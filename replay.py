#!/usr/bin/env python3
"""Rebuild the paper's Lean sources in isolation and check the exported theorems."""

import argparse
import concurrent.futures
import hashlib
import os
import re
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent
MATHLIB = "c44e0c8ee63ca166450922a373c7409c5d26b00b"
TOOLCHAIN = "leanprover/lean4:v4.19.0"
LEAN_COMMIT = "6caaee842e94"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
THEOREMS = ("KneserPoulsen.volume_d_plus_four", "KneserPoulsen.four_dimensions_eight_balls",
            "KneserPoulsen.csikos_power_variation")
AXIOMS = re.compile(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", re.MULTILINE)
EXTERNAL = {"Mathlib", "Lean", "Std", "Init", "Batteries", "Aesop", "Qq"}
FORBIDDEN = re.compile(r"\b(?:sorry|admit|axiom|native_decide|sorryAx|unsafe|partial)\b")


def run(command, cwd, env):
    process = subprocess.run(command, cwd=cwd, env=env, text=True,
                             stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if process.returncode:
        raise RuntimeError(f"{Path(command[0]).name} failed\n{process.stdout}")
    return process.stdout.strip()


def parse_source(source):
    # Strip nested Lean comments before checking proof placeholders and imports.
    clean = []
    depth = 0
    i = 0
    while i < len(source):
        if source.startswith("/-", i):
            depth += 1
            i += 2
        elif depth and source.startswith("-/", i):
            depth -= 1
            i += 2
            clean.append(" ")
        elif not depth and source.startswith("--", i):
            end = source.find("\n", i)
            i = len(source) if end < 0 else end
        else:
            char = source[i]
            if not depth or char == "\n":
                clean.append(char)
            i += 1
    if depth:
        raise ValueError("unclosed block comment")
    code = "".join(clean)
    if FORBIDDEN.search(code):
        raise ValueError(f"forbidden proof token {FORBIDDEN.search(code).group()!r}")
    imports = []
    for line in code.splitlines():
        if line.strip().startswith("import "):
            imports.extend(line.strip().split()[1:])
    return imports


def check_axioms(output):
    if re.search(r"uses ['‘]sorry|\bsorryAx\b", output):
        raise ValueError(f"Lean reported an unfinished proof\n{output}")
    seen = {}
    for theorem, names in AXIOMS.findall(output):
        actual = {x.strip() for x in names.split(",") if x.strip()}
        if not actual <= ALLOWED:
            raise ValueError(f"{theorem} uses unexpected axioms {sorted(actual - ALLOWED)}")
        seen[theorem] = sorted(actual)
    return seen


def replay(args):
    env = os.environ.copy()
    for name in ("LEAN_PATH", "LEAN_SRC_PATH", "LEAN_SYSROOT", "LEAN_OPTS", "LAKE_OVERRIDE_LEAN"):
        env.pop(name, None)
    mathlib = Path(args.mathlib).expanduser().resolve()
    if (ROOT / "lean-toolchain").read_text().strip() != TOOLCHAIN:
        raise ValueError("incorrect toolchain pin in the paper")
    if run(["git", "rev-parse", "HEAD"], mathlib, env) != MATHLIB:
        raise ValueError(f"mathlib checkout must be at {MATHLIB}")
    if run(["git", "status", "--porcelain", "--untracked-files=no"], mathlib, env):
        raise ValueError("mathlib contains modifications to tracked files")
    lake = shutil.which(args.lake)
    if not lake:
        raise ValueError("Lake is missing; pass --lake /path/to/lake")
    # A normal paper checkout keeps all transitive packages next to mathlib.
    # A separately maintained mathlib checkout has its own Lake workspace.
    workspace = ROOT if mathlib == (ROOT / ".lake/packages/mathlib").resolve() else mathlib
    version = run([lake, "env", "lean", "--version"], workspace, env)
    if not re.search(r"version 4\.19\.0,", version) or LEAN_COMMIT not in version:
        raise ValueError(f"unexpected Lean version {version}")
    sysroot = Path(run([lake, "env", "lean", "--print-prefix"], workspace, env))
    lean = sysroot / "bin" / ("lean.exe" if os.name == "nt" else "lean")
    dependencies = run([lake, "env", "lean", "--print-libdir"], workspace, env)
    # Lake exposes package library locations in LEAN_PATH, often relative to its checkout.
    lake_path = run([lake, "env", sys.executable, "-c",
                     "import os; print(os.environ['LEAN_PATH'])"], workspace, env)
    local_objects = (ROOT / ".lake/build").resolve()
    package_paths = []
    for raw_path in lake_path.split(os.pathsep):
        path = (workspace / raw_path).resolve()
        if raw_path and path != ROOT and local_objects not in path.parents:
            package_paths.append(path)
    if not (mathlib / ".lake/build/lib/lean/Mathlib/Tactic.olean").is_file():
        raise ValueError("compiled mathlib cache missing: run 'lake exe cache get' in mathlib")
    checker = ROOT / "tools/KernelReplay.lean"
    checker_source = checker.read_bytes()
    sources = {p.stem: p.read_bytes() for p in sorted(ROOT.glob("*.lean"))}
    if "DPlusFour" not in sources:
        raise ValueError("DPlusFour.lean missing")
    graph = {}
    for name, data in sources.items():
        imported = parse_source(data.decode("utf-8"))
        missing = [x for x in imported if x.split(".")[0] not in EXTERNAL and x not in sources]
        if missing:
            raise ValueError(f"{name} imports missing modules {missing}")
        graph[name] = {x for x in imported if x in sources}
    reachable = set()
    stack = ["DPlusFour"]
    while stack:
        name = stack.pop()
        if name not in reachable:
            reachable.add(name)
            stack.extend(graph[name])
    digest = hashlib.sha256()
    for name, data in sources.items():
        digest.update(f"{name}.lean\0".encode() + hashlib.sha256(data).digest())

    with tempfile.TemporaryDirectory(prefix="kp-lean-replay-") as temp:
        src, out = Path(temp) / "source", Path(temp) / "objects"
        src.mkdir()
        out.mkdir()
        for name, data in sources.items():
            (src / f"{name}.lean").write_bytes(data)
        env["LEAN_PATH"] = os.pathsep.join(map(str, [out, *package_paths, Path(dependencies)]))

        def compile_one(name):
            output = run([lean, "-R", str(src), "-o", str(out / f"{name}.olean"),
                          str(src / f"{name}.lean")], src, env)
            check_axioms(output)

        completed = set()
        remaining = set(sources)
        with concurrent.futures.ThreadPoolExecutor(max_workers=args.jobs) as pool:
            running = {}
            while remaining or running:
                for name in sorted(remaining):
                    if len(running) >= args.jobs:
                        break
                    if graph[name] <= completed:
                        running[pool.submit(compile_one, name)] = name
                        remaining.remove(name)
                if not running:
                    raise ValueError(f"cycle in project imports: {sorted(remaining)}")
                done, _ = concurrent.futures.wait(running, return_when=concurrent.futures.FIRST_COMPLETED)
                for future in done:
                    name = running.pop(future)
                    try:
                        future.result()
                    except Exception as exc:
                        raise RuntimeError(f"{name}.lean: {exc}") from exc
                    completed.add(name)
                    print(f"[{len(completed):2d}/{len(sources)}] {name}", file=sys.stderr, flush=True)
        audit = src / "CheckExports.lean"
        audit.write_text("import DPlusFour\n" + "".join(
            f"#check {t}\n#print axioms {t}\n" for t in THEOREMS), encoding="utf-8")
        output = run([lean, "-R", str(src), str(audit)], src, env)
        audit_axioms = check_axioms(output)
        if set(audit_axioms) != set(THEOREMS):
            raise ValueError(f"missing or unexpected theorem reports\n{output}")
        kernel_checker = src / "KernelReplay.lean"
        kernel_checker.write_bytes(checker_source)
        kernel_report = run([lean, "--run", str(kernel_checker), str(sysroot), *sorted(sources)], src, env)
        if not re.fullmatch(r"Kernel replay: \d+ logical declarations in " + str(len(sources))
                            + r" project modules; \d+ compiler-generated execution helpers excluded", kernel_report):
            raise ValueError(f"unexpected independent kernel replay output: {kernel_report}")
    if {p.stem: p.read_bytes() for p in ROOT.glob("*.lean")} != sources or checker.read_bytes() != checker_source:
        raise ValueError("publication sources changed during verification; rerun the new snapshot")
    print("Kneser–Poulsen volume inequalities for d+4 balls")
    print(f"Lean toolchain: {TOOLCHAIN} ({LEAN_COMMIT})")
    print(f"mathlib revision: {MATHLIB}")
    print(f"Lean module sources successfully rebuilt: {len(sources)}")
    print(f"Modules in DPlusFour import closure: {len(reachable)}")
    print(f"Lean source set SHA-256: {digest.hexdigest()}")
    for theorem in THEOREMS:
        print(f"{theorem}: {', '.join(audit_axioms[theorem])}")
    print(kernel_report)
    print("Result: PASS")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--mathlib", default=str(ROOT / ".lake/packages/mathlib"),
                        help="pinned mathlib checkout with compiled dependencies")
    parser.add_argument("--lake", default="lake", help="Lean 4.19.0 Lake executable")
    parser.add_argument("--jobs", type=int, choices=range(1, 9), default=3,
                        help="number of simultaneous Lean processes (1–8)")
    try:
        replay(parser.parse_args())
    except (OSError, ValueError, RuntimeError) as error:
        sys.exit(str(error))
