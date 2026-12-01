# The Kneser–Poulsen volume inequalities for d+4 balls

**Peiwei Wu and Qian Peng** · Preprint and formal proof · 28 November 2026

For a finite family of at most **d+4 balls in Euclidean d-space**, with d ≥ 3, expanding every pairwise center distance weakly increases the volume of the union and weakly decreases the volume of the common intersection. Each ball keeps its own radius. Radii may vanish and centers may coincide.

The result covers eight arbitrary balls in four dimensions. Bezdek identified d+4 balls as the next case in 2008. Bezdek and Lángi later stated it as Open Problem 13. [2008 paper, §6](https://arxiv.org/pdf/0903.4846#page=6) · [2019 monograph](https://doi.org/10.1201/9780429274572-3)

[Read on Hexagon](https://hexagonmath.org/2611.01327v1) · [Hexagon PDF](https://hexagonmath.org/pdf/2611.01327v1) · [Archived version on Zenodo](https://doi.org/10.5281/zenodo.24623358) · [Repository PDF](DPlusFourBalls.pdf) · [LaTeX source](DPlusFourBalls.tex) · [Main Lean theorem](DPlusFour.lean) · [Verification record](verification.txt) · [Prior-art search](prior-art.md)

## Formal proof

The proof works with mathlib's standard Euclidean metric and Lebesgue measure. The main declaration is `KneserPoulsen.volume_d_plus_four`. Its hypotheses concern the dimension, the number of balls, the radii and the endpoint pairwise distances. The specialization `KneserPoulsen.four_dimensions_eight_balls` is also included.

| Step | Lean source |
| --- | --- |
| Exact three-dimensional wedge integral and convexity in squared radius | [WedgeIdentity.lean](WedgeIdentity.lean), [WedgeConvex.lean](WedgeConvex.lean) |
| Convexity on the clipped power-diagram walls | [WallTheorem.lean](WallTheorem.lean), [ActualWall.lean](ActualWall.lean) |
| Derivative of each real cell and the near/far Csikós identity in the general position used here | [VariationSite.lean](VariationSite.lean), [DPlusFour.lean](DPlusFour.lean) |
| Return from four auxiliary dimensions to the prescribed endpoints | [VolumeDescent.lean](VolumeDescent.lean), [RegularizedDescent.lean](RegularizedDescent.lean) |

For a normal checkout with the toolchain in `lean-toolchain`, run the following commands from the repository root.

```sh
lake exe cache get
python3 replay.py
```

The replay uses a fresh build directory, checks the pinned dependencies, reports the axioms of the exported declarations, and checks project proofs again with Lean’s kernel replay facility. For an existing mathlib checkout at the pinned revision, supply `--mathlib /path/to/mathlib4`. A standard Lake build is also available with `lake build`.

## 作者与结果

Peiwei Wu 和 Qian Peng 证明了任意维数 d ≥ 3、至多 d+4 个欧氏球的并集与公共交集体积不等式，包括四维任意八球。球心可以重合，每个球可以有自己的半径。代码给出了截球凸性、证明所需的 Csikós 变分公式和端点降维的完整证明。

## Author contributions and use of AI

Peiwei Wu and Qian Peng jointly directed the study, selected the four-dimensional eight-ball question and its generalization, and specified the scope of the volume comparisons and their formal verification. They used OpenAI Codex to search the literature, develop the reductions and proofs, implement and test the Lean formalization, and draft and edit the manuscript.

## Further work on expansive motions

The [pairwise slack note](https://github.com/PEIWEIWU-AYS/peiweiwu-ays.github.io/tree/codex/research-archives/highdim-independent) gives a sufficient criterion for expansions in which individual distance increases cover the distortion of a low-dimensional projection. The [three-dimensional eight-ball note](https://github.com/PEIWEIWU-AYS/peiweiwu-ays.github.io/tree/codex/research-archives/eight-ball-local-descent) rules out local minima in two specified theta-graph branches. The eight-ball question for arbitrary placements remains open in these notes.
