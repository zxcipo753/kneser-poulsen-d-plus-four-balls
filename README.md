# The Kneser–Poulsen volume inequalities for d+4 balls

**Peiwei Wu and Qian Peng** · Revised preprint · 4 December 2026

**[Cite the revised preprint on Zenodo](https://doi.org/10.5281/zenodo.24788523)** · [Revised manuscript (PDF)](DPlusFourBalls.pdf) · [LaTeX](DPlusFourBalls.tex) · [Bibliography](reference.bib) · [First version on Zenodo](https://doi.org/10.5281/zenodo.24623358)

In Euclidean dimension **d ≥ 3**, expanding the distances between the centers of at most **d+4 balls** weakly increases their union volume and weakly decreases their common intersection volume. Each ball keeps its own radius, which may be zero. Theorem 1 answers Open Problem 13 of Bezdek and Lángi. [Problem statement](https://doi.org/10.1201/9780429274572-3)

**Theorem 2** allows an arbitrary number of balls. The union comparison holds if each pairwise intersection in the initial configuration meets at most **d+2 other balls**. Igors Gorbovickis suggested this extension of his **d+1** bound. Section 5 gives the analytic proof. The Lean archive verifies Theorem 1. [Higher-dimensional derivative method](https://arxiv.org/abs/1006.0531) · [Previous local intersection bound](https://doi.org/10.55016/ojs/cdm.v9i1.62082)

The first public version and its verification record are preserved in the [original repository](https://github.com/PEIWEIWU-AYS/kneser-poulsen-d-plus-four-balls/releases/tag/v1.0.0) and [Zenodo archive](https://doi.org/10.5281/zenodo.24623358). Earlier manuscript versions are available on [arXiv](https://arxiv.org/abs/2612.00056v1) and [Hexagon](https://hexagonmath.org/2611.01327v1).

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

## Author contributions and use of AI

Peiwei Wu and Qian Peng selected the eight-ball problem in four dimensions following their work on seven balls, and directed the study of both volume inequalities for arbitrary radii. They used OpenAI Codex to investigate the higher-dimensional lift, develop the clipped-ball convexity argument, search the literature, implement and test the Lean formalization, and draft and revise the manuscript.

## Further work on expansive motions

The [pairwise slack note](https://github.com/PEIWEIWU-AYS/peiweiwu-ays.github.io/tree/codex/research-archives/highdim-independent) gives a sufficient criterion for expansions in which individual distance increases cover the distortion of a low-dimensional projection. The [three-dimensional eight-ball note](https://github.com/PEIWEIWU-AYS/peiweiwu-ays.github.io/tree/codex/research-archives/eight-ball-local-descent) rules out local minima in two specified theta-graph branches. The eight-ball question for arbitrary placements remains open in these notes.
