# Brownian transport on the ball and the flat torus

A path paints the places it visits. What does it cost to spread that paint evenly? A shortcut across a seam can make a single trip 576 times cheaper. In the limit studied here, shortcuts cannot lower the leading price of the whole painting.

**[Download the film · 24:02](https://github.com/artnoage/brownian-transport/releases/download/v1.0/brownian-transport.mp4)** · [Release and captions](https://github.com/artnoage/brownian-transport/releases/tag/v1.0) · [Paper](paper/brownian-transport.pdf) · [DOI](https://doi.org/10.5281/zenodo.25534857) · [TeX](paper/brownian-transport.tex) · [Lean theorem](Torus/Result.lean)

[![The film shows a cyan Brownian path and the uniform gold distribution of the same mass.](film/preview.jpg)](https://github.com/artnoage/brownian-transport/releases/tag/v1.0)

The animated film builds the argument from a two-tap transport problem to the boundary repair. It includes English narration by George via ElevenLabs, switchable English subtitles and 17 chapter markers. The [transcript](film/transcript.md), [chapter list](film/chapters.txt), [SRT](film/brownian-transport.en.srt) and [WebVTT](film/brownian-transport.en.vtt) are available separately. Its two-dimensional diagrams are illustrations.

## The theorem

This repository gives a Lean proof of [Left to Solve problem arxiv-2307.10325](https://lefttosolve.com/p/arxiv-2307.10325), based on [Mariani and Trevisan, §1.3, question 1](https://arxiv.org/abs/2307.10325v2). Write $\mathcal C_{p,U}$ for the minimum cost of transporting the occupation in $U$ to the uniform measure of the same mass there. Each unit transported a distance $a$ costs $a^p$.

* On the unit ball $D$, $\sigma_n$ sums the occupations of $n$ independent Brownian motions started uniformly on the sphere and run forever. The distance is Euclidean.
* On the unit flat torus, $\mu_T$ is the occupation of one uniformly started Brownian motion up to real time $T$. The distance is periodic.

With $\alpha=1-p/(d-2)$ and $a_d=2\pi^{d/2}/\Gamma(d/2-1)$, the result is

$$
\lim_{n\to\infty}
\frac{\mathbb E\,\mathcal C_{p,D}(\sigma_n)}{|D|(n/a_d)^\alpha}
=
\lim_{T\to\infty}
\frac{\mathbb E\,\mathcal C_{p,\mathbb T^d}(\mu_T)}{T^\alpha}
= c_{d,p}\in(0,\infty).
$$

| Dimension | Powers covered |
| --- | --- |
| 3 | $0<p<1/2$ |
| 4 | $0<p<1$ |
| 5 and higher | Every $p>0$ |

The cost retains the actual mass and has no root. The expectation is taken before the limit. The result gives no numerical value for the constant or almost sure convergence claim. [`SharpTorus.sharp_limit`](Torus/Result.lean) also identifies the same constant as the limit of expected costs per volume in growing cubes of a stationary random measure.

## Follow the argument

| Film | Question | Paper | Lean entry points |
| --- | --- | --- | --- |
| 00:00 | Why can the order of averaging and optimizing change the answer? | §1, §2.1 | [Problem](Torus/Problem.lean), [Assembly](Torus/Assembly.lean) |
| 03:47 | What fixes the exponent, and where might a constant come from? | §2.2–2.5 | [Scales](Torus/Scales.lean), [BallMoments](Torus/BallMoments.lean) |
| 07:39 | Why do both experiments give the same cost in a fixed cube? | §4, §5.1 | [TorusRenewal](Torus/TorusRenewal.lean), [PowerMesh](Torus/PowerMesh.lean), [CommonPrices](Torus/CommonPrices.lean) |
| 09:25 | What does it cost to merge locally uniform boxes? | §5.2–5.3 | [WeightedDyadic](Torus/WeightedDyadic.lean), [BallLargePower](Torus/BallLargePower.lean) |
| 12:05 | Can a cheap plan survive in an infinite landscape? | §6 | [MarkLimit](Torus/MarkLimit.lean), [FieldEnergy](Torus/FieldEnergy.lean) |
| 13:57 | Why does direct repair stop working at one? | §7, §8.1 | [Crossing](Torus/Crossing.lean), [TwoScaleRepair](Torus/TwoScaleRepair.lean) |
| 16:38 | What cancels the long-distance error? | §8.5–8.6 | [SymmetricCost](Torus/SymmetricCost.lean), [BoxDrift](Torus/BoxDrift.lean), [SourceCancellation](Torus/SourceCancellation.lean) |
| 21:03 | Why does the inequality loop close? | §9 | [FixedPrice](Torus/FixedPrice.lean), [SharpPrice](Torus/SharpPrice.lean), [Result](Torus/Result.lean) |

Mariani and Trevisan identified the positive ball limit and obtained the torus upper bound. The reverse comparison is the main difficulty. The proof uses local limits, stationary plans and a repair that preserves the signs of the jumps. For $p>1$ the torus limit can also be deduced from a preprint of Goldman, Huesmann, Trevisan and Wachtel. The [paper](paper/brownian-transport.pdf) gives that argument in §10 and says what is new. See also [the historical notes and sources](film/reading.md).

## Check the proof

The modular proof has 283 modules plus an [axiom audit](Torus/Audit.lean). [Result.lean](Torus/Result.lean) proves `OMA.S_arxiv_2307_10325.main` verbatim and then `OMA.solution`. It also proves the three obligations of the existing [R1 reduction](statements/arxiv-2307.10325.R1.lean) in `SharpTorus.sharp_torus`.

Lean 4.33.1 and the Mathlib revision are pinned in [lean-toolchain](lean-toolchain) and [lakefile.toml](lakefile.toml). With Lean via elan, Lake and Python 3 installed, run the following from the repository root.

```sh
python3 scripts/goal.py --check
lake update
lake exe cache get
lake build Torus.Result
lake env lean Torus/Audit.lean
lake env leanchecker --fresh Torus.Result
```

The [input snapshots](statements) preserve the upstream statements for comparison. The original problem file contains the upstream `sorry`. The modular proof imports neither snapshot. It uses [the definitions and proposition](Torus/Problem.lean) and proves the full target. The fresh check and the [saved evidence](code-checks) serve different purposes. To inspect the recorded run, use `python3 scripts/audit.py --replayed`.

The [single-file export](challenge/arxiv-2307.10325.lean) imports the original challenge statement. Run `lake env python3 scripts/check_single.py` to compile it in isolation and check the type and dependencies of `OMA.solution`. The [size and verification record](code-checks/README.md#challenge-policy) explains how the export became 16.4% smaller. The modular proof and film remain unchanged.

The 2,691,223-byte export exceeds the ordinary 512 KiB cap. We have requested a [size allowance](https://github.com/lefttosolve2/open-math-agents/issues/327661) for the [single proof](https://github.com/lefttosolve2/open-math-agents/pull/327650). The [ball reduction](https://github.com/lefttosolve2/open-math-agents/pull/327728) and [two comparison reductions](https://github.com/lefttosolve2/open-math-agents/pull/327769) are a second route through the existing R1. Each reduction leaves explicit mathematical steps to prove. See [Left to Solve](https://lefttosolve.com/p/arxiv-2307.10325) for the official verdict.

## Lean 4.37.1

The branch [`palomar`](https://github.com/artnoage/brownian-transport/tree/palomar) has the modular proof for Lean 4.37.1 and the module system. Its [`Challenge.lean`](https://github.com/artnoage/brownian-transport/blob/palomar/Challenge.lean) states the theorem with a short explanation of every definition.

## Credits and sources

Author: Vaios Laschos. The proof, its formalization in Lean and the first draft of the paper were produced by AI systems (Codex, Gemini, Hermes and Claude) working under the direction of the author. To cite this work, use the [paper](https://doi.org/10.5281/zenodo.25534857), which is available under CC BY 4.0. The original formal statement is credited to [@OriRune](https://github.com/OriRune) and the R1 reduction to [@skycreeper233](https://github.com/skycreeper233). See the [upstream repository](https://github.com/lefttosolve2/open-math-agents), [LICENSE](LICENSE) and [NOTICE](NOTICE).

The [TeX source](paper) of the paper compiles with `latexmk -pdf brownian-transport.tex` in `paper/`.
