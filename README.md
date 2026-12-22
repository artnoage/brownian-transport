# Brownian transport on the ball and the flat torus: Lean 4 proof

Run a Brownian motion on the flat torus of dimension $d$ for a long time $T$. Move the mass of its occupation measure to the uniform measure, where a unit of mass moved over a distance $a$ costs $a^p$. Mariani and Trevisan ([arXiv:2307.10325v2](https://arxiv.org/abs/2307.10325v2)) showed that the expected cost is asymptotically at most $c\,T^{1-p/(d-2)}$, where $c$ is the constant of the corresponding limit for independent Brownian paths in a ball. They asked (Section 1.3, question 1) whether this bound is the limit.

**Theorem** (`BrownianTransport.common_limit`). It is, for $d=3$ and $0<p<1/2$, for $d=4$ and $0<p<1$, and for $d\ge5$ and every $p>0$. The ball limit, which is due to Mariani and Trevisan (Theorem 1.1), is proved again, with the same constant $0<c<\infty$.

The theorem concerns expected costs. It gives no value for $c$ and no almost sure statement.

The proof is written out in the paper [Brownian transport on the ball and the flat torus](https://doi.org/10.5281/zenodo.25534857).

## Files

| File | Content |
| --- | --- |
| [`Challenge.lean`](Challenge.lean) | The definitions and the statement, for a reader to audit. It imports only Mathlib. |
| [`Solution.lean`](Solution.lean) | The same statement, proved from `Torus.Result`. |
| [`Torus/`](Torus) | The proof. Start at [`Result.lean`](Torus/Result.lean). |
| [`comparator.json`](comparator.json), [`formalization.yaml`](formalization.yaml) | Settings and metadata for the [Palomar registry](https://palomar-registry.org). |

## How the proof goes

1. After rescaling, the occupation seen from a typical place has the same limit law for both experiments ([`UniqueField`](Torus/UniqueField.lean)).
2. The cost per volume is asymptotically at most the cost on a large cube of this limiting random measure ([`AllTorus`](Torus/AllTorus.lean), [`BallLargePower`](Torus/BallLargePower.lean)).
3. For the lower bound the optimal plan is not cut into boxes. The whole plan is passed to a stationary limit ([`FieldEnergy`](Torus/FieldEnergy.lean)).
4. That one plan gives plans on large cubes. For $p<1$ the edges that cross the boundary are replaced directly ([`Crossing`](Torus/Crossing.lean)). For $p\ge1$ a smooth cutoff is used, and averaging the plan with its mirror image cancels the main error ([`SymmetricCost`](Torus/SymmetricCost.lean), [`SourceCancellation`](Torus/SourceCancellation.lean)).

## What was known

| Part of the theorem | Status |
| --- | --- |
| Ball limit | Known: Mariani and Trevisan, Theorem 1.1. Proved again here. |
| Torus, upper bound | Known: Mariani and Trevisan. Proved again here. |
| Torus limit, $d\ge5$, $p>1$ | Not stated in the literature we know, but it follows from Corollary 8.10 of [Goldman, Huesmann, Trevisan and Wachtel](https://hexagonmath.org/2611.01214v1), and for $p=2$ from [Huesmann, Goldman and Trevisan](https://arxiv.org/abs/2409.08612v2). This is a second proof. |
| Torus limit, $p\le1$ | A search up to 22 December 2026 found no earlier proof. |

For $p\ge1$ the method has the same outline as that of Goldman, Huesmann, Trevisan and Wachtel, whose preprint we had read before our proof was complete.

## Check it

Lean 4.37.1 and Mathlib v4.37.1 are pinned. With [elan](https://github.com/leanprover/elan) installed:

```sh
lake exe cache get
lake build
echo 'import Solution
#print axioms BrownianTransport.common_limit' > /tmp/ax.lean && lake env lean /tmp/ax.lean
lake env leanchecker --fresh Solution
```

The only `sorry` is the one in `Challenge.lean`. The proof depends on `propext`, `Classical.choice` and `Quot.sound`.

## About this branch

This is a port of the modules on the [`main`](https://github.com/artnoage/brownian-transport/tree/main) branch, which use Lean 4.33.1, to the module system and Lean 4.37.1. The mathematical content is unchanged. The [`main`](https://github.com/artnoage/brownian-transport/tree/main) branch also has the text, the film and the single-file version for [Left to Solve](https://lefttosolve.com/p/arxiv-2307.10325).

## Credits

Author: Vaios Laschos. The proof and the Lean code were produced by AI systems (Codex, Gemini, Hermes and Claude) working under his direction. The formal statement was written by [@OriRune](https://github.com/OriRune) for Left to Solve. See [LICENSE](LICENSE) and [NOTICE](NOTICE).
