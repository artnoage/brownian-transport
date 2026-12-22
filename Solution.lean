module

public import Torus.Result

public section

/-! The proof is in `Torus`. `Torus.Result` proves the statement of `Challenge` under its original name. -/

open Filter MeasureTheory ProbabilityTheory OMA.S_arxiv_2307_10325
open scoped NNReal ENNReal BigOperators Topology

/-- **Brownian transport on the ball and the flat torus.** Let `d = 3` and `0 < p < 1/2`, or `d = 4` and `0 < p < 1`,
or `d ≥ 5` and `p > 0`. There is one constant `c > 0`, depending only on `d` and `p`, such that
* for `n` independent Brownian motions started uniformly on the unit sphere, the expected cost of transporting their
  occupation of the unit ball to the uniform measure, divided by `(n / capacity)^(1 - p/(d-2))` times the volume of the ball,
  tends to `c` as `n → ∞`;
* for one Brownian motion on the flat torus started uniformly, the expected cost of transporting its occupation measure up
  to time `T` to the uniform measure, divided by `T^(1 - p/(d-2))`, tends to `c` as `T → ∞` along the real numbers. -/
theorem BrownianTransport.common_limit :
    ∀ (d : ℕ) (p : ℝ), 0 < p →
      (((d = 3 ∨ d = 4) ∧ p < ((d : ℝ) - 2) / 2) ∨ 5 ≤ d) →
      ∃ c : ℝ, 0 < c ∧
        ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
          (W₁ W₂ : Motion d Ω) (Y₁ Y₂ : ℕ → Ω → Vec d),
          BrownianSample P W₁ Y₁ (ballInitial d) →
          BrownianSample P W₂ Y₂ (volume.restrict (fundamentalCube d)) →
          Tendsto (fun n : ℕ =>
            (∫ ω, uniformCost p (fun x y => euclideanNorm (x - y)) (unitBall d)
              (ballOccupation W₁ Y₁ n ω) ∂P) /
                (((n : ℝ) / ballCapacity d) ^ exponent d p * (volume (unitBall d)).toReal))
            atTop (𝓝 c) ∧
          Tendsto (fun T : ℝ =>
            (∫ ω, uniformCost p flatDistance (fundamentalCube d)
              (torusOccupation W₂ Y₂ T ω) ∂P) / (T ^ exponent d p))
            atTop (𝓝 c) := by
  exact OMA.S_arxiv_2307_10325.main
