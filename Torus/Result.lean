module

public import Torus.FixedPrice
public import Torus.SourceCancellation
public import Torus.Compat

@[expose] public section

/-! Common sharp asymptotics for Brownian occupation measures.
The final statement is printed verbatim from the pinned problem. -/

namespace SharpTorus
open MeasureTheory ProbabilityTheory Filter OMA.S_arxiv_2307_10325 OMA.R_arxiv_2307_10325_R1
open scoped ENNReal NNReal Topology
noncomputable section

variable {d : ℕ} {R : ProbabilityMeasure (CellSpace d)} {p : ℝ}

theorem CommonField.correction (u : CommonField R) (hd : Allowed d p) :
    u.model.Correction p :=
  u.all_correction hd (fun h5 hp ↦ u.symmetric_cancellation h5 hp)

theorem CommonField.sharp_limits (u : CommonField R) (hd : Allowed d p) (hp : 0 < p) :
    0 < u.priceLimit p ∧
    (∀ {A : Type} [MeasurableSpace A] {L : Measure A} {B : Motion d A} {Z : ℕ → A → Vec d},
      BrownianSample L B Z (ballInitial d) → Tendsto (ballSeq p L B Z) atTop (𝓝 (u.priceLimit p))) ∧
    (∀ {A : Type} [MeasurableSpace A] {L : Measure A} {B : Motion d A} {Z : ℕ → A → Vec d},
      BrownianSample L B Z (phase d) → Tendsto (torusSeq p L B Z) atTop (𝓝 (u.priceLimit p))) :=
  u.limits_of_correction hd hp (u.correction hd)

/-- The expected local box cost per volume also tends to the global constant. -/
theorem sharp_limit (hd : Allowed d p) (hp : 0 < p) : SharpLimit d p := by
  obtain ⟨R,u,_⟩ := unique_common_field hd.dim
  exact u.sharp_all_of_correction hd hp (u.correction hd)

theorem common_limit (hd : Allowed d p) (hp : 0 < p) : CommonLimitAt d p :=
  (sharp_limit hd hp).common

theorem sharp_torus : Goal ∧ H1 ∧ H2 ∧ H3 :=
  goal_and_r1_of_common_limits (fun _ _ hp hd ↦ common_limit hd hp)

theorem ball_limit_R1 : H1 := sharp_torus.2.1
theorem upper_R1 : H2 := sharp_torus.2.2.1
theorem lower_R1 : H3 := sharp_torus.2.2.2

end
end SharpTorus

namespace OMA.S_arxiv_2307_10325

open Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal BigOperators Topology

noncomputable section

theorem main :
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
  exact SharpTorus.sharp_torus.1

end

end OMA.S_arxiv_2307_10325

theorem OMA.solution : type_of% @OMA.S_arxiv_2307_10325.main :=
  OMA.S_arxiv_2307_10325.main
