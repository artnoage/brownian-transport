module

public import Torus.SharpPrice
public import Torus.BallTransfer
public import Torus.BallSource
public import Torus.Compat

@[expose] public section

/-! The sublinear part of the common-limit conjecture. The final theorem
uses the original target statement with one extra hypothesis, p < 1. -/

namespace SharpTorus
open MeasureTheory ProbabilityTheory Filter OMA.S_arxiv_2307_10325
open scoped ENNReal Topology
noncomputable section

variable {d : ℕ} {p : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  {W : Motion d Ω} {Y : ℕ → Ω → Vec d} {R : ProbabilityMeasure (CellSpace d)}

theorem CommonField.ball_observations (u : CommonField R) (hd : 3 ≤ d)
    (h : BrownianSample P W Y (ballInitial d)) :
    BallObservations u.model P W Y := by
  have := brownianSample_isProbabilityMeasure h
  exact u.ball_of_source hd h (fun hsrc ↦ ballSource_tendsto hd h hsrc)

theorem CommonField.ball_energy_of_gap (u : CommonField R) (hd : Allowed d p) (hp : 0 < p)
    (hg : p < ((d : ℝ) - 2) / 2) (h : BrownianSample P W Y (ballInitial d)) :
    FieldTransport u.model p (liminf (ballSeq p P W Y) atTop) := by
  obtain ⟨_,_,_,_,hu,_⟩ := two_sided_bounds hd.dim hp hg
  apply u.ball_energy hd hp h (u.ball_observations hd.dim h)
  exact (isBoundedUnder_of_eventually_le
    ((tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (ballCapacity d))).mono
      fun _ hn ↦ (hu h hn).2)).isCoboundedUnder_ge

theorem CommonField.sharp_of_correction (u : CommonField R) (hd : Allowed d p) (hp : 0 < p)
    (hg : p < ((d : ℝ)-2)/2) (hc : u.model.Correction p) : SharpLimit d p := by
  let h := canonical_brownianSample d (ballInitial d)
  exact u.sharp_of_gap hd hp hg h (u.ball_observations hd.dim h) hc

/-- All the specified sublinear powers, with the same positive constant
for the two global costs, the field cost, and the local box-price limit. -/
theorem sublinear_sharp_limit (hd : Allowed d p) (hp : 0 < p) (hp' : p < 1) :
    SharpLimit d p := by
  obtain ⟨R,u,_⟩ := unique_common_field hd.dim
  exact u.sharp_of_correction hd hp (sublinear_gap hp hp' hd) (u.model.correction_of_lt_one hp')

theorem low_dimensions (hd : d = 3 ∨ d = 4) (hp : 0 < p)
    (hg : p < ((d : ℝ)-2)/2) : SharpLimit d p := by
  apply sublinear_sharp_limit (Or.inl ⟨hd,hg⟩) hp
  rcases hd with rfl | rfl <;> norm_num at hg <;> linarith

theorem main_sublinear :
    ∀ (d : ℕ) (p : ℝ), 0 < p → p < 1 →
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
  intro d p hp hp' hd
  have h := sublinear_sharp_limit hd hp hp'
  exact ⟨_,h.positive,fun _ _ _ _ _ _ _ _ hs ht ↦ ⟨h.ball hs,h.torus ht⟩⟩

end
end SharpTorus
