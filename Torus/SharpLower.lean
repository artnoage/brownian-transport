module

public import Torus.BallToField
public import Torus.LowerTime
public import Torus.Compat

@[expose] public section

/-! The limiting torus field supplies a competitor at the full real-time
lower limit. The only hypothesis in the resulting lower comparison with
the ball is a local upper estimate for rational-side boxes in the ball. -/

namespace SharpTorus
open MeasureTheory Filter OMA.S_arxiv_2307_10325
open scoped Topology
noncomputable section

variable {d : ℕ} {p : ℝ} {Ω Ξ : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ]
  {P : Measure Ω} {W : Motion d Ω} {Y : ℕ → Ω → Vec d}
  {Q : Measure Ξ} [IsProbabilityMeasure Q] {V : Motion d Ξ} {X : ℕ → Ξ → Vec d}
  {h : BrownianSample Q V X (phase d)} {R : ProbabilityMeasure (CellSpace d)}

theorem SelectedField.lower_real (s : SelectedField p h R)
    (hd : Allowed d p) (hp : 0 < p) (hp' : p < 1) :
    limsup (fieldCost R p) atTop ≤ liminf (torusSeq p Q V X) atTop := by
  rw [← limsup_congr (s.profile_eq hp'), torus_liminf_grid hd hp hp' h]
  exact s.lower hd.dim hp hp'

/-- Unconditional selection and lower inequality under the Brownian hypotheses.
The cost in a box uses the exact local mass normalization of the question. -/
theorem torus_lower_field (hd : Allowed d p) (hp : 0 < p) (hp' : p < 1)
    (ht : BrownianSample Q V X (phase d)) :
    ∃ (R : ProbabilityMeasure (CellSpace d)) (s : SelectedField p ht R),
      LimitingPlan d p (s.model.profile p) (liminf (torusSeq p Q V X) atTop) ∧
      0 < liminf (torusSeq p Q V X) atTop ∧
      IsBoundedUnder (· ≤ ·) atTop (fieldCost R p) ∧
      limsup (fieldCost R p) atTop ≤ liminf (torusSeq p Q V X) atTop := by
  obtain ⟨R,s⟩ := exists_selected_field hd hp hp' ht
  refine ⟨R,s,?_,?_,?_,s.lower_real hd hp hp'⟩
  · rw [torus_liminf_grid hd hp hp' ht]
    exact s.plan hd.dim hp hp'
  · rw [torus_liminf_grid hd hp hp' ht]
    exact gridCost_liminf_pos hd hp hp' ht
  · obtain ⟨b,hb⟩ := (s.plan hd.dim hp hp').bounded hp hd
    apply isBoundedUnder_of_eventually_le (a := b)
    filter_upwards [eventually_map.mp hb, s.profile_eq hp'] with r hr he
    rwa [← he]

theorem SelectedField.lower_comparison (s : SelectedField p h R)
    (hd : Allowed d p) (hp : 0 < p) (hp' : p < 1)
    (hs : BrownianSample P W Y (ballInitial d)) (hi : BallRational s.model p P W Y) :
    limsup (ballSeq p P W Y) atTop ≤ liminf (torusSeq p Q V X) atTop :=
  (s.ball_limsup_le hd hp hp' hs hi).trans (s.lower_real hd hp hp')

/-- The sublinear part of the H3 implication for all samples follows from
a rational-side ball upper estimate for one representative and one selected field. -/
theorem SelectedField.h3 (s : SelectedField p h R)
    (hd : Allowed d p) (hp : 0 < p) (hp' : p < 1)
    (hs : BrownianSample P W Y (ballInitial d)) (hi : BallRational s.model p P W Y)
    {A : Type} [MeasurableSpace A] {L : Measure A} {U U' : Motion d A}
    {Z Z' : ℕ → A → Vec d} (hB : BrownianSample L U Z (ballInitial d))
    (hQ : BrownianSample L U' Z' (phase d)) {a b : ℝ} (hab : a < b)
    (hb : ∀ᶠ n in atTop, b < ballSeq p L U Z n) :
    ∀ᶠ T in atTop, a < torusSeq p L U' Z' T := by
  rw [ball_cost_sequence_unique hp hd.dim hB hs] at hb
  rw [torus_cost_sequence_unique hp hQ h]
  have hl : b ≤ liminf (torusSeq p Q V X) atTop := by
    rw [torus_liminf_grid hd hp hp' h]
    exact s.ball_bound hd hp hp' hs hi hb
  exact eventually_lt_of_lt_liminf (hab.trans_le hl) (isBoundedUnder_of_eventually_ge
    ((eventually_ge_atTop (0 : ℝ)).mono (torusSeq_nonneg p Q V X)))

end
end SharpTorus
