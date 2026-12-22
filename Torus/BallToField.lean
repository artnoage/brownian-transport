module

public import Torus.SelectedComparison
public import Torus.Compat

@[expose] public section

/-! One-sided comparison. The lower direction of the original question
uses only a local *upper* test on the ball. It needs no assumption on
observations of the ball optimizer or convergence of all the torus fields. -/

namespace SharpTorus
open MeasureTheory Filter OMA.S_arxiv_2307_10325
open scoped Topology
noncomputable section

variable {d : ℕ} {p : ℝ} {Ω Ξ : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ]
  {P : Measure Ω} {W : Motion d Ω} {Y : ℕ → Ω → Vec d}
  {Q : Measure Ξ} [IsProbabilityMeasure Q] {V : Motion d Ξ} {X : ℕ → Ξ → Vec d}
  {h : BrownianSample Q V X (phase d)} {R : ProbabilityMeasure (CellSpace d)}

theorem SelectedField.profile_eq (s : SelectedField p h R) (hp' : p < 1) :
    s.model.profile p =ᶠ[atTop] fieldCost R p := by
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  rw [CellModel.profile, if_pos hr, root, max_eq_left hp'.le, inv_one, Real.rpow_one]
  rfl

theorem SelectedField.ball_upper (s : SelectedField p h R)
    (hd : Allowed d p) (hp : 0 < p) (hp' : p < 1)
    (hs : BrownianSample P W Y (ballInitial d))
    (hi : BallRational s.model p P W Y) {b : ℝ}
    (hb : limsup (s.model.profile p) atTop < b) :
    ∀ᶠ n in atTop, ballSeq p P W Y n < b := by
  have H := (hi.levels hd hp (sublinear_gap hp hp' hd) hs).merge hp hd
  have hB := (s.plan hd.dim hp hp').bounded hp hd
  filter_upwards [H.upper_of_bounded hp hd hB hb, eventually_gt_atTop (0 : ℕ)] with n hn hn'
  simpa only [Function.comp_apply, root, max_eq_left hp'.le, inv_one, Real.rpow_one,
    ball_volume_formula hd.dim hs p hn'] using hn

theorem SelectedField.ball_limsup_le (s : SelectedField p h R)
    (hd : Allowed d p) (hp : 0 < p) (hp' : p < 1)
    (hs : BrownianSample P W Y (ballInitial d))
    (hi : BallRational s.model p P W Y) :
    limsup (ballSeq p P W Y) atTop ≤ limsup (fieldCost R p) atTop := by
  rw [← limsup_congr (s.profile_eq hp')]
  refine le_of_forall_gt_imp_ge_of_dense fun b hb ↦ ?_
  exact limsup_le_of_le (isCoboundedUnder_le_of_le atTop (ballSeq_nonneg hd P W Y))
    ((s.ball_upper hd hp hp' hs hi hb).mono fun _ h' ↦ h'.le)

theorem SelectedField.ball_bound (s : SelectedField p h R)
    (hd : Allowed d p) (hp : 0 < p) (hp' : p < 1)
    (hs : BrownianSample P W Y (ballInitial d))
    (hi : BallRational s.model p P W Y) {b : ℝ}
    (hb : ∀ᶠ n in atTop, b < ballSeq p P W Y n) :
    b ≤ liminf (gridCost p Q V X) atTop := by
  refine le_trans ?_ (s.lower hd.dim hp hp')
  by_contra! hlt
  obtain ⟨_, h₁, h₂⟩ := (hb.and (s.ball_upper hd hp hp' hs hi hlt)).exists
  exact h₁.not_ge h₂.le

end
end SharpTorus
