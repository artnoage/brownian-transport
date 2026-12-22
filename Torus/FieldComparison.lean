module

public import Torus.BallBoxLimit
public import Torus.Compat

@[expose] public section

/-! Conditional field identification. The remaining hypothesis for the
lower comparison concerns only local mass moments in the selected field.
One partition at each prescribed accuracy suffices. -/

namespace SharpTorus
open MeasureTheory ProbabilityTheory Filter OMA.S_arxiv_2307_10325
open scoped ENNReal Topology
noncomputable section

variable {d : ℕ} {p b r : ℝ} {M : CellModel d}
  {Ω Ξ : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ]
  {P : Measure Ω} {W : Motion d Ω} {Y : ℕ → Ω → Vec d}
  {Q : Measure Ξ} [IsProbabilityMeasure Q] {V : Motion d Ξ} {X : ℕ → Ξ → Vec d}
  {h : BrownianSample Q V X (phase d)} {R : ProbabilityMeasure (CellSpace d)}

def CellModel.FineMassIdentities (M : CellModel d) : Prop :=
  ∀ q : ℚ, 0 < (q : ℝ) → ∀ δ : ℝ, 0 < δ → ∃ D : BoxMesh d (q : ℝ) δ,
    MassMoments (M.P.prod (phase d)) (assembled M.a M.τ M.ν) D.cell

theorem CellModel.MassIdentities.fine (hM : M.MassIdentities) : M.FineMassIdentities := by
  intro q hq δ hδ
  obtain ⟨D⟩ := exists_box_mesh d hq hδ
  exact ⟨D,hM q hq δ hδ D⟩

theorem FieldTransport.box_price (ht : FieldTransport M p b)
    (hd : 3 ≤ d) (hp : 0 < p) (hp' : p ≤ 1) (hr : 0 < r)
    (hmatch : ∀ δ : ℝ, 0 < δ → ∃ D : BoxMesh d r δ,
       MassMoments (M.P.prod (phase d)) (assembled M.a M.τ M.ν) D.cell) :
    ballBoxValue d p r =
      expectedCost (M.P.prod (phase d)) (assembled M.a M.τ M.ν) p euclid (box 0 r) := by
  obtain ⟨hm,he⟩ := ht.intensity
  refine sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm ?_ (abs_nonneg _)))
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨δ,hδ,heq⟩ := exists_mesh_radius d hp hr (half_pos hε)
  obtain ⟨D,hD⟩ := hmatch δ hδ
  obtain ⟨U,hU,hcost⟩ := D.field_limit hr hm hD p
  have ha := D.price_error hd hr hδ hp hp' hU
  have hb := D.mean_error 0 hr hδ.le hp hp' hm (he _ (box_measurable _ _))
  rw [hcost,heq] at ha
  rw [abs_sub_comm,heq] at hb
  exact (abs_sub_le _ _ _).trans ((add_le_add ha hb).trans_eq (by ring))

theorem FieldTransport.profile_price (ht : FieldTransport M p b)
    (hd : 3 ≤ d) (hp : 0 < p) (hp' : p ≤ 1) (hM : M.FineMassIdentities)
    (q : ℚ) (hq : 0 < (q : ℝ)) :
    ballBoxValue d p q = M.profile p q ^ max 1 p * (q : ℝ)^d := by
  rw [ht.box_price hd hp hp' hq (hM q hq), CellModel.profile, if_pos hq, root,
    max_eq_left hp', inv_one, Real.rpow_one, Real.rpow_one, div_mul_cancel₀ _ (by positivity)]
  rfl

theorem FieldTransport.ball_rational (ht : FieldTransport M p b)
    (hd : 3 ≤ d) (hp : 0 < p) (hp' : p ≤ 1) (hM : M.FineMassIdentities)
    (hs : BrownianSample P W Y (ballInitial d)) :
    BallRational M p P W Y := by
  intro q hq ε hε
  have hpos : 0 < ε * (q : ℝ)^d := mul_pos hε (pow_pos hq d)
  filter_upwards [uniform_ball_box_limit hd hq hp hp' hs hpos] with n hn
  intro a ha
  have H := (abs_lt.mp (hn a ha)).2
  rw [ht.profile_price hd hp hp' hM q hq] at H
  rw [add_mul]
  exact (sub_lt_iff_lt_add'.mp H).le

theorem SelectedField.lower_of_mass_moments (s : SelectedField p h R)
    (hd : Allowed d p) (hp : 0 < p) (hp' : p < 1)
    (hs : BrownianSample P W Y (ballInitial d)) (hm : s.model.FineMassIdentities) :
    limsup (ballSeq p P W Y) atTop ≤ liminf (torusSeq p Q V X) atTop :=
  s.lower_comparison hd hp hp' hs
    ((s.transport hd hp hp').ball_rational hd.dim hp hp'.le hm hs)

theorem SelectedField.h3_of_mass_moments (s : SelectedField p h R)
    (hd : Allowed d p) (hp : 0 < p) (hp' : p < 1) (hm : s.model.FineMassIdentities)
    {A : Type} [MeasurableSpace A] {L : Measure A} {U U' : Motion d A}
    {Z Z' : ℕ → A → Vec d} (hB : BrownianSample L U Z (ballInitial d))
    (hQ : BrownianSample L U' Z' (phase d)) {a b : ℝ} (hab : a < b)
    (hb : ∀ᶠ n in atTop, b < ballSeq p L U Z n) :
    ∀ᶠ T in atTop, a < torusSeq p L U' Z' T :=
  s.h3 hd hp hp' hB ((s.transport hd hp hp').ball_rational hd.dim hp hp'.le hm hB)
    hB hQ hab hb

end
end SharpTorus
