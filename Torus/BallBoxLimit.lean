module

public import Torus.MeanMesh
public import Torus.MeshMoments
public import Torus.Compat

@[expose] public section

/-! A true local transport limit for the ball, for every positive
side and every 0 < p ≤ 1. No random field identification is assumed. -/

namespace SharpTorus
open MeasureTheory ProbabilityTheory Filter OMA.S_arxiv_2307_10325
open scoped ENNReal Topology
noncomputable section

variable {d n : ℕ} {p r δ ε : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  {W : Motion d Ω} {Y : ℕ → Ω → Vec d} {μ : Ω → Measure (Vec d)}

theorem BoxMesh.mean_error [IsProbabilityMeasure P] (D : BoxMesh d r δ) (a : Vec d)
    (hr : 0 < r) (hδ : 0 ≤ δ) (hp : 0 < p) (hp' : p ≤ 1)
    (hm : AEMeasurable μ P) (he : (∫⁻ ω, μ ω (box a r) ∂P) = volume (box a r)) :
    |expectedCost P μ p euclid (box a r) - D.mean P μ p a| ≤ 2 * δ ^ p * r ^ d := by
  have H := expectedCost_meshCost_approx hr hδ hp hp' (D.atCorner_meas a)
    (D.atCorner_disj a) (D.atCorner_cover a) (D.atCorner_inj a)
    (D.atCorner_point a) (D.atCorner_near a) hm he
  rw [D.atCorner_weights] at H
  exact H

theorem BoxMesh.ball_approx (D : BoxMesh d r δ) (hd : 3 ≤ d) (hr : 0 < r)
    (hδ : 0 < δ) (hp : 0 < p) (hp' : p ≤ 1)
    {Q : ProbabilityMeasure (Fin D.size → ℝ)} (hQ : IsWindowLimit (massTests D.cell) Q)
    (hε : 0 < ε) : BallBoxApprox d p r (D.limitCost p Q) (2 * δ ^ p * r ^ d + ε) := by
  intro Ω _ P W Y hS
  have : IsProbabilityMeasure P := brownianSample_isProbabilityMeasure hS
  filter_upwards [D.uniform hd hr hS hQ p hε, eventually_gt_atTop 0] with n hn hn'
  intro a ha
  have hl := ball_partition_law hd hS hn'
  have H := D.mean_error a hr hδ.le hp hp' hl.meas (hl.mean (box_measurable a r) ha)
  exact (abs_sub_le _ _ _).trans_lt (add_lt_add_of_le_of_lt H (hn a ha))

theorem exists_mesh_radius (d : ℕ) (hp : 0 < p) (hr : 0 < r) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ 2 * δ ^ p * r ^ d = ε := by
  let x := ε / 2 / r^d
  have hx : 0 < x := by unfold x; positivity
  refine ⟨x ^ p⁻¹, Real.rpow_pos_of_pos hx _, ?_⟩
  rw [Real.rpow_inv_rpow hx.le hp.ne']
  unfold x
  field_simp

theorem ball_box_limit (hd : 3 ≤ d) (hr : 0 < r) (hp : 0 < p) (hp' : p ≤ 1) :
    Tendsto (referenceBoxCost d p r) atTop (𝓝 (ballBoxValue d p r)) ∧
    ∀ ε : ℝ, 0 < ε → BallBoxApprox d p r (ballBoxValue d p r) ε := by
  apply ball_box_value_of_approx hd hr
  intro ε hε
  obtain ⟨δ,hδ,he⟩ := exists_mesh_radius d hp hr (half_pos hε)
  obtain ⟨D⟩ := exists_box_mesh d hr hδ
  obtain ⟨Q,hQ,_⟩ := exists_unique_mass_law hd hr D.meas D.subset
  have H : BallBoxApprox d p r (D.limitCost p Q) (2 * δ ^ p * r ^ d + ε/2) :=
    D.ball_approx hd hr hδ hp hp' hQ (half_pos hε)
  rw [he,add_halves] at H
  exact ⟨_,H⟩

theorem uniform_ball_box_limit (hd : 3 ≤ d) (hr : 0 < r) (hp : 0 < p) (hp' : p ≤ 1)
    (hS : BrownianSample P W Y (ballInitial d)) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ a, box a r ⊆ openBallAt d (ballLength d n) →
      |expectedCost P (fun ω ↦ blowUp (ballLength d n) (ballOccupation W Y n ω))
        p euclid (box a r) - ballBoxValue d p r| < ε :=
  (ball_box_limit hd hr hp hp').2 ε hε hS

theorem BoxMesh.price_error (D : BoxMesh d r δ) (hd : 3 ≤ d) (hr : 0 < r)
    (hδ : 0 < δ) (hp : 0 < p) (hp' : p ≤ 1)
    {Q : ProbabilityMeasure (Fin D.size → ℝ)} (hQ : IsWindowLimit (massTests D.cell) Q) :
    |ballBoxValue d p r - D.limitCost p Q| ≤ 2 * δ ^ p * r ^ d := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have H : BallBoxApprox d p r (D.limitCost p Q) (2 * δ ^ p * r ^ d + ε) :=
    D.ball_approx hd hr hδ hp hp' hQ hε
  have h := H.reference hd hr
  have hl := ((ball_box_limit hd hr hp hp').1.sub_const (D.limitCost p Q)).abs
  exact le_of_tendsto hl (h.mono fun _ hw ↦ hw.le)

end
end SharpTorus
