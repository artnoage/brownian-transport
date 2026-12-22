module

public import Torus.CommonPrices
public import Torus.FixedBall
public import Torus.Compat

@[expose] public section

/-! The fixed-side comparison forces the field's mean cost per volume
to attain the same limiting value as the finite domains. -/

namespace SharpTorus
open MeasureTheory ProbabilityTheory Filter OMA.S_arxiv_2307_10325
open scoped ENNReal Topology
noncomputable section

variable {d : ℕ} {p ε : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  {W : Motion d Ω} {Y : ℕ → Ω → Vec d} {R : ProbabilityMeasure (CellSpace d)}

theorem CommonField.ball_by_fixed_side (u : CommonField R)
    (hd : 3 ≤ d) (hp : 0 < p) (hg : p < ((d : ℝ)-2)/2)
    (hs : BrownianSample P W Y (ballInitial d)) (hε : 0 < ε) :
    ∀ᶠ r : ℝ in atTop, ∀ᶠ n : ℕ in atTop,
      ballSeq p P W Y n ≤ u.model.profile p r ^ max 1 p + ε := by
  have he : 0 < ε/3 := by positivity
  filter_upwards [fixed_side_estimate hd hp hg he hs,eventually_gt_atTop (0 : ℝ)] with r h hr
  have hpos : 0 < ε/3 * r^d := by positivity
  filter_upwards [h,uniform_ball_box_limit_any hd hr hp hs hpos] with n hn hi
  have hnn := Real.rpow_nonneg (u.model.profile_nonneg p r) (max 1 p)
  refine (hn _ (add_nonneg hnn he.le) ?_).trans (by linarith)
  intro y hy
  have H := (abs_lt.mp (hi y hy)).2
  rw [u.price hd hp hr] at H
  rw [add_mul]
  exact (sub_lt_iff_lt_add'.mp H).le

theorem CommonField.field_price (u : CommonField R) (hp : 0 < p) {r : ℝ} (hr : 0 < r) :
    fieldCost R p r = u.model.profile p r ^ max 1 p := by
  have hn : 0 ≤ fieldCost R p r :=
    div_nonneg (integral_nonneg fun _ ↦ uniformCost_nonneg p euclid_nonneg _ _) (by positivity)
  have he : 0 < max 1 p := lt_max_of_lt_right hp
  rw [CellModel.profile,if_pos hr,root]
  exact (Real.rpow_inv_rpow hn he.ne').symm

theorem CommonField.field_limit (u : CommonField R) (hd : Allowed d p) (hp : 0 < p)
    (hg : p < ((d : ℝ)-2)/2) (hs : BrownianSample P W Y (ballInitial d))
    (hb : BallObservations u.model P W Y) (hc : u.model.Correction p) :
    Tendsto (fieldCost R p) atTop (𝓝 ((limsup (u.model.profile p) atTop) ^ max 1 p)) := by
  have B := finite_ball_of_windows hd hs (M := u.model)
    ⟨u.ball_levels hd hp hg hs,hb.edges hd.dim hp hs⟩
  have hlim := B.converges hp hd hc (.of_forall (ballSeq_nonneg hd P W Y))
  have hg' := B.bounds hp hd hc
  let c := limsup (u.model.profile p) atTop
  have hpow : 0 < max 1 p := lt_max_of_lt_left zero_lt_one
  refine tendsto_order.mpr ⟨?_,?_⟩
  · intro a ha
    obtain ⟨b,hab,hbc⟩ := exists_between ha
    filter_upwards [u.ball_by_fixed_side hd.dim hp hg hs (sub_pos.mpr hab),
      eventually_gt_atTop (0 : ℝ)] with r hr hpos
    obtain ⟨n,hn,hn'⟩ := (hr.and (hlim.eventually (lt_mem_nhds hbc))).exists
    rw [u.field_price hp hpos]
    linarith
  · intro b hb'
    have hlim' : Tendsto (fun n : ℕ ↦ (c + 1/((n:ℝ)+1)) ^ max 1 p) atTop
        (𝓝 (c ^ max 1 p)) := by
      have hh := tendsto_one_div_add_atTop_nhds_zero_nat.const_add c
      rw [add_zero] at hh
      exact hh.rpow_const (.inr hpow.le)
    obtain ⟨n,hn⟩ := (hlim'.eventually (gt_mem_nhds hb')).exists
    have hh : c < c + 1/((n:ℝ)+1) := lt_add_of_pos_right _ (by positivity)
    filter_upwards [eventually_lt_of_limsup_lt hh hg'.bounded,
      eventually_gt_atTop (0 : ℝ)] with r hr hpos
    rw [u.field_price hp hpos]
    exact lt_trans (Real.rpow_lt_rpow (u.model.profile_nonneg _ _) hr hpow) hn

theorem CommonField.box_value_limit (u : CommonField R) (hd : Allowed d p) (hp : 0 < p)
    (hg : p < ((d : ℝ)-2)/2) (hs : BrownianSample P W Y (ballInitial d))
    (hb : BallObservations u.model P W Y) (hc : u.model.Correction p) :
    Tendsto (fun r ↦ ballBoxValue d p r / r^d) atTop
      (𝓝 ((limsup (u.model.profile p) atTop) ^ max 1 p)) := by
  apply (u.field_limit hd hp hg hs hb hc).congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  rw [u.field_price hp hr,u.price hd.dim hp hr,mul_div_cancel_right₀ _ (by positivity)]

end
end SharpTorus
