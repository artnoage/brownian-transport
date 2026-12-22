module

public import Torus.AllLimits
public import Torus.Compat

@[expose] public section

/-! Local formulas for the sharp constant. For each prescribed scale use real
horizons at which an exact dyadic tiling has that bottom scale. -/

namespace SharpTorus
open MeasureTheory ProbabilityTheory Filter OMA.S_arxiv_2307_10325
open scoped ENNReal NNReal Topology
noncomputable section

variable {d : ℕ} {R : ProbabilityMeasure (CellSpace d)} {p : ℝ} {Ω : Type}
  [MeasurableSpace Ω] {P : Measure Ω} {W : Motion d Ω} {Y : ℕ → Ω → Vec d}

theorem CommonField.profile_limit_large (u : CommonField R)
    (hd : 5 ≤ d) (hp : 1 ≤ p) (hc : u.model.Correction p)
    (hs : BrownianSample P W Y (phase d)) :
    Tendsto (u.model.profile p) atTop (𝓝 (limsup (u.model.profile p) atTop)) := by
  have ha : Allowed d p := Or.inr hd
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have B := u.torus_model ha hp0 hs
  have hB := B.bounds hp0 ha hc
  have hlim := root_convergence hp0 ha hB (B.levels.merge hp0 ha)
    ((B.compactness hp0 hc).extraction hp0 ha)
  let c := limsup (u.model.profile p) atTop
  refine tendsto_order.mpr ⟨?_,fun b hb ↦ eventually_lt_of_limsup_lt hb hB.bounded⟩
  intro b hb
  let ε := (c-b)/5
  have hε : 0 < ε := div_pos (sub_pos.mpr hb) (by norm_num)
  have he : b + 4*ε < c := by dsimp [ε,c] at *; linarith
  let A := torusMergeFactor d p
  have hA := torusMergeFactor_nonneg ha.dim hp
  have herr : Tendsto (fun r : ℝ ↦ A * scaleSum d p * r ^ gap d p) atTop (𝓝 0) := by
    simpa only [mul_zero,gap] using (cost_error_vanishes hp0 ha).const_mul (A * scaleSum d p)
  filter_upwards [herr.eventually (gt_mem_nhds hε), eventually_ge_atTop (1 : ℝ)] with r hr h1
  have hr0 := zero_lt_one.trans_le h1
  let L (n : ℕ) := (2 : ℝ)^n * r
  let T (n : ℕ) := L n ^ (d-2)
  have hL : Tendsto L atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).atTop_mul_const hr0
  have hT : Tendsto T atTop atTop := (tendsto_pow_atTop (by omega : d-2 ≠ 0)).comp hL
  have hw := uniform_torus_box_limit_real ha.dim hr0 hp0 hs
    (mul_pos (Real.rpow_pos_of_pos hε p) (pow_pos hr0 d))
  obtain ⟨n,⟨hn,hc'⟩,hl⟩ := ((hT.eventually
    (hw.and (hlim.eventually (lt_mem_nhds he)))).and
    (hL.eventually (eventually_ge_atTop (2*r)))).exists
  have hLn : 0 < L n := mul_pos (by positivity) hr0
  have hTn : 0 < T n := pow_pos hLn _
  have hl' : lengthAt d (T n) = L n := lengthAt_rpow_sub_two ha.dim hLn
  have hs' : lengthAt d (T n) / (2 : ℝ)^n = r := by
    rw [hl',show L n = (2 : ℝ)^n * r from rfl, mul_div_cancel_left₀ _ (by positivity)]
  have hh : lengthAt d (T n) / (2 : ℝ)^n ≤ lengthAt d (T n) / 2 := by
    rw [hs',hl']
    linarith
  obtain ⟨C,h0,hj,hend⟩ := u.torus_dyadic_comparison hd hp hs (q := r) h1 hε hTn n
    hs'.ge hh (by
      rw [hs']
      intro a hsub
      have h := (abs_lt.mp (hn a hsub)).2
      rw [u.price ha.dim hp0 hr0] at h
      rw [add_mul]
      exact (sub_lt_iff_lt_add'.mp h).le)
  rw [torus_volume_formula ha.dim hs p hTn] at hend
  change b + 4 * ε < root p (torusSeq p P W Y (T n)) at hc'
  have hsum := tower_sum hp0 ha hA hr0 hj
  change torusMergeFactor d p * scaleSum d p * r ^ gap d p < ε at hr
  linarith

theorem CommonField.sharp_all_of_correction (u : CommonField R)
    (hd : Allowed d p) (hp : 0 < p) (hc : u.model.Correction p) : SharpLimit d p := by
  rcases hd.convex_or_gap with ⟨h5,h1⟩ | hg
  · have hh := u.profile_limit_large h5 h1 hc (canonical_brownianSample d (phase d))
    have ht : Tendsto (fun r ↦ ballBoxValue d p r / r^d) atTop (𝓝 (u.priceLimit p)) := by
      refine (hh.rpow_const (p := max 1 p) (.inr (le_max_of_le_left zero_le_one))).congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
      rw [u.price hd.dim hp hr,mul_div_cancel_right₀ _ (by positivity)]
    obtain ⟨hc',hb,hq⟩ := u.limits_of_correction hd hp hc
    have he : sharpPrice d p = u.priceLimit p := ht.limUnder_eq
    rw [← he] at ht hc' hb hq
    refine ⟨hc',ht,?_,hb,hq⟩
    intro S v
    have he' : S = R := (unique_common_field hd.dim).unique v u
    rw [he']
    refine ht.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    rw [u.field_price hp hr,u.price hd.dim hp hr,mul_div_cancel_right₀ _ (by positivity)]
  · exact u.sharp_of_correction hd hp hg hc

end
end SharpTorus
