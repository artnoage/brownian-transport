module

public import Torus.TorusRenewal
public import Torus.TorusPath
public import Torus.WindowTests
public import Torus.IntegerCells
public import Torus.Compat

@[expose] public section

namespace SharpTorus

open Filter MeasureTheory ProbabilityTheory OMA.S_arxiv_2307_10325
open scoped NNReal ENNReal BigOperators Topology

noncomputable section

/-! ### Section 1: Periodicity of `periodicLift` and kernel representation of `heatOp` -/

lemma wrapCube_add_smul_inv {d : ℕ} {L : ℝ} (hL : 0 < L) (x z : Vec d) :
    wrapCube (L⁻¹ • (L • wrapCube (L⁻¹ • x) + z)) = wrapCube (L⁻¹ • (x + z)) := by
  funext j
  simp only [wrapCube, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  rw [mul_add, mul_add, ← mul_assoc, inv_mul_cancel₀ hL.ne', one_mul]
  have hfr : Int.fract (L⁻¹ * x j) + L⁻¹ * z j = (L⁻¹ * x j + L⁻¹ * z j) - (⌊L⁻¹ * x j⌋ : ℝ) := by
    rw [Int.fract]; ring
  rw [hfr, Int.fract_sub_intCast]

lemma periodicLift_shift_wrap {d : ℕ} {L : ℝ} (hL : 0 < L) (g : Vec d → ℝ≥0∞) (x z : Vec d) :
    periodicLift L g (L • wrapCube (L⁻¹ • x) + z) = periodicLift L g (x + z) := by
  unfold periodicLift
  rw [wrapCube_add_smul_inv hL x z]

lemma heatOp_periodicLift_periodic {d : ℕ} {L : ℝ} (hL : 0 < L) (g : Vec d → ℝ≥0∞)
    (t : ℝ≥0) (x : Vec d) :
    heatOp t (periodicLift L g) (L • wrapCube (L⁻¹ • x)) = heatOp t (periodicLift L g) x := by
  unfold heatOp
  refine lintegral_congr fun z => periodicLift_shift_wrap hL g x z

lemma timeTail_periodicLift_periodic {d : ℕ} {L : ℝ} (hL : 0 < L) (g : Vec d → ℝ≥0∞) :
    ∀ (k : ℕ) (A : ℝ) (x : Vec d),
      timeTail (periodicLift L g) k A (L • wrapCube (L⁻¹ • x)) =
        timeTail (periodicLift L g) k A x
  | 0, _, _ => rfl
  | k + 1, A, x => by
      simp only [timeTail]
      refine setLIntegral_congr_fun measurableSet_Icc fun s _ => ?_
      have hmul : (fun y : Vec d => periodicLift L g y * timeTail (periodicLift L g) k (A - s) y) =
          periodicLift L (fun y : Vec d => g y * timeTail (periodicLift L g) k (A - s) y) := by
        funext y
        simp only [periodicLift]
        rw [timeTail_periodicLift_periodic hL g k (A - s) y]
      rw [hmul, heatOp_periodicLift_periodic hL]

lemma periodicLift_mul_timeTail {d : ℕ} {L : ℝ} (hL : 0 < L) (g : Vec d → ℝ≥0∞)
    (k : ℕ) (A : ℝ) :
    (fun y : Vec d => periodicLift L g y * timeTail (periodicLift L g) k A y) =
      periodicLift L (fun y : Vec d => g y * timeTail (periodicLift L g) k A y) := by
  funext y
  simp only [periodicLift]
  rw [timeTail_periodicLift_periodic hL g k A y]

lemma toNNReal_inv_sq_mul {L s : ℝ} (hL : 0 < L) (hs : 0 < s) :
    ((L⁻¹) ^ 2 * s).toNNReal = s.toNNReal / Real.toNNReal (L ^ 2) := by
  apply NNReal.coe_injective
  have h1 : 0 ≤ (L⁻¹) ^ 2 * s := by positivity
  rw [Real.coe_toNNReal _ h1, NNReal.coe_div, Real.coe_toNNReal s hs.le,
    Real.coe_toNNReal (L ^ 2) (sq_nonneg L)]
  field_simp [hL.ne']

/-- Exact `box 0 L` kernel representation of `heatOp s.toNNReal (periodicLift L g)`. -/
theorem heatOp_periodicLift_eq {d : ℕ} {L s : ℝ} (hL : 0 < L) (hs : 0 < s)
    {g : Vec d → ℝ≥0∞} (hg : Measurable g) (x : Vec d) :
    heatOp s.toNNReal (periodicLift L g) x =
      ∫⁻ y : Vec d in box (0 : Vec d) L,
        ENNReal.ofReal (periodicHeatRealL d L s.toNNReal (y - x)) * g y := by
  let f : Vec d → ℝ≥0∞ := fun u => g (L • u)
  have hf : Measurable f := hg.comp (measurable_const_smul L)
  have hstep1 : heatOp s.toNNReal (periodicLift L g) x =
      heatOp ((L⁻¹) ^ 2 * s).toNNReal (f ∘ wrapCube) (L⁻¹ • x) := by
    unfold heatOp
    have hm : Measurable (fun z : Vec d => (f ∘ wrapCube) (L⁻¹ • x + z)) :=
      (hf.comp (measurable_wrapCube d)).comp (measurable_const.add measurable_id)
    rw [← heatMeasure_scale L⁻¹ s, lintegral_map hm (measurable_const_smul L⁻¹)]
    refine lintegral_congr fun z => ?_
    simp only [periodicLift, f, Function.comp_apply, smul_add]
  let v : ℝ≥0 := s.toNNReal / Real.toNNReal (L ^ 2)
  have hv_eq : ((L⁻¹) ^ 2 * s).toNNReal = v := toNNReal_inv_sq_mul hL hs
  have hv_ne : v ≠ 0 := by
    intro h0
    have hcoe : (v : ℝ) = 0 := congrArg NNReal.toReal h0
    have hv_pos : (0 : ℝ) < (v : ℝ) := by
      dsimp only [v]
      rw [NNReal.coe_div, Real.coe_toNNReal s hs.le, Real.coe_toNNReal (L ^ 2) (sq_nonneg L)]
      positivity
    linarith
  rw [hstep1, hv_eq, heatOp_wrapCube_eq_periodicHeat hv_ne hf (L⁻¹ • x)]
  let H : Vec d → ℝ≥0∞ := fun y =>
    g y * ENNReal.ofReal (periodicHeatReal d v (L⁻¹ • (y - x)))
  have hH_meas : Measurable H :=
    hg.mul (ENNReal.measurable_ofReal.comp ((measurable_periodicHeatReal hv_ne).comp
      ((measurable_const_smul L⁻¹).comp (measurable_id.sub measurable_const))))
  have hrew : (∫⁻ u : Vec d in fundamentalCube d, f u * periodicHeatENNReal d v (u - L⁻¹ • x)) =
      ∫⁻ u : Vec d, H (L • u) ∂phase d := by
    change (∫⁻ u : Vec d, f u * periodicHeatENNReal d v (u - L⁻¹ • x) ∂phase d) = _
    refine lintegral_congr fun u => ?_
    dsimp only [f, H]
    rw [periodicHeatENNReal_eq_ofReal hv_ne, smul_sub, inv_smul_smul₀ hL.ne']
  rw [hrew, phase_dilate hL hH_meas, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_congr_fun (box_measurable 0 L) fun y _ => ?_
  dsimp only [H, periodicHeatRealL]
  have hLneg : (L ^ d)⁻¹ = L ^ (-(d : ℝ)) := by
    rw [Real.rpow_neg hL.le, Real.rpow_natCast]
  rw [mul_left_comm, ← ENNReal.ofReal_mul (inv_nonneg.mpr (pow_nonneg hL.le d)), hLneg, mul_comm]

/-- Exact normalization `∫⁻ x in box 0 L, ENNReal.ofReal (periodicHeatRealL d L s.toNNReal (y - x)) = 1`. -/
lemma lintegral_periodicHeatRealL_eq_one {d : ℕ} {L s : ℝ} (hL : 0 < L) (hs : 0 < s) (y : Vec d) :
    ∫⁻ x : Vec d in box (0 : Vec d) L,
      ENNReal.ofReal (periodicHeatRealL d L s.toNNReal (y - x)) = 1 := by
  let v : ℝ≥0 := s.toNNReal / Real.toNNReal (L ^ 2)
  have hv_ne : v ≠ 0 := by
    intro h0
    have hcoe : (v : ℝ) = 0 := congrArg NNReal.toReal h0
    have hv_pos : (0 : ℝ) < (v : ℝ) := by
      dsimp only [v]
      rw [NNReal.coe_div, Real.coe_toNNReal s hs.le, Real.coe_toNNReal (L ^ 2) (sq_nonneg L)]
      positivity
    linarith
  have hLneg : L ^ (-(d : ℝ)) = (L ^ d)⁻¹ := by
    rw [Real.rpow_neg hL.le, Real.rpow_natCast]
  have hpt : ∀ x : Vec d,
      ENNReal.ofReal (periodicHeatRealL d L s.toNNReal (y - x)) =
        ENNReal.ofReal ((L ^ d)⁻¹) * ENNReal.ofReal (periodicHeatReal d v (L⁻¹ • (x - y))) := by
    intro x
    unfold periodicHeatRealL
    rw [hLneg, ENNReal.ofReal_mul (inv_nonneg.mpr (pow_nonneg hL.le d))]
    congr 2
    have hneg : L⁻¹ • (y - x) = -(L⁻¹ • (x - y)) := by rw [← smul_neg, neg_sub]
    rw [hneg, periodicHeatReal_neg]
  simp_rw [hpt]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  let H : Vec d → ℝ≥0∞ := fun x => ENNReal.ofReal (periodicHeatReal d v (L⁻¹ • (x - y)))
  have hH_meas : Measurable H :=
    ENNReal.measurable_ofReal.comp ((measurable_periodicHeatReal hv_ne).comp
      ((measurable_const_smul L⁻¹).comp (measurable_id.sub measurable_const)))
  rw [← phase_dilate hL hH_meas]
  change ∫⁻ u : Vec d in fundamentalCube d, H (L • u) = 1
  have hrew : ∀ u : Vec d, H (L • u) = periodicHeatENNReal d v (u - L⁻¹ • y) := by
    intro u
    dsimp only [H]
    rw [smul_sub, inv_smul_smul₀ hL.ne', periodicHeatENNReal_eq_ofReal hv_ne]
  simp_rw [hrew]
  exact lintegral_periodicHeatENNReal_eq_one hv_ne (L⁻¹ • y)

/-- Side-length monotonicity for nested half-open boxes in positive dimension. -/
lemma le_of_box_subset {d : ℕ} (hd : 0 < d) {a : Vec d} {R L : ℝ} (hL : 0 < L) (_hR : 0 < R)
    (hsub : box a R ⊆ box (0 : Vec d) L) : R ≤ L := by
  by_contra hlt
  push Not at hlt
  have ha0 : a ∈ box a R := mem_box.mpr fun j => ⟨le_rfl, by linarith⟩
  have ha_nn : ∀ j : Fin d, 0 ≤ a j := fun j => by
    simpa using (mem_box.mp (hsub ha0) j).1
  let x : Vec d := fun j => a j + L
  have hx : x ∈ box a R := mem_box.mpr fun j => ⟨by simp [x, hL.le], by simp [x, hlt]⟩
  have hxL := (mem_box.mp (hsub hx) ⟨0, hd⟩).2
  simp only [x, Pi.zero_apply, zero_add] at hxL
  linarith [ha_nn ⟨0, hd⟩]

/-! ### Section 2: Identification of `timeTail` with `torusFuture` and `torusOrdered` -/

lemma integrableOn_periodicHeatRealL_box {d : ℕ} {L R : ℝ} (hL : 0 < L) (_hR : 0 < R)
    {s : ℝ} (hs : 0 < s) (a x : Vec d) :
    IntegrableOn (fun y : Vec d => periodicHeatRealL d L s.toNNReal (y - x)) (box a R) := by
  have hs_ne : s.toNNReal ≠ 0 := (Real.toNNReal_pos.mpr hs).ne'
  let v : ℝ≥0 := s.toNNReal / Real.toNNReal (L ^ 2)
  have hv_ne : v ≠ 0 := by
    intro h0
    have hcoe : (v : ℝ) = 0 := congrArg NNReal.toReal h0
    have hv_pos : (0 : ℝ) < (v : ℝ) := by
      dsimp only [v]
      rw [NNReal.coe_div, Real.coe_toNNReal s hs.le, Real.coe_toNNReal (L ^ 2) (sq_nonneg L)]
      positivity
    linarith
  have hmeas : Measurable (fun y : Vec d => periodicHeatRealL d L s.toNNReal (y - x)) := by
    unfold periodicHeatRealL
    exact measurable_const.mul ((measurable_periodicHeatReal hv_ne).comp
      ((measurable_const_smul L⁻¹).comp (measurable_id.sub measurable_const)))
  have hdom : IntegrableOn (fun y : Vec d =>
      L ^ (-(d : ℝ)) + |centeredTorusHeat d L s.toNNReal (y - x)|) (box a R) :=
    (integrableOn_const (box_volume_finite a R)).add
      (integrableOn_abs_centeredTorusHeat_box hL hs_ne a x R)
  refine hdom.mono' hmeas.aestronglyMeasurable (Eventually.of_forall fun y => ?_)
  have hnn : 0 ≤ periodicHeatRealL d L s.toNNReal (y - x) :=
    mul_nonneg (Real.rpow_nonneg hL.le _) (periodicHeatReal_nonneg d _ _)
  rw [Real.norm_eq_abs, abs_of_nonneg hnn]
  have heq : periodicHeatRealL d L s.toNNReal (y - x) =
      L ^ (-(d : ℝ)) + centeredTorusHeat d L s.toNNReal (y - x) := by
    unfold centeredTorusHeat; ring
  linarith [le_abs_self (centeredTorusHeat d L s.toNNReal (y - x))]

/-- Exact pointwise identification of `timeTail (periodicLift L (boxTestENN (box a R) V))`
with `ENNReal.ofReal (torusFuture d L (box a R) V)`. -/
theorem timeTail_periodicLift_eq_ofReal_torusFuture {d : ℕ} (hd : 0 < d) {L R B : ℝ}
    (hL : 0 < L) (hR : 0 < R) (hB : 0 ≤ B) {a : Vec d} (hsub : box a R ⊆ box (0 : Vec d) L)
    {V : Vec d → ℝ} (hV : Measurable V)
    (hV_nn : ∀ x ∈ box a R, 0 ≤ V x) (hV_le : ∀ x ∈ box a R, V x ≤ B) :
    ∀ (k : ℕ) {A : ℝ}, 0 ≤ A → ∀ x : Vec d,
      timeTail (periodicLift L (boxTestENN (box a R) V)) k A x =
        ENNReal.ofReal (torusFuture d L (box a R) V k A x)
  | 0, A, hA, _ => by
      simp [timeTail, torusFuture, hA]
  | k + 1, A, hA, x => by
      have hRL : R ≤ L := le_of_box_subset hd hL hR hsub
      let Venn : Vec d → ℝ≥0∞ := boxTestENN (box a R) V
      have hVenn_meas : Measurable Venn := measurable_boxTestENN (box_measurable a R) hV
      have hlift_meas : Measurable (periodicLift L Venn) := measurable_periodicLift hVenn_meas L
      rw [timeTail, Measure.restrict_congr_set Ioo_ae_eq_Icc.symm]
      let inner : ℝ → ℝ := fun s =>
        ∫ y : Vec d in box a R, periodicHeatRealL d L s.toNNReal (y - x) *
          (V y * torusFuture d L (box a R) V k (A - s) y)
      have hstep : ∀ s ∈ Set.Ioo (0 : ℝ) A,
          heatOp s.toNNReal
              (fun y => periodicLift L Venn y * timeTail (periodicLift L Venn) k (A - s) y) x =
            ENNReal.ofReal (inner s) := by
        intro s hs
        have hAs : 0 ≤ A - s := sub_nonneg.mpr hs.2.le
        have hmul_meas : Measurable (fun y : Vec d =>
            Venn y * timeTail (periodicLift L Venn) k (A - s) y) :=
          hVenn_meas.mul (measurable_timeTail_at hlift_meas k (A - s))
        rw [periodicLift_mul_timeTail hL Venn k (A - s),
          heatOp_periodicLift_eq hL hs.1 hmul_meas x]
        have hind : (∫⁻ y : Vec d in box (0 : Vec d) L,
            ENNReal.ofReal (periodicHeatRealL d L s.toNNReal (y - x)) *
              (Venn y * timeTail (periodicLift L Venn) k (A - s) y)) =
            ∫⁻ y : Vec d in box a R,
              ENNReal.ofReal (periodicHeatRealL d L s.toNNReal (y - x) *
                (V y * torusFuture d L (box a R) V k (A - s) y)) := by
          rw [← lintegral_indicator (box_measurable 0 L), ← lintegral_indicator (box_measurable a R)]
          refine lintegral_congr fun y => ?_
          by_cases hy : y ∈ box a R
          · rw [Set.indicator_of_mem (hsub hy), Set.indicator_of_mem hy]
            have hVy : Venn y = ENNReal.ofReal (V y) := Set.indicator_of_mem hy _
            rw [hVy,
              timeTail_periodicLift_eq_ofReal_torusFuture hd hL hR hB hsub hV hV_nn hV_le k hAs y]
            have hfb := (torusFuture_bounds hL hR.le hRL hB hV_nn hV_le k (A - s) y).1
            have hp_nn : 0 ≤ periodicHeatRealL d L s.toNNReal (y - x) :=
              mul_nonneg (Real.rpow_nonneg hL.le _) (periodicHeatReal_nonneg d _ _)
            rw [← ENNReal.ofReal_mul (hV_nn y hy), ← ENNReal.ofReal_mul hp_nn]
          · rw [Set.indicator_of_notMem hy]
            by_cases hyL : y ∈ box (0 : Vec d) L
            · rw [Set.indicator_of_mem hyL]
              have hVy : Venn y = 0 := Set.indicator_of_notMem hy _
              rw [hVy, zero_mul, mul_zero]
            · rw [Set.indicator_of_notMem hyL]
        rw [hind]
        have hint_y : IntegrableOn (fun y : Vec d =>
            periodicHeatRealL d L s.toNNReal (y - x) *
              (V y * torusFuture d L (box a R) V k (A - s) y)) (box a R) := by
          let v : ℝ≥0 := s.toNNReal / Real.toNNReal (L ^ 2)
          have hv_ne : v ≠ 0 := by
            intro h0
            have hcoe : (v : ℝ) = 0 := congrArg NNReal.toReal h0
            have hs_pos : 0 < s := hs.1
            have hv_pos : (0 : ℝ) < (v : ℝ) := by
              dsimp only [v]
              rw [NNReal.coe_div, Real.coe_toNNReal s hs_pos.le, Real.coe_toNNReal (L ^ 2) (sq_nonneg L)]
              positivity
            linarith
          have hp_meas : Measurable (fun y : Vec d => periodicHeatRealL d L s.toNNReal (y - x)) := by
            unfold periodicHeatRealL
            exact measurable_const.mul ((measurable_periodicHeatReal hv_ne).comp
              ((measurable_const_smul L⁻¹).comp (measurable_id.sub measurable_const)))
          have hfut_meas : Measurable (fun y : Vec d =>
              torusFuture d L (box a R) V k (A - s) y) :=
            (stronglyMeasurable_torusFuture hL (box a R) hV k).measurable.comp
              (measurable_const.prodMk measurable_id)
          let Cf : ℝ := B * (3 * B * max 0 A) ^ k
          refine ((integrableOn_periodicHeatRealL_box hL hR hs.1 a x).mul_const Cf).mono'
            (hp_meas.mul (hV.mul hfut_meas)).aestronglyMeasurable ?_
          filter_upwards [ae_restrict_mem (box_measurable a R)] with y hy
          have hfb := torusFuture_bounds hL hR.le hRL hB hV_nn hV_le k (A - s) y
          have hp_nn : 0 ≤ periodicHeatRealL d L s.toNNReal (y - x) :=
            mul_nonneg (Real.rpow_nonneg hL.le _) (periodicHeatReal_nonneg d _ _)
          have hAu : max 0 (A - s) ≤ max 0 A := max_le_max_left 0 (by linarith [hs.1])
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hp_nn (mul_nonneg (hV_nn y hy) hfb.1))]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul (hV_le y hy) (hfb.2.trans (pow_le_pow_left₀ (by positivity)
              (mul_le_mul_of_nonneg_left hAu (by positivity)) k)) hfb.1 hB) hp_nn
        have hnn_y : ∀ᵐ y : Vec d ∂volume.restrict (box a R),
            0 ≤ periodicHeatRealL d L s.toNNReal (y - x) *
              (V y * torusFuture d L (box a R) V k (A - s) y) := by
          filter_upwards [ae_restrict_mem (box_measurable a R)] with y hy
          have hp_nn : 0 ≤ periodicHeatRealL d L s.toNNReal (y - x) :=
            mul_nonneg (Real.rpow_nonneg hL.le _) (periodicHeatReal_nonneg d _ _)
          exact mul_nonneg hp_nn (mul_nonneg (hV_nn y hy)
            (torusFuture_bounds hL hR.le hRL hB hV_nn hV_le k (A - s) y).1)
        exact (ofReal_integral_eq_lintegral_ofReal hint_y hnn_y).symm
      rw [setLIntegral_congr_fun measurableSet_Ioo hstep]
      have hheat_meas : Measurable (fun s : ℝ =>
          heatOp s.toNNReal
            (fun y => periodicLift L Venn y * timeTail (periodicLift L Venn) k (A - s) y) x) := by
        let G : ℝ → Vec d → ℝ≥0∞ := fun s y =>
          periodicLift L Venn y * timeTail (periodicLift L Venn) k (A - s) y
        have hG : Measurable (Function.uncurry G) :=
          (hlift_meas.comp measurable_snd).mul
            ((measurable_timeTail hlift_meas k).comp
              ((measurable_const.sub measurable_fst).prodMk measurable_snd))
        exact measurable_heatOp_family measurable_id measurable_const hG
      have hinner_nn : ∀ᵐ s : ℝ ∂volume.restrict (Set.Ioo (0 : ℝ) A), 0 ≤ inner s := by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with s _
        refine setIntegral_nonneg (box_measurable a R) fun y hy => ?_
        have hp_nn : 0 ≤ periodicHeatRealL d L s.toNNReal (y - x) :=
          mul_nonneg (Real.rpow_nonneg hL.le _) (periodicHeatReal_nonneg d _ _)
        exact mul_nonneg hp_nn (mul_nonneg (hV_nn y hy)
          (torusFuture_bounds hL hR.le hRL hB hV_nn hV_le k (A - s) y).1)
      have hinner_meas : AEStronglyMeasurable inner (volume.restrict (Set.Ioo (0 : ℝ) A)) := by
        refine (ENNReal.measurable_toReal.comp hheat_meas).aestronglyMeasurable.congr ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo, hinner_nn] with s hs hnn
        dsimp only [Function.comp_apply]
        rw [hstep s hs, ENNReal.toReal_ofReal hnn]
      have hinner_int : IntegrableOn inner (Set.Ioo (0 : ℝ) A) := by
        let Cf : ℝ := B * (3 * B * max 0 A) ^ k
        refine (integrableOn_const (C := Cf)
          (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)).mono' hinner_meas ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo, hinner_nn] with s hs hnn
        rw [Real.norm_eq_abs, abs_of_nonneg hnn]
        have hle_enn : ENNReal.ofReal (inner s) ≤ ENNReal.ofReal Cf := by
          rw [← hstep s hs]
          have hAs : 0 ≤ A - s := sub_nonneg.mpr hs.2.le
          have hmul_meas : Measurable (fun y : Vec d =>
              Venn y * timeTail (periodicLift L Venn) k (A - s) y) :=
            hVenn_meas.mul (measurable_timeTail_at hlift_meas k (A - s))
          rw [periodicLift_mul_timeTail hL Venn k (A - s),
            heatOp_periodicLift_eq hL hs.1 hmul_meas x]
          calc
            ∫⁻ y : Vec d in box (0 : Vec d) L,
                ENNReal.ofReal (periodicHeatRealL d L s.toNNReal (y - x)) *
                  (Venn y * timeTail (periodicLift L Venn) k (A - s) y)
                ≤ ∫⁻ y : Vec d in box (0 : Vec d) L,
                    ENNReal.ofReal (periodicHeatRealL d L s.toNNReal (y - x)) *
                      ENNReal.ofReal Cf := by
                  refine lintegral_mono fun y => mul_le_mul' le_rfl ?_
                  by_cases hy : y ∈ box a R
                  · have hVy : Venn y = ENNReal.ofReal (V y) := Set.indicator_of_mem hy _
                    rw [hVy,
                      timeTail_periodicLift_eq_ofReal_torusFuture hd hL hR hB hsub hV hV_nn hV_le
                        k hAs y,
                      ← ENNReal.ofReal_mul (hV_nn y hy)]
                    have hfb := torusFuture_bounds hL hR.le hRL hB hV_nn hV_le k (A - s) y
                    have hAu : max 0 (A - s) ≤ max 0 A := max_le_max_left 0 (by linarith [hs.1])
                    exact ENNReal.ofReal_le_ofReal (mul_le_mul (hV_le y hy)
                      (hfb.2.trans (pow_le_pow_left₀ (by positivity)
                        (mul_le_mul_of_nonneg_left hAu (by positivity)) k)) hfb.1 hB)
                  · have hVy : Venn y = 0 := Set.indicator_of_notMem hy _
                    rw [hVy, zero_mul]
                    exact zero_le
            _ = (∫⁻ y : Vec d in box (0 : Vec d) L,
                  ENNReal.ofReal (periodicHeatRealL d L s.toNNReal (y - x))) *
                  ENNReal.ofReal Cf :=
                  lintegral_mul_const' _ _ ENNReal.ofReal_ne_top
            _ = ENNReal.ofReal Cf := by
                  have hsym : ∀ y : Vec d,
                      periodicHeatRealL d L s.toNNReal (y - x) =
                        periodicHeatRealL d L s.toNNReal (x - y) := fun y => by
                    unfold periodicHeatRealL
                    have : L⁻¹ • (y - x) = -(L⁻¹ • (x - y)) := by rw [← smul_neg, neg_sub]
                    rw [this, periodicHeatReal_neg]
                  simp_rw [hsym]
                  rw [lintegral_periodicHeatRealL_eq_one hL hs.1 x, one_mul]
        exact (ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ Cf)).mp hle_enn
      rw [← ofReal_integral_eq_lintegral_ofReal hinner_int hinner_nn]
      rfl

/-- Exact identification of the `box 0 L`-averaged `timeTail` with `torusOrdered`. -/
theorem lintegral_timeTail_periodicLift_eq_ofReal_torusOrdered {d : ℕ} (hd : 0 < d) {L R B : ℝ}
    (hL : 0 < L) (hR : 0 < R) (hB : 0 ≤ B) {a : Vec d} (hsub : box a R ⊆ box (0 : Vec d) L)
    {V : Vec d → ℝ} (hV : Measurable V)
    (hV_nn : ∀ x ∈ box a R, 0 ≤ V x) (hV_le : ∀ x ∈ box a R, V x ≤ B) :
    ∀ (k : ℕ) {A : ℝ}, 0 ≤ A →
      ENNReal.ofReal ((L ^ d)⁻¹) *
          ∫⁻ x : Vec d in box (0 : Vec d) L,
            timeTail (periodicLift L (boxTestENN (box a R) V)) k A x =
        ENNReal.ofReal (torusOrdered d L (box a R) V k A)
  | 0, A, hA => by
      simp only [timeTail, torusOrdered, if_pos hA, setLIntegral_const, one_mul, box_volume]
      rw [← ENNReal.ofReal_pow hL.le, ← ENNReal.ofReal_mul (inv_nonneg.mpr (pow_nonneg hL.le d)),
        inv_mul_cancel₀ (pow_pos hL d).ne']
  | k + 1, A, hA => by
      have hRL : R ≤ L := le_of_box_subset hd hL hR hsub
      let Venn : Vec d → ℝ≥0∞ := boxTestENN (box a R) V
      have hVenn_meas : Measurable Venn := measurable_boxTestENN (box_measurable a R) hV
      have hlift_meas : Measurable (periodicLift L Venn) := measurable_periodicLift hVenn_meas L
      -- Step 1: Swap `∫⁻ x in box 0 L` with `∫⁻ s in Set.Ioo 0 A`.
      let F : Vec d → ℝ → ℝ≥0∞ := fun x s =>
        heatOp s.toNNReal
          (fun y => periodicLift L Venn y * timeTail (periodicLift L Venn) k (A - s) y) x
      have hF_meas : Measurable (Function.uncurry F) := by
        let G : Vec d × ℝ → Vec d → ℝ≥0∞ := fun p y =>
          periodicLift L Venn y * timeTail (periodicLift L Venn) k (A - p.2) y
        have hG : Measurable (Function.uncurry G) :=
          (hlift_meas.comp measurable_snd).mul
            ((measurable_timeTail hlift_meas k).comp
              ((measurable_const.sub (measurable_snd.comp measurable_fst)).prodMk measurable_snd))
        exact measurable_heatOp_family measurable_snd measurable_fst hG
      have hstep1 :
          (∫⁻ x : Vec d in box (0 : Vec d) L, timeTail (periodicLift L Venn) (k + 1) A x) =
            ∫⁻ s : ℝ in Set.Ioo (0 : ℝ) A, ∫⁻ x : Vec d in box (0 : Vec d) L, F x s := by
        have hrew : ∀ x : Vec d,
            timeTail (periodicLift L Venn) (k + 1) A x = ∫⁻ s : ℝ in Set.Ioo (0 : ℝ) A, F x s :=
          fun x => by
            rw [timeTail, Measure.restrict_congr_set Ioo_ae_eq_Icc.symm]
        simp_rw [hrew]
        exact lintegral_lintegral_swap hF_meas.aemeasurable
      -- Step 2: For each fixed `s ∈ Set.Ioo 0 A`, swap `∫⁻ x in box 0 L` with `∫⁻ y in box a R`.
      have hstep2 : ∀ s ∈ Set.Ioo (0 : ℝ) A,
          (∫⁻ x : Vec d in box (0 : Vec d) L, F x s) =
            ∫⁻ y : Vec d in box a R,
              ENNReal.ofReal (V y * torusFuture d L (box a R) V k (A - s) y) := by
        intro s hs
        have hAs : 0 ≤ A - s := sub_nonneg.mpr hs.2.le
        have hmul_meas : Measurable (fun y : Vec d =>
            Venn y * timeTail (periodicLift L Venn) k (A - s) y) :=
          hVenn_meas.mul (measurable_timeTail_at hlift_meas k (A - s))
        have hFx : ∀ x : Vec d, F x s =
            ∫⁻ y : Vec d in box a R,
              ENNReal.ofReal (periodicHeatRealL d L s.toNNReal (y - x)) *
                ENNReal.ofReal (V y * torusFuture d L (box a R) V k (A - s) y) := by
          intro x
          dsimp only [F]
          rw [periodicLift_mul_timeTail hL Venn k (A - s),
            heatOp_periodicLift_eq hL hs.1 hmul_meas x,
            ← lintegral_indicator (box_measurable 0 L), ← lintegral_indicator (box_measurable a R)]
          refine lintegral_congr fun y => ?_
          by_cases hy : y ∈ box a R
          · rw [Set.indicator_of_mem (hsub hy), Set.indicator_of_mem hy]
            have hVy : Venn y = ENNReal.ofReal (V y) := Set.indicator_of_mem hy _
            rw [hVy,
              timeTail_periodicLift_eq_ofReal_torusFuture hd hL hR hB hsub hV hV_nn hV_le k hAs y,
              ← ENNReal.ofReal_mul (hV_nn y hy)]
          · rw [Set.indicator_of_notMem hy]
            by_cases hyL : y ∈ box (0 : Vec d) L
            · rw [Set.indicator_of_mem hyL]
              have hVy : Venn y = 0 := Set.indicator_of_notMem hy _
              rw [hVy, zero_mul, mul_zero]
            · rw [Set.indicator_of_notMem hyL]
        simp_rw [hFx]
        let v : ℝ≥0 := s.toNNReal / Real.toNNReal (L ^ 2)
        have hv_ne : v ≠ 0 := by
          intro h0
          have hcoe : (v : ℝ) = 0 := congrArg NNReal.toReal h0
          have hs_pos : 0 < s := hs.1
          have hv_pos : (0 : ℝ) < (v : ℝ) := by
            dsimp only [v]
            rw [NNReal.coe_div, Real.coe_toNNReal s hs_pos.le, Real.coe_toNNReal (L ^ 2) (sq_nonneg L)]
            positivity
          linarith
        have hxy_meas : Measurable (fun p : Vec d × Vec d =>
            ENNReal.ofReal (periodicHeatRealL d L s.toNNReal (p.2 - p.1)) *
              ENNReal.ofReal (V p.2 * torusFuture d L (box a R) V k (A - s) p.2)) := by
          have hp_m : Measurable (fun p : Vec d × Vec d =>
              periodicHeatRealL d L s.toNNReal (p.2 - p.1)) := by
            unfold periodicHeatRealL
            exact measurable_const.mul ((measurable_periodicHeatReal hv_ne).comp
              ((measurable_const_smul L⁻¹).comp (measurable_snd.sub measurable_fst)))
          have hf_m : Measurable (fun p : Vec d × Vec d =>
              V p.2 * torusFuture d L (box a R) V k (A - s) p.2) :=
            (hV.comp measurable_snd).mul
              ((stronglyMeasurable_torusFuture hL (box a R) hV k).measurable.comp
                (measurable_const.prodMk measurable_snd))
          exact (ENNReal.measurable_ofReal.comp hp_m).mul (ENNReal.measurable_ofReal.comp hf_m)
        rw [lintegral_lintegral_swap hxy_meas.aemeasurable]
        refine setLIntegral_congr_fun (box_measurable a R) fun y _ => ?_
        rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top,
          lintegral_periodicHeatRealL_eq_one hL hs.1 y, one_mul]
      rw [hstep1, setLIntegral_congr_fun measurableSet_Ioo hstep2,
        ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      -- Step 3: Convert the remaining `ℝ≥0∞` integral to `ENNReal.ofReal (torusOrdered ...)`.
      have hLneg : (L ^ d)⁻¹ = L ^ (-(d : ℝ)) := by
        rw [Real.rpow_neg hL.le, Real.rpow_natCast]
      have hinner_eq : ∀ s ∈ Set.Ioo (0 : ℝ) A,
          ENNReal.ofReal ((L ^ d)⁻¹) *
              (∫⁻ y : Vec d in box a R,
                ENNReal.ofReal (V y * torusFuture d L (box a R) V k (A - s) y)) =
            ENNReal.ofReal (L ^ (-(d : ℝ)) *
              ∫ y : Vec d in box a R, V y * torusFuture d L (box a R) V k (A - s) y) := by
        intro s hs
        have hfut_m : Measurable (fun y : Vec d => V y * torusFuture d L (box a R) V k (A - s) y) :=
          hV.mul ((stronglyMeasurable_torusFuture hL (box a R) hV k).measurable.comp
            (measurable_const.prodMk measurable_id))
        let Cf : ℝ := B * (3 * B * max 0 A) ^ k
        have hint_y : IntegrableOn (fun y : Vec d =>
            V y * torusFuture d L (box a R) V k (A - s) y) (box a R) := by
          refine (integrableOn_const (C := Cf) (box_volume_finite a R)).mono'
            hfut_m.aestronglyMeasurable ?_
          filter_upwards [ae_restrict_mem (box_measurable a R)] with y hy
          have hfb := torusFuture_bounds hL hR.le hRL hB hV_nn hV_le k (A - s) y
          have hAu : max 0 (A - s) ≤ max 0 A := max_le_max_left 0 (by linarith [hs.1])
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hV_nn y hy) hfb.1)]
          exact mul_le_mul (hV_le y hy) (hfb.2.trans (pow_le_pow_left₀ (by positivity)
            (mul_le_mul_of_nonneg_left hAu (by positivity)) k)) hfb.1 hB
        have hnn_y : ∀ᵐ y : Vec d ∂volume.restrict (box a R),
            0 ≤ V y * torusFuture d L (box a R) V k (A - s) y := by
          filter_upwards [ae_restrict_mem (box_measurable a R)] with y hy
          exact mul_nonneg (hV_nn y hy)
            (torusFuture_bounds hL hR.le hRL hB hV_nn hV_le k (A - s) y).1
        rw [← ofReal_integral_eq_lintegral_ofReal hint_y hnn_y,
          ← ENNReal.ofReal_mul (inv_nonneg.mpr (pow_nonneg hL.le d)), hLneg]
      rw [setLIntegral_congr_fun measurableSet_Ioo hinner_eq]
      let g : ℝ → ℝ := fun s =>
        L ^ (-(d : ℝ)) * ∫ y : Vec d in box a R, V y * torusFuture d L (box a R) V k (A - s) y
      have hg_meas : StronglyMeasurable g := by
        have hfut := stronglyMeasurable_torusFuture hL (box a R) hV k
        have hprod : StronglyMeasurable (fun q : ℝ × Vec d =>
            V q.2 * torusFuture d L (box a R) V k (A - q.1) q.2) :=
          ((hV.comp measurable_snd).mul
            (hfut.measurable.comp ((measurable_const.sub measurable_fst).prodMk measurable_snd))).stronglyMeasurable
        exact (measurable_const.mul
          (hprod.integral_prod_right' (ν := volume.restrict (box a R))).measurable).stronglyMeasurable
      have hg_nn : ∀ᵐ s : ℝ ∂volume.restrict (Set.Ioo (0 : ℝ) A), 0 ≤ g s := by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with s _
        refine mul_nonneg (Real.rpow_nonneg hL.le _)
          (setIntegral_nonneg (box_measurable a R) fun y hy => ?_)
        exact mul_nonneg (hV_nn y hy)
          (torusFuture_bounds hL hR.le hRL hB hV_nn hV_le k (A - s) y).1
      have hg_int : IntegrableOn g (Set.Ioo (0 : ℝ) A) := by
        let Cg : ℝ := L ^ (-(d : ℝ)) * (B * R ^ d * (3 * B * max 0 A) ^ k)
        refine (integrableOn_const (C := Cg)
          (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)).mono'
          hg_meas.aestronglyMeasurable ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo, hg_nn] with s hs hnn
        rw [Real.norm_eq_abs, abs_of_nonneg hnn]
        dsimp only [g, Cg]
        refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hL.le _)
        calc
          ∫ y : Vec d in box a R, V y * torusFuture d L (box a R) V k (A - s) y
              ≤ ∫ _y : Vec d in box a R, B * (3 * B * max 0 A) ^ k := by
                refine integral_mono_of_nonneg ?_ (integrableOn_const (box_volume_finite a R)) ?_
                · filter_upwards [ae_restrict_mem (box_measurable a R)] with y hy
                  exact mul_nonneg (hV_nn y hy)
                    (torusFuture_bounds hL hR.le hRL hB hV_nn hV_le k (A - s) y).1
                · filter_upwards [ae_restrict_mem (box_measurable a R)] with y hy
                  have hfb := torusFuture_bounds hL hR.le hRL hB hV_nn hV_le k (A - s) y
                  have hAu : max 0 (A - s) ≤ max 0 A := max_le_max_left 0 (by linarith [hs.1])
                  exact mul_le_mul (hV_le y hy) (hfb.2.trans (pow_le_pow_left₀ (by positivity)
                    (mul_le_mul_of_nonneg_left hAu (by positivity)) k)) hfb.1 hB
          _ = B * R ^ d * (3 * B * max 0 A) ^ k := by
                rw [setIntegral_const, box_real_volume a hR.le, smul_eq_mul]; ring
      rw [← ofReal_integral_eq_lintegral_ofReal hg_int hg_nn]
      rfl

/-! ### Section 3: Exact translation invariance of `torusFuture` and `torusOrdered` -/

lemma setIntegral_box_shift {d : ℕ} (a : Vec d) (R : ℝ) (f : Vec d → ℝ) :
    (∫ y : Vec d in box a R, f y) = ∫ y : Vec d in box (0 : Vec d) R, f (a + y) := by
  rw [← integral_indicator (box_measurable a R), ← integral_indicator (box_measurable 0 R),
    ← integral_add_left_eq_self ((box a R).indicator f) a]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  have hmem : a + y ∈ box a R ↔ y ∈ box (0 : Vec d) R := by
    simp only [mem_box, Pi.add_apply, Pi.zero_apply, zero_add]
    exact forall_congr' fun j => ⟨fun h => ⟨by linarith, by linarith⟩, fun h => ⟨by linarith, by linarith⟩⟩
  by_cases hy : y ∈ box (0 : Vec d) R
  · dsimp only
    rw [Set.indicator_of_mem (hmem.mpr hy), Set.indicator_of_mem hy]
  · dsimp only
    rw [Set.indicator_of_notMem (mt hmem.mp hy), Set.indicator_of_notMem hy]

lemma torusFuture_translate {d : ℕ} (L R : ℝ) (a : Vec d) (V : Vec d → ℝ) :
    ∀ (k : ℕ) (A : ℝ) (x : Vec d),
      torusFuture d L (box a R) (fun y => V (-a + y)) k A (a + x) =
        torusFuture d L (box (0 : Vec d) R) V k A x
  | 0, _, _ => rfl
  | k + 1, A, x => by
      simp only [torusFuture]
      refine setIntegral_congr_fun measurableSet_Ioo fun u _ => ?_
      rw [setIntegral_box_shift a R]
      refine setIntegral_congr_fun (box_measurable 0 R) fun y _ => ?_
      have hsub : a + y - (a + x) = y - x := by abel
      have hneg : -a + (a + y) = y := by abel
      rw [hsub, hneg, torusFuture_translate L R a V k (A - u) y]

/-- Exact translation invariance of `torusOrdered` across boxes `box a R`. -/
theorem torusOrdered_translate {d : ℕ} (L R : ℝ) (a : Vec d) (V : Vec d → ℝ) :
    ∀ (k : ℕ) (A : ℝ),
      torusOrdered d L (box a R) (fun y => V (-a + y)) k A =
        torusOrdered d L (box (0 : Vec d) R) V k A
  | 0, _ => rfl
  | k + 1, A => by
      simp only [torusOrdered]
      refine setIntegral_congr_fun measurableSet_Ioo fun s _ => ?_
      congr 1
      rw [setIntegral_box_shift a R]
      refine setIntegral_congr_fun (box_measurable 0 R) fun x _ => ?_
      have hneg : -a + (a + x) = x := by abel
      rw [hneg, torusFuture_translate L R a V k (A - s) x]

/-! ### Section 4: Exact moments and convergence of `scaledTorusTest` -/

/-- Real-valued linear observable of the blown-up torus occupation at side `n` and time `gridTime d n`. -/
def scaledTorusTest {d : ℕ} {Ω : Type} (W : Motion d Ω) (Y : ℕ → Ω → Vec d) (n : ℕ)
    (V : Vec d → ℝ≥0∞) (ω : Ω) : ℝ :=
  (∫⁻ x, V x ∂blowUp (n : ℝ) (torusOccupation W Y (gridTime d n) ω)).toReal

lemma aemeasurable_scaledTorusTest_enn {d : ℕ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {W : Motion d Ω} {Y : ℕ → Ω → Vec d} (hS : BrownianSample P W Y (phase d))
    {V : Vec d → ℝ≥0∞} (hV : Measurable V) (n : ℕ) :
    AEMeasurable (fun ω => ∫⁻ x, V x ∂blowUp (n : ℝ) (torusOccupation W Y (gridTime d n) ω)) P :=
  (Measure.measurable_lintegral hV).comp_aemeasurable
    ((measurable_blowUp (n : ℝ)).comp_aemeasurable
      (brownianSample_aemeasurable_torusOccupation hS (gridTime d n)))

lemma aemeasurable_scaledTorusTest {d : ℕ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {W : Motion d Ω} {Y : ℕ → Ω → Vec d} (hS : BrownianSample P W Y (phase d))
    {V : Vec d → ℝ≥0∞} (hV : Measurable V) (n : ℕ) :
    AEMeasurable (scaledTorusTest W Y n V) P :=
  ENNReal.measurable_toReal.comp_aemeasurable (aemeasurable_scaledTorusTest_enn hS hV n)

lemma boxTestENN_toReal_eq {d : ℕ} {W : Set (Vec d)} {V : Vec d → ℝ≥0∞} {b : ℝ≥0∞}
    (hb : b ≠ ∞) (hV : ∀ x, V x ≤ b * W.indicator 1 x) :
    boxTestENN W (fun x => (V x).toReal) = V := by
  funext x
  unfold boxTestENN
  by_cases hx : x ∈ W
  · rw [Set.indicator_of_mem hx]
    have hfin : V x ≠ ∞ := by
      have h1 := hV x
      rw [Set.indicator_of_mem hx, Pi.one_apply, mul_one] at h1
      exact ne_top_of_le_ne_top hb h1
    exact ENNReal.ofReal_toReal hfin
  · rw [Set.indicator_of_notMem hx]
    have h1 := hV x
    rw [Set.indicator_of_notMem hx, mul_zero, nonpos_iff_eq_zero] at h1
    exact h1.symm

lemma gridTime_budget {d n : ℕ} (hd : 2 ≤ d) :
    (n : ℝ) ^ 2 * gridTime d n = (n : ℝ) ^ d := by
  unfold gridTime
  rw [← pow_add, show 2 + (d - 2) = d by omega]

/-- Exact `k`-th moment of `scaledTorusTest W Y n (fun x => V (-a + x))` on any translated
box `box a R ⊆ box 0 n`, completely independent of the translation `a`. -/
theorem scaledTorusTest_moment {d n : ℕ} (hd : 3 ≤ d) (hn : 0 < n)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {W : Motion d Ω} {Y : ℕ → Ω → Vec d} (hS : BrownianSample P W Y (phase d))
    {V : Vec d → ℝ≥0∞} {R : ℝ} {b : ℝ≥0∞} (hR : 0 < R) (hb : b ≠ ∞)
    (hV : Measurable V) (hVb : ∀ x, V x ≤ b * (box (0 : Vec d) R).indicator 1 x)
    {a : Vec d} (hsub : box a R ⊆ box (0 : Vec d) (n : ℝ)) (k : ℕ) :
    (∫⁻ ω, (∫⁻ x, V (-a + x) ∂blowUp (n : ℝ) (torusOccupation W Y (gridTime d n) ω)) ^ k ∂P) ≠ ∞ ∧
    Integrable (fun ω => scaledTorusTest W Y n (fun x => V (-a + x)) ω ^ k) P ∧
    (∫ ω, scaledTorusTest W Y n (fun x => V (-a + x)) ω ^ k ∂P) =
      (k.factorial : ℝ) * torusOrdered d (n : ℝ) (box (0 : Vec d) R) (fun x => (V x).toReal) k
        ((n : ℝ) ^ d) := by
  have hd_pos : 0 < d := by omega
  have hL : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hRL : R ≤ (n : ℝ) := le_of_box_subset hd_pos hL hR hsub
  let Va : Vec d → ℝ≥0∞ := fun x => V (-a + x)
  have hVa_meas : Measurable Va := hV.comp (measurable_const.add measurable_id)
  have hVa_b : ∀ x, Va x ≤ b * (box a R).indicator 1 x := by
    intro x
    have hmem : -a + x ∈ box (0 : Vec d) R ↔ x ∈ box a R := by
      simp only [mem_box, Pi.add_apply, Pi.neg_apply, Pi.zero_apply, zero_add]
      exact forall_congr' fun j => ⟨fun h => ⟨by linarith, by linarith⟩, fun h => ⟨by linarith, by linarith⟩⟩
    have h1 := hVb (-a + x)
    by_cases hx : x ∈ box a R
    · rw [Set.indicator_of_mem (hmem.mpr hx)] at h1
      rw [Set.indicator_of_mem hx]
      exact h1
    · rw [Set.indicator_of_notMem (mt hmem.mp hx)] at h1
      rw [Set.indicator_of_notMem hx]
      exact h1
  let VaR : Vec d → ℝ := fun x => (Va x).toReal
  have hVaR_meas : Measurable VaR := ENNReal.measurable_toReal.comp hVa_meas
  have hVaR_nn : ∀ x ∈ box a R, 0 ≤ VaR x := fun _ _ => ENNReal.toReal_nonneg
  have hVaR_le : ∀ x ∈ box a R, VaR x ≤ b.toReal := fun x hx => by
    have h1 := hVa_b x
    rw [Set.indicator_of_mem hx, Pi.one_apply, mul_one] at h1
    exact ENNReal.toReal_mono hb h1
  have hbox_eq : boxTestENN (box a R) VaR = Va := boxTestENN_toReal_eq hb hVa_b
  have hmom_enn :
      (∫⁻ ω, (∫⁻ x, Va x ∂blowUp (n : ℝ) (torusOccupation W Y (gridTime d n) ω)) ^ k ∂P) =
        ENNReal.ofReal ((k.factorial : ℝ) *
          torusOrdered d (n : ℝ) (box (0 : Vec d) R) (fun x => (V x).toReal) k ((n : ℝ) ^ d)) := by
    rw [torus_path_moment hL hS hVa_meas k (gridTime d n), gridTime_budget (by omega : 2 ≤ d),
      ← hbox_eq,
      lintegral_timeTail_periodicLift_eq_ofReal_torusOrdered hd_pos hL hR ENNReal.toReal_nonneg
        hsub hVaR_meas hVaR_nn hVaR_le k (pow_nonneg hL.le d)]
    have htr : torusOrdered d (n : ℝ) (box a R) VaR k ((n : ℝ) ^ d) =
        torusOrdered d (n : ℝ) (box (0 : Vec d) R) (fun x => (V x).toReal) k ((n : ℝ) ^ d) :=
      torusOrdered_translate (n : ℝ) R a (fun x => (V x).toReal) k ((n : ℝ) ^ d)
    rw [htr, ← ENNReal.ofReal_natCast k.factorial,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg k.factorial)]
  have hfin :
      (∫⁻ ω, (∫⁻ x, Va x ∂blowUp (n : ℝ) (torusOccupation W Y (gridTime d n) ω)) ^ k ∂P) ≠ ∞ := by
    rw [hmom_enn]
    exact ENNReal.ofReal_ne_top
  have hm := (aemeasurable_scaledTorusTest_enn hS hVa_meas n).pow_const k
  have hVR_nn : ∀ x ∈ box (0 : Vec d) R, 0 ≤ (V x).toReal := fun _ _ => ENNReal.toReal_nonneg
  have hVR_le : ∀ x ∈ box (0 : Vec d) R, (V x).toReal ≤ b.toReal := fun x hx => by
    have h1 := hVb x
    rw [Set.indicator_of_mem hx, Pi.one_apply, mul_one] at h1
    exact ENNReal.toReal_mono hb h1
  have hord_nn : 0 ≤ torusOrdered d (n : ℝ) (box (0 : Vec d) R) (fun x => (V x).toReal) k
      ((n : ℝ) ^ d) :=
    (torusOrdered_bounds hL hR.le hRL ENNReal.toReal_nonneg hVR_nn hVR_le k ((n : ℝ) ^ d)).1
  refine ⟨hfin, ?_, ?_⟩
  · simpa only [scaledTorusTest, ENNReal.toReal_pow] using
      integrable_toReal_of_lintegral_ne_top hm hfin
  · simp_rw [scaledTorusTest, ← ENNReal.toReal_pow]
    rw [integral_toReal hm (ae_lt_top' hm hfin), hmom_enn,
      ENNReal.toReal_ofReal (mul_nonneg (Nat.cast_nonneg k.factorial) hord_nn)]

/-- Convergence of the `k`-th moment of `scaledTorusTest` on any sequence of translated boxes
`box (a t) R ⊆ box 0 (N t)` with `N t → ∞` to the free-chain moment `chainMoment (realChain V) k`. -/
theorem scaledTorusTest_tendsto {d : ℕ} (hd : 3 ≤ d)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {W : Motion d Ω} {Y : ℕ → Ω → Vec d} (hS : BrownianSample P W Y (phase d))
    {V : Vec d → ℝ≥0∞} {R : ℝ} {b : ℝ≥0∞} (hR : 0 < R) (hb : b ≠ ∞)
    (hV : Measurable V) (hVb : ∀ x, V x ≤ b * (box (0 : Vec d) R).indicator 1 x)
    {N : ℕ → ℕ} (hN : Tendsto N atTop atTop) (hn : ∀ t, 0 < N t)
    {a : ℕ → Vec d} (hsub : ∀ t, box (a t) R ⊆ box (0 : Vec d) (N t : ℝ)) (k : ℕ) :
    Tendsto (fun t => ∫ ω, scaledTorusTest W Y (N t) (fun x => V (-a t + x)) ω ^ k ∂P)
      atTop (𝓝 (chainMoment (realChain V) k)) := by
  let VR : Vec d → ℝ := fun x => (V x).toReal
  have hVR_meas : Measurable VR := ENNReal.measurable_toReal.comp hV
  have hVR_nn : ∀ x ∈ box (0 : Vec d) R, 0 ≤ VR x := fun _ _ => ENNReal.toReal_nonneg
  have hVR_le : ∀ x ∈ box (0 : Vec d) R, VR x ≤ b.toReal := fun x hx => by
    have h1 := hVb x
    rw [Set.indicator_of_mem hx, Pi.one_apply, mul_one] at h1
    exact ENNReal.toReal_mono hb h1
  have hbox_eq : boxTestENN (box (0 : Vec d) R) VR = V := boxTestENN_toReal_eq hb hVb
  have hN_real : Tendsto (fun t => (N t : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hN
  have hlim := (tendsto_torusOrdered hd hR ENNReal.toReal_nonneg hVR_meas hVR_nn hVR_le k).comp hN_real
  rw [hbox_eq] at hlim
  refine hlim.congr fun t => ?_
  exact (scaledTorusTest_moment hd (hn t) hS hR hb hV hVb (hsub t) k).2.2.symm

end

end SharpTorus
