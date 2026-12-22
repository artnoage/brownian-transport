module

public import Torus.CompactModel
public import Torus.CodeSupport
public import Mathlib.MeasureTheory.MeasurableSpace.Prod
public import Torus.Compat

@[expose] public section

namespace SharpTorus

open MeasureTheory ProbabilityTheory Filter TopologicalSpace OMA.S_arxiv_2307_10325
open scoped ENNReal NNReal Topology BoundedContinuousFunction

noncomputable section

/-! ### Section 1: Code coordinates and truncated product tests -/

/-- The continuous code coordinate `e 0 s m` of cell `0` in `CellSpace d`. -/
def cellTestCoord {d : ℕ} (s : Finset (countableBasis (UnitCell d))) (m : ℕ)
    (e : CellSpace d) : ℝ≥0∞ :=
  e 0 s m

lemma continuous_cellTestCoord {d : ℕ} (s : Finset (countableBasis (UnitCell d))) (m : ℕ) :
    Continuous (cellTestCoord (d := d) s m) := by
  unfold cellTestCoord
  exact (continuous_apply m).comp ((continuous_apply s).comp (continuous_apply (0 : Grid d)))

lemma lintegral_testFun_decodeCell_eq_coord {d : ℕ}
    (s : Finset (countableBasis (UnitCell d))) (m : ℕ) {e : CellSpace d}
    (he : e 0 ∈ Set.range (cellCode (X := UnitCell d))) :
    (∫⁻ k, (testFun (X := UnitCell d) s m k : ℝ≥0∞) ∂decodeCell (e 0)) =
      cellTestCoord s m e := by
  unfold cellTestCoord
  rcases he with ⟨μ, hμ⟩
  rw [← hμ]
  change (∫⁻ k, (testFun (X := UnitCell d) s m k : ℝ≥0∞) ∂decodeCell (testCode (μ : Measure _))) =
    testCode (μ : Measure _) s m
  rw [decodeCell_code]
  rfl

lemma testFun_le_one {d : ℕ} (s : Finset (countableBasis (UnitCell d))) (m : ℕ) (k : UnitCell d) :
    testFun (X := UnitCell d) s m k ≤ 1 := by
  unfold testFun
  exact thickenedIndicator_le_one (by positivity : (0 : ℝ) < 1 / ((m : ℝ) + 1)) (closedTest s) k

lemma cellTestCoord_le_decodeCell_univ {d : ℕ}
    (s : Finset (countableBasis (UnitCell d))) (m : ℕ) {e : CellSpace d}
    (he : e 0 ∈ Set.range (cellCode (X := UnitCell d))) :
    cellTestCoord s m e ≤ decodeCell (e 0) Set.univ := by
  rw [← lintegral_testFun_decodeCell_eq_coord s m he]
  calc
    ∫⁻ k, (testFun (X := UnitCell d) s m k : ℝ≥0∞) ∂decodeCell (e 0)
        ≤ ∫⁻ _k, (1 : ℝ≥0∞) ∂decodeCell (e 0) :=
          lintegral_mono fun k ↦ ENNReal.coe_le_one_iff.mpr (testFun_le_one s m k)
    _ = decodeCell (e 0) Set.univ := by simp

/-- Truncated coordinate `min (e 0 s m) M` as a bounded continuous function on `CellSpace d`. -/
def truncTestCoordBCF {d : ℕ} (s : Finset (countableBasis (UnitCell d))) (m M : ℕ) :
    CellSpace d →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun e ↦ (min (cellTestCoord s m e) (M : ℝ≥0∞)).toReal, by
      have hmin : Continuous (fun e : CellSpace d ↦ min (cellTestCoord s m e) (M : ℝ≥0∞)) :=
        (continuous_cellTestCoord s m).min continuous_const
      refine ENNReal.continuousOn_toReal.comp_continuous hmin fun e ↦ ?_
      exact ne_of_lt (lt_of_le_of_lt (min_le_right _ _) (ENNReal.natCast_lt_top M))⟩
    (M : ℝ) (by
      intro e₁ e₂
      change dist (min (cellTestCoord s m e₁) (M : ℝ≥0∞)).toReal
        (min (cellTestCoord s m e₂) (M : ℝ≥0∞)).toReal ≤ (M : ℝ)
      rw [Real.dist_eq]
      have h1 : (min (cellTestCoord s m e₁) (M : ℝ≥0∞)).toReal ≤ (M : ℝ) := by
        simpa using ENNReal.toReal_mono (ENNReal.natCast_ne_top M)
          (min_le_right (cellTestCoord s m e₁) (M : ℝ≥0∞))
      have h2 : (min (cellTestCoord s m e₂) (M : ℝ≥0∞)).toReal ≤ (M : ℝ) := by
        simpa using ENNReal.toReal_mono (ENNReal.natCast_ne_top M)
          (min_le_right (cellTestCoord s m e₂) (M : ℝ≥0∞))
      exact abs_sub_le_iff.mpr
        ⟨by linarith [ENNReal.toReal_nonneg (a := min (cellTestCoord s m e₂) M)],
          by linarith [ENNReal.toReal_nonneg (a := min (cellTestCoord s m e₁) M)]⟩)

/-- Bounded continuous function `(e, k) ↦ f e * (testFun s m k : ℝ)` on
`CellSpace d × UnitCell d`. -/
def prodTestBCF {d : ℕ} (f : CellSpace d →ᵇ ℝ)
    (s : Finset (countableBasis (UnitCell d))) (m : ℕ) :
    (CellSpace d × UnitCell d) →ᵇ ℝ :=
  let g : UnitCell d →ᵇ ℝ := BoundedContinuousFunction.mkOfBound
    ⟨fun k ↦ (testFun (X := UnitCell d) s m k : ℝ),
      NNReal.continuous_coe.comp (testFun (X := UnitCell d) s m).continuous⟩
    1 (by
      intro k₁ k₂
      change dist (testFun (X := UnitCell d) s m k₁ : ℝ) (testFun (X := UnitCell d) s m k₂ : ℝ) ≤ 1
      rw [Real.dist_eq]
      have h1 : (testFun (X := UnitCell d) s m k₁ : ℝ) ≤ 1 := by
        exact_mod_cast testFun_le_one s m k₁
      have h2 : (testFun (X := UnitCell d) s m k₂ : ℝ) ≤ 1 := by
        exact_mod_cast testFun_le_one s m k₂
      exact abs_sub_le_iff.mpr ⟨by linarith [NNReal.coe_nonneg (testFun (X := UnitCell d) s m k₂)],
        by linarith [NNReal.coe_nonneg (testFun (X := UnitCell d) s m k₁)]⟩)
  (f.compContinuous ⟨Prod.fst, continuous_fst⟩) * (g.compContinuous ⟨Prod.snd, continuous_snd⟩)

lemma prodTestBCF_apply {d : ℕ} (f : CellSpace d →ᵇ ℝ)
    (s : Finset (countableBasis (UnitCell d))) (m : ℕ) (x : CellSpace d × UnitCell d) :
    prodTestBCF f s m x = f x.1 * (testFun (X := UnitCell d) s m x.2 : ℝ) := rfl

lemma compProd_cellKernel_univ_le {d : ℕ} (μ : Measure (CellSpace d)) [IsProbabilityMeasure μ]
    {C₂ : ℝ≥0∞} (hsq : (∫⁻ e, decodeCell (e 0) Set.univ ^ 2 ∂μ) ≤ C₂) :
    (μ ⊗ₘ cellKernel d) Set.univ ≤ 1 + C₂ := by
  rw [Measure.compProd_apply MeasurableSet.univ]
  have hslice : ∀ e : CellSpace d,
      cellKernel d e (Prod.mk e ⁻¹' Set.univ) = decodeCell (e 0) Set.univ := fun _ ↦ rfl
  simp_rw [hslice]
  exact first_moment_le_one_add_second_moment μ hsq

lemma isFiniteMeasure_compProd_cellKernel {d : ℕ} (μ : Measure (CellSpace d))
    [IsProbabilityMeasure μ] {C₂ : ℝ≥0∞} (hC₂ : C₂ ≠ ∞)
    (hsq : (∫⁻ e, decodeCell (e 0) Set.univ ^ 2 ∂μ) ≤ C₂) :
    IsFiniteMeasure (μ ⊗ₘ cellKernel d) :=
  ⟨(compProd_cellKernel_univ_le μ hsq).trans_lt
    (ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top, hC₂.lt_top⟩)⟩

lemma prodTest_trunc_error {d : ℕ} (μ : ProbabilityMeasure (CellSpace d))
    (hval : ∀ᵐ e ∂(μ : Measure (CellSpace d)),
      e 0 ∈ Set.range (cellCode (X := UnitCell d)))
    {C₂ : ℝ≥0∞} (hC₂ : C₂ ≠ ∞)
    (hsq : (∫⁻ e, decodeCell (e 0) Set.univ ^ 2 ∂(μ : Measure (CellSpace d))) ≤ C₂)
    {f : CellSpace d →ᵇ ℝ} (hf0 : ∀ e, 0 ≤ f e)
    (s : Finset (countableBasis (UnitCell d))) (m : ℕ) {M : ℕ} (hM : 0 < M) :
    0 ≤ (∫ x, prodTestBCF f s m x ∂((μ : Measure (CellSpace d)) ⊗ₘ cellKernel d)) -
        (∫ e, (f * truncTestCoordBCF s m M) e ∂(μ : Measure (CellSpace d))) ∧
      (∫ x, prodTestBCF f s m x ∂((μ : Measure (CellSpace d)) ⊗ₘ cellKernel d)) -
        (∫ e, (f * truncTestCoordBCF s m M) e ∂(μ : Measure (CellSpace d))) ≤
        ‖f‖ * C₂.toReal / (M : ℝ) := by
  have : IsFiniteMeasure ((μ : Measure (CellSpace d)) ⊗ₘ cellKernel d) :=
    isFiniteMeasure_compProd_cellKernel (μ : Measure (CellSpace d)) hC₂ hsq
  have hprod_nn : ∀ x : CellSpace d × UnitCell d, 0 ≤ prodTestBCF f s m x := fun x ↦
    mul_nonneg (hf0 x.1) (NNReal.coe_nonneg _)
  have htrunc_nn : ∀ e : CellSpace d, 0 ≤ (f * truncTestCoordBCF s m M) e := fun e ↦
    mul_nonneg (hf0 e) ENNReal.toReal_nonneg
  have hI_eq : ENNReal.ofReal
      (∫ x, prodTestBCF f s m x ∂((μ : Measure (CellSpace d)) ⊗ₘ cellKernel d)) =
      ∫⁻ e, ENNReal.ofReal (f e) * cellTestCoord s m e ∂(μ : Measure (CellSpace d)) := by
    rw [ofReal_integral_eq_lintegral_ofReal
      ((prodTestBCF f s m).integrable (μ := (μ : Measure (CellSpace d)) ⊗ₘ cellKernel d))
      (.of_forall hprod_nn)]
    rw [Measure.lintegral_compProd (f := fun x ↦ ENNReal.ofReal (prodTestBCF f s m x))
      (ENNReal.measurable_ofReal.comp (prodTestBCF f s m).continuous.measurable)]
    refine lintegral_congr_ae ?_
    filter_upwards [hval] with e he
    have hpt : ∀ k : UnitCell d,
        ENNReal.ofReal (prodTestBCF f s m (e, k)) =
          ENNReal.ofReal (f e) * (testFun (X := UnitCell d) s m k : ℝ≥0∞) := fun k ↦ by
      rw [prodTestBCF_apply, ENNReal.ofReal_mul (hf0 e), ENNReal.ofReal_coe_nnreal]
    simp_rw [hpt]
    have hm_tf : Measurable (fun k : UnitCell d ↦ (testFun (X := UnitCell d) s m k : ℝ≥0∞)) :=
      ENNReal.continuous_coe.measurable.comp (testFun s m).continuous.measurable
    rw [lintegral_const_mul _ hm_tf]
    exact congrArg (ENNReal.ofReal (f e) * ·) (lintegral_testFun_decodeCell_eq_coord s m he)
  have hIM_eq : ENNReal.ofReal
      (∫ e, (f * truncTestCoordBCF s m M) e ∂(μ : Measure (CellSpace d))) =
      ∫⁻ e, ENNReal.ofReal (f e) * min (cellTestCoord s m e) (M : ℝ≥0∞)
        ∂(μ : Measure (CellSpace d)) := by
    rw [ofReal_integral_eq_lintegral_ofReal
      ((f * truncTestCoordBCF s m M).integrable (μ := (μ : Measure (CellSpace d))))
      (.of_forall htrunc_nn)]
    refine lintegral_congr fun e ↦ ?_
    have hfin : min (cellTestCoord s m e) (M : ℝ≥0∞) ≠ ∞ :=
      ne_of_lt (lt_of_le_of_lt (min_le_right _ _) (ENNReal.natCast_lt_top M))
    change ENNReal.ofReal (f e * (min (cellTestCoord s m e) (M : ℝ≥0∞)).toReal) = _
    rw [ENNReal.ofReal_mul (hf0 e), ENNReal.ofReal_toReal hfin]
  have hle_enn :
      (∫⁻ e, ENNReal.ofReal (f e) * min (cellTestCoord s m e) (M : ℝ≥0∞)
        ∂(μ : Measure (CellSpace d))) ≤
        ∫⁻ e, ENNReal.ofReal (f e) * cellTestCoord s m e ∂(μ : Measure (CellSpace d)) :=
    lintegral_mono fun e ↦ mul_le_mul_right (min_le_left _ _) _
  have hupper_enn :
      (∫⁻ e, ENNReal.ofReal (f e) * cellTestCoord s m e ∂(μ : Measure (CellSpace d))) ≤
        (∫⁻ e, ENNReal.ofReal (f e) * min (cellTestCoord s m e) (M : ℝ≥0∞)
          ∂(μ : Measure (CellSpace d))) +
          ENNReal.ofReal (‖f‖ * C₂.toReal / (M : ℝ)) := by
    have hpt : ∀ᵐ e ∂(μ : Measure (CellSpace d)),
        ENNReal.ofReal (f e) * cellTestCoord s m e ≤
          ENNReal.ofReal (f e) * min (cellTestCoord s m e) (M : ℝ≥0∞) +
            ENNReal.ofReal ‖f‖ * (decodeCell (e 0) Set.univ ^ 2 / (M : ℝ≥0∞)) := by
      filter_upwards [hval] with e he
      have h1 := ennreal_le_min_add_sq_div (cellTestCoord s m e) hM
      have h2 := cellTestCoord_le_decodeCell_univ s m he
      have hfe : f e ≤ ‖f‖ := (le_abs_self (f e)).trans (f.norm_coe_le_norm e)
      have hsq_le : cellTestCoord s m e ^ 2 / (M : ℝ≥0∞) ≤
          decodeCell (e 0) Set.univ ^ 2 / (M : ℝ≥0∞) := by gcongr
      calc
        ENNReal.ofReal (f e) * cellTestCoord s m e
            ≤ ENNReal.ofReal (f e) *
                (min (cellTestCoord s m e) (M : ℝ≥0∞) + cellTestCoord s m e ^ 2 / (M : ℝ≥0∞)) :=
              mul_le_mul_right h1 _
        _ = ENNReal.ofReal (f e) * min (cellTestCoord s m e) (M : ℝ≥0∞) +
              ENNReal.ofReal (f e) * (cellTestCoord s m e ^ 2 / (M : ℝ≥0∞)) := mul_add _ _ _
        _ ≤ ENNReal.ofReal (f e) * min (cellTestCoord s m e) (M : ℝ≥0∞) +
              ENNReal.ofReal ‖f‖ * (decodeCell (e 0) Set.univ ^ 2 / (M : ℝ≥0∞)) :=
              add_le_add_right (mul_le_mul (ENNReal.ofReal_le_ofReal hfe) hsq_le zero_le zero_le) _
    have hm_div : Measurable (fun e : CellSpace d ↦ decodeCell (e 0) Set.univ ^ 2 / (M : ℝ≥0∞)) :=
      (((Measure.measurable_coe MeasurableSet.univ).comp
        (measurable_decodeCell.comp (measurable_pi_apply (0 : Grid d)))).pow_const 2).div_const _
    have htail_meas : Measurable
        (fun e : CellSpace d ↦
          ENNReal.ofReal ‖f‖ * (decodeCell (e 0) Set.univ ^ 2 / (M : ℝ≥0∞))) :=
      measurable_const.mul hm_div
    calc
      ∫⁻ e, ENNReal.ofReal (f e) * cellTestCoord s m e ∂(μ : Measure (CellSpace d))
          ≤ ∫⁻ e, (ENNReal.ofReal (f e) * min (cellTestCoord s m e) (M : ℝ≥0∞) +
              ENNReal.ofReal ‖f‖ * (decodeCell (e 0) Set.univ ^ 2 / (M : ℝ≥0∞)))
              ∂(μ : Measure (CellSpace d)) := lintegral_mono_ae hpt
      _ = (∫⁻ e, ENNReal.ofReal (f e) * min (cellTestCoord s m e) (M : ℝ≥0∞)
            ∂(μ : Measure (CellSpace d))) +
            ENNReal.ofReal ‖f‖ *
              ((∫⁻ e, decodeCell (e 0) Set.univ ^ 2 ∂(μ : Measure (CellSpace d))) / (M : ℝ≥0∞)) := by
            rw [lintegral_add_right _ htail_meas]
            congr 1
            rw [lintegral_const_mul _ hm_div]
            congr 1
            simp_rw [div_eq_mul_inv]
            exact lintegral_mul_const _ (((Measure.measurable_coe MeasurableSet.univ).comp
              (measurable_decodeCell.comp (measurable_pi_apply (0 : Grid d)))).pow_const 2)
      _ ≤ (∫⁻ e, ENNReal.ofReal (f e) * min (cellTestCoord s m e) (M : ℝ≥0∞)
            ∂(μ : Measure (CellSpace d))) +
            ENNReal.ofReal ‖f‖ * (C₂ / (M : ℝ≥0∞)) := by gcongr
      _ = (∫⁻ e, ENNReal.ofReal (f e) * min (cellTestCoord s m e) (M : ℝ≥0∞)
            ∂(μ : Measure (CellSpace d))) +
            ENNReal.ofReal (‖f‖ * C₂.toReal / (M : ℝ)) := by
            congr 1
            conv_lhs =>
              rw [← ENNReal.ofReal_toReal hC₂, ← ENNReal.ofReal_natCast,
                ← ENNReal.ofReal_div_of_pos (Nat.cast_pos.mpr hM),
                ← ENNReal.ofReal_mul (norm_nonneg f), ← mul_div_assoc]
  have hI_nn : 0 ≤ ∫ x, prodTestBCF f s m x ∂((μ : Measure (CellSpace d)) ⊗ₘ cellKernel d) :=
    integral_nonneg hprod_nn
  have hIM_nn : 0 ≤ ∫ e, (f * truncTestCoordBCF s m M) e ∂(μ : Measure (CellSpace d)) :=
    integral_nonneg htrunc_nn
  have h1 : (∫ e, (f * truncTestCoordBCF s m M) e ∂(μ : Measure (CellSpace d))) ≤
      ∫ x, prodTestBCF f s m x ∂((μ : Measure (CellSpace d)) ⊗ₘ cellKernel d) := by
    rw [← ENNReal.ofReal_le_ofReal_iff hI_nn, hIM_eq, hI_eq]
    exact hle_enn
  have h2 : (∫ x, prodTestBCF f s m x ∂((μ : Measure (CellSpace d)) ⊗ₘ cellKernel d)) ≤
      (∫ e, (f * truncTestCoordBCF s m M) e ∂(μ : Measure (CellSpace d))) +
        ‖f‖ * C₂.toReal / (M : ℝ) := by
    have hrhs_nn : 0 ≤ (∫ e, (f * truncTestCoordBCF s m M) e ∂(μ : Measure (CellSpace d))) +
        ‖f‖ * C₂.toReal / (M : ℝ) := by positivity
    rw [← ENNReal.ofReal_le_ofReal_iff hrhs_nn, ENNReal.ofReal_add hIM_nn (by positivity),
      hI_eq, hIM_eq]
    exact hupper_enn
  exact ⟨by linarith, by linarith⟩

/-- Product-test convergence for any nonnegative `f : CellSpace d →ᵇ ℝ` and any
countable cell test `testFun s m`. -/
theorem weighted_limit_prodTest {d : ℕ}
    {Q : ℕ → ProbabilityMeasure (CellSpace d)} {R : ProbabilityMeasure (CellSpace d)}
    (hQ : Tendsto Q atTop (𝓝 R))
    (hvalid : ∀ n, ∀ᵐ e ∂(Q n : Measure (CellSpace d)),
      ∀ j : Grid d, e j ∈ Set.range (cellCode (X := UnitCell d)))
    {C₂ : ℝ≥0∞} (hC₂ : C₂ ≠ ∞)
    (hsq : ∀ n (j : Grid d),
      (∫⁻ e, decodeCell (e j) Set.univ ^ 2 ∂(Q n : Measure (CellSpace d))) ≤ C₂)
    {f : CellSpace d →ᵇ ℝ} (hf0 : ∀ e, 0 ≤ f e)
    (s : Finset (countableBasis (UnitCell d))) (m : ℕ) :
    Tendsto
      (fun n ↦ ∫ x, prodTestBCF f s m x ∂((Q n : Measure (CellSpace d)) ⊗ₘ cellKernel d))
      atTop
      (𝓝 (∫ x, prodTestBCF f s m x ∂((R : Measure (CellSpace d)) ⊗ₘ cellKernel d))) := by
  have hfirst : ∀ n (j : Grid d),
      (∫⁻ e, decodeCell (e j) Set.univ ∂(Q n : Measure (CellSpace d))) ≤ 1 + C₂ :=
    fun n j ↦ first_moment_le_one_add_second_moment (Q n : Measure (CellSpace d)) (hsq n j)
  have hR_valid := valid_limit_codes_of_bound hQ hvalid
    (ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top, hC₂⟩) hfirst
  have hR_sq := limit_mass_sq_lintegral_le hQ hvalid hC₂ hsq 0
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨M, hM⟩ := exists_nat_gt (3 * (‖f‖ * C₂.toReal + 1) / ε)
  have hMpos : 0 < M := by
    have hpos : 0 < 3 * (‖f‖ * C₂.toReal + 1) / ε := by positivity
    exact_mod_cast hpos.trans hM
  have herr : ‖f‖ * C₂.toReal / (M : ℝ) < ε / 3 := by
    have h1 : 3 * (‖f‖ * C₂.toReal + 1) < (M : ℝ) * ε := (div_lt_iff₀ hε).mp hM
    rw [div_lt_div_iff₀ (Nat.cast_pos.mpr hMpos) (by norm_num : (0 : ℝ) < 3)]
    linarith
  have htendM :=
    ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hQ (f * truncTestCoordBCF s m M)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp htendM (ε / 3) (by positivity)
  refine ⟨N, fun n hn ↦ ?_⟩
  have hQn := prodTest_trunc_error (Q n) ((hvalid n).mono fun e he ↦ he 0) hC₂ (hsq n 0) hf0 s m hMpos
  have hR := prodTest_trunc_error R (hR_valid.mono fun e he ↦ he 0) hC₂ hR_sq hf0 s m hMpos
  have hmid := hN n hn
  rw [Real.dist_eq] at hmid ⊢
  have habs1 : |(∫ x, prodTestBCF f s m x ∂((Q n : Measure (CellSpace d)) ⊗ₘ cellKernel d)) -
      (∫ e, (f * truncTestCoordBCF s m M) e ∂(Q n : Measure (CellSpace d)))| ≤
      ‖f‖ * C₂.toReal / (M : ℝ) := by
    rw [abs_of_nonneg hQn.1]
    exact hQn.2
  have habs2 : |(∫ x, prodTestBCF f s m x ∂((R : Measure (CellSpace d)) ⊗ₘ cellKernel d)) -
      (∫ e, (f * truncTestCoordBCF s m M) e ∂(R : Measure (CellSpace d)))| ≤
      ‖f‖ * C₂.toReal / (M : ℝ) := by
    rw [abs_of_nonneg hR.1]
    exact hR.2
  have htri := abs_sub_le
    ((∫ x, prodTestBCF f s m x ∂((Q n : Measure (CellSpace d)) ⊗ₘ cellKernel d)) -
      (∫ e, (f * truncTestCoordBCF s m M) e ∂(Q n : Measure (CellSpace d))))
    0
    ((∫ x, prodTestBCF f s m x ∂((R : Measure (CellSpace d)) ⊗ₘ cellKernel d)) -
      (∫ e, (f * truncTestCoordBCF s m M) e ∂(R : Measure (CellSpace d))))
  have hident :
      (∫ x, prodTestBCF f s m x ∂((Q n : Measure (CellSpace d)) ⊗ₘ cellKernel d)) -
        (∫ x, prodTestBCF f s m x ∂((R : Measure (CellSpace d)) ⊗ₘ cellKernel d)) =
      ((∫ x, prodTestBCF f s m x ∂((Q n : Measure (CellSpace d)) ⊗ₘ cellKernel d)) -
        (∫ e, (f * truncTestCoordBCF s m M) e ∂(Q n : Measure (CellSpace d)))) +
      ((∫ e, (f * truncTestCoordBCF s m M) e ∂(Q n : Measure (CellSpace d))) -
        (∫ e, (f * truncTestCoordBCF s m M) e ∂(R : Measure (CellSpace d)))) -
      ((∫ x, prodTestBCF f s m x ∂((R : Measure (CellSpace d)) ⊗ₘ cellKernel d)) -
        (∫ e, (f * truncTestCoordBCF s m M) e ∂(R : Measure (CellSpace d)))) := by ring
  rw [hident]
  have hstep1 := abs_sub
    (((∫ x, prodTestBCF f s m x ∂((Q n : Measure (CellSpace d)) ⊗ₘ cellKernel d)) -
        (∫ e, (f * truncTestCoordBCF s m M) e ∂(Q n : Measure (CellSpace d)))) +
      ((∫ e, (f * truncTestCoordBCF s m M) e ∂(Q n : Measure (CellSpace d))) -
        (∫ e, (f * truncTestCoordBCF s m M) e ∂(R : Measure (CellSpace d)))))
    ((∫ x, prodTestBCF f s m x ∂((R : Measure (CellSpace d)) ⊗ₘ cellKernel d)) -
      (∫ e, (f * truncTestCoordBCF s m M) e ∂(R : Measure (CellSpace d))))
  have hstep2 := abs_add_le
    ((∫ x, prodTestBCF f s m x ∂((Q n : Measure (CellSpace d)) ⊗ₘ cellKernel d)) -
      (∫ e, (f * truncTestCoordBCF s m M) e ∂(Q n : Measure (CellSpace d))))
    ((∫ e, (f * truncTestCoordBCF s m M) e ∂(Q n : Measure (CellSpace d))) -
      (∫ e, (f * truncTestCoordBCF s m M) e ∂(R : Measure (CellSpace d))))
  linarith

/-! ### Section 2: Uniqueness on `CellSpace d × UnitCell d` from product tests -/

lemma measure_eq_of_forall_prodTest_eq {d : ℕ}
    {μ ν : Measure (CellSpace d × UnitCell d)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ (f : CellSpace d →ᵇ ℝ), (∀ e, 0 ≤ f e) →
      ∀ (s : Finset (countableBasis (UnitCell d))) (m : ℕ),
        (∫ x, prodTestBCF f s m x ∂μ) = ∫ x, prodTestBCF f s m x ∂ν) :
    μ = ν := by
  let _ : MetricSpace (CellSpace d) := TopologicalSpace.metrizableSpaceMetric (CellSpace d)
  have hrect : ∀ (A : Set (CellSpace d)), IsClosed A →
      ∀ (s : Finset (countableBasis (UnitCell d))),
        μ (A ×ˢ closedTest s) = ν (A ×ˢ closedTest s) := by
    intro A hA s
    let g : ℕ → CellSpace d →ᵇ ℝ := fun n ↦
      BoundedContinuousFunction.mkOfBound
        ⟨fun e ↦ (thickenedIndicator (Nat.one_div_pos_of_nat (n := n)) A e : ℝ),
          NNReal.continuous_coe.comp (thickenedIndicator _ A).continuous⟩
        1 (by
          intro e₁ e₂
          change dist (thickenedIndicator (Nat.one_div_pos_of_nat (n := n)) A e₁ : ℝ)
            (thickenedIndicator (Nat.one_div_pos_of_nat (n := n)) A e₂ : ℝ) ≤ 1
          rw [Real.dist_eq]
          have h1 : (thickenedIndicator (Nat.one_div_pos_of_nat (n := n)) A e₁ : ℝ) ≤ 1 := by
            exact_mod_cast thickenedIndicator_le_one (Nat.one_div_pos_of_nat (n := n)) A e₁
          have h2 : (thickenedIndicator (Nat.one_div_pos_of_nat (n := n)) A e₂ : ℝ) ≤ 1 := by
            exact_mod_cast thickenedIndicator_le_one (Nat.one_div_pos_of_nat (n := n)) A e₂
          have hnn1 : 0 ≤ (thickenedIndicator (Nat.one_div_pos_of_nat (n := n)) A e₁ : ℝ) :=
            NNReal.coe_nonneg _
          have hnn2 : 0 ≤ (thickenedIndicator (Nat.one_div_pos_of_nat (n := n)) A e₂ : ℝ) :=
            NNReal.coe_nonneg _
          exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩)
    have hg0 : ∀ n e, 0 ≤ g n e := fun _ _ ↦ NNReal.coe_nonneg _
    have htend : ∀ (ξ : Measure (CellSpace d × UnitCell d)) [IsFiniteMeasure ξ],
        Tendsto (fun n ↦ ∫ x, prodTestBCF (g n) s n x ∂ξ) atTop
          (𝓝 (ξ.real (A ×ˢ closedTest s))) := by
      intro ξ _
      have hind_eq : ξ.real (A ×ˢ closedTest s) =
          ∫ x, (A ×ˢ closedTest s).indicator (fun _ ↦ (1 : ℝ)) x ∂ξ := by
        rw [integral_indicator_const (1 : ℝ)
          (hA.measurableSet.prod (closedTest_closed s).measurableSet), smul_eq_mul, mul_one]
      rw [hind_eq]
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ)) ?_
        (integrable_const 1) ?_ ?_
      · intro n
        exact (prodTestBCF (g n) s n).continuous.aestronglyMeasurable
      · intro n
        refine .of_forall fun x ↦ ?_
        rw [Real.norm_eq_abs, prodTestBCF_apply,
          abs_of_nonneg (mul_nonneg (hg0 n x.1) (NNReal.coe_nonneg _))]
        have h1 : g n x.1 ≤ 1 := by
          change (thickenedIndicator (Nat.one_div_pos_of_nat (n := n)) A x.1 : ℝ) ≤ 1
          exact_mod_cast thickenedIndicator_le_one (Nat.one_div_pos_of_nat (n := n)) A x.1
        have h2 : (testFun (X := UnitCell d) s n x.2 : ℝ) ≤ 1 := by
          exact_mod_cast testFun_le_one s n x.2
        simpa only [mul_one] using mul_le_mul h1 h2 (NNReal.coe_nonneg _) zero_le_one
      · refine .of_forall fun x ↦ ?_
        have hA_lim := tendsto_pi_nhds.mp
          (thickenedIndicator_tendsto_indicator_closure (α := CellSpace d)
            (fun n ↦ Nat.one_div_pos_of_nat (n := n)) tendsto_one_div_add_atTop_nhds_zero_nat A)
          x.1
        have hS_lim := tendsto_pi_nhds.mp
          (thickenedIndicator_tendsto_indicator_closure (α := UnitCell d)
            (δseq := fun n : ℕ ↦ 1 / ((n : ℝ) + 1))
            (fun _ ↦ by positivity)
            (tendsto_one_div_add_atTop_nhds_zero_nat :
              Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 0))
            (closedTest s))
          x.2
        rw [hA.closure_eq] at hA_lim
        rw [(closedTest_closed s).closure_eq] at hS_lim
        have h1 : Tendsto (fun n ↦ g n x.1) atTop
            (𝓝 (A.indicator (fun _ ↦ (1 : ℝ)) x.1)) := by
          have hc := (NNReal.continuous_coe.continuousAt.tendsto).comp hA_lim
          have heq : ((A.indicator (fun _ ↦ (1 : ℝ≥0)) x.1 : ℝ≥0) : ℝ) =
              A.indicator (fun _ ↦ (1 : ℝ)) x.1 := by
            by_cases hx : x.1 ∈ A <;> simp [hx]
          rw [← heq]
          exact hc
        have h2 : Tendsto (fun n ↦ (testFun (X := UnitCell d) s n x.2 : ℝ)) atTop
            (𝓝 ((closedTest s).indicator (fun _ ↦ (1 : ℝ)) x.2)) := by
          have hc := (NNReal.continuous_coe.continuousAt.tendsto).comp hS_lim
          have heq : (((closedTest s).indicator (fun _ ↦ (1 : ℝ≥0)) x.2 : ℝ≥0) : ℝ) =
              (closedTest s).indicator (fun _ ↦ (1 : ℝ)) x.2 := by
            by_cases hx : x.2 ∈ closedTest s <;> simp [hx]
          rw [← heq]
          exact hc
        have hmul := h1.mul h2
        have hprod_ind :
            A.indicator (fun _ ↦ (1 : ℝ)) x.1 * (closedTest s).indicator (fun _ ↦ (1 : ℝ)) x.2 =
              (A ×ˢ closedTest s).indicator (fun _ ↦ (1 : ℝ)) x := by
          by_cases hx1 : x.1 ∈ A <;> by_cases hx2 : x.2 ∈ closedTest s <;>
            simp [hx1, hx2]
        simpa only [prodTestBCF_apply, hprod_ind] using hmul
    have hreal : μ.real (A ×ˢ closedTest s) = ν.real (A ×ˢ closedTest s) :=
      tendsto_nhds_unique (htend μ) (by
        have heq : (fun n ↦ ∫ x, prodTestBCF (g n) s n x ∂μ) =
            fun n ↦ ∫ x, prodTestBCF (g n) s n x ∂ν := funext fun n ↦ h (g n) (hg0 n) s n
        rw [heq]
        exact htend ν)
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ _), ← ENNReal.ofReal_toReal (measure_ne_top ν _)]
    exact congrArg ENNReal.ofReal hreal
  let C₁ : Set (Set (CellSpace d)) := {A | IsClosed A}
  let C₂ : Set (Set (UnitCell d)) := Set.range (closedTest (X := UnitCell d))
  have hC₁_pi : IsPiSystem C₁ := fun A hA B hB _ ↦ hA.inter hB
  have hC₂_pi : IsPiSystem C₂ := closedTest_pi (X := UnitCell d)
  have hC₁_span : IsCountablySpanning C₁ :=
    ⟨fun _ ↦ Set.univ, fun _ ↦ isClosed_univ, Set.iUnion_const _⟩
  have hC₂_span : IsCountablySpanning C₂ :=
    ⟨fun _ ↦ closedTest (X := UnitCell d) ∅, fun _ ↦ Set.mem_range_self ∅,
      by simp only [closedTest, Finset.notMem_empty, Set.iUnion_of_empty, Set.iUnion_empty,
        Set.compl_empty]; exact Set.iUnion_const _⟩
  have hC₁_gen : (inferInstance : MeasurableSpace (CellSpace d)) =
      MeasurableSpace.generateFrom C₁ := by
    rw [BorelSpace.measurable_eq (α := CellSpace d), borel_eq_generateFrom_isClosed]
  have hC₂_gen : (inferInstance : MeasurableSpace (UnitCell d)) =
      MeasurableSpace.generateFrom C₂ := closedTest_gen (X := UnitCell d)
  have hgen : (inferInstance : MeasurableSpace (CellSpace d × UnitCell d)) =
      MeasurableSpace.generateFrom (Set.image2 (· ×ˢ ·) C₁ C₂) := by
    change MeasurableSpace.prod (inferInstance : MeasurableSpace (CellSpace d))
      (inferInstance : MeasurableSpace (UnitCell d)) = _
    rw [hC₁_gen, hC₂_gen]
    exact generateFrom_prod_eq hC₁_span hC₂_span
  refine ext_of_generate_finite (Set.image2 (· ×ˢ ·) C₁ C₂) hgen (hC₁_pi.prod hC₂_pi) ?_ ?_
  · rintro _ ⟨A, hA, _, ⟨s, rfl⟩, rfl⟩
    exact hrect A hA s
  · simpa [closedTest] using hrect Set.univ isClosed_univ ∅

/-! ### Section 3: Full weak convergence of `(Q n) ⊗ₘ cellKernel d` -/

/-- Full weak convergence in `FiniteMeasure (CellSpace d × UnitCell d)` of the
occupation-weighted measures `(Q n) ⊗ₘ cellKernel d` to `R ⊗ₘ cellKernel d`, assuming only
weak convergence `Q n → R`, a.s. code validity, and a uniform second-moment bound on cell
masses. -/
theorem weighted_limit_finiteMeasure {d : ℕ}
    {Q : ℕ → ProbabilityMeasure (CellSpace d)} {R : ProbabilityMeasure (CellSpace d)}
    (hQ : Tendsto Q atTop (𝓝 R))
    (hvalid : ∀ n, ∀ᵐ e ∂(Q n : Measure (CellSpace d)),
      ∀ j : Grid d, e j ∈ Set.range (cellCode (X := UnitCell d)))
    {C₂ : ℝ≥0∞} (hC₂ : C₂ ≠ ∞)
    (hsq : ∀ n (j : Grid d),
      (∫⁻ e, decodeCell (e j) Set.univ ^ 2 ∂(Q n : Measure (CellSpace d))) ≤ C₂)
    (μ : ℕ → FiniteMeasure (CellSpace d × UnitCell d))
    (μ₀ : FiniteMeasure (CellSpace d × UnitCell d))
    (hμ : ∀ n, (μ n : Measure (CellSpace d × UnitCell d)) =
      (Q n : Measure (CellSpace d)) ⊗ₘ cellKernel d)
    (hμ₀ : (μ₀ : Measure (CellSpace d × UnitCell d)) =
      (R : Measure (CellSpace d)) ⊗ₘ cellKernel d) :
    Tendsto μ atTop (𝓝 μ₀) := by
  let B : ℝ≥0 := (1 + C₂).toNNReal
  let K : Set (FiniteMeasure (CellSpace d × UnitCell d)) := {ν | ν.mass ≤ B}
  have hK_compact : IsCompact K :=
    isCompact_setOfPred_finiteMeasure_le_of_compactSpace (CellSpace d × UnitCell d) B
  have hmem : ∀ n, μ n ∈ K := fun n ↦ by
    change (μ n).mass ≤ B
    have h1 : (μ n : Measure (CellSpace d × UnitCell d)) Set.univ ≤ 1 + C₂ := by
      rw [hμ n]
      exact compProd_cellKernel_univ_le (Q n : Measure (CellSpace d)) (hsq n 0)
    exact ENNReal.toNNReal_mono (ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top, hC₂⟩) h1
  have hcluster : ∀ ν, MapClusterPt ν atTop μ → ν = μ₀ := by
    intro ν hν
    apply FiniteMeasure.toMeasure_injective
    refine measure_eq_of_forall_prodTest_eq fun f hf0 s m ↦ ?_
    let G := prodTestBCF f s m
    have hcont : Continuous (fun ξ : FiniteMeasure (CellSpace d × UnitCell d) ↦
        ∫ x, G x ∂(ξ : Measure (CellSpace d × UnitCell d))) :=
      FiniteMeasure.continuous_integral_boundedContinuousFunction G
    have hcl_real : ClusterPt (∫ x, G x ∂(ν : Measure (CellSpace d × UnitCell d)))
        (map (fun n ↦ ∫ x, G x ∂(μ n : Measure (CellSpace d × UnitCell d))) atTop) := by
      have h1 := hν.map hcont.continuousAt tendsto_map
      rwa [Filter.map_map] at h1
    have hlim_real : Tendsto (fun n ↦ ∫ x, G x ∂(μ n : Measure (CellSpace d × UnitCell d)))
        atTop (𝓝 (∫ x, G x ∂(μ₀ : Measure (CellSpace d × UnitCell d)))) := by
      simp_rw [hμ, hμ₀]
      exact weighted_limit_prodTest hQ hvalid hC₂ hsq hf0 s m
    have hne : NeBot (𝓝 (∫ x, G x ∂(ν : Measure (CellSpace d × UnitCell d))) ⊓
        𝓝 (∫ x, G x ∂(μ₀ : Measure (CellSpace d × UnitCell d)))) :=
      (hcl_real.mono hlim_real).neBot
    exact eq_of_nhds_neBot hne
  rw [tendsto_nhds]
  intro U hU hμ₀U
  by_contra hnot
  have hfreq : ∃ᶠ n in atTop, μ n ∈ Uᶜ := by
    simpa [Filter.Frequently, not_eventually] using hnot
  have hne : NeBot (map μ atTop ⊓ 𝓟 (K ∩ Uᶜ)) := by
    rw [Filter.inf_principal_neBot_iff]
    intro S hS
    have hS' : ∀ᶠ n in atTop, μ n ∈ S := mem_map.mp hS
    obtain ⟨n, hnUc, hnS⟩ := (hfreq.and_eventually hS').exists
    exact ⟨μ n, hnS, hmem n, hnUc⟩
  have hK_inf : map μ atTop ⊓ 𝓟 (K ∩ Uᶜ) ≤ 𝓟 K :=
    inf_le_right.trans (principal_mono.mpr Set.inter_subset_left)
  obtain ⟨ν, hνK, hν_cl⟩ := hK_compact hK_inf
  have hν_map : MapClusterPt ν atTop μ :=
    ClusterPt.mono hν_cl inf_le_left
  have hν_eq : ν = μ₀ := hcluster ν hν_map
  have hν_Uc : ν ∈ Uᶜ := by
    have hcl_Uc : ClusterPt ν (𝓟 (K ∩ Uᶜ)) := ClusterPt.mono hν_cl inf_le_right
    have hmem_cl : ν ∈ closure (K ∩ Uᶜ) := mem_closure_iff_clusterPt.mpr hcl_Uc
    exact ((hU.isClosed_compl.closure_eq) ▸ closure_mono Set.inter_subset_right hmem_cl)
  exact hν_Uc (hν_eq ▸ hμ₀U)

/-- Full integral convergence of `(Q n) ⊗ₘ cellKernel d` to `R ⊗ₘ cellKernel d` for every
bounded continuous function `F : (CellSpace d × UnitCell d) →ᵇ ℝ`. -/
theorem weighted_limit_integral {d : ℕ}
    {Q : ℕ → ProbabilityMeasure (CellSpace d)} {R : ProbabilityMeasure (CellSpace d)}
    (hQ : Tendsto Q atTop (𝓝 R))
    (hvalid : ∀ n, ∀ᵐ e ∂(Q n : Measure (CellSpace d)),
      ∀ j : Grid d, e j ∈ Set.range (cellCode (X := UnitCell d)))
    {C₂ : ℝ≥0∞} (hC₂ : C₂ ≠ ∞)
    (hsq : ∀ n (j : Grid d),
      (∫⁻ e, decodeCell (e j) Set.univ ^ 2 ∂(Q n : Measure (CellSpace d))) ≤ C₂)
    (F : (CellSpace d × UnitCell d) →ᵇ ℝ) :
    Tendsto
      (fun n ↦ ∫ x, F x ∂((Q n : Measure (CellSpace d)) ⊗ₘ cellKernel d))
      atTop
      (𝓝 (∫ x, F x ∂((R : Measure (CellSpace d)) ⊗ₘ cellKernel d))) := by
  let μ : ℕ → FiniteMeasure (CellSpace d × UnitCell d) := fun n ↦
    ⟨(Q n : Measure (CellSpace d)) ⊗ₘ cellKernel d,
      isFiniteMeasure_compProd_cellKernel (Q n : Measure (CellSpace d)) hC₂ (hsq n 0)⟩
  let μ₀ : FiniteMeasure (CellSpace d × UnitCell d) :=
    ⟨(R : Measure (CellSpace d)) ⊗ₘ cellKernel d,
      isFiniteMeasure_compProd_cellKernel (R : Measure (CellSpace d)) hC₂
        (limit_mass_sq_lintegral_le hQ hvalid hC₂ hsq 0)⟩
  exact (FiniteMeasure.continuous_integral_boundedContinuousFunction F).continuousAt.tendsto.comp
    (weighted_limit_finiteMeasure hQ hvalid hC₂ hsq μ μ₀ (fun _ ↦ rfl) rfl)

/-- Probability-measure version when the cell masses have unit mean (yielding both
`IsProbabilityMeasure (R ⊗ₘ cellKernel d)` and weak convergence for all
`F : (CellSpace d × UnitCell d) →ᵇ ℝ`). -/
theorem weighted_limit_unit {d : ℕ}
    {Q : ℕ → ProbabilityMeasure (CellSpace d)} {R : ProbabilityMeasure (CellSpace d)}
    (hQ : Tendsto Q atTop (𝓝 R))
    (hvalid : ∀ n, ∀ᵐ e ∂(Q n : Measure (CellSpace d)),
      ∀ j : Grid d, e j ∈ Set.range (cellCode (X := UnitCell d)))
    {C₂ : ℝ≥0∞} (hC₂ : C₂ ≠ ∞)
    (hmean : ∀ j : Grid d,
      Tendsto (fun n ↦ ∫⁻ e, decodeCell (e j) Set.univ ∂(Q n : Measure (CellSpace d)))
        atTop (𝓝 1))
    (hsq : ∀ n (j : Grid d),
      (∫⁻ e, decodeCell (e j) Set.univ ^ 2 ∂(Q n : Measure (CellSpace d))) ≤ C₂) :
    IsProbabilityMeasure ((R : Measure (CellSpace d)) ⊗ₘ cellKernel d) ∧
      ∀ F : (CellSpace d × UnitCell d) →ᵇ ℝ,
        Tendsto
          (fun n ↦ ∫ x, F x ∂((Q n : Measure (CellSpace d)) ⊗ₘ cellKernel d))
          atTop
          (𝓝 (∫ x, F x ∂((R : Measure (CellSpace d)) ⊗ₘ cellKernel d))) :=
  ⟨limit_compProd_isProbabilityMeasure hQ hvalid hC₂ hmean hsq,
    fun F ↦ weighted_limit_integral hQ hvalid hC₂ hsq F⟩

end

end SharpTorus
