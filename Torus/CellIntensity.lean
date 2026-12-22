module

public import Torus.FieldLimit
public import Torus.FiniteMarks
public import Torus.WeightedLimit
public import Torus.Compat

@[expose] public section

namespace SharpTorus

open MeasureTheory ProbabilityTheory Filter OMA.S_arxiv_2307_10325
open scoped ENNReal Topology BoundedContinuousFunction

noncomputable section

variable {d n : ℕ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {W : Motion d Ω} {Y : ℕ → Ω → Vec d}

/-- At every positive integer side `n`, the `UnitCell d` marginal of the finite
occupation-weighted torus field law is exactly `cellUniform d`. -/
theorem torusFieldLaw_target_snd (hd : 3 ≤ d) (h : BrownianSample P W Y (phase d))
    (hn : 0 < n) :
    ((torusFieldLaw h n : Measure (CellSpace d)) ⊗ₘ cellKernel d).snd = cellUniform d := by
  let T : ℝ := gridTime d n
  have hT : 0 < T := by unfold T gridTime; positivity
  let μ : Ω → Measure (Vec d) := fun ω ↦ (torusOccupation W Y T ω).restrict (fundamentalCube d)
  have hm : AEMeasurable μ P :=
    (measurable_restrictTo (measurableSet_fundamentalCube d)).comp_aemeasurable
      (brownianSample_aemeasurable_torusOccupation h T)
  have hfin : ∀ᵐ ω ∂P, IsFiniteMeasure (μ ω) := by
    filter_upwards [ae_torusOccupation_fundamentalCube_ne_top h T] with ω hw
    exact ⟨by simpa only [μ, Measure.restrict_apply_univ, lt_top_iff_ne_top] using hw⟩
  let g : Vec d → UnitCell d := fun x ↦ place (frac ((n : ℝ) • x))
  have hg : Measurable g :=
    measurable_place.comp (measurable_frac.comp (measurable_id.const_smul (n : ℝ)))
  ext B hB
  rw [Measure.snd_apply hB, ← target_gridMark hd h hn]
  let F : CellSpace d × UnitCell d → ℝ≥0∞ := (Prod.snd ⁻¹' B).indicator (fun _ ↦ (1 : ℝ≥0∞))
  have hF : Measurable F := measurable_const.indicator (measurable_snd hB)
  have hseen :
      seenTarget P (torusOccupation W Y T) (fundamentalCube d) (gridMark h n) T (Prod.snd ⁻¹' B) =
        ∫⁻ y, F y ∂edgeAverage P μ (gridMark h n) T := by
    change edgeAverage P μ (gridMark h n) T (Prod.snd ⁻¹' B) = _
    simp only [F, lintegral_indicator_const (measurable_snd hB), one_mul]
  rw [hseen, edgeAverage_ae hm hfin (measurable_gridMark h n) hF]
  have hinner : ∀ ω : Ω,
      (∫⁻ x, F (gridMark h n (ω, x)) ∂μ ω) =
        torusOccupation W Y T ω (g ⁻¹' B ∩ fundamentalCube d) := by
    intro ω
    have hpt : ∀ x : Vec d, F (gridMark h n (ω, x)) = (g ⁻¹' B).indicator (fun _ ↦ (1 : ℝ≥0∞)) x := by
      intro x
      by_cases hx : g x ∈ B <;> simp [F, gridMark, g, hx]
    simp_rw [hpt]
    rw [lintegral_indicator_const (hg hB), one_mul]
    exact Measure.restrict_apply (hg hB)
  simp_rw [hinner]
  rw [torus_first_moment_apply h T ((hg hB).inter (measurableSet_fundamentalCube d)),
    Set.inter_assoc, Set.inter_self, ← mul_assoc,
    ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hT).ne' ENNReal.ofReal_ne_top, one_mul]
  have hphase : volume (g ⁻¹' B ∩ fundamentalCube d) =
      ∫⁻ x, B.indicator (fun _ ↦ (1 : ℝ≥0∞)) (g x) ∂phase d := by
    have hpt : ∀ x : Vec d,
        B.indicator (fun _ ↦ (1 : ℝ≥0∞)) (g x) = (g ⁻¹' B).indicator (fun _ ↦ (1 : ℝ≥0∞)) x := by
      intro x
      by_cases hx : g x ∈ B <;> simp [hx]
    simp_rw [hpt]
    rw [lintegral_indicator_const (hg hB), one_mul, phase, Measure.restrict_apply (hg hB)]
  rw [hphase]
  have hf_meas : Measurable (Function.uncurry fun (_ : Grid d) (k : UnitCell d) ↦
      B.indicator (fun _ ↦ (1 : ℝ≥0∞)) k) :=
    (measurable_const.indicator hB).comp measurable_snd
  have havg := uniform_average hn (fun (_ : Grid d) (k : UnitCell d) ↦
    B.indicator (fun _ ↦ (1 : ℝ≥0∞)) k) hf_meas
  change (∫⁻ x, B.indicator (fun _ ↦ (1 : ℝ≥0∞)) (place (frac ((n : ℝ) • x))) ∂phase d) = _
  rw [havg]
  simp only [lintegral_indicator_const hB, one_mul, lintegral_const, measure_univ, mul_one]

/-- Along any weakly convergent subsequence `torusFieldLaw h ∘ a → R` with positive integer
sides `a n`, the `UnitCell d` marginal of `R ⊗ₘ cellKernel d` is `cellUniform d`. -/
theorem torusField_limit_target_snd (hd : 3 ≤ d) (h : BrownianSample P W Y (phase d))
    {a : ℕ → ℕ} (ha : ∀ n, 0 < a n) {R : ProbabilityMeasure (CellSpace d)}
    (ht : Tendsto (torusFieldLaw h ∘ a) atTop (𝓝 R)) :
    ((R : Measure (CellSpace d)) ⊗ₘ cellKernel d).snd = cellUniform d := by
  let Q : ℕ → ProbabilityMeasure (CellSpace d) := torusFieldLaw h ∘ a
  have hvalid : ∀ n, ∀ᵐ e ∂(Q n : Measure (CellSpace d)),
      ∀ j : Grid d, e j ∈ Set.range (cellCode (X := UnitCell d)) :=
    fun n ↦ torusFieldLaw_valid h (a n)
  have hC₂ : fieldBound d ≠ ∞ := ENNReal.ofReal_ne_top
  have hsq : ∀ n (j : Grid d),
      (∫⁻ e, decodeCell (e j) Set.univ ^ 2 ∂(Q n : Measure (CellSpace d))) ≤ fieldBound d :=
    fun n j ↦ torusFieldLaw_second hd h (ha n) j
  have hR_props : FieldProperties R := torusField_limit hd h ha ht
  have : IsProbabilityMeasure ((R : Measure (CellSpace d)) ⊗ₘ cellKernel d) := hR_props.target
  have : IsFiniteMeasure (((R : Measure (CellSpace d)) ⊗ₘ cellKernel d).snd) :=
    Measure.isFiniteMeasure_map _ _
  have hint_eq : ∀ G : UnitCell d →ᵇ ℝ,
      (∫ k, G k ∂((R : Measure (CellSpace d)) ⊗ₘ cellKernel d).snd) =
        ∫ k, G k ∂cellUniform d := by
    intro G
    let F : (CellSpace d × UnitCell d) →ᵇ ℝ := G.compContinuous ⟨Prod.snd, continuous_snd⟩
    have hlim := weighted_limit_integral ht hvalid hC₂ hsq F
    have hQn : ∀ n,
        (∫ x, F x ∂((Q n : Measure (CellSpace d)) ⊗ₘ cellKernel d)) =
          ∫ k, G k ∂cellUniform d := fun n ↦ by
      have hm : (∫ x, G x.2 ∂((Q n : Measure (CellSpace d)) ⊗ₘ cellKernel d)) =
          ∫ k, G k ∂((Q n : Measure (CellSpace d)) ⊗ₘ cellKernel d).snd :=
        (integral_map measurable_snd.aemeasurable G.continuous.aestronglyMeasurable).symm
      change (∫ x, G x.2 ∂((Q n : Measure (CellSpace d)) ⊗ₘ cellKernel d)) = _
      rw [hm]
      dsimp only [Q, Function.comp_apply]
      rw [torusFieldLaw_target_snd hd h (ha n)]
    have hR_int :
        (∫ x, F x ∂((R : Measure (CellSpace d)) ⊗ₘ cellKernel d)) =
          ∫ k, G k ∂((R : Measure (CellSpace d)) ⊗ₘ cellKernel d).snd :=
      (integral_map measurable_snd.aemeasurable G.continuous.aestronglyMeasurable).symm
    change Tendsto (fun n ↦ ∫ x, F x ∂((Q n : Measure (CellSpace d)) ⊗ₘ cellKernel d))
      atTop (𝓝 (∫ x, F x ∂((R : Measure (CellSpace d)) ⊗ₘ cellKernel d))) at hlim
    rw [hR_int] at hlim
    simp_rw [hQn] at hlim
    exact tendsto_nhds_unique hlim tendsto_const_nhds
  refine testCode_injective ?_
  funext s m
  let G : UnitCell d →ᵇ ℝ := BoundedContinuousFunction.mkOfBound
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
      have hnn1 : 0 ≤ (testFun (X := UnitCell d) s m k₁ : ℝ) := NNReal.coe_nonneg _
      have hnn2 : 0 ≤ (testFun (X := UnitCell d) s m k₂ : ℝ) := NNReal.coe_nonneg _
      exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩)
  have heq_int := congrArg ENNReal.ofReal (hint_eq G)
  rw [ofReal_integral_eq_lintegral_ofReal
      (G.integrable (μ := ((R : Measure (CellSpace d)) ⊗ₘ cellKernel d).snd))
      (.of_forall fun _ ↦ NNReal.coe_nonneg _),
    ofReal_integral_eq_lintegral_ofReal
      (G.integrable (μ := cellUniform d))
      (.of_forall fun _ ↦ NNReal.coe_nonneg _)] at heq_int
  have hpt : ∀ k : UnitCell d, ENNReal.ofReal (G k) = (testFun (X := UnitCell d) s m k : ℝ≥0∞) :=
    fun k ↦ ENNReal.ofReal_coe_nnreal
  simpa only [testCode, hpt] using heq_int

/-- Corollary: for every cell `j : Grid d` and measurable `B : Set (UnitCell d)`, the
expected cell occupation `∫⁻ e, decodeCell (e j) B ∂R` equals `cellUniform d B`. -/
theorem torusField_limit_cell_mean_apply (hd : 3 ≤ d) (h : BrownianSample P W Y (phase d))
    {a : ℕ → ℕ} (ha : ∀ n, 0 < a n) {R : ProbabilityMeasure (CellSpace d)}
    (ht : Tendsto (torusFieldLaw h ∘ a) atTop (𝓝 R))
    (j : Grid d) {B : Set (UnitCell d)} (hB : MeasurableSet B) :
    (∫⁻ e, decodeCell (e j) B ∂(R : Measure (CellSpace d))) = cellUniform d B := by
  have hR_props : FieldProperties R := torusField_limit hd h ha ht
  have hshift := hR_props.invariant j
  have hm : Measurable (fun e : CellSpace d ↦ decodeCell (e 0) B) :=
    (Measure.measurable_coe hB).comp (measurable_decodeCell.comp (measurable_pi_apply (0 : Grid d)))
  have h0 : (∫⁻ e, decodeCell (e 0) B ∂(R : Measure (CellSpace d))) = cellUniform d B := by
    have hcomp : ((R : Measure (CellSpace d)) ⊗ₘ cellKernel d).snd B =
        ∫⁻ e, decodeCell (e 0) B ∂(R : Measure (CellSpace d)) := by
      rw [Measure.snd_apply hB, Measure.compProd_apply (measurable_snd hB)]
      rfl
    rw [← hcomp, torusField_limit_target_snd hd h ha ht]
  have hcomp_shift : (∫⁻ e, decodeCell (e j) B ∂(R : Measure (CellSpace d))) =
      ∫⁻ e, decodeCell (cellShift j e 0) B ∂(R : Measure (CellSpace d)) := by
    refine lintegral_congr fun e ↦ ?_
    simp [cellShift]
  rw [hcomp_shift, hshift.lintegral_comp hm, h0]

end

end SharpTorus
