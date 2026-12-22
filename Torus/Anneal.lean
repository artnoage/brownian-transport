module

public import Torus.Projection
public import Torus.Compat

@[expose] public section

/-! Sample a random finite plan by its mass, even when its total mass is not
constant. Normalization is performed once, after averaging over the sample. -/

namespace SharpTorus
open MeasureTheory Filter
open scoped ENNReal
noncomputable section

variable {Ω X Y : Type*} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]
    {P : Measure Ω} {π : Ω → Measure X} {V : ℝ} {tag : Ω × X → Y}

def sampled (P : Measure Ω) (π : Ω → Measure X) : Measure (Ω × X) :=
  P.bind fun ω ↦ (π ω).map (Prod.mk ω)

theorem sampled_lintegral (hm : Measurable π) (hf : ∀ᵐ ω ∂P, IsFiniteMeasure (π ω))
    {F : Ω × X → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ y, F y ∂sampled P π) = ∫⁻ ω, ∫⁻ x, F (ω, x) ∂π ω ∂P := by
  let ξ (ω : Ω) : FiniteMeasure X := ⟨if π ω Set.univ = ∞ then 0 else π ω, by
    split
    · infer_instance
    · rename_i h
      exact ⟨lt_top_iff_ne_top.mpr h⟩⟩
  let δ (ω : Ω) : FiniteMeasure Ω := ⟨Measure.dirac ω, inferInstance⟩
  have hξ : Measurable ξ :=
    (Measurable.ite (measurableSet_eq_fun
      ((Measure.measurable_coe MeasurableSet.univ).comp hm) measurable_const)
      measurable_const hm).subtype_mk
  have hδ : Measurable δ := Measure.measurable_dirac.subtype_mk
  have hmap : AEMeasurable (fun ω ↦ (π ω).map (Prod.mk ω)) P := by
    refine (FiniteMeasure.measurable_fun_prod.comp (hδ.prodMk hξ)).aemeasurable.congr ?_
    filter_upwards [hf] with ω hω
    change (Measure.dirac ω).prod (ξ ω : Measure X) = _
    rw [Measure.dirac_prod]
    have hx : (ξ ω : Measure X) = π ω := if_neg (measure_ne_top (π ω) Set.univ)
    rw [hx]
  rw [sampled, Measure.lintegral_bind hmap hF.aemeasurable]
  exact lintegral_congr fun ω ↦ lintegral_map hF measurable_prodMk_left

def edgeAverage (P : Measure Ω) (π : Ω → Measure X) (tag : Ω × X → Y) (V : ℝ) :=
  (ENNReal.ofReal V)⁻¹ • (sampled P π).map tag

theorem edgeAverage_lintegral (hm : Measurable π) (hf : ∀ᵐ ω ∂P, IsFiniteMeasure (π ω))
    (ht : Measurable tag) {F : Y → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ y, F y ∂edgeAverage P π tag V) =
      (ENNReal.ofReal V)⁻¹ * ∫⁻ ω, ∫⁻ x, F (tag (ω, x)) ∂π ω ∂P := by
  rw [edgeAverage, lintegral_smul_measure, lintegral_map hF ht]
  exact congrArg (_ * ·) (sampled_lintegral hm hf (hF.comp ht))

theorem edgeAverage_probability (hm : Measurable π) (hf : ∀ᵐ ω ∂P, IsFiniteMeasure (π ω))
    (ht : Measurable tag) (hv : 0 < V)
    (hV : (∫⁻ ω, π ω Set.univ ∂P) = ENNReal.ofReal V) :
    IsProbabilityMeasure (edgeAverage P π tag V) := by
  have h := edgeAverage_lintegral (V := V) hm hf ht (measurable_const (a := (1 : ℝ≥0∞)))
  simp only [lintegral_one, hV, ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hv).ne'
    ENNReal.ofReal_ne_top] at h
  exact ⟨h⟩

theorem edgeAverage_integral (hm : Measurable π) (hf : ∀ᵐ ω ∂P, IsFiniteMeasure (π ω))
    (ht : Measurable tag) (hv : 0 < V) {c : Y → ℝ} (hc : Measurable c) (hn : ∀ x, 0 ≤ c x)
    {g : Ω → ℝ} (hi : Integrable g P) (hg : ∀ ω, 0 ≤ g ω)
    (he : ∀ᵐ ω ∂P, (∫⁻ x, ENNReal.ofReal (c (tag (ω,x))) ∂π ω) = ENNReal.ofReal (g ω)) :
    Integrable c (edgeAverage P π tag V) ∧ (∫ y, c y ∂edgeAverage P π tag V) = (∫ ω, g ω ∂P) / V := by
  have H := edgeAverage_lintegral (V := V) hm hf ht hc.ennreal_ofReal
  rw [lintegral_congr_ae he, ← ofReal_integral_eq_lintegral_ofReal hi (.of_forall hg),
    mul_comm, ← div_eq_mul_inv, ← ENNReal.ofReal_div_of_pos hv] at H
  have hi' : Integrable c (edgeAverage P π tag V) :=
    ⟨hc.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal (.of_forall hn)).mpr
      (H.trans_lt ENNReal.ofReal_lt_top)⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hi' (.of_forall hn)] at H
  exact ⟨hi', (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg hn)
    (div_nonneg (integral_nonneg hg) hv.le)).mp H⟩

end
end SharpTorus
