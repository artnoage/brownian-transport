module

public import Torus.WeightedReal
public import Torus.WeightedDyadic
public import Torus.Compat

@[expose] public section

/-! The field multiplied by a continuous weight comparable to a constant
on one box has uniform control of its weighted mass ratio. -/

namespace SharpTorus
open Finset MeasureTheory ProbabilityTheory Filter OMA.S_arxiv_2307_10325
open scoped ENNReal NNReal Topology
noncomputable section

variable {d : ℕ} {R : ProbabilityMeasure (CellSpace d)} {r s p t : ℝ} {v : Vec d}
  {w : Vec d → ℝ} {S : Set (Vec d)}

def weightedField (w : Vec d → ℝ) (z : CellSpace d × Vec d) :=
  (fieldMeasure d z).withDensity (fun x ↦ ENNReal.ofReal (w x))

theorem measurable_weightedField (hw : Measurable w) : Measurable (weightedField w) := by
  have hm : Measurable (fieldMeasure d) :=
    Measure.measurable_of_measurable_coe _ fun _ h ↦ measurable_assembled_apply h
  refine Measure.measurable_of_measurable_coe _ fun A ha ↦ ?_
  simp only [weightedField,withDensity_apply _ ha]
  exact (Measure.measurable_lintegral (ENNReal.measurable_ofReal.comp hw)).comp
    ((measurable_restrictTo ha).comp hm)

theorem weightedField_finite (u : CommonField R) (hd : 3 ≤ d)
    (hu : ∀ x ∈ box v s, w x ≤ 2*t) :
    ∀ᵐ z ∂fieldProb R, weightedField w z (box v s) ≠ ∞ := by
  filter_upwards [u.finite_on_box hd v s] with z hz
  rw [weightedField,withDensity_apply _ (box_measurable _ _)]
  have he : (∫⁻ x in box v s, ENNReal.ofReal (w x) ∂fieldMeasure d z) ≤
      ∫⁻ _ in box v s, ENNReal.ofReal (2*t) ∂fieldMeasure d z :=
    lintegral_mono_ae (ae_restrict_of_forall_mem (box_measurable _ _)
      (fun x hx ↦ ENNReal.ofReal_le_ofReal (hu x hx)))
  rw [setLIntegral_const] at he
  exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hz) he

theorem siteTest_normalized (μ : Measure (Vec d)) (hS : MeasurableSet S)
    (hw : Measurable w) (ht : 0 < t) :
    siteTest μ (boxWeight S (fun x ↦ w x / (2*t))) =
      (μ.withDensity (fun x ↦ ENNReal.ofReal (w x)) S).toReal / (2*t) := by
  rw [siteTest,boxWeight,lintegral_indicator hS,withDensity_apply _ hS]
  simp_rw [div_eq_mul_inv, mul_comm (w _) _,ENNReal.ofReal_mul (by positivity : 0 ≤ (2*t)⁻¹)]
  have hm : Measurable (fun x ↦ ENNReal.ofReal (w x)) := ENNReal.measurable_ofReal.comp hw
  rw [lintegral_const_mul _ hm,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity),mul_comm]

theorem normalized_weightMass (hw : Measurable w) (ht : 0 < t) (hs : 0 < s)
    (hl : ∀ x ∈ box v s, t ≤ w x) (hu : ∀ x ∈ box v s, w x ≤ 2*t) :
    siteTest volume (boxWeight (box v s) (fun x ↦ w x / (2*t))) =
      weightMass w (box v s) / (2*t) := by
  obtain ⟨hi,_,_,hp⟩ := weightMass_box_bounds hs ht hw hl hu
  unfold weightMass at hp ⊢
  rw [siteTest_normalized _ (box_measurable _ _) hw ht,withDensity_apply _ (box_measurable _ _),
    ← ofReal_integral_eq_lintegral_ofReal hi (ae_restrict_of_forall_mem (box_measurable _ _)
      (fun x hx ↦ ht.le.trans (hl x hx))), ENNReal.toReal_ofReal hp.le]

theorem CommonField.weighted_ratio (u : CommonField R) (hd : 3 ≤ d) (hp : 0 < p)
    (hr : 0 < r) (hs : 1 ≤ s) (hS : box v s ⊆ box 0 r) (hc : Continuous w)
    (ht : 0 < t) (hl : ∀ x ∈ box v s, t ≤ w x) (hu : ∀ x ∈ box v s, w x ≤ 2*t) :
    Integrable (fun z ↦ |weightedRatio w (box v s) (weightedField w z) - 1| ^ p) (fieldProb R) ∧
      (∫ z, |weightedRatio w (box v s) (weightedField w z) - 1| ^ p ∂fieldProb R) ≤
        fieldRatioConst d p * s^(-(((d : ℝ)-2)/2)*p) := by
  let V := boxWeight (box v s) (fun x ↦ w x / (2*t))
  have hs' := zero_lt_one.trans_le hs
  have hw (x) (hx : x ∈ box v s) : w x / (2*t) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (ht.le.trans (hl x hx)) (by positivity), (div_le_one (by positivity)).mpr (hu x hx)⟩
  have h := u.weighted_even hd hr hs hS (hc.div_const (2*t)) hw
  have hv : Measurable V := (ENNReal.measurable_ofReal.comp (hc.div_const (2*t)).measurable).indicator
    (box_measurable _ _)
  have he : siteTest volume V = _ := normalized_weightMass hc.measurable ht hs' hl hu
  have hM : s^d/2 ≤ siteTest volume V := by
    rw [he,le_div_iff₀ (by positivity)]
    exact (by ring : s^d/2 * (2*t) = t*s^d).le.trans
      (weightMass_box_bounds hs' ht hc.measurable hl hu).2.1
  have heq (z) : weightedRatio w (box v s) (weightedField w z) =
      siteTest (fieldMeasure d z) V / siteTest volume V := by
    rw [he,show siteTest (fieldMeasure d z) V = _ from
      siteTest_normalized (fieldMeasure d z) (box_measurable v s) hc.measurable ht,
      div_div_div_cancel_right₀ (by positivity : 2*t ≠ 0)]
    rfl
  simp_rw [heq]
  exact h.ratio_moment u hd hs hv hp hM

end
end SharpTorus
