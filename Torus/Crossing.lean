module

public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.MeanInequalitiesPow
public import Torus.Compat

@[expose] public section

/-! Boundary loss at a fixed displacement law. No first moment is assumed for concave powers. -/

namespace SharpTorus
open Filter MeasureTheory
open scoped Topology

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- Dominated convergence with the zero target written as a scalar. -/
theorem integral_zero_limit {F : ℝ → α → ℝ} {g : α → ℝ} (hg : Integrable g μ)
    (hF : ∀ r : ℝ, Measurable (F r))
    (hbound : ∀ r : ℝ, 0 < r → ∀ x, |F r x| ≤ g x)
    (hlim : ∀ x, Tendsto (fun r ↦ F r x) atTop (𝓝 0)) :
    Tendsto (fun r ↦ ∫ x, F r x ∂μ) atTop (𝓝 0) := by
  have h := tendsto_integral_filter_of_dominated_convergence (μ := μ) (F := F)
    (f := fun _ ↦ (0 : ℝ)) g
    (Eventually.of_forall fun r ↦ (hF r).aestronglyMeasurable)
    ((eventually_gt_atTop 0).mono fun r hr ↦ ae_of_all μ fun x ↦ by
      simpa only [Real.norm_eq_abs] using hbound r hr x)
    hg (ae_of_all μ hlim)
  simpa only [integral_zero] using h

/-- Cost per unit volume charged by the direct crossing repair, up to a dimension factor. -/
noncomputable def crossing (p a r : ℝ) : ℝ := r ^ p * min 1 (a / r)

theorem crossing_nonneg {p a r : ℝ} (ha : 0 ≤ a) (hr : 0 < r) :
    0 ≤ crossing p a r := by
  exact mul_nonneg (Real.rpow_nonneg hr.le _) (le_min zero_le_one (div_nonneg ha hr.le))

theorem crossing_le {p a r : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (ha : 0 ≤ a) (hr : 0 < r) :
    crossing p a r ≤ a ^ p := by
  have hmin : min 1 (a / r) ≤ (a / r) ^ p := by
    rcases le_total (a / r) 1 with h | h
    · calc
        _ ≤ a / r := min_le_right _ _
        _ = (a / r) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge' (div_nonneg ha hr.le) h hp hp1
    · exact (min_le_left _ _).trans (Real.one_le_rpow h hp)
  unfold crossing
  calc
    _ ≤ r ^ p * (a / r) ^ p := mul_le_mul_of_nonneg_left hmin (Real.rpow_nonneg hr.le p)
    _ = _ := by rw [← Real.mul_rpow hr.le (div_nonneg ha hr.le), mul_div_cancel₀ _ hr.ne']

theorem crossing_tendsto {p a : ℝ} (hp1 : p < 1) (ha : 0 ≤ a) :
    Tendsto (crossing p a) atTop (𝓝 0) := by
  have h : Tendsto (fun r : ℝ ↦ r ^ (p - 1) * a) atTop (𝓝 0) := by
    simpa only [neg_sub, zero_mul] using
      (tendsto_rpow_neg_atTop (sub_pos.mpr hp1)).mul_const a
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    ((eventually_gt_atTop 0).mono fun _ hr ↦ crossing_nonneg ha hr) ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  unfold crossing
  calc
    _ ≤ r ^ p * (a / r) :=
      mul_le_mul_of_nonneg_left (min_le_right _ _) (Real.rpow_nonneg hr.le p)
    _ = _ := by rw [Real.rpow_sub hr, Real.rpow_one]; ring

/-- Integrating the crossing bound at *one fixed law* eliminates the boundary penalty. -/
theorem crossing_integral_tendsto {p : ℝ} (hp : 0 < p) (hp1 : p < 1)
    {a : α → ℝ} (ha : Measurable a) (ha0 : ∀ x, 0 ≤ a x)
    (hint : Integrable (fun x ↦ a x ^ p) μ) :
    Tendsto (fun r : ℝ ↦ ∫ x, crossing p (a x) r ∂μ) atTop (𝓝 0) := by
  refine integral_zero_limit hint (fun r ↦ ?_) (fun r hr x ↦ ?_)
    (fun x ↦ crossing_tendsto hp1 (ha0 x))
  · exact measurable_const.mul (measurable_const.min (ha.div_const r))
  · rw [abs_of_nonneg (crossing_nonneg (ha0 x) hr)]
    exact crossing_le hp.le hp1.le (ha0 x) hr

/-- Counting unit cells introduces the additive one, also allowed under the same moment. -/
theorem cell_crossing_integral_tendsto [IsFiniteMeasure μ] {p : ℝ} (hp : 0 < p)
    (hp1 : p < 1) {a : α → ℝ} (ha : Measurable a) (ha0 : ∀ x, 0 ≤ a x)
    (hint : Integrable (fun x ↦ a x ^ p) μ) :
    Tendsto (fun r : ℝ ↦ ∫ x, crossing p (1 + a x) r ∂μ) atTop (𝓝 0) := by
  refine crossing_integral_tendsto hp hp1 (measurable_const.add ha)
    (fun x ↦ add_nonneg zero_le_one (ha0 x)) ?_
  refine ((integrable_const (1 : ℝ)).add hint).mono'
    (((Real.continuous_rpow_const hp.le).measurable.comp
      (measurable_const.add ha)).aestronglyMeasurable) (ae_of_all μ fun x ↦ ?_)
  change ‖(1 + a x) ^ p‖ ≤ 1 + a x ^ p
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (add_nonneg zero_le_one (ha0 x)) p)]
  simpa using Real.rpow_add_le_add_rpow (p := p) zero_le_one (ha0 x) hp.le hp1.le

/-- The extra cost of filling incoming edges of length at least r tends to zero, for every p > 0. -/
theorem incoming_integral_tendsto {p : ℝ} (hp : 0 < p)
    {a : α → ℝ} (ha : Measurable a) (ha0 : ∀ x, 0 ≤ a x)
    (hint : Integrable (fun x ↦ a x ^ p) μ) :
    Tendsto (fun r : ℝ ↦ ∫ x, (if r ≤ a x then r ^ p else 0) ∂μ) atTop (𝓝 0) := by
  refine integral_zero_limit hint (fun r ↦ ?_) (fun r hr x ↦ ?_) (fun x ↦ ?_)
  · exact Measurable.ite (measurableSet_le measurable_const ha) measurable_const measurable_const
  · split_ifs with h
    · rw [abs_of_nonneg (Real.rpow_nonneg hr.le _)]
      exact Real.rpow_le_rpow hr.le h hp.le
    · rw [abs_zero]
      exact Real.rpow_nonneg (ha0 x) p
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (a x)] with r hr
    simp [not_le.mpr hr]

end SharpTorus
