module

public import Torus.TailPower
public import Torus.Compat

@[expose] public section

/-! The finite-time power rule follows by cutting the integrand off
at a fixed upper endpoint. -/

namespace SharpTorus
open MeasureTheory Filter
open scoped ENNReal
noncomputable section

def finiteTail (f : ℝ → ℝ≥0∞) (T a : ℝ) := ∫⁻ t in Set.Icc a T, f t

theorem finiteTail_eq (f : ℝ → ℝ≥0∞) (T a : ℝ) :
    finiteTail f T a = tailIntegral ((Set.Iic T).indicator f) a := by
  rw [finiteTail, tailIntegral, lintegral_indicator measurableSet_Iic, Measure.restrict_restrict
    measurableSet_Iic, Set.inter_comm, Set.Ici_inter_Iic]

theorem measurable_finiteTail {f : ℝ → ℝ≥0∞} (hf : Measurable f) (T : ℝ) :
    Measurable (finiteTail f T) := by
  rw [show finiteTail f T = tailIntegral ((Set.Iic T).indicator f) from funext (finiteTail_eq f T)]
  exact measurable_tailIntegral (hf.indicator measurableSet_Iic)

theorem measurable_moving_finiteTail {Ω : Type} [MeasurableSpace Ω] {f : ℝ × Ω → ℝ≥0∞}
    (hf : Measurable f) (T : ℝ) :
    Measurable (fun u : ℝ × Ω ↦ finiteTail (fun t ↦ f (t,u.2)) T u.1) := by
  let B : Set (ℝ × Ω) := {u | u.1 ≤ T}
  have hb : MeasurableSet B := measurableSet_le measurable_fst measurable_const
  have he (ω : Ω) : (Set.Iic T).indicator (fun t ↦ f (t,ω)) =
      (fun t ↦ B.indicator f (t,ω)) := by
    funext t
    by_cases h : t ≤ T
    · rw [Set.indicator_of_mem (show t ∈ Set.Iic T from h),
        Set.indicator_of_mem (show (t,ω) ∈ B from h)]
    · rw [Set.indicator_of_notMem (show t ∉ Set.Iic T from h),
        Set.indicator_of_notMem (show (t,ω) ∉ B from h)]
  simp_rw [finiteTail_eq,he]
  exact measurable_moving_tail (hf.indicator hb)

theorem finiteTail_power {f : ℝ → ℝ≥0∞} (hf : Measurable f) (T a : ℝ) (k : ℕ) :
    (finiteTail f T a)^(k+1) =
      ((k+1 : ℕ) : ℝ≥0∞) * finiteTail (fun t ↦ f t * (finiteTail f T t)^k) T a := by
  simp_rw [finiteTail_eq]
  rw [tail_power (hf.indicator measurableSet_Iic)]
  congr 2
  funext t
  by_cases ht : t ≤ T <;> simp [ht]

theorem finiteTail_shift (f : ℝ → ℝ≥0∞) (T a : ℝ) :
    finiteTail f T a = ∫⁻ u : ℝ in Set.Icc 0 (T-a), f (a+u) := by
  rw [finiteTail, ← lintegral_indicator measurableSet_Icc,
    ← lintegral_add_left_eq_self (μ := (volume : Measure ℝ)) _ a,
    ← lintegral_indicator measurableSet_Icc]
  refine lintegral_congr fun u ↦ ?_
  have he : a+u ∈ Set.Icc a T ↔ u ∈ Set.Icc 0 (T-a) := by
    simp only [Set.mem_Icc]; constructor <;> rintro ⟨h,i⟩ <;> constructor <;> linarith
  by_cases hu : u ∈ Set.Icc (0 : ℝ) (T-a)
  · rw [Set.indicator_of_mem (he.mpr hu),Set.indicator_of_mem hu]
  · rw [Set.indicator_of_notMem (mt he.mp hu),Set.indicator_of_notMem hu]

end
end SharpTorus
