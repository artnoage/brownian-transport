module

public import Torus.Problem
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Torus.Compat

@[expose] public section

namespace SharpTorus

open OMA.S_arxiv_2307_10325
open MeasureTheory

open scoped Interval ENNReal NNReal

noncomputable section

/-- Cumulative integral of a real density along `[0,t]`. -/
def lineCumulative (g : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..t, g x

/-- The clamped, normalised cumulative map on `[0,r]`. -/
def lineMap (g : ℝ → ℝ) (r : ℝ) (t : ℝ) : ℝ :=
  max 0 (min r (r * lineCumulative g t / lineCumulative g r))

lemma lineCumulative_zero (g : ℝ → ℝ) : lineCumulative g 0 = 0 := by
  unfold lineCumulative
  simp

lemma lineCumulative_self (g : ℝ → ℝ) (t : ℝ) :
    lineCumulative g t = ∫ x in (0 : ℝ)..t, g x := rfl

lemma lineCumulative_continuous {g : ℝ → ℝ} (hg : Integrable g volume) :
    Continuous (lineCumulative g) := by
  unfold lineCumulative
  exact hg.continuous_primitive 0

lemma lineCumulative_mono {g : ℝ → ℝ} (hg_nonneg : ∀ x, 0 ≤ g x)
    (hg : Integrable g volume) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    lineCumulative g a ≤ lineCumulative g b := by
  unfold lineCumulative
  exact intervalIntegral.integral_mono_interval (c := 0) (d := b)
    le_rfl ha hab
    (ae_of_all _ hg_nonneg)
    hg.intervalIntegrable

lemma lineCumulative_nonneg {g : ℝ → ℝ} (hg_nonneg : ∀ x, 0 ≤ g x)
    {t : ℝ} (ht : 0 ≤ t) : 0 ≤ lineCumulative g t := by
  unfold lineCumulative
  exact intervalIntegral.integral_nonneg ht (fun x _hx => hg_nonneg x)

lemma lineCumulative_total_nonneg {g : ℝ → ℝ} (hg_nonneg : ∀ x, 0 ≤ g x)
    {r : ℝ} (hr : 0 ≤ r) : 0 ≤ lineCumulative g r :=
  lineCumulative_nonneg hg_nonneg hr

lemma lineMap_mem_Icc (g : ℝ → ℝ) (r t : ℝ) (hr : 0 ≤ r) :
    lineMap g r t ∈ Set.Icc (0 : ℝ) r := by
  constructor
  · exact le_max_left _ _
  · unfold lineMap
    exact max_le hr (min_le_left _ _)

lemma lineMap_measurable {g : ℝ → ℝ} (hg : Integrable g volume) (r : ℝ) :
    Measurable (lineMap g r) := by
  have hF : Measurable (lineCumulative g) :=
    (lineCumulative_continuous hg).measurable
  unfold lineMap
  have h1 : Measurable fun t : ℝ =>
      r * lineCumulative g t / lineCumulative g r :=
    (hF.const_mul r).div_const _
  have h2 : Measurable fun t : ℝ =>
      min r (r * lineCumulative g t / lineCumulative g r) :=
    Measurable.min measurable_const h1
  exact Measurable.max measurable_const h2

/-- Two finite measures on `ℝ` are equal once their values on all `Iic z` agree. -/
lemma measure_eq_of_forall_Iic {μ ν : Measure ℝ} [IsFiniteMeasure μ]
    (h : ∀ z : ℝ, μ (Set.Iic z) = ν (Set.Iic z)) : μ = ν := by
  exact Measure.ext_of_Iic μ ν h

/-- If a measurable map pushes all left rays to the same masses, it pushes the measure. -/
lemma map_eq_of_forall_preimage_Iic {μ ν : Measure ℝ} [IsFiniteMeasure μ]
    {T : ℝ → ℝ} (hT : Measurable T)
    (h : ∀ z : ℝ, μ (T ⁻¹' Set.Iic z) = ν (Set.Iic z)) :
    Measure.map T μ = ν := by
  have hfinite_map : IsFiniteMeasure (Measure.map T μ) := by
    constructor
    rw [Measure.map_apply hT MeasurableSet.univ]
    simp [measure_lt_top μ Set.univ]
  refine Measure.ext_of_Iic (Measure.map T μ) ν ?_
  intro z
  rw [Measure.map_apply hT measurableSet_Iic]
  exact h z

/-- On `[0,r]`, the clamped map is monotone when `g` is nonnegative. -/
lemma lineMap_mono_on {g : ℝ → ℝ} (hg_nonneg : ∀ x, 0 ≤ g x)
    (hg : Integrable g volume) {r a b : ℝ} (hr : 0 ≤ r)
    (ha : 0 ≤ a) (hab : a ≤ b) :
    lineMap g r a ≤ lineMap g r b := by
  have hF : lineCumulative g a ≤ lineCumulative g b :=
    lineCumulative_mono hg_nonneg hg ha hab
  have htotal : 0 ≤ lineCumulative g r :=
    lineCumulative_total_nonneg hg_nonneg hr
  unfold lineMap
  apply max_le_max_left
  apply min_le_min_left
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hF hr) htotal

lemma lineMap_eq_of_cumulative_eq (g : ℝ → ℝ) (r : ℝ) {a b : ℝ}
    (h : lineCumulative g a = lineCumulative g b) :
    lineMap g r a = lineMap g r b := by
  unfold lineMap
  rw [h]

lemma lineMap_of_total_zero (g : ℝ → ℝ) (r : ℝ) (hr : 0 ≤ r)
    (h0 : lineCumulative g r = 0) (t : ℝ) :
    lineMap g r t = 0 := by
  unfold lineMap
  rw [h0]
  simp [hr]

end

end SharpTorus
