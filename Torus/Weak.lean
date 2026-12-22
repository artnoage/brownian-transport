module

public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Torus.Compat

@[expose] public section

/-! Weak extraction of a marked edge. The two projections need not be coordinate
projections. In particular the second one may shift the environment by a discrete mark. -/

namespace SharpTorus
open MeasureTheory Filter TopologicalSpace
open scoped ENNReal Topology

variable {X Y : Type*}
  [TopologicalSpace X] [MetrizableSpace X] [MeasurableSpace X] [BorelSpace X]
  [TopologicalSpace Y] [MetrizableSpace Y] [MeasurableSpace Y] [BorelSpace Y]

/-- Portmanteau controls the moment even if some of the energy escapes to infinity. -/
theorem moment_of_weak_limit {μ : ProbabilityMeasure X} {μs : ℕ → ProbabilityMeasure X}
    (h : Tendsto μs atTop (𝓝 μ)) {c : X → ℝ} (hc : Continuous c)
    (hn : ∀ x, 0 ≤ c x) {B : ℕ → ℝ} {b : ℝ} (hb : 0 ≤ b) (hB : Tendsto B atTop (𝓝 b))
    (hi : ∀ i, Integrable c (μs i : Measure X))
    (hcost : ∀ i, (∫ x, c x ∂(μs i : Measure X)) ≤ B i) :
    Integrable c (μ : Measure X) ∧ (∫ x, c x ∂(μ : Measure X)) ≤ b := by
  have he : (∫⁻ x, ENNReal.ofReal (c x) ∂(μ : Measure X)) ≤ ENNReal.ofReal b := by
    refine (lintegral_le_liminf_lintegral_of_forall_isOpen_measure_le_liminf_measure
      (μs := fun i ↦ (μs i : Measure X)) hc hn
      (fun _ ho ↦ ProbabilityMeasure.le_liminf_measure_open_of_tendsto h ho)).trans ?_
    have hl := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hB
    rw [← hl.liminf_eq]
    refine liminf_le_liminf (.of_forall fun i ↦ ?_)
    rw [← ofReal_integral_eq_lintegral_ofReal (hi i) (.of_forall hn)]
    exact ENNReal.ofReal_le_ofReal (hcost i)
  have hi' : Integrable c (μ : Measure X) :=
    ⟨hc.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal (.of_forall hn)).mpr
      (he.trans_lt ENNReal.ofReal_lt_top)⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hi' (.of_forall hn)] at he
  exact ⟨hi', (ENNReal.ofReal_le_ofReal_iff hb).mp he⟩

variable [SeparableSpace X]

theorem tight_sequence_subseq (μs : ℕ → ProbabilityMeasure X)
    (ht : IsTightMeasureSet (Set.range fun i ↦ (μs i : Measure X))) :
    ∃ (μ : ProbabilityMeasure X) (φ : ℕ → ℕ), StrictMono φ ∧ Tendsto (μs ∘ φ) atTop (𝓝 μ) := by
  have hc : IsCompact (closure (Set.range μs)) := by
    apply isCompact_closure_of_isTightMeasureSet
    convert ht using 1
    ext ν
    simp
  obtain ⟨μ, _, φ, hφ, h⟩ :=
    hc.tendsto_subseq (x := μs) (fun i ↦ subset_closure (Set.mem_range_self i))
  exact ⟨μ, φ, hφ, h⟩

/-- Two weak limits of endpoint views and an upper bound on the cost suffice. -/
theorem weak_limit_with_marginals (μs : ℕ → ProbabilityMeasure X)
    (ht : IsTightMeasureSet (Set.range fun i ↦ (μs i : Measure X)))
    {src dst : X → Y} (hs : Continuous src) (hd : Continuous dst)
    (σ δ : ProbabilityMeasure Y)
    (hs' : Tendsto (fun i ↦ (μs i).map src) atTop (𝓝 σ))
    (hd' : Tendsto (fun i ↦ (μs i).map dst) atTop (𝓝 δ))
    {c : X → ℝ} (hc : Continuous c) (hn : ∀ x, 0 ≤ c x)
    {B : ℕ → ℝ} {b : ℝ} (hb : 0 ≤ b) (hB : Tendsto B atTop (𝓝 b))
    (hi : ∀ i, Integrable c (μs i : Measure X))
    (hcost : ∀ i, (∫ x, c x ∂(μs i : Measure X)) ≤ B i) :
    ∃ μ : ProbabilityMeasure X, (μ : Measure X).map src = σ ∧
      (μ : Measure X).map dst = δ ∧ Integrable c (μ : Measure X) ∧
      (∫ x, c x ∂(μ : Measure X)) ≤ b := by
  obtain ⟨μ, φ, hm, h⟩ := tight_sequence_subseq μs ht
  have proj {f : X → Y} (hf : Continuous f) {ν : ProbabilityMeasure Y}
      (hl : Tendsto (fun i ↦ (μs i).map f) atTop (𝓝 ν)) :
      (μ : Measure X).map f = ν := by
    have H := tendsto_nhds_unique
      (ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ h hf)
      (hl.comp hm.tendsto_atTop)
    exact congrArg (fun p : ProbabilityMeasure Y ↦ (p : Measure Y)) H
  exact ⟨μ, proj hs hs', proj hd hd', moment_of_weak_limit h hc hn hb
    (hB.comp hm.tendsto_atTop) (fun i ↦ hi (φ i)) (fun i ↦ hcost (φ i))⟩

end SharpTorus
