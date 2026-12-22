module

public import Torus.Weak
public import Torus.Compat

@[expose] public section

/-! No independent tightness assumption on the edge law. It follows from convergence
of its source view and the cost of leaving compact subsets of the mark space. -/

namespace SharpTorus
open MeasureTheory Filter TopologicalSpace
open scoped ENNReal Topology

variable {X Y : Type*}
  [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
  [MetricSpace Y] [CompleteSpace Y] [SecondCountableTopology Y]
  [MeasurableSpace Y] [BorelSpace Y]

theorem tight_of_weak_convergence {σ : ProbabilityMeasure Y} {σs : ℕ → ProbabilityMeasure Y}
    (h : Tendsto σs atTop (𝓝 σ)) :
    IsTightMeasureSet (Set.range fun i ↦ (σs i : Measure Y)) := by
  have hc : IsCompact (closure (Set.range σs)) :=
    h.isCompact_insert_range.of_isClosed_subset isClosed_closure
      (closure_minimal (Set.subset_insert _ _) h.isCompact_insert_range.isClosed)
  convert isTightMeasureSet_of_isCompact_closure hc using 1
  ext ν
  simp

/-- A compact source and bounded cost confine each edge to a compact set. -/
def Confined (src : X → Y) (c : X → ℝ) : Prop :=
  ∀ K : Set Y, IsCompact K → ∀ r : ℝ, 0 ≤ r →
    ∃ L : Set X, IsCompact L ∧ ∀ x, src x ∈ K → c x ≤ r → x ∈ L

theorem tight_of_cost (μs : ℕ → ProbabilityMeasure X)
    {src : X → Y} (hs : Continuous src) {σ : ProbabilityMeasure Y}
    (hs' : Tendsto (fun i ↦ (μs i).map src) atTop (𝓝 σ))
    {c : X → ℝ} (hc : Continuous c) (hn : ∀ x, 0 ≤ c x) (hconf : Confined src c)
    {B : ℕ → ℝ} {b : ℝ} (hB : Tendsto B atTop (𝓝 b))
    (hi : ∀ i, Integrable c (μs i : Measure X))
    (hcost : ∀ i, (∫ x, c x ∂(μs i : Measure X)) ≤ B i) :
    IsTightMeasureSet (Set.range fun i ↦ (μs i : Measure X)) := by
  have ht := tight_of_weak_convergence hs'
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le] at ht ⊢
  intro ε hε
  have hpos : 0 < ε / 2 := ENNReal.half_pos hε.ne'
  obtain ⟨K, hK, hKK⟩ := ht (ε/2) hpos
  obtain ⟨C, hC⟩ := hB.bddAbove_range
  obtain ⟨n, hn'⟩ := ENNReal.exists_nat_mul_gt hpos.ne' (ENNReal.ofReal_ne_top (r := C))
  obtain ⟨L, hL, hLK⟩ := hconf K hK n (Nat.cast_nonneg _)
  refine ⟨L, hL, ?_⟩
  rintro _ ⟨i, rfl⟩
  let μ : Measure X := μs i
  have hsrc : μ (src ⁻¹' Kᶜ) ≤ ε/2 := by
    rw [← Measure.map_apply hs.measurable hK.measurableSet.compl]
    exact hKK _ ⟨i, rfl⟩
  have htail : μ {x | (n : ℝ) ≤ c x} ≤ ε/2 := by
    by_contra! h
    have H := mul_meas_ge_le_lintegral (μ := μ) hc.measurable.ennreal_ofReal (n : ℝ≥0∞)
    rw [← ofReal_integral_eq_lintegral_ofReal (hi i) (.of_forall hn)] at H
    refine hn'.not_ge (le_trans (mul_le_mul_right h.le _) ?_)
    refine le_trans (mul_le_mul_right (measure_mono ?_) _) (H.trans
      (ENNReal.ofReal_le_ofReal ((hcost i).trans (hC (Set.mem_range_self i)))))
    intro x hx
    simpa using ENNReal.ofReal_le_ofReal (show (n : ℝ) ≤ c x from hx)
  have incl : Lᶜ ⊆ src ⁻¹' Kᶜ ∪ {x | (n : ℝ) ≤ c x} := by
    intro x hx
    by_cases h : src x ∈ K
    · exact Or.inr (le_of_not_ge fun h' ↦ hx (hLK x h h'))
    · exact Or.inl h
  exact (measure_mono incl).trans ((measure_union_le _ _).trans
    ((add_le_add hsrc htail).trans (ENNReal.add_halves ε).le))

end SharpTorus
