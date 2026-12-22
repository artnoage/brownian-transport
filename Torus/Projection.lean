module

public import Torus.Tests
public import Torus.Compat

@[expose] public section

/-! Compactness gives a measurable test for the existence of a bounded-cost
coupling with specified marginals. No measurable selection theorem is used. -/

namespace SharpTorus
open MeasureTheory TopologicalSpace
open scoped ENNReal NNReal BoundedContinuousFunction
noncomputable section

variable {X : Type*} [MetricSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  {K : Set X} {c : X × X → ℝ}

def endpointCodes (π : FiniteMeasure (X × X)) :=
  (testCode (π : Measure (X × X)).fst, testCode (π : Measure (X × X)).snd)

theorem continuous_endpointCodes : Continuous (endpointCodes (X := X)) :=
  (continuous_testCode.comp (FiniteMeasure.continuous_map continuous_fst)).prodMk
    (continuous_testCode.comp (FiniteMeasure.continuous_map continuous_snd))

omit [SecondCountableTopology X] [BorelSpace X] in
theorem bounded_cost_representative (hK : IsCompact K) (hc : Continuous c)
    (hn : ∀ x, 0 ≤ c x) : ∃ f : X × X →ᵇ ℝ,
      ∀ π : FiniteMeasure (X × X), π (K ×ˢ K)ᶜ = 0 →
        (∫ x, c x ∂(π : Measure (X × X))) = ∫ x, f x ∂(π : Measure (X × X)) := by
  obtain ⟨B,hB⟩ := (hK.prod hK).bddAbove_image hc.continuousOn
  let f : X × X →ᵇ ℝ := BoundedContinuousFunction.mkOfBound
    ⟨fun x ↦ min (c x) (max B 0), hc.min continuous_const⟩ (max B 0) (by
      intro x y
      change dist (min (c x) (max B 0)) (min (c y) (max B 0)) ≤ max B 0
      rw [Real.dist_eq]
      have h₁ := le_min (hn x) (le_max_right B 0)
      have h₂ := le_min (hn y) (le_max_right B 0)
      exact abs_sub_le_iff.mpr ⟨(sub_le_self _ h₂).trans (min_le_right _ _),
        (sub_le_self _ h₁).trans (min_le_right _ _)⟩)
  have he (π : FiniteMeasure (X × X)) (hs : π (K ×ˢ K)ᶜ = 0) :
      (∫ x, c x ∂(π : Measure (X × X))) = ∫ x, f x ∂(π : Measure (X × X)) := by
    have hh : ∀ᵐ x ∂(π : Measure (X × X)), x ∈ K ×ˢ K :=
      ae_iff.mpr ((π.null_iff_toMeasure_null _).mp hs)
    apply integral_congr_ae
    filter_upwards [hh] with x hx using
      (min_eq_left ((hB (Set.mem_image_of_mem c hx)).trans (le_max_left B 0))).symm
  exact ⟨f, he⟩

/-- The sublevel is compact even when c is unbounded off the compact set K × K. -/
theorem compact_transport_sublevel (hK : IsCompact K) (hc : Continuous c)
    (hn : ∀ x, 0 ≤ c x) (q : ℝ) (N : ℝ≥0) :
    IsCompact {π : FiniteMeasure (X × X) |
      (π.mass ≤ N ∧ π (K ×ˢ K)ᶜ = 0) ∧ (∫ x, c x ∂(π : Measure (X × X))) ≤ q} := by
  obtain ⟨f, he⟩ := bounded_cost_representative hK hc hn
  have H := (isCompact_setOfPred_finiteMeasure_le_of_isCompact N (hK.prod hK)).inter_right
    (isClosed_le (FiniteMeasure.continuous_integral_boundedContinuousFunction f)
      (continuous_const (y := q)))
  convert H using 1
  ext π
  exact and_congr_right fun h ↦ by rw [he π h.2]; rfl

variable {A : Type*} [MeasurableSpace A] {μ ν : A → Measure X}

theorem measurable_capped_feasibility (hK : IsCompact K) (hc : Continuous c)
    (hn : ∀ x, 0 ≤ c x) (hm : Measurable μ) (hn' : Measurable ν)
    (hf : ∀ a, IsFiniteMeasure (μ a)) (hg : ∀ a, IsFiniteMeasure (ν a))
    (q : ℝ) (N : ℝ≥0) :
    MeasurableSet {a | ∃ π : FiniteMeasure (X × X),
      (π.mass ≤ N ∧ π (K ×ˢ K)ᶜ = 0) ∧ (∫ x, c x ∂(π : Measure (X × X))) ≤ q ∧
      (π : Measure (X × X)).fst = μ a ∧ (π : Measure (X × X)).snd = ν a} := by
  have h := ((compact_transport_sublevel hK hc hn q N).image continuous_endpointCodes).isClosed
  have hh := ((measurable_testCode.comp hm).prodMk (measurable_testCode.comp hn')) h.measurableSet
  convert hh using 1
  ext a
  constructor
  · rintro ⟨π, hπ, hcost, hs, hd⟩
    exact ⟨π, ⟨hπ, hcost⟩, Prod.ext (congrArg testCode hs) (congrArg testCode hd)⟩
  · rintro ⟨π, ⟨hπ, hcost⟩, he⟩
    exact ⟨π, hπ, hcost, testCode_injective (congrArg Prod.fst he),
      testCode_injective (congrArg Prod.snd he)⟩

theorem measurable_feasibility (hK : IsCompact K) (hc : Continuous c)
    (hn : ∀ x, 0 ≤ c x) (hm : Measurable μ) (hn' : Measurable ν)
    (hf : ∀ a, IsFiniteMeasure (μ a)) (hg : ∀ a, IsFiniteMeasure (ν a)) (r : ℝ) :
    MeasurableSet {a | ∃ π : Measure (X × X), IsFiniteMeasure π ∧ π (K ×ˢ K)ᶜ = 0 ∧
      (∫ x, c x ∂π) < r ∧ π.fst = μ a ∧ π.snd = ν a} := by
  have H := MeasurableSet.iUnion fun n : ℕ ↦ MeasurableSet.iUnion fun q : {q : ℚ // (q : ℝ) < r} ↦
    measurable_capped_feasibility hK hc hn hm hn' hf hg (q.1 : ℝ) (n : ℝ≥0)
  convert H using 1
  ext a
  simp only [Set.mem_ofPred, Set.mem_iUnion]
  constructor
  · rintro ⟨π, hπ, hk, hr, hs, hd⟩
    let P : FiniteMeasure (X × X) := ⟨π, hπ⟩
    obtain ⟨n, hn⟩ := exists_nat_gt P.mass
    obtain ⟨q, hq, hqr⟩ := exists_rat_btwn hr
    exact ⟨n, ⟨q, hqr⟩, P, ⟨hn.le, (P.null_iff_toMeasure_null _).mpr hk⟩, hq.le, hs, hd⟩
  · rintro ⟨n, q, π, ⟨_, hk⟩, hq, hs, hd⟩
    exact ⟨π, inferInstance, (π.null_iff_toMeasure_null _).mp hk, hq.trans_lt q.2, hs, hd⟩

end
end SharpTorus
