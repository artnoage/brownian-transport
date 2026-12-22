module

public import Torus.Weak
public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Torus.Compat

@[expose] public section

/-! A countable vector of weakly continuous tests, measurable for the Giry
sigma algebra, which determines a finite measure. -/

namespace SharpTorus
open MeasureTheory TopologicalSpace Metric Filter
open scoped ENNReal NNReal Topology BoundedContinuousFunction
noncomputable section

variable {X : Type*} [MetricSpace X] [SecondCountableTopology X] [m : MeasurableSpace X]
  [BorelSpace X]

def closedTest (s : Finset (countableBasis X)) : Set X :=
  (⋃ U ∈ s, (U : Set X))ᶜ

omit m [BorelSpace X] in
theorem closedTest_closed (s : Finset (countableBasis X)) : IsClosed (closedTest s) :=
  (isOpen_biUnion (fun U _ ↦ isOpen_of_mem_countableBasis U.property)).isClosed_compl

omit m [BorelSpace X] in
theorem closedTest_pi : IsPiSystem (Set.range (closedTest (X := X))) := by
  classical
  rintro _ ⟨s, rfl⟩ _ ⟨t, rfl⟩ _
  exact ⟨s ∪ t, by unfold closedTest; rw [Finset.set_biUnion_union, Set.compl_union]⟩

theorem closedTest_gen :
    m = MeasurableSpace.generateFrom (Set.range (closedTest (X := X))) := by
  apply le_antisymm
  · rw [‹BorelSpace X›.measurable_eq, (isBasis_countableBasis X).borel_eq_generateFrom]
    apply MeasurableSpace.generateFrom_le
    intro s hs
    have H := MeasurableSpace.measurableSet_generateFrom
      (Set.mem_range_self (f := closedTest (X := X)) {⟨s, hs⟩})
    simpa [closedTest] using H.compl
  · apply MeasurableSpace.generateFrom_le
    rintro _ ⟨s, rfl⟩
    exact (closedTest_closed s).measurableSet

def testFun (s : Finset (countableBasis X)) (n : ℕ) : X →ᵇ ℝ≥0 :=
  thickenedIndicator (δ := 1 / ((n : ℝ) + 1)) (by positivity) (closedTest s)

def testCode (μ : Measure X) : Finset (countableBasis X) → ℕ → ℝ≥0∞ :=
  fun s n ↦ ∫⁻ x, testFun s n x ∂μ

theorem measurable_testCode : Measurable (testCode (X := X)) := by
  refine Measurable.of_eval fun s ↦ Measurable.of_eval fun n ↦ ?_
  exact Measure.measurable_lintegral (testFun s n).continuous.measurable.coe_nnreal_ennreal

theorem continuous_testCode : Continuous (fun μ : FiniteMeasure X ↦ testCode (μ : Measure X)) :=
  continuous_pi fun s ↦ continuous_pi fun n ↦
    FiniteMeasure.continuous_lintegral_boundedContinuousFunction (testFun s n)

theorem testCode_injective {μ ν : Measure X} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : testCode μ = testCode ν) : μ = ν := by
  have he (s : Finset (countableBasis X)) : μ (closedTest s) = ν (closedTest s) := by
    have ht (ξ : Measure X) [IsFiniteMeasure ξ] :
        Tendsto (testCode ξ s) atTop (𝓝 (ξ (closedTest s))) :=
      tendsto_lintegral_thickenedIndicator_of_isClosed ξ (closedTest_closed s)
        (fun _ ↦ Nat.one_div_pos_of_nat) tendsto_one_div_add_atTop_nhds_zero_nat
    exact tendsto_nhds_unique (ht μ) (by rw [h]; exact ht ν)
  apply ext_of_generate_finite _ closedTest_gen closedTest_pi
  · rintro _ ⟨s, rfl⟩
    exact he s
  · simpa [closedTest] using he ∅

end
end SharpTorus
