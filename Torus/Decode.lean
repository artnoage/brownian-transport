module

public import Torus.Comparison
public import Torus.Compat

@[expose] public section

/-! Compact codes for the cell law. All finite measures can be recovered
measurably, including the zero measure. No separate normalized probability
coordinate is stored on empty cells. -/

namespace SharpTorus
open MeasureTheory TopologicalSpace Filter
open scoped ENNReal NNReal Topology
noncomputable section

variable {X : Type} [MetricSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X] [CompactSpace X]

abbrev CellCode (X : Type) [MetricSpace X] [SecondCountableTopology X] :=
  Finset (countableBasis X) → ℕ → ℝ≥0∞

def cellCode (μ : FiniteMeasure X) : CellCode X := testCode (μ : Measure X)

theorem code_cap_compact (N : ℝ≥0) :
    IsCompact (cellCode '' {μ : FiniteMeasure X | μ.mass ≤ N}) := by
  have hc := isCompact_setOfPred_finiteMeasure_le_of_isCompact N
    (isCompact_univ (X := X))
  have hk : IsCompact {μ : FiniteMeasure X | μ.mass ≤ N} := by
    simpa using hc
  exact hk.image continuous_testCode

theorem code_range_measurable :
    MeasurableSet (Set.range (cellCode (X := X))) := by
  have he : Set.range (cellCode (X := X)) =
      ⋃ n : ℕ, cellCode '' {μ : FiniteMeasure X | μ.mass ≤ (n : ℝ≥0)} := by
    ext z
    constructor
    · rintro ⟨μ, rfl⟩
      obtain ⟨n, hn⟩ := exists_nat_gt μ.mass
      exact Set.mem_iUnion.mpr ⟨n, μ, hn.le, rfl⟩
    · intro hz
      obtain ⟨_, μ, _, rfl⟩ := Set.mem_iUnion.mp hz
      exact Set.mem_range_self μ
  rw [he]
  exact MeasurableSet.iUnion fun n ↦ (code_cap_compact _).isClosed.measurableSet

open Classical in
def decodeCell (z : CellCode X) : Measure X :=
  if z ∈ Set.range (cellCode (X := X)) then
    (Function.invFun cellCode z : FiniteMeasure X) else 0

instance decodeCell_finite (z : CellCode X) : IsFiniteMeasure (decodeCell z) := by
  unfold decodeCell
  split <;> infer_instance

omit [CompactSpace X] in
theorem decodeCell_code (μ : Measure X) [IsFiniteMeasure μ] :
    decodeCell (testCode μ) = μ := by
  have hi : Function.Injective (cellCode (X := X)) :=
    fun _ _ h ↦ FiniteMeasure.toMeasure_injective (testCode_injective h)
  let ξ : FiniteMeasure X := ⟨μ, inferInstance⟩
  change decodeCell (cellCode ξ) = μ
  rw [decodeCell, if_pos (Set.mem_range_self ξ), Function.leftInverse_invFun hi ξ]
  rfl

theorem measurable_decodeCell : Measurable (decodeCell (X := X)) := by
  classical
  have hr := code_range_measurable (X := X)
  have hc (s : Finset (countableBasis X)) :
      Measurable (fun z : CellCode X ↦ decodeCell z (closedTest s)) := by
    refine measurable_of_tendsto_metrizable
      (f := fun n (z : CellCode X) ↦ if z ∈ Set.range (cellCode (X := X))
        then z s n else 0) ?_ ?_
    · intro n
      exact Measurable.ite hr ((measurable_pi_apply n).comp (measurable_pi_apply s))
        measurable_const
    refine tendsto_pi_nhds.mpr fun z ↦ ?_
    by_cases hz : z ∈ Set.range (cellCode (X := X))
    · obtain ⟨μ, rfl⟩ := hz
      have ht : Tendsto (testCode (μ : Measure X) s) atTop
          (𝓝 ((μ : Measure X) (closedTest s))) :=
        tendsto_lintegral_thickenedIndicator_of_isClosed (μ : Measure X)
          (closedTest_closed s) (fun _ ↦ Nat.one_div_pos_of_nat)
          tendsto_one_div_add_atTop_nhds_zero_nat
      change Tendsto _ _ (𝓝 (decodeCell (testCode (μ : Measure X)) (closedTest s)))
      rw [decodeCell_code]
      exact ht.congr (fun _ ↦ (if_pos (show cellCode μ ∈
        Set.range (cellCode (X := X)) from ⟨μ,rfl⟩)).symm)
    · simp [hz, decodeCell]
  refine Measurable.measure_of_isPiSystem closedTest_gen closedTest_pi ?_ ?_
  · rintro _ ⟨s,rfl⟩
    exact hc s
  · simpa [closedTest] using hc ∅

end
end SharpTorus
