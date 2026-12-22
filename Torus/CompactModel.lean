module

public import Torus.CellSpace
public import Torus.Compat

@[expose] public section

/-! Compactness and the cell model for any candidate law. -/

namespace SharpTorus
open MeasureTheory ProbabilityTheory Filter TopologicalSpace OMA.S_arxiv_2307_10325
open scoped ENNReal NNReal Topology
noncomputable section

variable {d : ℕ}

theorem cell_subsequence (Q : ℕ → ProbabilityMeasure (CellSpace d)) :
    ∃ (R : ProbabilityMeasure (CellSpace d)) (φ : ℕ → ℕ),
      StrictMono φ ∧ Tendsto (Q ∘ φ) atTop (𝓝 R) := by
  apply tight_sequence_subseq
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε _
  exact ⟨Set.univ, isCompact_univ, by simp⟩

theorem marked_cell_subsequence (Q : ℕ → ProbabilityMeasure (CellSpace d × UnitCell d)) :
    ∃ (R : ProbabilityMeasure (CellSpace d × UnitCell d)) (φ : ℕ → ℕ),
      StrictMono φ ∧ Tendsto (Q ∘ φ) atTop (𝓝 R) := by
  apply tight_sequence_subseq
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε _
  exact ⟨Set.univ, isCompact_univ, by simp⟩

def ShiftInvariant (R : Measure (CellSpace d)) :=
  ∀ i, MeasurePreserving (cellShift i) R R

def NonLebesgue (R : Measure (CellSpace d)) :=
  ¬ ∀ᵐ w ∂R.prod (phase d), assembled Subtype.val cellShift (cellKernel d) w = volume

theorem shiftInvariant_limit {Q : ℕ → ProbabilityMeasure (CellSpace d)}
    {R : ProbabilityMeasure (CellSpace d)} (h : Tendsto Q atTop (𝓝 R))
    (hQ : ∀ᶠ n in atTop, ShiftInvariant (Q n : Measure (CellSpace d))) :
    ShiftInvariant (R : Measure (CellSpace d)) := by
  intro i
  have hc := continuous_cellShift i
  refine ⟨hc.measurable, ?_⟩
  have hm := (ProbabilityMeasure.continuous_map hc).continuousAt.tendsto.comp h
  have he : (fun n ↦ (Q n).map (cellShift i)) =ᶠ[atTop] Q := by
    filter_upwards [hQ] with n hn
    exact Subtype.ext (hn i).map_eq
  exact congrArg (fun P : ProbabilityMeasure (CellSpace d) ↦ (P : Measure (CellSpace d)))
    (tendsto_nhds_unique hm (h.congr' he.symm))

def compactModel (R : Measure (CellSpace d)) [IsProbabilityMeasure R]
    (hs : ShiftInvariant R) (hn : NonLebesgue R) : CellModel d := by
  let : MetricSpace (CellSpace d) := TopologicalSpace.metrizableSpaceMetric _
  exact {
    E := CellSpace d
    K := UnitCell d
    P := R
    u := cellUniform d
    ν := cellKernel d
    finite := .of_forall fun _ ↦ inferInstance
    τ := cellShift
    shift := hs
    cont := continuous_cellShift
    action := cellShift_add
    zero := cellShift_zero
    a := Subtype.val
    locate := continuous_subtypeVal
    cell := fun k i ↦ k.property i (Set.mem_univ _)
    uniform := cellUniform_map d
    random := hn
  }

end
end SharpTorus
