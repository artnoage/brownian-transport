module

public import Torus.MidRows
public import Torus.Compat

@[expose] public section

/-! Reflection reverses every displacement. The arrival identity follows
by reversing the index of the incoming edge sum. -/

namespace SharpTorus
open MeasureTheory ProbabilityTheory Filter OMA.S_arxiv_2307_10325
open scoped ENNReal NNReal Topology
noncomputable section

abbrev CellEdge (d : ℕ) := UnitCell d × Grid d × UnitCell d
abbrev CellRows (d : ℕ) := Kernel (CellSpace d) (CellEdge d)

variable {d : ℕ} {R : ProbabilityMeasure (CellSpace d)} {κ : CellRows d}

def mirrorEdge (m : CellEdge d) : CellEdge d :=
  (mirrorOffset m.1,-m.2.1,mirrorOffset m.2.2)

theorem measurable_mirrorEdge : Measurable (mirrorEdge (d := d)) :=
  (continuous_mirrorOffset.measurable.comp measurable_fst).prodMk
    ((measurable_snd.fst.neg).prodMk (continuous_mirrorOffset.measurable.comp measurable_snd.snd))

theorem mirrorEdge_jump (m : CellEdge d) :
    jump Subtype.val (mirrorEdge m) = -jump Subtype.val m := by
  ext i
  simp only [jump,mirrorEdge,mirrorOffset,embedCell,Pi.sub_apply,Pi.one_apply,
    Pi.add_apply,Pi.neg_apply,Int.cast_neg]
  ring

def mirrorRows (κ : CellRows d) : CellRows d where
  toFun e := (κ (mirrorField e)).map mirrorEdge
  measurable' := (Measure.measurable_map _ measurable_mirrorEdge).comp
    (κ.measurable.comp measurable_mirrorField)

theorem mirrorRows_apply (κ : CellRows d) (e : CellSpace d) :
    mirrorRows κ e = (κ (mirrorField e)).map mirrorEdge := rfl

instance isMarkovKernel_mirrorRows (κ : CellRows d) [IsMarkovKernel κ] :
    IsMarkovKernel (mirrorRows κ) :=
  ⟨fun e ↦ SharpTorus.isProbabilityMeasure_map (μ := κ (mirrorField e))
    measurable_mirrorEdge.aemeasurable⟩

theorem mirrorRows_fst (κ : CellRows d) (e : CellSpace d) :
    (mirrorRows κ e).fst = (κ (mirrorField e)).fst.map mirrorOffset := by
  rw [Measure.fst,mirrorRows_apply,Measure.map_map measurable_fst measurable_mirrorEdge,
    Measure.fst,Measure.map_map continuous_mirrorOffset.measurable measurable_fst]
  rfl

theorem mirrorRows_slice (κ : CellRows d) (e : CellSpace d) (z : Grid d) :
    edgeSlice (mirrorRows κ).snd z e =
      (edgeSlice κ.snd (-z) (mirrorField e)).map mirrorOffset := by
  ext s hs
  have ht := (continuous_mirrorOffset (d := d)).measurable
  rw [Measure.map_apply ht hs,edgeSlice_apply _ _ _ hs,edgeSlice_apply _ _ _ (ht hs),
    Kernel.snd_apply,Kernel.snd_apply,mirrorRows_apply,Measure.map_map measurable_snd
      measurable_mirrorEdge,Measure.map_apply (measurable_snd.comp measurable_mirrorEdge)
        ((measurableSet_singleton _).prod hs),
    Measure.map_apply measurable_snd ((measurableSet_singleton _).prod (ht hs))]
  congr 1
  ext m
  simp [mirrorEdge,neg_eq_iff_eq_neg]

theorem mirror_balance (u : CommonField R) (hd : 3 ≤ d)
    (h : RowBalance (R : Measure (CellSpace d)) cellShift (cellUniform d) (cellKernel d) κ) :
    RowBalance (R : Measure (CellSpace d)) cellShift (cellUniform d) (cellKernel d) (mirrorRows κ) := by
  filter_upwards [(u.reflection hd).quasiMeasurePreserving.ae h] with e he j
  constructor
  · rw [mirrorRows_fst,mirrorField_shift,(he (-j)).1,mirrorOffset_uniform]
  · have hh := (he (-j)).2
    rw [← mirrorField_shift] at hh
    rw [mirrorField_kernel] at hh
    ext s hs
    have ht := (continuous_mirrorOffset (d := d)).measurable
    have hset := congrArg (fun μ : Measure (UnitCell d) ↦ μ (mirrorOffset ⁻¹' s)) hh
    have hinv : mirrorOffset ⁻¹' (mirrorOffset ⁻¹' s : Set (UnitCell d)) = s := by
      ext x
      simp only [Set.mem_preimage,mirrorOffset_twice]
    simp only [Measure.sum_apply _ (ht hs),Measure.map_apply ht (ht hs),hinv] at hset
    rw [Measure.sum_apply _ hs,← hset]
    have hsum := (Equiv.neg (Grid d)).tsum_eq
      (fun z ↦ edgeSlice κ.snd z (cellShift (-z) (mirrorField (cellShift j e))) (mirrorOffset ⁻¹' s))
    refine Eq.trans ?_ hsum
    refine tsum_congr fun z ↦ ?_
    rw [mirrorRows_slice,mirrorField_shift (-z),Measure.map_apply ht hs]
    rfl

end
end SharpTorus
