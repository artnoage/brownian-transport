module

public import Torus.Decode
public import Torus.Compat

@[expose] public section

/-! A compact state space for cell observations. The compactification
does not impose a deterministic bound on the mass of a cell. -/

namespace SharpTorus
open MeasureTheory ProbabilityTheory Filter TopologicalSpace OMA.S_arxiv_2307_10325
open scoped ENNReal NNReal Topology
noncomputable section

/-- A pointwise finite kernel can be decomposed by levels of total mass. -/
theorem sFinite_of_finite_rows {A X : Type} [MeasurableSpace A] [MeasurableSpace X]
    (κ : Kernel A X) (h : ∀ a, IsFiniteMeasure (κ a)) : IsSFiniteKernel κ := by
  classical
  let k : A → ℕ := fun a ↦ ⌊(κ a Set.univ).toReal⌋₊
  have hk : Measurable k := (κ.measurable_coe MeasurableSet.univ).ennreal_toReal.nat_floor
  let κs : ℕ → Kernel A X := fun n ↦
    ⟨fun a ↦ if k a = n then κ a else 0,
      Measurable.ite (measurableSet_eq_fun hk measurable_const) κ.measurable measurable_const⟩
  have happ (n : ℕ) (a : A) (B : Set X) :
      κs n a B = if k a = n then κ a B else 0 := by
    change (if k a = n then κ a else 0) B = _
    split <;> rfl
  refine ⟨κs, fun n ↦ ⟨⟨ENNReal.ofReal ((n : ℝ)+1), ENNReal.ofReal_lt_top, ?_⟩⟩, ?_⟩
  · intro a
    rw [happ]
    split
    · rename_i he
      rw [← he, ← ENNReal.toReal_le_toReal (measure_ne_top (κ a) _) ENNReal.ofReal_ne_top,
        ENNReal.toReal_ofReal (by positivity)]
      exact (Nat.lt_floor_add_one _).le
    · exact zero_le
  · ext a B hB
    rw [Kernel.sum_apply' _ _ hB]
    simp only [happ]
    rw [tsum_eq_single (k a) (fun n hn ↦ if_neg (Ne.symm hn))]
    simp

abbrev UnitCell (d : ℕ) := ↥(Set.univ.pi fun _ : Fin d ↦ Set.Icc (0 : ℝ) 1)

instance compactUnitCell (d : ℕ) : CompactSpace (UnitCell d) :=
  isCompact_iff_compactSpace.mp (isCompact_univ_pi fun _ ↦ isCompact_Icc)

def cellZero (d : ℕ) : UnitCell d :=
  ⟨0, fun _ _ ↦ ⟨le_rfl, zero_le_one⟩⟩

instance nonemptyUnitCell (d : ℕ) : Nonempty (UnitCell d) := ⟨cellZero d⟩

variable {d : ℕ}

open Classical in
def place (x : Vec d) : UnitCell d :=
  if hx : x ∈ fundamentalCube d then ⟨x, fun i _ ↦ ⟨(hx i).1, (hx i).2.le⟩⟩ else cellZero d

theorem place_val {x : Vec d} (hx : x ∈ fundamentalCube d) : (place x).val = x := by
  simp [place, hx]

theorem measurable_place : Measurable (place (d := d)) := by
  classical
  apply Measurable.subtype_mk
  have he : (fun x : Vec d ↦ (place x).val) =
      fun x ↦ if x ∈ fundamentalCube d then x else 0 := by
    classical
    funext x
    unfold place
    split <;> rfl
  change Measurable (fun x : Vec d ↦ (place x).val)
  rw [he]
  exact Measurable.ite (measurableSet_fundamentalCube d) measurable_id measurable_const

def cellUniform (d : ℕ) := (phase d).map place

instance cellUniform_probability (d : ℕ) : IsProbabilityMeasure (cellUniform d) :=
  SharpTorus.isProbabilityMeasure_map measurable_place.aemeasurable

theorem cellUniform_map (d : ℕ) : (cellUniform d).map Subtype.val = phase d := by
  rw [cellUniform, Measure.map_map measurable_subtype_coe measurable_place]
  refine (Measure.map_congr ?_).trans (Measure.map_id (μ := phase d))
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_fundamentalCube d)] with x hx
  exact place_val hx

abbrev CellSpace (d : ℕ) := Grid d → CellCode (UnitCell d)

def cellShift (i : Grid d) (e : CellSpace d) : CellSpace d := fun j ↦ e (j+i)

theorem continuous_cellShift (i : Grid d) : Continuous (cellShift i) :=
  continuous_pi fun j ↦ continuous_apply (j+i)

theorem cellShift_add (i j : Grid d) (e : CellSpace d) :
    cellShift i (cellShift j e) = cellShift (i+j) e := by
  funext k
  simp only [cellShift, add_assoc]

theorem cellShift_zero (e : CellSpace d) : cellShift 0 e = e := by
  funext k
  simp [cellShift]

def cellKernel (d : ℕ) : Kernel (CellSpace d) (UnitCell d) :=
  ⟨fun e ↦ decodeCell (e 0), measurable_decodeCell.comp (measurable_pi_apply 0)⟩

instance cellKernel_finite (e : CellSpace d) : IsFiniteMeasure (cellKernel d e) :=
  decodeCell_finite _

instance cellKernel_sfinite (d : ℕ) : IsSFiniteKernel (cellKernel d) :=
  sFinite_of_finite_rows _ fun _ ↦ inferInstance

theorem cellKernel_shift (μ : Grid d → Measure (UnitCell d)) [∀ i, IsFiniteMeasure (μ i)]
    (i : Grid d) : cellKernel d (cellShift i (fun j ↦ testCode (μ j))) = μ i := by
  change decodeCell (testCode (μ (0+i))) = μ i
  rw [zero_add, decodeCell_code]

end
end SharpTorus
