module

public import Torus.CompactModel
public import Torus.IntegerCells
public import Torus.Compat

@[expose] public section

/-! Exact reconstruction from the marked cell space and a periodic
encoding for every integer torus. Values on cell faces use the half-open
convention in the target. -/

namespace SharpTorus
open MeasureTheory ProbabilityTheory Filter OMA.S_arxiv_2307_10325
open scoped ENNReal Topology
noncomputable section

variable {d n : ℕ}

def cellPart (μ : Measure (Vec d)) (i : Grid d) :=
  (μ.restrict (box (embedCell i) 1)).map (place ∘ frac)

def encodeField (μ : Measure (Vec d)) : CellSpace d :=
  fun i ↦ testCode (cellPart μ i)

theorem measurable_restrictTo {A : Type} [MeasurableSpace A] {S : Set A}
    (hs : MeasurableSet S) : Measurable (fun ν : Measure A ↦ ν.restrict S) := by
  refine Measure.measurable_of_measurable_coe _ fun B hB ↦ ?_
  simp only [Measure.restrict_apply hB]
  exact Measure.measurable_coe (hB.inter hs)

theorem measurable_encodeField : Measurable (encodeField (d := d)) :=
  Measurable.of_eval fun i ↦ measurable_testCode.comp
    ((Measure.measurable_map _ (measurable_place.comp measurable_frac)).comp
      (measurable_restrictTo (box_measurable (embedCell i) 1)))

variable (μ : Measure (Vec d)) [IsFiniteMeasure μ]

instance cellPart_finite (i : Grid d) : IsFiniteMeasure (cellPart μ i) := by
  unfold cellPart
  infer_instance

omit [IsFiniteMeasure μ] in
theorem cellPart_mass (i : Grid d) : cellPart μ i Set.univ = μ (box (embedCell i) 1) := by
  rw [cellPart, Measure.map_apply (measurable_place.comp measurable_frac) MeasurableSet.univ]
  simp

theorem encodeField_valid (i : Grid d) :
    encodeField μ i ∈ Set.range (cellCode (X := UnitCell d)) :=
  ⟨⟨cellPart μ i, inferInstance⟩, rfl⟩

theorem decodeField_mass (i : Grid d) :
    decodeCell (encodeField μ i) Set.univ = μ (box (embedCell i) 1) := by
  rw [encodeField, decodeCell_code, cellPart_mass]

theorem assembled_encodeField :
    assembled Subtype.val cellShift (cellKernel d) (encodeField μ, 0) = μ := by
  have he (i : Grid d) : (cellKernel d (cellShift i (encodeField μ))).map
      (site Subtype.val 0 i) = μ.restrict (box (embedCell i) 1) := by
    unfold encodeField
    rw [cellKernel_shift, cellPart,
      Measure.map_map (measurable_site measurable_subtype_coe _ _)
        (measurable_place.comp measurable_frac)]
    refine (Measure.map_congr ?_).trans (Measure.map_id (μ := μ.restrict (box (embedCell i) 1)))
    filter_upwards [ae_restrict_mem (box_measurable (embedCell i) 1)] with x hx
    change embedCell i + 0 + (place (frac x)).val = x
    rw [place_val (frac_mem x), ← (grid_partition x i).mp hx]
    ext j
    simp only [add_zero, Pi.add_apply, embedCell, frac, Int.fract]
    ring
  have hd : Pairwise fun i j : Grid d ↦ Disjoint (box (embedCell i) 1) (box (embedCell j) 1) :=
    fun i j h ↦ Set.disjoint_left.mpr fun x hx hx' ↦
      h (((grid_partition x i).mp hx).symm.trans ((grid_partition x j).mp hx'))
  have hall : (⋃ i : Grid d, box (embedCell i) 1) = Set.univ := by
    refine Set.eq_univ_of_forall fun x ↦ Set.mem_iUnion.mpr ⟨label x, ?_⟩
    exact (grid_partition x _).mpr rfl
  simp only [assembled, he]
  rw [← Measure.restrict_iUnion hd (fun i ↦ box_measurable (embedCell i) 1),
    hall, Measure.restrict_univ]

def residue (n : ℕ) (i : Grid d) : Grid d := fun j ↦ i j % n

def repeatField (n : ℕ) (e : CellSpace d) : CellSpace d := fun i ↦ e (residue n i)

theorem measurable_repeatField (n : ℕ) : Measurable (repeatField (d := d) n) :=
  Measurable.of_eval fun i ↦ measurable_pi_apply (residue n i)

theorem repeatField_periodic (n : ℕ) (e : CellSpace d) (z : Grid d) :
    cellShift (n • z) (repeatField n e) = repeatField n e := by
  funext i
  apply congrArg e
  ext j
  simp [residue, nsmul_eq_mul]

theorem residue_box (hn : 0 < n) (i : Grid d) :
    box (embedCell (residue n i)) 1 ⊆ box 0 (n : ℝ) := by
  intro x hx
  refine mem_box.mpr fun j ↦ ?_
  have hi := mem_box.mp hx j
  have h0 : 0 < (n : ℤ) := by exact_mod_cast hn
  have ha : 0 ≤ embedCell (residue n i) j := by
    unfold embedCell residue
    exact_mod_cast Int.emod_nonneg (i j) h0.ne'
  have hb : embedCell (residue n i) j + 1 ≤ (n : ℝ) := by
    unfold embedCell residue
    exact_mod_cast Int.add_one_le_of_lt (Int.emod_lt_of_pos (i j) h0)
  simpa using And.intro (ha.trans hi.1) (hi.2.trans_le hb)

end
end SharpTorus
