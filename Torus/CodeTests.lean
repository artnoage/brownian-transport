module

public import Torus.CodeCut
public import Torus.CellEncoding
public import Torus.WeightedLimit
public import Torus.UniformMesh
public import Torus.Compat

@[expose] public section

/-! Express a finite family of code coordinates as one family of bounded
Brownian tests. A common shift of the root handles negative cell indices. -/

namespace SharpTorus
open MeasureTheory Filter TopologicalSpace OMA.S_arxiv_2307_10325
open scoped ENNReal NNReal Topology
noncomputable section

variable {d m : ℕ} {a : Fin m → CellAddress d} {b : Grid d} {r : ℝ}

def codeTest (b : Grid d) (c : CellAddress d) : Vec d → ℝ≥0∞ :=
  (box (embedCell (c.1+b)) 1).indicator fun x ↦
    (testFun c.2.1 c.2.2 (place (frac x)) : ℝ≥0∞)

theorem measurable_codeTest (b : Grid d) (c : CellAddress d) : Measurable (codeTest b c) :=
  (((testFun c.2.1 c.2.2).continuous.measurable.coe_nnreal_ennreal).comp
    (measurable_place.comp measurable_frac)).indicator (box_measurable _ _)

def CodeFits (a : Fin m → CellAddress d) (b : Grid d) (r : ℝ) : Prop :=
  ∀ i, box (embedCell ((a i).1+b)) 1 ⊆ box 0 r

theorem exists_codeFits (a : Fin m → CellAddress d) :
    ∃ (b : Grid d) (r : ℝ), 0 < r ∧ CodeFits a b r := by
  obtain ⟨B,hB⟩ := (Set.finite_range (fun ij : Fin m × Fin d ↦ |(a ij.1).1 ij.2|)).bddAbove
  let C := max B 0
  have hc : (0 : ℝ) ≤ C := by exact_mod_cast le_max_right B (0 : ℤ)
  refine ⟨fun _ ↦ C, (C : ℝ) + C + 1, by positivity, ?_⟩
  intro i x hx
  refine mem_box.mpr fun j ↦ ?_
  have hi := mem_box.mp hx j
  have ht : |(a i).1 j| ≤ C :=
    le_trans (hB (Set.mem_range_self (i,j))) (le_max_left _ _)
  have he : |((a i).1 j : ℝ)| ≤ C := by exact_mod_cast ht
  rw [abs_le] at he
  simp only [embedCell, Pi.add_apply, Int.cast_add, Pi.zero_apply] at hi ⊢
  constructor <;> linarith

theorem CodeFits.bound (h : CodeFits a b r) (i : Fin m) (x : Vec d) :
    codeTest b (a i) x ≤ (1 : ℝ≥0∞) * (box (0 : Vec d) r).indicator 1 x := by
  by_cases hx : x ∈ box (embedCell ((a i).1+b)) 1
  · simp only [codeTest, Set.indicator_of_mem hx, Set.indicator_of_mem (h i hx),
      Pi.one_apply, one_mul]
    exact_mod_cast testFun_le_one (a i).2.1 (a i).2.2 (place (frac x))
  · simp [codeTest,hx]

theorem CodeFits.tests (h : CodeFits a b r) : WindowTests (codeTest b ∘ a) :=
  ⟨fun i ↦ measurable_codeTest b (a i),box 0 r,1,box_measurable _ _,box_volume_finite _ _,
    ENNReal.one_ne_top,h.bound⟩

theorem CodeFits.law (h : CodeFits a b r) (hd : 3 ≤ d) (hr : 0 < r) :
    ∃! Q : ProbabilityMeasure (Fin m → ℝ), IsWindowLimit (codeTest b ∘ a) Q := by
  have hz : (0 : Vec d) ∈ box 0 r := mem_box.mpr fun _ ↦ by simp [hr]
  refine exists_unique_window_law hd h.tests (R := Real.sqrt d * r) ?_
  intro i x hx
  have he : x ∉ box (embedCell ((a i).1+b)) 1 := by
    intro hi
    have := box_diameter 0 hr.le x (h i hi) 0 hz
    rw [sub_zero] at this
    exact hx.not_ge this
  simp [codeTest,he]

theorem code_translate_mem (i j : Grid d) (x : Vec d) :
    -embedCell i + x ∈ box (embedCell j) 1 ↔ x ∈ box (embedCell (j+i)) 1 := by
  simp only [embedCell_add,mem_box,Pi.add_apply,Pi.neg_apply]
  exact forall_congr' fun k ↦ by constructor <;> rintro ⟨hl,hu⟩ <;> constructor <;> linarith

theorem codeTest_shift (b i : Grid d) (c : CellAddress d) (x : Vec d) :
    codeTest b c (-embedCell i + x) =
      (box (embedCell (c.1 + (b+i))) 1).indicator
        (fun z ↦ (testFun c.2.1 c.2.2 (place (frac z)) : ℝ≥0∞)) x := by
  have hf : frac (-embedCell i + x) = frac x := by
    ext j
    simp only [frac,Pi.add_apply,Pi.neg_apply,embedCell,← Int.cast_neg,Int.fract_intCast_add]
  by_cases hx : x ∈ box (embedCell (c.1+b+i)) 1
  · have hm := (code_translate_mem i (c.1+b) x).mpr hx
    rw [add_assoc] at hx
    rw [codeTest,Set.indicator_of_mem hm,Set.indicator_of_mem hx,hf]
  · have hm := mt (code_translate_mem i (c.1+b) x).mp hx
    rw [add_assoc] at hx
    rw [codeTest,Set.indicator_of_notMem hm,Set.indicator_of_notMem hx]

theorem codeTest_integral (μ : Measure (Vec d)) (b i : Grid d) (c : CellAddress d) :
    (∫⁻ x, codeTest b c (-embedCell i + x) ∂μ) =
      cellEntry c (cellShift (b+i) (encodeField μ)) := by
  simp only [codeTest_shift]
  rw [lintegral_indicator (box_measurable _ _),cellEntry,cellShift,encodeField,testCode,
    cellPart, lintegral_map (testFun _ _).continuous.measurable.coe_nnreal_ennreal
      (measurable_place.comp measurable_frac)]
  rfl

theorem codeEntry_finite (μ : Measure (Vec d)) [IsFiniteMeasure μ] (c : CellAddress d) :
    cellEntry c (encodeField μ) ≠ ∞ := by
  apply ne_top_of_le_ne_top (measure_ne_top (cellPart μ c.1) Set.univ)
  rw [← setLIntegral_one, setLIntegral_univ]
  exact lintegral_mono fun x ↦ by
    change (testFun c.2.1 c.2.2 x : ℝ≥0∞) ≤ 1
    exact_mod_cast testFun_le_one c.2.1 c.2.2 x

end
end SharpTorus
