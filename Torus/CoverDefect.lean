module

public import Torus.CellCover
public import Torus.GridPlans
public import Torus.Compat

@[expose] public section

/-! A finite obstruction to spatial uniformity detected by occupations.
The discrepancy estimate works pathwise for arbitrary measurable covers
whose enlargement contains the c/n coordinate neighborhood. -/

namespace SharpTorus
open MeasureTheory ProbabilityTheory Filter OMA.S_arxiv_2307_10325
open scoped ENNReal Topology
noncomputable section

variable {d n : ℕ} {c : ℝ} {U : Set (CellCode (UnitCell d))}

def neighborhoodBound (U : Set (CellCode (UnitCell d))) (c : ℝ) :=
  ∀ z ∈ U, ∀ A B : Set (UnitCell d), (∀ x ∈ A, ∀ y, dist x y < c → y ∈ B) →
    decodeCell z A ≤ cellUniform d B + ENNReal.ofReal (1/32)

def outsideMass (U : Set (CellCode (UnitCell d))) (e : CellSpace d) :=
  {z : CellSpace d | z 0 ∉ U}.indicator (fun z ↦ cellKernel d z Set.univ) e

theorem measurable_outsideMass (hu : MeasurableSet U) : Measurable (outsideMass U) :=
  ((cellKernel d).measurable_coe MeasurableSet.univ).indicator
    ((show Measurable (fun z : CellSpace d ↦ z 0) from measurable_pi_apply _) hu.compl)

theorem covered_in_cell (hn : 0 < n) (hu : neighborhoodBound U c) (i : Grid d)
    (e : CellSpace d) {A B : Set (Vec d)}
    (hab : ∀ x ∈ A, ∀ y : Vec d, (∀ j, |x j - y j| < c / (n : ℝ)) → y ∈ B) :
    cellKernel d e (unsplit n i ⁻¹' A) ≤
      cellUniform d (unsplit n i ⁻¹' B) + ENNReal.ofReal (1/32) + outsideMass U e := by
  by_cases h : e 0 ∈ U
  · exact (hu (e 0) h _ _ (fun x hx y hy ↦ hab _ hx _ (unsplit_near hn i hy))).trans
      le_self_add
  · rw [outsideMass, Set.indicator_of_mem (show e ∈ {z : CellSpace d | z 0 ∉ U} from h)]
    exact (measure_mono (Set.subset_univ _)).trans le_add_self

theorem covered_in_cube (hd : 3 ≤ d) (hn : 0 < n) (hu : neighborhoodBound U c)
    (μ : Measure (Vec d)) (e : CellSpace d)
    (hk : ∀ i, residue n i = i → cellKernel d (cellShift i e) = cellPart (blowUp n μ) i)
    {A B : Set (Vec d)} (ha : MeasurableSet A) (hb : MeasurableSet B)
    (hab : ∀ x ∈ A, ∀ y : Vec d, (∀ j, |x j - y j| < c / (n : ℝ)) → y ∈ B) :
    (ENNReal.ofReal (gridTime d n))⁻¹ * (μ.restrict (fundamentalCube d)) A ≤
      (phase d) B + ENNReal.ofReal (1/32) +
      ∫⁻ x, outsideMass U (cellShift (label ((n : ℝ) • x)) e) ∂phase d := by
  rw [target_set_average hd hn μ _ hk ha, uniform_set_average hn hb]
  let g (i : Grid d) := cellUniform d (unsplit n i ⁻¹' B)
  have hg : Measurable (fun x : Vec d ↦ g (label ((n : ℝ) • x))) :=
    (measurable_of_countable g).comp (measurable_label.comp (measurable_const_smul _))
  refine (lintegral_mono fun x ↦ covered_in_cell hn hu (label ((n : ℝ) • x))
    (cellShift (label ((n : ℝ) • x)) e) hab).trans_eq ?_
  have hh : Measurable (fun x : Vec d ↦ cellUniform d
      (unsplit n (label ((n : ℝ) • x)) ⁻¹' B) + ENNReal.ofReal (1/32)) := hg.add measurable_const
  unfold g at hg
  rw [lintegral_add_left hh, lintegral_add_left hg, lintegral_const, measure_univ, mul_one]

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  {W : Motion d Ω} {Y : ℕ → Ω → Vec d}

theorem torus_cover_outside (hd : 3 ≤ d) (hn : 0 < n) (h : BrownianSample P W Y (phase d))
    {α : ℝ} (hc : 0 < c) (hα : 0 < α) (hu : neighborhoodBound U c)
    (hgrid : ((⌊gridTime d n / (α * (c / n) ^ 2)⌋₊ : ℝ) + 1) * (4 * (c / n)) ^ d ≤ 1 / 8) :
    ∀ᵐ ω ∂P, (ENNReal.ofReal (gridTime d n))⁻¹ *
        torusCatch W Y (gridTime d n) (c/n) α ω ≤
      ENNReal.ofReal (1/8) + ENNReal.ofReal (1/32) +
        ∫⁻ x, outsideMass U (atOrigin n (torusField h n) (ω,x)) ∂phase d := by
  let T := gridTime d n
  let r := c/(n : ℝ)
  have hr : 0 < r := by unfold r; positivity
  filter_upwards [cellPart_torusWindow hd h hn, torus_caught_le h hr hα T] with ω hk hle
  let S := (wrappedTubes d).forest (tracks W Y ω) 1 T (α*r^2)
  have hb : (phase d) (S (2*r)) ≤ ENNReal.ofReal (1/8) := by
    have H := (wrappedTubes d).forest_count (X := tracks W Y ω) (n := 1)
      (H := T) (δ := α*r^2) hr (by
        simpa [← box_fundamental, box_volume, T, r] using hgrid)
    simpa only [← box_fundamental, box_volume, ENNReal.ofReal_one, one_pow, ENNReal.toReal_one]
      using (show (phase d) (S (2*r)) ≤ ENNReal.ofReal
        ((volume (fundamentalCube d)).toReal / 8) from H)
  have hab : ∀ x ∈ S r, ∀ y : Vec d, (∀ j, |x j - y j| < c / (n : ℝ)) → y ∈ S (2*r) := by
    intro x hx y hy
    obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hx
    exact Set.mem_iUnion.mpr ⟨j, circleBox_near hj hy⟩
  have H := covered_in_cube hd hn hu (torusOccupation W Y T ω) (repeatField n (torusField h n ω))
    hk (Tubes.measurable_forest _) (Tubes.measurable_forest _) hab
  exact (mul_le_mul_right hle _).trans (H.trans (add_le_add (add_le_add hb le_rfl) le_rfl))

end
end SharpTorus
