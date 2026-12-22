module

public import Torus.OrbitLaw
public import Torus.Compat

@[expose] public section

/-! Disintegration into cells inside an exact integer cube. -/

namespace SharpTorus
open MeasureTheory ProbabilityTheory Filter OMA.S_arxiv_2307_10325
open scoped ENNReal Topology
noncomputable section

variable {d n : ℕ}

theorem residue_label {x : Vec d} (hx : x ∈ box 0 (n : ℝ)) :
    residue n (label x) = label x := by
  ext j
  have hj : 0 ≤ x j ∧ x j < (n : ℝ) := by simpa using mem_box.mp hx j
  change ⌊x j⌋ % (n : ℤ) = ⌊x j⌋
  exact Int.emod_eq_of_lt (Int.floor_nonneg.mpr hj.1)
    (Int.floor_lt.mpr (by simpa using hj.2))

theorem integral_on_cells (μ : Measure (Vec d)) (f : Vec d → ℝ≥0∞) :
    (∫⁻ x, f x ∂μ) = ∑' i : Grid d, ∫⁻ x in box (embedCell i) 1, f x ∂μ := by
  have hd : Pairwise fun i j : Grid d ↦ Disjoint (box (embedCell i) 1) (box (embedCell j) 1) :=
    fun i j h ↦ Set.disjoint_left.mpr fun x hx hx' ↦
      h (((grid_partition x i).mp hx).symm.trans ((grid_partition x j).mp hx'))
  have hall : (⋃ i : Grid d, box (embedCell i) 1) = Set.univ := by
    refine Set.eq_univ_of_forall fun x ↦ Set.mem_iUnion.mpr ⟨label x, ?_⟩
    exact (grid_partition x _).mpr rfl
  rw [← lintegral_sum_measure, ← Measure.restrict_iUnion hd
    (fun i ↦ box_measurable (embedCell i) 1), hall, Measure.restrict_univ]

theorem cellPart_volume (i : Grid d) : cellPart volume i = cellUniform d := by
  have hf := measurePreserving_add_left (volume : Measure (Vec d)) (embedCell i)
  have hpre : (embedCell i + ·) ⁻¹' box (embedCell i) 1 = fundamentalCube d := by
    ext x
    simp [mem_box, fundamentalCube]
  have hh := Measure.restrict_map (μ := volume) hf.measurable (box_measurable (embedCell i) 1)
  rw [hf.map_eq, hpre] at hh
  rw [cellPart, hh, Measure.map_map (measurable_place.comp measurable_frac) hf.measurable]
  apply Measure.map_congr
  filter_upwards [ae_restrict_mem (measurableSet_fundamentalCube d)] with x hx
  change place (frac (embedCell i + x)) = place x
  apply congrArg place
  ext j
  simp only [frac, embedCell, Pi.add_apply, Int.fract_intCast_add]
  exact (Int.fract_eq_self.mpr (hx j))

theorem cell_average (hn : 0 < n) (μ : Measure (Vec d))
    (κ : Grid d → Measure (UnitCell d)) (f : Grid d → UnitCell d → ℝ≥0∞)
    (hf : ∀ i, Measurable (f i))
    (hk : ∀ i, residue n i = i → κ i = cellPart μ i) :
    (∫⁻ x in box 0 (n : ℝ), f (label x) (place (frac x)) ∂μ) =
      ∫⁻ x in box 0 (n : ℝ), ∫⁻ k, f (label x) k ∂κ (label x) := by
  rw [integral_on_cells, integral_on_cells (volume.restrict (box (0 : Vec d) (n : ℝ)))]
  apply tsum_congr
  intro i
  have hb := box_measurable (embedCell i) 1
  by_cases hi : residue n i = i
  · have hs : box (embedCell i) 1 ⊆ box 0 (n : ℝ) := by
      simpa only [hi] using residue_box hn i
    rw [Measure.restrict_restrict_of_subset hs, Measure.restrict_restrict_of_subset hs]
    calc
      _ = ∫⁻ k, f i k ∂κ i := by
        rw [hk i hi, cellPart, lintegral_map (hf i) (measurable_place.comp measurable_frac)]
        refine lintegral_congr_ae (ae_restrict_of_forall_mem hb fun x hx ↦ ?_)
        dsimp only
        rw [show label x = i from (grid_partition x i).mp hx]
        rfl
      _ = ∫⁻ _x in box (embedCell i) 1, ∫⁻ k, f i k ∂κ i := by
        simp [box_volume]
      _ = _ := by
        refine lintegral_congr_ae (ae_restrict_of_forall_mem hb fun x hx ↦ ?_)
        dsimp only
        rw [show label x = i from (grid_partition x i).mp hx]
  · have he : box (embedCell i) 1 ∩ box 0 (n : ℝ) = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      intro x hx
      have hh := residue_label hx.2
      rw [show label x = i from (grid_partition x i).mp hx.1] at hh
      exact hi hh
    simp only [Measure.restrict_restrict hb, he, Measure.restrict_empty, lintegral_zero_measure]

end
end SharpTorus
