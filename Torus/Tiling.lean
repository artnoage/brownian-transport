module

public import Torus.Lattice
public import Torus.Compat

@[expose] public section

/-! Half-open grid tiling, also used to average an independent grid phase. -/

namespace SharpTorus
open MeasureTheory OMA.S_arxiv_2307_10325
open scoped ENNReal
noncomputable section

variable {d : ℕ}

def phase (d : ℕ) : Measure (Vec d) := volume.restrict (fundamentalCube d)

instance phase_probability (d : ℕ) : IsProbabilityMeasure (phase d) where
  measure_univ := by simp [phase, ← box_fundamental, box_volume]

theorem grid_partition (x : Vec d) (i : Grid d) :
    x ∈ box (embedCell i) 1 ↔ (fun j ↦ ⌊x j⌋) = i := by
  simp only [mem_box, funext_iff, Int.floor_eq_iff, embedCell]

theorem grid_tiling :
    Measure.sum (fun i : Grid d ↦ (phase d).map (embedCell i + ·)) = volume := by
  have he (i : Grid d) :
      (phase d).map (embedCell i + ·) = volume.restrict (box (embedCell i) 1) := by
    have hf := measurePreserving_add_left (volume : Measure (Vec d)) (embedCell i)
    have hpre : (embedCell i + ·) ⁻¹' box (embedCell i) 1 = fundamentalCube d := by
      ext x
      simp [mem_box, fundamentalCube]
    have hh := Measure.restrict_map (μ := volume) hf.measurable (box_measurable (embedCell i) 1)
    rw [hf.map_eq, hpre] at hh
    exact hh.symm
  have hd : Pairwise fun i j : Grid d ↦ Disjoint (box (embedCell i) 1) (box (embedCell j) 1) :=
    fun i j h ↦ Set.disjoint_left.mpr fun x hx hx' ↦
      h (((grid_partition x i).mp hx).symm.trans ((grid_partition x j).mp hx'))
  have hall : (⋃ i : Grid d, box (embedCell i) 1) = Set.univ := by
    refine Set.eq_univ_of_forall fun x ↦ Set.mem_iUnion.mpr ⟨fun j ↦ ⌊x j⌋, ?_⟩
    exact (grid_partition x _).mpr rfl
  simp_rw [he]
  rw [← Measure.restrict_iUnion hd (fun i ↦ box_measurable (embedCell i) 1), hall,
    Measure.restrict_univ]

theorem grid_integral (g : Vec d → ℝ≥0∞) (hg : Measurable g) :
    (∑' i : Grid d, ∫⁻ t, g (embedCell i + t) ∂phase d) = ∫⁻ x, g x := by
  conv_rhs => rw [← grid_tiling, lintegral_sum_measure]
  exact tsum_congr fun i ↦ (lintegral_map hg (measurable_const.add measurable_id)).symm

variable {K : Type*} [MeasurableSpace K] {a : K → Vec d} {u : Measure K}

def site (a : K → Vec d) (t : Vec d) (i : Grid d) (k : K) := embedCell i + t + a k

theorem measurable_site (ha : Measurable a) (t : Vec d) (i : Grid d) :
    Measurable (site a t i) := measurable_const.add ha

theorem tile_uniform (ha : Measurable a) (hu : u.map a = phase d) (t : Vec d) :
    Measure.sum (fun i : Grid d ↦ u.map (site a t i)) = volume := by
  have hm (x : Vec d) : Measurable (x + ·) := measurable_const.add measurable_id
  have he (i : Grid d) : u.map (site a t i) =
      ((phase d).map (embedCell i + ·)).map (t + ·) := by
    rw [← hu, Measure.map_map (hm (embedCell i)) ha,
      Measure.map_map (hm t) ((hm _).comp ha)]
    congr 1
    funext x
    simp [site, add_assoc, add_left_comm]
  simp_rw [he]
  rw [← Measure.map_sum (hm t).aemeasurable, grid_tiling]
  exact (measurePreserving_add_left volume t).map_eq

end
end SharpTorus
