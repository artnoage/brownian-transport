module

public import Torus.Ticks
public import Torus.Compat

@[expose] public section

/-! A path snapshot covers a box of radius r. Its r-neighborhood in the
transport metric lies in a box of radius 2r, also across the periodic faces. -/

namespace SharpTorus
open MeasureTheory OMA.S_arxiv_2307_10325
open scoped ENNReal
noncomputable section

variable {d : ℕ}

structure Tubes (S : Set (Vec d)) (φ : Vec d → Vec d) (dist : Vec d → Vec d → ℝ) where
  region : Vec d → ℝ → Set (Vec d)
  meas : ∀ a r, MeasurableSet (region a r)
  count : ∀ a r, 0 < r → (volume.restrict S) (region a (2*r)) ≤ ENNReal.ofReal ((4*r)^d)
  cover : ∀ a x r, euclideanNorm (x-a) < r → φ x ∈ region a r
  enlarge : ∀ a r x y, x ∈ S → y ∈ S → x ∈ region a r → dist x y < r → y ∈ region a (2*r)

def plainTubes (S : Set (Vec d)) : Tubes S id euclid where
  region a r := box (fun i ↦ a i - r) (2*r)
  meas _ _ := box_measurable _ _
  count a r hr := by
    refine le_trans (Measure.restrict_le_self _ ) ?_
    rw [box_volume, ← ENNReal.ofReal_pow (by positivity)]
    norm_num [show 2 * (2*r) = 4*r by ring]
  cover a x r hx := by
    apply mem_box.mpr
    intro i
    have hu : |x i - a i| < r := (coordinate_bound (x-a) i).trans_lt hx
    dsimp
    constructor <;> linarith [(abs_lt.mp hu).1, (abs_lt.mp hu).2]
  enlarge a r x y _ _ hx hy := by
    apply mem_box.mpr
    intro i
    have hu : |x i - y i| < r := (coordinate_bound (x-y) i).trans_lt hy
    specialize hx i (Set.mem_univ _)
    change a i - r ≤ x i ∧ x i < a i - r + 2*r at hx
    constructor <;> linarith [(abs_lt.mp hu).1, (abs_lt.mp hu).2]

theorem fract_lt_of_bounds {u v : ℝ} (hl : 0 ≤ u) (hu : u < v) : Int.fract u < v := by
  have hn : (0 : ℝ) ≤ (⌊u⌋ : ℝ) := by exact_mod_cast Int.floor_nonneg.mpr hl
  exact lt_of_le_of_lt (sub_le_self _ hn) hu

def circleBox (a : Vec d) (r : ℝ) :=
  (fun x : Vec d ↦ wrapCube (x + (fun i ↦ r - a i))) ⁻¹' box 0 (2*r)

theorem circle_enlarge {x y a : Vec d} {r : ℝ}
    (hx : x ∈ fundamentalCube d) (hy : y ∈ fundamentalCube d)
    (hu : x ∈ circleBox a r) (hd : flatDistance x y < r) : y ∈ circleBox a (2*r) := by
  rw [← shortestLift_distance x y hx hy] at hd
  apply mem_box.mpr
  intro i
  have h := (coordinate_bound (y - shortestLift (x,y)) i).trans_lt hd
  let z := shiftOne (y i - x i)
  change |y i - (x i + (z : ℝ))| < r at h
  have h' := mem_box.mp hu i
  change 0 ≤ Int.fract (x i + (r-a i)) ∧ Int.fract (x i + (r-a i)) < 0 + 2*r at h'
  let u := Int.fract (x i + (r-a i)) + (y i - (x i + (z : ℝ))) + r
  have hl : 0 ≤ u := by unfold u; linarith [(abs_lt.mp h).1]
  have hb : u < 2*(2*r) := by unfold u; linarith [(abs_lt.mp h).2]
  have he : y i + (2*r-a i) = u + (↑(⌊x i + (r-a i)⌋ + z) : ℝ) := by
    unfold u Int.fract
    rw [Int.cast_add]
    ring
  change 0 ≤ Int.fract (y i + (2*r-a i)) ∧ Int.fract (y i + (2*r-a i)) < 0 + 2*(2*r)
  rw [he, Int.fract_add_intCast, zero_add]
  exact ⟨Int.fract_nonneg _, fract_lt_of_bounds hl hb⟩

def wrappedTubes (d : ℕ) : Tubes (fundamentalCube d) wrapCube flatDistance where
  region := circleBox
  meas a r := (measurePreserving_wrapCube_add (fun i ↦ r - a i)).measurable (box_measurable _ _)
  count a r hr := by
    have ht := measurePreserving_wrapCube_add (fun i ↦ 2*r - a i)
    unfold circleBox
    rw [ht.measure_preimage (box_measurable _ _).nullMeasurableSet]
    refine le_trans (Measure.restrict_le_self _) ?_
    rw [box_volume, ← ENNReal.ofReal_pow (by positivity)]
    norm_num [show 2 * (2*r) = 4*r by ring]
  cover a x r hx := by
    unfold circleBox
    rw [Set.mem_preimage, wrapCube_add_wrapCube]
    apply mem_box.mpr
    intro i
    have hu : |x i - a i| < r := (coordinate_bound (x-a) i).trans_lt hx
    change 0 ≤ Int.fract (x i + (r-a i)) ∧ Int.fract (x i + (r-a i)) < 0 + 2*r
    exact ⟨Int.fract_nonneg _, fract_lt_of_bounds (by linarith [(abs_lt.mp hu).1])
      (by linarith [(abs_lt.mp hu).2])⟩
  enlarge _ _ _ _ hx hy hu hd := circle_enlarge hx hy hu hd

end
end SharpTorus
