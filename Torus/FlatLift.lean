module

public import Torus.Intensity
public import Torus.Compat

@[expose] public section

/-! A measurable integer lift of a torus edge, with the exact periodic distance.
Ties at one half are resolved by keeping the zero shift. -/

namespace SharpTorus
open MeasureTheory OMA.S_arxiv_2307_10325
noncomputable section

variable {d : ℕ}

def shiftOne (r : ℝ) : ℤ := if 1/2 < r then 1 else if r < -(1/2) then -1 else 0

theorem shiftOne_eq (r : ℝ) (hr : |r| ≤ 1) :
    |r - (shiftOne r : ℝ)| = min |r| (1 - |r|) := by
  obtain ⟨hl, hu⟩ := abs_le.mp hr
  unfold shiftOne
  split
  · rename_i h
    rw [Int.cast_one, abs_of_nonpos (by linarith : r - 1 ≤ 0), abs_of_pos (by linarith : 0 < r),
      min_eq_right (by linarith)]
    ring
  · rename_i h
    split
    · rename_i h'
      rw [Int.cast_neg, Int.cast_one, abs_of_nonneg (by linarith : 0 ≤ r - -1),
        abs_of_neg (by linarith : r < 0), min_eq_right (by linarith)]
      ring
    · rename_i h'
      rw [Int.cast_zero, sub_zero, min_eq_left]
      have hh : |r| ≤ 1/2 := abs_le.mpr ⟨le_of_not_gt h', le_of_not_gt h⟩
      linarith

def shortestLift (z : Vec d × Vec d) : Vec d :=
  z.1 + embedCell (fun j ↦ shiftOne (z.2 j - z.1 j))

theorem measurable_shiftOne : Measurable shiftOne := by
  unfold shiftOne
  exact Measurable.ite (measurableSet_lt measurable_const measurable_id) measurable_const
    (Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const measurable_const)

theorem measurable_shortestLift : Measurable (shortestLift (d := d)) := by
  have he : Measurable (embedCell (d := d)) := measurable_of_countable _
  exact measurable_fst.add (he.comp (Measurable.of_eval fun j ↦
    measurable_shiftOne.comp (((measurable_pi_apply j).comp measurable_snd).sub
      ((measurable_pi_apply j).comp measurable_fst))))

theorem shortestLift_distance (x y : Vec d) (hx : x ∈ fundamentalCube d)
    (hy : y ∈ fundamentalCube d) :
    euclideanNorm (y - shortestLift (x,y)) = flatDistance x y := by
  unfold flatDistance euclideanNorm
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  have hab : |y j - x j| ≤ 1 := abs_le.mpr (by
    constructor <;> linarith [(hx j).1, (hx j).2, (hy j).1, (hy j).2])
  change (y j - (x j + (shiftOne (y j - x j) : ℝ))) ^ 2 = _
  rw [← sub_sub, ← sq_abs, shiftOne_eq _ hab, abs_sub_comm (y j)]

def label (x : Vec d) : Grid d := fun j ↦ ⌊x j⌋
def frac (x : Vec d) : Vec d := fun j ↦ Int.fract (x j)

theorem frac_mem (x : Vec d) : frac x ∈ fundamentalCube d :=
  fun j ↦ ⟨Int.fract_nonneg (x j), Int.fract_lt_one (x j)⟩

theorem measurable_label : Measurable (label (d := d)) :=
  Measurable.of_eval fun j ↦ (measurable_pi_apply j).floor

theorem measurable_frac : Measurable (frac (d := d)) := by
  unfold frac
  fun_prop

variable {K E : Type*}

def recordEdge (k : Vec d → K) (e : E) (x y : Vec d) : E × K × Grid d × K :=
  (e, k (frac y), label x - label y, k (frac x))

theorem recordEdge_jump {a : K → Vec d} {k : Vec d → K}
    (hk : ∀ u ∈ fundamentalCube d, a (k u) = u) (e : E) (x y : Vec d) :
    jump a (recordEdge k e x y).2 = y - x := by
  change a (k (frac y)) - (embedCell (label x - label y) + a (k (frac x))) = _
  rw [hk _ (frac_mem y), hk _ (frac_mem x)]
  ext j
  simp only [frac, label, Int.fract, embedCell, Pi.sub_apply, Pi.add_apply, Int.cast_sub]
  ring

theorem recordEdge_cost {a : K → Vec d} {k : Vec d → K}
    (hk : ∀ u ∈ fundamentalCube d, a (k u) = u) (e : E) (x y : Vec d)
    {r : ℝ} (hr : 0 < r) (p : ℝ) :
    edgeCost a p (recordEdge k e (r • x) (r • y)) = r ^ p * euclideanNorm (y-x) ^ p := by
  unfold edgeCost
  rw [recordEdge_jump hk, ← smul_sub, euclideanNorm_smul_pos hr,
    Real.mul_rpow hr.le (euclideanNorm_nonneg _)]

end
end SharpTorus
