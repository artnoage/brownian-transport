module

public import Torus.Cut
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Real
public import Torus.Compat

@[expose] public section

/-! Euclidean transport geometry for the public function-space model. -/

namespace SharpTorus
open MeasureTheory OMA.S_arxiv_2307_10325
open scoped ENNReal

variable {d : ℕ}

theorem norm_identification (x : Vec d) :
    euclideanNorm x = ‖WithLp.toLp 2 x‖ := by
  rw [← Real.sqrt_sq (norm_nonneg (WithLp.toLp 2 x)), EuclideanSpace.real_norm_sq_eq]
  rfl

theorem coordinate_bound (x : Vec d) (i : Fin d) : |x i| ≤ euclideanNorm x := by
  rw [norm_identification, ← Real.norm_eq_abs]
  exact PiLp.norm_apply_le (WithLp.toLp 2 x) i

theorem continuous_euclideanNorm : Continuous (euclideanNorm (d := d)) := by
  unfold euclideanNorm
  fun_prop

theorem euclideanNorm_neg (x : Vec d) : euclideanNorm (-x) = euclideanNorm x := by
  simp [euclideanNorm]

/-- Half-open translated cube. -/
def box (x : Vec d) (R : ℝ) : Set (Vec d) :=
  Set.pi Set.univ (fun i ↦ Set.Ico (x i) (x i + R))

theorem mem_box {x y : Vec d} {R : ℝ} :
    y ∈ box x R ↔ ∀ i, x i ≤ y i ∧ y i < x i + R := by
  simp [box, Set.mem_pi]

theorem box_measurable (x : Vec d) (R : ℝ) : MeasurableSet (box x R) :=
  MeasurableSet.pi Set.countable_univ fun _ _ ↦ measurableSet_Ico

theorem box_volume (x : Vec d) (R : ℝ) :
    volume (box x R) = (ENNReal.ofReal R) ^ d := by
  unfold box
  rw [Real.volume_pi_Ico]
  simp

theorem box_real_volume (x : Vec d) {R : ℝ} (hR : 0 ≤ R) :
    volume.real (box x R) = R ^ d := by
  rw [measureReal_def, box_volume, ENNReal.toReal_pow, ENNReal.toReal_ofReal hR]

theorem box_volume_finite (x : Vec d) (R : ℝ) : volume (box x R) ≠ ∞ := by
  rw [box_volume]
  finiteness

theorem box_fundamental : box (0 : Vec d) 1 = fundamentalCube d := by
  ext x
  simp [mem_box, fundamentalCube]

theorem box_diameter (a : Vec d) {R : ℝ} (hR : 0 ≤ R)
    (x : Vec d) (hx : x ∈ box a R) (y : Vec d) (hy : y ∈ box a R) :
    euclideanNorm (x - y) ≤ Real.sqrt d * R := by
  have hh (i : Fin d) : ((x - y) i) ^ 2 ≤ R ^ 2 := by
    have hu := mem_box.mp hx i
    have hv := mem_box.mp hy i
    rw [Pi.sub_apply, sq_le_sq]
    exact (abs_le.mpr ⟨by linarith, by linarith⟩).trans (le_abs_self R)
  have hsum : ∑ i, ((x - y) i) ^ 2 ≤ (d : ℝ) * R ^ 2 := by
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦ hh i)
  unfold euclideanNorm
  exact (Real.sqrt_le_sqrt hsum).trans_eq (by rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hR])

/-- Source locations whose translate exits the cube. -/
def exits (z : Vec d) (R : ℝ) : Set (Vec d) :=
  {x | x ∈ box 0 R ∧ x + z ∉ box 0 R}

/-- The inner box is shifted separately in the negative coordinates of z. -/
theorem inside_shift (z : Vec d) (R : ℝ) :
    box (fun i ↦ max 0 (-z i)) (R - euclideanNorm z) ⊆
      box 0 R ∩ ((fun x ↦ x + z) ⁻¹' box 0 R) := by
  intro x hx
  constructor
  · apply mem_box.mpr
    intro i
    have hx' := mem_box.mp hx i
    have hz := abs_le.mp (coordinate_bound z i)
    simp only [Pi.zero_apply, zero_add]
    constructor
    · exact (le_max_left _ _).trans hx'.1
    · have hmax : max 0 (-z i) ≤ euclideanNorm z :=
        max_le (euclideanNorm_nonneg _) (by linarith)
      linarith
  · apply mem_box.mpr
    intro i
    have hx' := mem_box.mp hx i
    have hz := abs_le.mp (coordinate_bound z i)
    simp only [Pi.zero_apply, zero_add, Pi.add_apply]
    have hmin := le_max_right (0 : ℝ) (-z i)
    have hmax : max 0 (-z i) ≤ euclideanNorm z - z i :=
      max_le (by linarith) (by linarith [euclideanNorm_nonneg z])
    constructor <;> linarith

/-- Sharp enough for sublinear costs, with a dimensional constant independent of z and R. -/
theorem exit_volume_le (hd : 1 ≤ d) (z : Vec d) {R : ℝ} (hR : 0 < R) :
    volume.real (exits z R) ≤ R ^ d * d * min 1 (euclideanNorm z / R) := by
  have hq := box_volume_finite (0 : Vec d) R
  have hv := box_real_volume (0 : Vec d) hR.le
  rcases le_total R (euclideanNorm z) with he | he
  · rw [min_eq_left ((le_div_iff₀ hR).mpr (by simpa)), mul_one]
    have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
    exact (measureReal_mono (fun _ hx ↦ hx.1 : exits z R ⊆ box 0 R) hq).trans
      (hv.trans_le (le_mul_of_one_le_right (by positivity) hd'))
  · rw [min_eq_right ((div_le_iff₀ hR).mpr (by simpa))]
    let T := (fun x ↦ x + z) ⁻¹' box 0 R
    have ht : MeasurableSet T :=
      (box_measurable _ _).preimage (measurable_id.add_const z)
    have heq : volume.real (exits z R) + volume.real (box 0 R ∩ T) = R ^ d :=
      (measureReal_sdiff_add_inter ht hq).trans hv
    have hlow : (R - euclideanNorm z) ^ d ≤ volume.real (box 0 R ∩ T) := by
      rw [← box_real_volume (fun i ↦ max 0 (-z i)) (sub_nonneg.mpr he)]
      exact measureReal_mono (inside_shift z R)
        (measure_ne_top_of_subset Set.inter_subset_left hq)
    have hrat := (div_le_iff₀ hR).mpr (by simpa : euclideanNorm z ≤ 1 * R)
    have hpow := one_add_mul_le_pow (a := -(euclideanNorm z / R)) (by linarith) d
    have hmul := mul_le_mul_of_nonneg_left hpow (pow_nonneg hR.le d)
    rw [← mul_pow, show R * (1 + -(euclideanNorm z / R)) = R - euclideanNorm z by
      field_simp; ring] at hmul
    linarith

end SharpTorus
