module

public import Torus.FiniteMarks
public import Torus.Positive
public import Torus.Compat

@[expose] public section

/-! Reconstruction of a point and a set from the scaled cells. The
sets in this file can vary with the entire path. -/

namespace SharpTorus
open MeasureTheory ProbabilityTheory Filter OMA.S_arxiv_2307_10325
open scoped ENNReal Topology
noncomputable section

variable {d n : ℕ} {c : ℝ}

def unsplit (n : ℕ) (i : Grid d) (k : UnitCell d) :=
  (n : ℝ)⁻¹ • (embedCell i + k.val)

theorem unsplit_point (hn : 0 < n) (x : Vec d) :
    unsplit n (label ((n : ℝ) • x)) (place (frac ((n : ℝ) • x))) = x := by
  have he (z : Vec d) : embedCell (label z) + (place (frac z)).val = z := by
    rw [place_val (frac_mem z)]
    ext j
    simp only [embedCell,label,Pi.add_apply,frac,Int.fract]
    ring
  exact (congrArg ((n : ℝ)⁻¹ • ·) (he ((n : ℝ) • x))).trans
    (inv_smul_smul₀ (by positivity : (n : ℝ) ≠ 0) x)

theorem unsplit_near (hn : 0 < n) (i : Grid d) {x y : UnitCell d} (h : dist x y < c)
    (j : Fin d) : |unsplit n i x j - unsplit n i y j| < c / (n : ℝ) := by
  have hh : dist (x.val j) (y.val j) < c := (dist_le_pi_dist x.val y.val j).trans_lt h
  rw [Real.dist_eq] at hh
  simp only [unsplit, Pi.smul_apply, smul_eq_mul, Pi.add_apply, ← mul_sub,
    add_sub_add_left_eq_sub, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (n : ℝ)⁻¹),
    div_eq_mul_inv]
  rw [mul_comm]
  exact mul_lt_mul_of_pos_right hh (by positivity)

theorem circleBox_near {a x y : Vec d} {r : ℝ} (hx : x ∈ circleBox a r)
    (hy : ∀ j, |x j - y j| < r) : y ∈ circleBox a (2*r) := by
  apply mem_box.mpr
  intro i
  have h := abs_lt.mp (hy i)
  have h' := mem_box.mp hx i
  change 0 ≤ Int.fract (x i + (r-a i)) ∧ Int.fract (x i + (r-a i)) < 0 + 2*r at h'
  let u := Int.fract (x i + (r-a i)) + (y i - x i) + r
  have hl : 0 ≤ u := by unfold u; linarith
  have hb : u < 2*(2*r) := by unfold u; linarith
  have he : y i + (2*r-a i) = u + (↑⌊x i + (r-a i)⌋ : ℝ) := by
    unfold u Int.fract
    ring
  change 0 ≤ Int.fract (y i + (2*r-a i)) ∧ Int.fract (y i + (2*r-a i)) < 0 + 2*(2*r)
  rw [he, Int.fract_add_intCast, zero_add]
  exact ⟨Int.fract_nonneg _, fract_lt_of_bounds hl hb⟩

def offsetTest (n : ℕ) (S : Set (Vec d)) (i : Grid d) (k : UnitCell d) :=
  S.indicator (1 : Vec d → ℝ≥0∞) (unsplit n i k)

theorem measurable_offsetTest {S : Set (Vec d)} (hS : MeasurableSet S) :
    Measurable (Function.uncurry (offsetTest n S)) := by
  have he : Measurable (embedCell (d := d)) := measurable_of_countable _
  exact (measurable_const.indicator hS).comp
    (((he.comp measurable_fst).add (measurable_subtype_coe.comp measurable_snd)).const_smul
      (n : ℝ)⁻¹)

theorem offsetTest_integral {S : Set (Vec d)} (hS : MeasurableSet S) (i : Grid d)
    (μ : Measure (UnitCell d)) :
    (∫⁻ k, offsetTest n S i k ∂μ) = μ (unsplit n i ⁻¹' S) := by
  have hu : Measurable (unsplit n i) :=
    by unfold unsplit; fun_prop
  rw [← Measure.map_apply hu hS, ← lintegral_indicator_one hS]
  exact (lintegral_map (measurable_const.indicator hS :
    Measurable (S.indicator (1 : Vec d → ℝ≥0∞))) hu (μ := μ)).symm

theorem uniform_set_average (hn : 0 < n) {S : Set (Vec d)} (hS : MeasurableSet S) :
    (phase d) S = ∫⁻ x, cellUniform d (unsplit n (label ((n : ℝ) • x)) ⁻¹' S) ∂phase d := by
  have he := uniform_average hn (offsetTest n S) (measurable_offsetTest hS)
  simp_rw [offsetTest_integral hS] at he
  simpa only [offsetTest, unsplit_point hn, lintegral_indicator_one hS] using he

theorem target_set_average (hd : 3 ≤ d) (hn : 0 < n) (μ : Measure (Vec d))
    (κ : Grid d → Measure (UnitCell d)) (hk : ∀ i, residue n i = i →
      κ i = cellPart (blowUp n μ) i) {S : Set (Vec d)} (hS : MeasurableSet S) :
    (ENNReal.ofReal (gridTime d n))⁻¹ * (μ.restrict (fundamentalCube d)) S =
      ∫⁻ x, κ (label ((n : ℝ) • x)) (unsplit n (label ((n : ℝ) • x)) ⁻¹' S) ∂phase d := by
  have he := target_average hd hn μ κ (offsetTest n S) (measurable_offsetTest hS) hk
  simp_rw [offsetTest_integral hS] at he
  simpa only [offsetTest, unsplit_point hn, lintegral_indicator_one hS] using he

end
end SharpTorus
