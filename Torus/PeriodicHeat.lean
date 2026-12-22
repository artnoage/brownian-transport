module

public import Torus.HeatKernel
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt
public import Torus.Compat

@[expose] public section

namespace SharpTorus

open Filter MeasureTheory ProbabilityTheory OMA.S_arxiv_2307_10325
open scoped NNReal ENNReal BigOperators Topology Pointwise

noncomputable section

/-! ### Section 1: 1D periodic theta kernel, summability, periodicity, and semigroup -/

/-- 1D periodic Gaussian heat kernel in `ℝ≥0∞`. -/
def thetaENNReal (v : ℝ≥0) (u : ℝ) : ℝ≥0∞ :=
  ∑' k : ℤ, gaussianPDF 0 v (u + (k : ℝ))

/-- 1D periodic Gaussian heat kernel in `ℝ`. -/
def thetaReal (v : ℝ≥0) (u : ℝ) : ℝ :=
  ∑' k : ℤ, gaussianPDFReal 0 v (u + (k : ℝ))

lemma measurable_thetaENNReal (v : ℝ≥0) : Measurable (thetaENNReal v) := by
  unfold thetaENNReal
  exact Measurable.tsum fun k : ℤ =>
    (measurable_gaussianPDF 0 v).comp (measurable_id.add measurable_const)

lemma thetaENNReal_add_int (v : ℝ≥0) (u : ℝ) (m : ℤ) :
    thetaENNReal v (u + (m : ℝ)) = thetaENNReal v u := by
  unfold thetaENNReal
  have heq : (fun k : ℤ => gaussianPDF 0 v (u + (m : ℝ) + (k : ℝ))) =
      fun k : ℤ => gaussianPDF 0 v (u + (((k + m : ℤ) : ℝ))) := by
    funext k
    push_cast
    ring_nf
  rw [heq]
  exact Equiv.tsum_eq (Equiv.addRight m) (fun k : ℤ => gaussianPDF 0 v (u + (k : ℝ)))

lemma thetaReal_add_int (v : ℝ≥0) (u : ℝ) (m : ℤ) :
    thetaReal v (u + (m : ℝ)) = thetaReal v u := by
  unfold thetaReal
  have heq : (fun k : ℤ => gaussianPDFReal 0 v (u + (m : ℝ) + (k : ℝ))) =
      fun k : ℤ => gaussianPDFReal 0 v (u + (((k + m : ℤ) : ℝ))) := by
    funext k
    push_cast
    ring_nf
  rw [heq]
  exact Equiv.tsum_eq (Equiv.addRight m) (fun k : ℤ => gaussianPDFReal 0 v (u + (k : ℝ)))

lemma thetaENNReal_neg (v : ℝ≥0) (u : ℝ) :
    thetaENNReal v (-u) = thetaENNReal v u := by
  unfold thetaENNReal
  have h1 : (fun k : ℤ => gaussianPDF 0 v (-u + (k : ℝ))) =
      fun k : ℤ => gaussianPDF 0 v (u + ((-k : ℤ) : ℝ)) := by
    funext k
    have hsq : (-u + (k : ℝ)) ^ 2 = (u + ((-k : ℤ) : ℝ)) ^ 2 := by push_cast; ring
    simp only [gaussianPDF, gaussianPDFReal, sub_zero, hsq]
  rw [h1]
  exact Equiv.tsum_eq (Equiv.neg ℤ) (fun k : ℤ => gaussianPDF 0 v (u + (k : ℝ)))

lemma thetaReal_neg (v : ℝ≥0) (u : ℝ) :
    thetaReal v (-u) = thetaReal v u := by
  unfold thetaReal
  have h1 : (fun k : ℤ => gaussianPDFReal 0 v (-u + (k : ℝ))) =
      fun k : ℤ => gaussianPDFReal 0 v (u + ((-k : ℤ) : ℝ)) := by
    funext k
    have hsq : (-u + (k : ℝ)) ^ 2 = (u + ((-k : ℤ) : ℝ)) ^ 2 := by push_cast; ring
    simp only [gaussianPDFReal, sub_zero, hsq]
  rw [h1]
  exact Equiv.tsum_eq (Equiv.neg ℤ) (fun k : ℤ => gaussianPDFReal 0 v (u + (k : ℝ)))

lemma thetaReal_nonneg (v : ℝ≥0) (u : ℝ) : 0 ≤ thetaReal v u :=
  tsum_nonneg fun k => gaussianPDFReal_nonneg 0 v (u + (k : ℝ))

/-- Shift any real number into `[-1/2, 1/2)` by subtracting an integer. -/
lemma exists_int_add_mem_half (u : ℝ) :
    ∃ m : ℤ, -((1 : ℝ) / 2) ≤ u + (m : ℝ) ∧ u + (m : ℝ) < (1 : ℝ) / 2 := by
  refine ⟨-⌊u + 1 / 2⌋, ?_, ?_⟩
  · have h := Int.floor_le (u + 1 / 2)
    push_cast
    linarith
  · have h := Int.lt_floor_add_one (u + 1 / 2)
    push_cast
    linarith

lemma summable_gaussianPDFReal_int {v : ℝ≥0} (hv : v ≠ 0) (u : ℝ) :
    Summable (fun k : ℤ => gaussianPDFReal 0 v (u + (k : ℝ))) := by
  rcases exists_int_add_mem_half u with ⟨m, hm1, hm2⟩
  have hshift : Summable (fun k : ℤ => gaussianPDFReal 0 v ((u + (m : ℝ)) + (k : ℝ))) ↔
      Summable (fun k : ℤ => gaussianPDFReal 0 v (u + (k : ℝ))) := by
    have heq : (fun k : ℤ => gaussianPDFReal 0 v ((u + (m : ℝ)) + (k : ℝ))) =
        (fun k : ℤ => gaussianPDFReal 0 v (u + (k : ℝ))) ∘ Equiv.addRight m := by
      funext k
      change gaussianPDFReal 0 v (u + (m : ℝ) + (k : ℝ)) =
        gaussianPDFReal 0 v (u + ((k + m : ℤ) : ℝ))
      push_cast
      ring_nf
    rw [heq]
    exact Equiv.summable_iff (Equiv.addRight m)
  rw [← hshift]
  let u' : ℝ := u + (m : ℝ)
  have hvpos : (0 : ℝ) < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  let q : ℝ := Real.exp (-(1 : ℝ) / (8 * (v : ℝ)))
  have hq0 : 0 ≤ q := Real.exp_nonneg _
  have hq1 : q < 1 := by
    rw [Real.exp_lt_one_iff]
    exact div_neg_of_neg_of_pos (by norm_num) (by positivity)
  have hgeom : Summable (fun n : ℕ => (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ * q ^ n) :=
    (summable_geometric_of_lt_one hq0 hq1).mul_left _
  have hpos_bound : ∀ n : ℕ,
      gaussianPDFReal 0 v (u' + (n : ℝ)) ≤
        (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ * q ^ n := by
    intro n
    rw [gaussianPDFReal, sub_zero]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [← Real.exp_natCast_mul, Real.exp_le_exp]
    cases n with
    | zero =>
        simp only [Nat.cast_zero, zero_mul]
        exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)
    | succ k =>
        have hk1 : (1 : ℝ) ≤ (k + 1 : ℕ) := by exact_mod_cast Nat.succ_pos k
        have hu'_ge : ((k + 1 : ℕ) : ℝ) / 2 ≤ u' + ((k + 1 : ℕ) : ℝ) := by linarith
        have hsq : (((k + 1 : ℕ) : ℝ) / 2) ^ 2 ≤ (u' + ((k + 1 : ℕ) : ℝ)) ^ 2 := by
          nlinarith
        have hlin : ((k + 1 : ℕ) : ℝ) ≤ ((k + 1 : ℕ) : ℝ) ^ 2 := by nlinarith
        have h1 : -((u' + ((k + 1 : ℕ) : ℝ)) ^ 2) / (2 * (v : ℝ)) ≤
            -(((((k + 1 : ℕ) : ℝ) / 2) ^ 2)) / (2 * (v : ℝ)) := by
          exact div_le_div_of_nonneg_right (neg_le_neg hsq) (by positivity)
        have h2 : -(((((k + 1 : ℕ) : ℝ) / 2) ^ 2)) / (2 * (v : ℝ)) =
            -(((k + 1 : ℕ) : ℝ) ^ 2) / (8 * (v : ℝ)) := by ring
        have h3 : -(((k + 1 : ℕ) : ℝ) ^ 2) / (8 * (v : ℝ)) ≤
            ((k + 1 : ℕ) : ℝ) * (-(1 : ℝ) / (8 * (v : ℝ))) := by
          have : ((k + 1 : ℕ) : ℝ) * (-(1 : ℝ) / (8 * (v : ℝ))) =
              -((k + 1 : ℕ) : ℝ) / (8 * (v : ℝ)) := by ring
          rw [this]
          exact div_le_div_of_nonneg_right (neg_le_neg hlin) (by positivity)
        linarith
  have hneg_bound : ∀ n : ℕ,
      gaussianPDFReal 0 v (u' + ((-(n + 1 : ℕ) : ℤ) : ℝ)) ≤
        (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ * q ^ (n + 1) := by
    intro n
    rw [gaussianPDFReal, sub_zero]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [← Real.exp_natCast_mul, Real.exp_le_exp]
    have hk1 : (1 : ℝ) ≤ (n + 1 : ℕ) := by exact_mod_cast Nat.succ_pos n
    have hval : ((-(n + 1 : ℕ) : ℤ) : ℝ) = -((n + 1 : ℕ) : ℝ) := by push_cast; ring
    rw [hval]
    have hu'_le : u' + -((n + 1 : ℕ) : ℝ) ≤ -(((n + 1 : ℕ) : ℝ) / 2) := by linarith
    have hsq : (((n + 1 : ℕ) : ℝ) / 2) ^ 2 ≤ (u' + -((n + 1 : ℕ) : ℝ)) ^ 2 := by
      nlinarith
    have hlin : ((n + 1 : ℕ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ 2 := by nlinarith
    have h1 : -((u' + -((n + 1 : ℕ) : ℝ)) ^ 2) / (2 * (v : ℝ)) ≤
        -(((((n + 1 : ℕ) : ℝ) / 2) ^ 2)) / (2 * (v : ℝ)) :=
      div_le_div_of_nonneg_right (neg_le_neg hsq) (by positivity)
    have h2 : -(((((n + 1 : ℕ) : ℝ) / 2) ^ 2)) / (2 * (v : ℝ)) =
        -(((n + 1 : ℕ) : ℝ) ^ 2) / (8 * (v : ℝ)) := by ring
    have h3 : -(((n + 1 : ℕ) : ℝ) ^ 2) / (8 * (v : ℝ)) ≤
        ((n + 1 : ℕ) : ℝ) * (-(1 : ℝ) / (8 * (v : ℝ))) := by
      have : ((n + 1 : ℕ) : ℝ) * (-(1 : ℝ) / (8 * (v : ℝ))) =
          -((n + 1 : ℕ) : ℝ) / (8 * (v : ℝ)) := by ring
      rw [this]
      exact div_le_div_of_nonneg_right (neg_le_neg hlin) (by positivity)
    linarith
  refine Summable.of_nat_of_neg_add_one ?_ ?_
  · refine Summable.of_nonneg_of_le (fun n => gaussianPDFReal_nonneg 0 v _) hpos_bound hgeom
  · have hgeom' : Summable (fun n : ℕ => (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ * q ^ (n + 1)) :=
      hgeom.comp_injective Nat.succ_injective
    refine Summable.of_nonneg_of_le (fun n => gaussianPDFReal_nonneg 0 v _)
      (fun n => by simpa using hneg_bound n) hgeom'

lemma thetaENNReal_eq_ofReal {v : ℝ≥0} (hv : v ≠ 0) (u : ℝ) :
    thetaENNReal v u = ENNReal.ofReal (thetaReal v u) := by
  unfold thetaENNReal thetaReal
  rw [ENNReal.ofReal_tsum_of_nonneg (fun k => gaussianPDFReal_nonneg 0 v _)
    (summable_gaussianPDFReal_int hv u)]
  rfl

/-- Explicit 1D short-time constant `C₁ = (2 π)^(-1/2) * (1 + 2 * (1 - exp(-1/8))⁻¹)`. -/
def thetaShortConst : ℝ :=
  (Real.sqrt (2 * Real.pi))⁻¹ * (1 + 2 * (1 - Real.exp (-(1 : ℝ) / 8))⁻¹)

lemma thetaShortConst_pos : 0 < thetaShortConst := by
  unfold thetaShortConst
  have h1 : Real.exp (-(1 : ℝ) / 8) < 1 := by
    rw [Real.exp_lt_one_iff]; norm_num
  have h2 : 0 < 1 - Real.exp (-(1 : ℝ) / 8) := sub_pos.mpr h1
  positivity

/-- Short-time 1D upper bound: for `0 < v ≤ 1`, `thetaReal v u ≤ thetaShortConst * v^(-1/2)`. -/
theorem thetaReal_le_of_le_one {v : ℝ≥0} (hv : v ≠ 0) (hv1 : v ≤ 1) (u : ℝ) :
    thetaReal v u ≤ thetaShortConst * (v : ℝ) ^ (-(1 : ℝ) / 2) := by
  rcases exists_int_add_mem_half u with ⟨m, hm1, hm2⟩
  rw [← thetaReal_add_int v u m]
  let u' : ℝ := u + (m : ℝ)
  have hvpos : (0 : ℝ) < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  have hvle1 : (v : ℝ) ≤ 1 := hv1
  let q : ℝ := Real.exp (-(1 : ℝ) / 8)
  have hq0 : 0 ≤ q := Real.exp_nonneg _
  have hq1 : q < 1 := by rw [Real.exp_lt_one_iff]; norm_num
  have hgeom : Summable (fun n : ℕ => (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ * q ^ n) :=
    (summable_geometric_of_lt_one hq0 hq1).mul_left _
  have hpos_le : ∀ n : ℕ,
      gaussianPDFReal 0 v (u' + (n : ℝ)) ≤
        (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ * q ^ n := by
    intro n
    rw [gaussianPDFReal, sub_zero]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [← Real.exp_natCast_mul, Real.exp_le_exp]
    cases n with
    | zero =>
        simp only [Nat.cast_zero, zero_mul]
        exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)
    | succ k =>
        have hk1 : (1 : ℝ) ≤ (k + 1 : ℕ) := by exact_mod_cast Nat.succ_pos k
        have hu'_ge : ((k + 1 : ℕ) : ℝ) / 2 ≤ u' + ((k + 1 : ℕ) : ℝ) := by linarith
        have hsq : (((k + 1 : ℕ) : ℝ) / 2) ^ 2 ≤ (u' + ((k + 1 : ℕ) : ℝ)) ^ 2 := by nlinarith
        have hlin : ((k + 1 : ℕ) : ℝ) ≤ ((k + 1 : ℕ) : ℝ) ^ 2 := by nlinarith
        have h1 : -((u' + ((k + 1 : ℕ) : ℝ)) ^ 2) / (2 * (v : ℝ)) ≤
            -(((k + 1 : ℕ) : ℝ) ^ 2) / (8 * (v : ℝ)) := by
          have : -(((((k + 1 : ℕ) : ℝ) / 2) ^ 2)) / (2 * (v : ℝ)) =
              -(((k + 1 : ℕ) : ℝ) ^ 2) / (8 * (v : ℝ)) := by ring
          rw [← this]
          exact div_le_div_of_nonneg_right (neg_le_neg hsq) (by positivity)
        have h2 : -(((k + 1 : ℕ) : ℝ) ^ 2) / (8 * (v : ℝ)) ≤
            -((k + 1 : ℕ) : ℝ) / (8 * (v : ℝ)) :=
          div_le_div_of_nonneg_right (neg_le_neg hlin) (by positivity)
        have h3 : -((k + 1 : ℕ) : ℝ) / (8 * (v : ℝ)) ≤ -((k + 1 : ℕ) : ℝ) / 8 := by
          rw [neg_div, neg_div, neg_le_neg_iff]
          exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
        have h4 : ((k + 1 : ℕ) : ℝ) * (-(1 : ℝ) / 8) = -((k + 1 : ℕ) : ℝ) / 8 := by ring
        linarith
  let negIdx : ℕ → ℤ := fun n => -((n : ℤ) + 1)
  have hneg_le : ∀ n : ℕ,
      gaussianPDFReal 0 v (u' + (negIdx n : ℝ)) ≤
        (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ * q ^ n := by
    intro n
    rw [gaussianPDFReal, sub_zero]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [← Real.exp_natCast_mul, Real.exp_le_exp]
    have hk1 : (1 : ℝ) ≤ (n + 1 : ℕ) := by exact_mod_cast Nat.succ_pos n
    have hval : (negIdx n : ℝ) = -((n + 1 : ℕ) : ℝ) := by dsimp only [negIdx]; push_cast; ring
    rw [hval]
    have hu'_le : u' + -((n + 1 : ℕ) : ℝ) ≤ -(((n + 1 : ℕ) : ℝ) / 2) := by linarith
    have hsq : (((n + 1 : ℕ) : ℝ) / 2) ^ 2 ≤ (u' + -((n + 1 : ℕ) : ℝ)) ^ 2 := by nlinarith
    have hlin : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ 2 := by
      have : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ n
      nlinarith
    have h1 : -((u' + -((n + 1 : ℕ) : ℝ)) ^ 2) / (2 * (v : ℝ)) ≤
        -(((n + 1 : ℕ) : ℝ) ^ 2) / (8 * (v : ℝ)) := by
      have : -(((((n + 1 : ℕ) : ℝ) / 2) ^ 2)) / (2 * (v : ℝ)) =
          -(((n + 1 : ℕ) : ℝ) ^ 2) / (8 * (v : ℝ)) := by ring
      rw [← this]
      exact div_le_div_of_nonneg_right (neg_le_neg hsq) (by positivity)
    have h2 : -(((n + 1 : ℕ) : ℝ) ^ 2) / (8 * (v : ℝ)) ≤ -(n : ℝ) / (8 * (v : ℝ)) :=
      div_le_div_of_nonneg_right (neg_le_neg hlin) (by positivity)
    have h3 : -(n : ℝ) / (8 * (v : ℝ)) ≤ -(n : ℝ) / 8 := by
      rw [neg_div, neg_div, neg_le_neg_iff]
      exact div_le_div_of_nonneg_left (Nat.cast_nonneg n) (by positivity) (by linarith)
    have h4 : (n : ℝ) * (-(1 : ℝ) / 8) = -(n : ℝ) / 8 := by ring
    linarith
  have hsum_int := summable_gaussianPDFReal_int hv u'
  have hsum_pos : Summable (fun n : ℕ => gaussianPDFReal 0 v (u' + (n : ℝ))) :=
    hsum_int.comp_injective Nat.cast_injective
  have hsum_neg : Summable (fun n : ℕ => gaussianPDFReal 0 v (u' + (negIdx n : ℝ))) :=
    hsum_int.comp_injective (i := negIdx) fun a b h => by
      dsimp only [negIdx] at h
      omega
  unfold thetaReal
  rw [tsum_of_nat_of_neg_add_one (f := fun k : ℤ => gaussianPDFReal 0 v (u' + (k : ℝ)))
    hsum_pos hsum_neg]
  have hS1 : ∑' n : ℕ, gaussianPDFReal 0 v (u' + (n : ℝ)) ≤
      (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ * (1 - q)⁻¹ := by
    calc
      ∑' n : ℕ, gaussianPDFReal 0 v (u' + (n : ℝ))
          ≤ ∑' n : ℕ, (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ * q ^ n :=
            hsum_pos.tsum_le_tsum hpos_le hgeom
      _ = (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ * ∑' n : ℕ, q ^ n := tsum_mul_left
      _ = (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ * (1 - q)⁻¹ := by
            rw [tsum_geometric_of_lt_one hq0 hq1]
  have hS2 : ∑' n : ℕ, gaussianPDFReal 0 v (u' + (negIdx n : ℝ)) ≤
      (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ * (1 - q)⁻¹ := by
    calc
      ∑' n : ℕ, gaussianPDFReal 0 v (u' + (negIdx n : ℝ))
          ≤ ∑' n : ℕ, (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ * q ^ n :=
            hsum_neg.tsum_le_tsum hneg_le hgeom
      _ = (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ * ∑' n : ℕ, q ^ n := tsum_mul_left
      _ = (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ * (1 - q)⁻¹ := by
            rw [tsum_geometric_of_lt_one hq0 hq1]
  have hsqrt_split : (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ =
      (Real.sqrt (2 * Real.pi))⁻¹ * (v : ℝ) ^ (-(1 : ℝ) / 2) := by
    rw [Real.sqrt_mul (by positivity), mul_inv, Real.sqrt_eq_rpow (v : ℝ), ← Real.rpow_neg hvpos.le]
    congr 2
    ring
  have hnonneg_pref : 0 ≤ (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ := by positivity
  calc
    (∑' n : ℕ, gaussianPDFReal 0 v (u' + (n : ℝ))) +
        ∑' n : ℕ, gaussianPDFReal 0 v (u' + (negIdx n : ℝ))
        ≤ (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ * (1 - q)⁻¹ +
            (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ * (1 - q)⁻¹ := add_le_add hS1 hS2
    _ ≤ (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ * (1 + 2 * (1 - q)⁻¹) := by nlinarith
    _ = thetaShortConst * (v : ℝ) ^ (-(1 : ℝ) / 2) := by
          unfold thetaShortConst
          rw [hsqrt_split]
          ring

/-- Explicit 1D Doeblin minorization constant at `v = 1`. -/
def thetaDoeblinConst : ℝ :=
  (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1 : ℝ) / 2)

lemma thetaDoeblinConst_pos : 0 < thetaDoeblinConst := by
  unfold thetaDoeblinConst
  positivity

lemma thetaDoeblinConst_lt_one : thetaDoeblinConst < 1 := by
  unfold thetaDoeblinConst
  have hpi : (1 : ℝ) < 2 * Real.pi := by linarith [Real.two_le_pi]
  have hsqrt : 1 < Real.sqrt (2 * Real.pi) := by
    rw [Real.lt_sqrt zero_le_one]
    linarith
  have hinv : (Real.sqrt (2 * Real.pi))⁻¹ < 1 := inv_lt_one_of_one_lt₀ hsqrt
  have hexp : Real.exp (-(1 : ℝ) / 2) < 1 := by
    rw [Real.exp_lt_one_iff]; norm_num
  have h0 : 0 ≤ (Real.sqrt (2 * Real.pi))⁻¹ := by positivity
  nlinarith

/-- Doeblin minorization in 1D: at `v = 1`, `thetaReal 1 u ≥ thetaDoeblinConst` everywhere. -/
theorem thetaDoeblinConst_le_thetaReal_one (u : ℝ) :
    thetaDoeblinConst ≤ thetaReal 1 u := by
  have hsum := summable_gaussianPDFReal_int (v := 1) one_ne_zero u
  have hle : gaussianPDFReal 0 1 (u + ((-⌊u⌋ : ℤ) : ℝ)) ≤ thetaReal 1 u :=
    hsum.le_tsum (-⌊u⌋) (fun k _ => gaussianPDFReal_nonneg 0 1 _)
  refine le_trans ?_ hle
  unfold thetaDoeblinConst
  rw [gaussianPDFReal, sub_zero, NNReal.coe_one, mul_one, mul_one]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [Real.exp_le_exp]
  have hfr0 : 0 ≤ u + ((-⌊u⌋ : ℤ) : ℝ) := by
    push_cast; linarith [Int.floor_le u]
  have hfr1 : u + ((-⌊u⌋ : ℤ) : ℝ) < 1 := by
    push_cast; linarith [Int.lt_floor_add_one u]
  have hsq : (u + ((-⌊u⌋ : ℤ) : ℝ)) ^ 2 ≤ 1 := by nlinarith
  linarith

/-- Partition of `ℝ` into unit half-open intervals `[k, k+1)` for `k : ℤ`. -/
lemma lintegral_eq_tsum_Ico (g : ℝ → ℝ≥0∞) :
    ∫⁻ y : ℝ, g y = ∑' k : ℤ, ∫⁻ u : ℝ in Set.Ico (0 : ℝ) 1, g (u + (k : ℝ)) := by
  have hunion : (⋃ k : ℤ, Set.Ico (k : ℝ) ((k : ℝ) + 1)) = Set.univ := by
    ext y
    simp only [Set.mem_iUnion, Set.mem_Ico, Set.mem_univ, iff_true]
    exact ⟨⌊y⌋, Int.floor_le y, Int.lt_floor_add_one y⟩
  have hdisj : Pairwise (Function.onFun Disjoint fun k : ℤ => Set.Ico (k : ℝ) ((k : ℝ) + 1)) := by
    intro a b hab
    rw [Function.onFun, Set.disjoint_left]
    intro y hy1 hy2
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · have hle : (a : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hlt
      linarith [hy1.2, hy2.1]
    · have hle : (b : ℝ) + 1 ≤ (a : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hgt
      linarith [hy2.2, hy1.1]
  rw [← setLIntegral_univ, ← hunion,
    lintegral_iUnion (fun _ => measurableSet_Ico) hdisj]
  refine tsum_congr fun k => ?_
  have hshift := lintegral_add_right_eq_self (μ := (volume : Measure ℝ))
    (fun y => (Set.Ico (k : ℝ) ((k : ℝ) + 1)).indicator g y) (k : ℝ)
  rw [← lintegral_indicator measurableSet_Ico, ← hshift, ← lintegral_indicator measurableSet_Ico]
  refine lintegral_congr fun u => ?_
  by_cases hu : u ∈ Set.Ico (0 : ℝ) 1
  · have huk : u + (k : ℝ) ∈ Set.Ico (k : ℝ) ((k : ℝ) + 1) := by
      simp only [Set.mem_Ico] at hu ⊢
      constructor <;> linarith
    rw [Set.indicator_of_mem huk, Set.indicator_of_mem hu]
  · have huk : u + (k : ℝ) ∉ Set.Ico (k : ℝ) ((k : ℝ) + 1) := by
      simp only [Set.mem_Ico] at hu ⊢
      intro h; exact hu ⟨by linarith, by linarith⟩
    rw [Set.indicator_of_notMem huk, Set.indicator_of_notMem hu]

/-- Exact 1D normalization: `∫⁻ u in [0, 1), thetaENNReal v (u - x) = 1` for `v ≠ 0`. -/
lemma lintegral_thetaENNReal_eq_one {v : ℝ≥0} (hv : v ≠ 0) (x : ℝ) :
    ∫⁻ u : ℝ in Set.Ico (0 : ℝ) 1, thetaENNReal v (u - x) = 1 := by
  unfold thetaENNReal
  have hm : ∀ k : ℤ, Measurable (fun u : ℝ => gaussianPDF 0 v (u - x + (k : ℝ))) := fun k =>
    (measurable_gaussianPDF 0 v).comp ((measurable_id.sub measurable_const).add measurable_const)
  rw [lintegral_tsum fun k : ℤ => (hm k).aemeasurable]
  have hre : (∑' k : ℤ, ∫⁻ u : ℝ in Set.Ico (0 : ℝ) 1, gaussianPDF 0 v (u - x + (k : ℝ))) =
      ∑' k : ℤ, ∫⁻ u : ℝ in Set.Ico (0 : ℝ) 1, gaussianPDF 0 v ((u + (k : ℝ)) - x) := by
    refine tsum_congr fun k => lintegral_congr fun u => by ring_nf
  rw [hre, ← lintegral_eq_tsum_Ico (fun y => gaussianPDF 0 v (y - x)),
    lintegral_sub_right_eq_self (gaussianPDF 0 v) x, lintegral_gaussianPDF_eq_one 0 hv]

/-- Exact 1D Gaussian convolution density identity by completing the square. -/
lemma lintegral_gaussianPDF_conv {s t : ℝ≥0} (hs : s ≠ 0) (ht : t ≠ 0) (u : ℝ) :
    ∫⁻ z : ℝ, gaussianPDF 0 s (u - z) * gaussianPDF 0 t z =
      gaussianPDF 0 (s + t) u := by
  have hs_pos : (0 : ℝ) < (s : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hs)
  have ht_pos : (0 : ℝ) < (t : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr ht)
  have hst_pos : (0 : ℝ) < (s : ℝ) + (t : ℝ) := add_pos hs_pos ht_pos
  let v : ℝ≥0 := s * t / (s + t)
  have hv_coe : (v : ℝ) = (s : ℝ) * (t : ℝ) / ((s : ℝ) + (t : ℝ)) := by simp [v]
  have hv_pos : (0 : ℝ) < (v : ℝ) := by rw [hv_coe]; positivity
  have hv_ne : v ≠ 0 := by
    intro h0
    have : (v : ℝ) = 0 := congrArg NNReal.toReal h0
    linarith
  let μ₀ : ℝ := (t : ℝ) / ((s : ℝ) + (t : ℝ)) * u
  have hpt : ∀ z : ℝ,
      gaussianPDFReal 0 s (u - z) * gaussianPDFReal 0 t z =
        gaussianPDFReal 0 (s + t) u * gaussianPDFReal μ₀ v z := by
    intro z
    simp only [gaussianPDFReal, sub_zero, NNReal.coe_add]
    have hsqrt : (Real.sqrt (2 * Real.pi * (s : ℝ)))⁻¹ * (Real.sqrt (2 * Real.pi * (t : ℝ)))⁻¹ =
        (Real.sqrt (2 * Real.pi * ((s : ℝ) + (t : ℝ))))⁻¹ * (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ := by
      rw [← mul_inv, ← mul_inv, ← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]
      congr 2
      rw [hv_coe]
      field_simp [hst_pos.ne']
    have hexp_arg : -(u - z) ^ 2 / (2 * (s : ℝ)) + -(z ^ 2) / (2 * (t : ℝ)) =
        -(u ^ 2) / (2 * ((s : ℝ) + (t : ℝ))) + -(z - μ₀) ^ 2 / (2 * (v : ℝ)) := by
      rw [hv_coe]
      dsimp only [μ₀]
      field_simp [hs_pos.ne', ht_pos.ne', hst_pos.ne']
      ring
    calc
      (Real.sqrt (2 * Real.pi * (s : ℝ)))⁻¹ * Real.exp (-(u - z) ^ 2 / (2 * (s : ℝ))) *
          ((Real.sqrt (2 * Real.pi * (t : ℝ)))⁻¹ * Real.exp (-(z ^ 2) / (2 * (t : ℝ))))
          = ((Real.sqrt (2 * Real.pi * (s : ℝ)))⁻¹ * (Real.sqrt (2 * Real.pi * (t : ℝ)))⁻¹) *
              (Real.exp (-(u - z) ^ 2 / (2 * (s : ℝ))) * Real.exp (-(z ^ 2) / (2 * (t : ℝ)))) := by
            ring
      _ = ((Real.sqrt (2 * Real.pi * ((s : ℝ) + (t : ℝ))))⁻¹ * (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹) *
            Real.exp (-(u - z) ^ 2 / (2 * (s : ℝ)) + -(z ^ 2) / (2 * (t : ℝ))) := by
            rw [hsqrt, ← Real.exp_add]
      _ = ((Real.sqrt (2 * Real.pi * ((s : ℝ) + (t : ℝ))))⁻¹ * (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹) *
            (Real.exp (-(u ^ 2) / (2 * ((s : ℝ) + (t : ℝ)))) * Real.exp (-(z - μ₀) ^ 2 / (2 * (v : ℝ)))) := by
            rw [hexp_arg, Real.exp_add]
      _ = (Real.sqrt (2 * Real.pi * ((s : ℝ) + (t : ℝ))))⁻¹ *
            Real.exp (-(u ^ 2) / (2 * ((s : ℝ) + (t : ℝ)))) *
            ((Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ * Real.exp (-(z - μ₀) ^ 2 / (2 * (v : ℝ)))) := by
            ring
  have hpt_enn : ∀ z : ℝ,
      gaussianPDF 0 s (u - z) * gaussianPDF 0 t z =
        gaussianPDF 0 (s + t) u * gaussianPDF μ₀ v z := by
    intro z
    simp only [gaussianPDF]
    rw [← ENNReal.ofReal_mul (gaussianPDFReal_nonneg 0 s _),
      ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg 0 (s + t) _), hpt z]
  simp_rw [hpt_enn]
  rw [lintegral_const_mul _ (measurable_gaussianPDF μ₀ v), lintegral_gaussianPDF_eq_one μ₀ hv_ne,
    mul_one]

/-- Exact 1D periodic theta semigroup identity. -/
lemma lintegral_thetaENNReal_semigroup {s t : ℝ≥0} (hs : s ≠ 0) (ht : t ≠ 0) (x y : ℝ) :
    ∫⁻ w : ℝ in Set.Ico (0 : ℝ) 1, thetaENNReal s (x - w) * thetaENNReal t (w - y) =
      thetaENNReal (s + t) (x - y) := by
  have h1 : ∀ w : ℝ, thetaENNReal s (x - w) * thetaENNReal t (w - y) =
      ∑' k : ℤ, thetaENNReal s (x - (w + (k : ℝ))) * gaussianPDF 0 t ((w + (k : ℝ)) - y) := by
    intro w
    conv_lhs => rw [show thetaENNReal t (w - y) = ∑' k : ℤ, gaussianPDF 0 t (w - y + (k : ℝ)) from rfl]
    rw [← ENNReal.tsum_mul_left]
    refine tsum_congr fun k => ?_
    have hper : thetaENNReal s (x - (w + (k : ℝ))) = thetaENNReal s (x - w) := by
      have harg : x - (w + (k : ℝ)) = (x - w) + ((-k : ℤ) : ℝ) := by push_cast; ring
      rw [harg, thetaENNReal_add_int]
    have harg2 : (w + (k : ℝ)) - y = w - y + (k : ℝ) := by ring
    rw [← hper, harg2]
  simp_rw [h1]
  have hm1 : ∀ k : ℤ, Measurable (fun w : ℝ =>
      thetaENNReal s (x - (w + (k : ℝ))) * gaussianPDF 0 t ((w + (k : ℝ)) - y)) := fun k =>
    ((measurable_thetaENNReal s).comp (measurable_const.sub (measurable_id.add measurable_const))).mul
      ((measurable_gaussianPDF 0 t).comp ((measurable_id.add measurable_const).sub measurable_const))
  rw [lintegral_tsum fun k : ℤ => (hm1 k).aemeasurable,
    ← lintegral_eq_tsum_Ico (fun z => thetaENNReal s (x - z) * gaussianPDF 0 t (z - y))]
  have h2 : ∀ z : ℝ, thetaENNReal s (x - z) * gaussianPDF 0 t (z - y) =
      ∑' m : ℤ, gaussianPDF 0 s (x - z + (m : ℝ)) * gaussianPDF 0 t (z - y) := by
    intro z
    unfold thetaENNReal
    rw [ENNReal.tsum_mul_right]
  simp_rw [h2]
  have hm2 : ∀ m : ℤ, Measurable (fun z : ℝ =>
      gaussianPDF 0 s (x - z + (m : ℝ)) * gaussianPDF 0 t (z - y)) := fun m =>
    ((measurable_gaussianPDF 0 s).comp ((measurable_const.sub measurable_id).add measurable_const)).mul
      ((measurable_gaussianPDF 0 t).comp (measurable_id.sub measurable_const))
  rw [lintegral_tsum fun m : ℤ => (hm2 m).aemeasurable]
  unfold thetaENNReal
  refine tsum_congr fun m => ?_
  have hshift := lintegral_add_right_eq_self (μ := (volume : Measure ℝ))
    (fun z => gaussianPDF 0 s (x - z + (m : ℝ)) * gaussianPDF 0 t (z - y)) y
  rw [← hshift]
  have harg : ∀ z : ℝ, gaussianPDF 0 s (x - (z + y) + (m : ℝ)) * gaussianPDF 0 t (z + y - y) =
      gaussianPDF 0 s ((x - y + (m : ℝ)) - z) * gaussianPDF 0 t z := by
    intro z
    ring_nf
  simp_rw [harg]
  exact lintegral_gaussianPDF_conv hs ht (x - y + (m : ℝ))

/-! ### Section 2: d-dimensional periodic torus heat kernel and semigroup -/

/-- The `d`-dimensional unit-torus heat kernel in `ℝ≥0∞`. -/
def periodicHeatENNReal (d : ℕ) (v : ℝ≥0) (x : Vec d) : ℝ≥0∞ :=
  ∏ j : Fin d, thetaENNReal v (x j)

/-- The `d`-dimensional unit-torus heat kernel in `ℝ`. -/
def periodicHeatReal (d : ℕ) (v : ℝ≥0) (x : Vec d) : ℝ :=
  ∏ j : Fin d, thetaReal v (x j)

lemma measurable_periodicHeatENNReal (d : ℕ) (v : ℝ≥0) :
    Measurable (periodicHeatENNReal d v) := by
  unfold periodicHeatENNReal
  exact Finset.measurable_prod Finset.univ fun j _ =>
    (measurable_thetaENNReal v).comp (measurable_pi_apply j)

lemma periodicHeatReal_nonneg (d : ℕ) (v : ℝ≥0) (x : Vec d) :
    0 ≤ periodicHeatReal d v x :=
  Finset.prod_nonneg fun j _ => thetaReal_nonneg v (x j)

lemma periodicHeatENNReal_eq_ofReal {d : ℕ} {v : ℝ≥0} (hv : v ≠ 0) (x : Vec d) :
    periodicHeatENNReal d v x = ENNReal.ofReal (periodicHeatReal d v x) := by
  unfold periodicHeatENNReal periodicHeatReal
  rw [ENNReal.ofReal_prod_of_nonneg fun j _ => thetaReal_nonneg v (x j)]
  refine Finset.prod_congr rfl fun j _ => thetaENNReal_eq_ofReal hv (x j)

lemma measurable_periodicHeatReal {d : ℕ} {v : ℝ≥0} (hv : v ≠ 0) :
    Measurable (periodicHeatReal d v) := by
  have heq : periodicHeatReal d v = fun x => (periodicHeatENNReal d v x).toReal := by
    funext x
    rw [periodicHeatENNReal_eq_ofReal hv x, ENNReal.toReal_ofReal (periodicHeatReal_nonneg d v x)]
  rw [heq]
  exact ENNReal.measurable_toReal.comp (measurable_periodicHeatENNReal d v)

lemma periodicHeatENNReal_neg (d : ℕ) (v : ℝ≥0) (x : Vec d) :
    periodicHeatENNReal d v (-x) = periodicHeatENNReal d v x := by
  unfold periodicHeatENNReal
  refine Finset.prod_congr rfl fun j _ => thetaENNReal_neg v (x j)

lemma periodicHeatReal_neg (d : ℕ) (v : ℝ≥0) (x : Vec d) :
    periodicHeatReal d v (-x) = periodicHeatReal d v x := by
  unfold periodicHeatReal
  refine Finset.prod_congr rfl fun j _ => thetaReal_neg v (x j)

/-- Exact normalization on `[0, 1)^d`. -/
lemma lintegral_periodicHeatENNReal_eq_one {d : ℕ} {v : ℝ≥0} (hv : v ≠ 0) (x : Vec d) :
    ∫⁻ y : Vec d in fundamentalCube d, periodicHeatENNReal d v (y - x) = 1 := by
  rw [volume_restrict_fundamentalCube d]
  change ∫⁻ y : Vec d, (∏ j : Fin d, thetaENNReal v (y j - x j))
      ∂Measure.pi (fun _ : Fin d => (volume : Measure ℝ).restrict (Set.Ico (0 : ℝ) 1)) = 1
  rw [lintegral_pi_prod_fin (fun _ => (volume : Measure ℝ).restrict (Set.Ico (0 : ℝ) 1))
      (fun j u => thetaENNReal v (u - x j))
      (fun j => (measurable_thetaENNReal v).comp (measurable_id.sub measurable_const))]
  refine Finset.prod_eq_one fun j _ => lintegral_thetaENNReal_eq_one hv (x j)

/-- Exact `d`-dimensional periodic torus semigroup identity in `ℝ≥0∞`. -/
lemma lintegral_periodicHeatENNReal_semigroup {d : ℕ} {s t : ℝ≥0} (hs : s ≠ 0) (ht : t ≠ 0)
    (x y : Vec d) :
    ∫⁻ w : Vec d in fundamentalCube d,
      periodicHeatENNReal d s (x - w) * periodicHeatENNReal d t (w - y) =
      periodicHeatENNReal d (s + t) (x - y) := by
  rw [volume_restrict_fundamentalCube d]
  unfold periodicHeatENNReal
  have hprod : ∀ w : Vec d,
      (∏ j : Fin d, thetaENNReal s ((x - w) j)) * (∏ j : Fin d, thetaENNReal t ((w - y) j)) =
        ∏ j : Fin d, (thetaENNReal s (x j - w j) * thetaENNReal t (w j - y j)) := by
    intro w
    rw [← Finset.prod_mul_distrib]
    rfl
  simp_rw [hprod]
  rw [lintegral_pi_prod_fin (fun _ => (volume : Measure ℝ).restrict (Set.Ico (0 : ℝ) 1))
      (fun j w => thetaENNReal s (x j - w) * thetaENNReal t (w - y j))
      (fun j => ((measurable_thetaENNReal s).comp (measurable_const.sub measurable_id)).mul
        ((measurable_thetaENNReal t).comp (measurable_id.sub measurable_const)))]
  refine Finset.prod_congr rfl fun j _ => lintegral_thetaENNReal_semigroup hs ht (x j) (y j)

/-- Link between `heatOp v (f ∘ wrapCube)` from `Torus.Increments` and `periodicHeatENNReal`. -/
theorem heatOp_wrapCube_eq_periodicHeat {d : ℕ} {v : ℝ≥0} (hv : v ≠ 0)
    {f : Vec d → ℝ≥0∞} (hf : Measurable f) (x : Vec d) :
    heatOp v (f ∘ wrapCube) x =
      ∫⁻ y : Vec d in fundamentalCube d, f y * periodicHeatENNReal d v (y - x) := by
  rw [heatOp_eq_lintegral_kernel hv (hf.comp (measurable_wrapCube d)) x]
  have hunion : (⋃ k : Fin d → ℤ, Set.univ.pi fun j => Set.Ico (k j : ℝ) ((k j : ℝ) + 1)) =
      Set.univ := by
    ext y
    simp only [Set.mem_iUnion, Set.mem_univ_pi, Set.mem_Ico, Set.mem_univ, iff_true]
    exact ⟨fun j => ⌊y j⌋, fun j => ⟨Int.floor_le (y j), Int.lt_floor_add_one (y j)⟩⟩
  have hdisj : Pairwise (Function.onFun Disjoint fun k : Fin d → ℤ =>
      Set.univ.pi fun j => Set.Ico (k j : ℝ) ((k j : ℝ) + 1)) := by
    intro k₁ k₂ hne
    rw [Function.onFun, Set.disjoint_left]
    intro y hy1 hy2
    have hex : ∃ j : Fin d, k₁ j ≠ k₂ j := by
      by_contra h
      push Not at h
      exact hne (funext h)
    rcases hex with ⟨j, hj⟩
    have h1 := hy1 j (Set.mem_univ j)
    have h2 := hy2 j (Set.mem_univ j)
    rcases lt_or_gt_of_ne hj with hlt | hgt
    · have hle : (k₁ j : ℝ) + 1 ≤ (k₂ j : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hlt
      linarith [h1.2, h2.1]
    · have hle : (k₂ j : ℝ) + 1 ≤ (k₁ j : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hgt
      linarith [h2.2, h1.1]
  rw [← setLIntegral_univ, ← hunion,
    lintegral_iUnion (fun _ => MeasurableSet.univ_pi fun _ => measurableSet_Ico) hdisj]
  have hshift_k : ∀ k : Fin d → ℤ,
      ∫⁻ y in Set.univ.pi (fun j => Set.Ico (k j : ℝ) ((k j : ℝ) + 1)),
        (f ∘ wrapCube) y * heatKernelENNReal d v (y - x) =
      ∫⁻ u in fundamentalCube d,
        f u * heatKernelENNReal d v (u - x + fun j => (k j : ℝ)) := by
    intro k
    let vk : Vec d := fun j => (k j : ℝ)
    have hshift := lintegral_add_right_eq_self (μ := (volume : Measure (Vec d)))
      (fun y => (Set.univ.pi fun j => Set.Ico (k j : ℝ) ((k j : ℝ) + 1)).indicator
        (fun y => (f ∘ wrapCube) y * heatKernelENNReal d v (y - x)) y) vk
    rw [← lintegral_indicator (MeasurableSet.univ_pi fun _ => measurableSet_Ico),
      ← hshift, ← lintegral_indicator (measurableSet_fundamentalCube d)]
    refine lintegral_congr fun u => ?_
    by_cases hu : u ∈ fundamentalCube d
    · have huk : u + vk ∈ Set.univ.pi (fun j => Set.Ico (k j : ℝ) ((k j : ℝ) + 1)) := by
        intro j _
        have huj := hu j
        simp only [Set.mem_Ico, Pi.add_apply, vk]
        constructor <;> linarith
      rw [Set.indicator_of_mem huk, Set.indicator_of_mem hu]
      have hwrap : wrapCube (u + vk) = u := by
        funext j
        simp only [wrapCube, Pi.add_apply, vk]
        rw [Int.fract_add_intCast, Int.fract_eq_self.mpr (hu j)]
      have harg : u + vk - x = u - x + vk := by funext j; simp only [Pi.add_apply, Pi.sub_apply]; ring
      rw [Function.comp_apply, hwrap, harg]
    · have huk : u + vk ∉ Set.univ.pi (fun j => Set.Ico (k j : ℝ) ((k j : ℝ) + 1)) := by
        intro h
        apply hu
        intro j
        have hj := h j (Set.mem_univ j)
        simp only [Set.mem_Ico, Pi.add_apply, vk] at hj
        exact ⟨by linarith, by linarith⟩
      rw [Set.indicator_of_notMem huk, Set.indicator_of_notMem hu]
  simp_rw [hshift_k]
  have hm_k : ∀ k : Fin d → ℤ, Measurable (fun u : Vec d =>
      f u * heatKernelENNReal d v (u - x + fun j => (k j : ℝ))) := fun k =>
    hf.mul ((measurable_heatKernelENNReal d v).comp
      ((measurable_id.sub measurable_const).add measurable_const))
  rw [← lintegral_tsum fun k : Fin d → ℤ => (hm_k k).aemeasurable]
  refine lintegral_congr fun u => ?_
  rw [ENNReal.tsum_mul_left]
  congr 1
  have hprod_tsum : ∀ {m : ℕ} (a : Fin m → ℤ → ℝ≥0∞),
      (∑' k : Fin m → ℤ, ∏ j : Fin m, a j (k j)) = ∏ j : Fin m, ∑' n : ℤ, a j n := by
    intro m
    induction m with
    | zero =>
        intro a
        simp only [Finset.univ_eq_empty, Finset.prod_empty]
        rw [tsum_fintype, Fintype.sum_unique]
    | succ m ih =>
        intro a
        let e : ℤ × (Fin m → ℤ) ≃ (Fin (m + 1) → ℤ) :=
          { toFun := fun p => Fin.cons (α := fun _ => ℤ) p.1 p.2
            invFun := fun k => (k 0, fun j => k j.succ)
            left_inv := fun ⟨z, k⟩ => by
              ext
              · simp
              · simp
            right_inv := fun k => by
              funext j
              cases j using Fin.cases with
              | zero => simp
              | succ r => simp }
        rw [← Equiv.tsum_eq e, Fin.prod_univ_succ]
        have heq : ∀ p : ℤ × (Fin m → ℤ),
            (∏ j : Fin (m + 1), a j (e p j)) =
              a 0 p.1 * ∏ j : Fin m, a j.succ (p.2 j) := by
          intro p
          rw [Fin.prod_univ_succ]
          rfl
        simp_rw [heq]
        rw [ENNReal.tsum_prod (f := fun (z : ℤ) (k : Fin m → ℤ) =>
          a 0 z * ∏ j : Fin m, a j.succ (k j))]
        simp_rw [ENNReal.tsum_mul_left]
        rw [ENNReal.tsum_mul_right, ih (fun j => a j.succ)]
  exact hprod_tsum (fun j n => gaussianPDF 0 v (u j - x j + (n : ℝ)))

/-! ### Section 3: Uniform Eq. (1) bounds on the unit torus via Doeblin contraction -/

/-- Short-time `d`-dimensional upper bound for `0 < v ≤ 1`. -/
theorem periodicHeatReal_le_of_le_one {d : ℕ} {v : ℝ≥0} (hv : v ≠ 0) (hv1 : v ≤ 1) (z : Vec d) :
    periodicHeatReal d v z ≤ thetaShortConst ^ d * (v : ℝ) ^ (-(d : ℝ) / 2) := by
  have hvpos : (0 : ℝ) < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  unfold periodicHeatReal
  calc
    ∏ j : Fin d, thetaReal v (z j)
        ≤ ∏ _j : Fin d, (thetaShortConst * (v : ℝ) ^ (-(1 : ℝ) / 2)) :=
          Finset.prod_le_prod₀ (fun j _ => thetaReal_nonneg v (z j))
            (fun j _ => thetaReal_le_of_le_one hv hv1 (z j))
    _ = (thetaShortConst * (v : ℝ) ^ (-(1 : ℝ) / 2)) ^ d := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    _ = thetaShortConst ^ d * (v : ℝ) ^ (-(d : ℝ) / 2) := by
          rw [mul_pow, ← Real.rpow_natCast ((v : ℝ) ^ _) d, ← Real.rpow_mul hvpos.le]
          congr 2
          ring

/-- `d`-dimensional Doeblin lower bound at `v = 1`. -/
theorem periodicHeatReal_one_ge (d : ℕ) (z : Vec d) :
    thetaDoeblinConst ^ d ≤ periodicHeatReal d 1 z := by
  unfold periodicHeatReal
  calc
    thetaDoeblinConst ^ d
        = ∏ _j : Fin d, thetaDoeblinConst := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    _ ≤ ∏ j : Fin d, thetaReal 1 (z j) :=
          Finset.prod_le_prod₀ (fun _ _ => thetaDoeblinConst_pos.le)
            (fun j _ => thetaDoeblinConst_le_thetaReal_one (z j))

/-- For all `v ≥ 1`, `periodicHeatReal d v z` is uniformly bounded by `thetaShortConst ^ d`. -/
theorem periodicHeatReal_le_of_one_le {d : ℕ} {v : ℝ≥0} (hv : 1 ≤ v) (z : Vec d) :
    periodicHeatReal d v z ≤ thetaShortConst ^ d := by
  by_cases hv1 : v = 1
  · subst hv1
    have h := periodicHeatReal_le_of_le_one (d := d) one_ne_zero le_rfl z
    simpa using h
  · have hlt : (1 : ℝ≥0) < v := lt_of_le_of_ne hv (Ne.symm hv1)
    let s : ℝ≥0 := v - 1
    have hs : s ≠ 0 := (tsub_pos_of_lt hlt).ne'
    have hsv : s + 1 = v := tsub_add_cancel_of_le hv
    have hv0 : v ≠ 0 := (zero_lt_one.trans hlt).ne'
    have hbound1 : ∀ w : Vec d, periodicHeatENNReal d 1 w ≤ ENNReal.ofReal (thetaShortConst ^ d) := by
      intro w
      rw [periodicHeatENNReal_eq_ofReal one_ne_zero w]
      have h := periodicHeatReal_le_of_le_one (d := d) one_ne_zero le_rfl w
      exact ENNReal.ofReal_le_ofReal (by simpa using h)
    have hsem := lintegral_periodicHeatENNReal_semigroup (d := d) hs one_ne_zero z 0
    rw [hsv, sub_zero] at hsem
    have hle_enn : periodicHeatENNReal d v z ≤ ENNReal.ofReal (thetaShortConst ^ d) := by
      rw [← hsem]
      calc
        ∫⁻ w : Vec d in fundamentalCube d,
            periodicHeatENNReal d s (z - w) * periodicHeatENNReal d 1 (w - 0)
            ≤ ∫⁻ w : Vec d in fundamentalCube d,
                periodicHeatENNReal d s (z - w) * ENNReal.ofReal (thetaShortConst ^ d) := by
              refine lintegral_mono fun w => by gcongr; exact hbound1 (w - 0)
        _ = (∫⁻ w : Vec d in fundamentalCube d, periodicHeatENNReal d s (z - w)) *
              ENNReal.ofReal (thetaShortConst ^ d) :=
              lintegral_mul_const _ ((measurable_periodicHeatENNReal d s).comp
                (measurable_const.sub measurable_id))
        _ = ENNReal.ofReal (thetaShortConst ^ d) := by
              have hsym : ∀ w : Vec d, periodicHeatENNReal d s (z - w) =
                  periodicHeatENNReal d s (w - z) := fun w => by
                rw [← periodicHeatENNReal_neg d s (w - z), neg_sub]
              simp_rw [hsym]
              rw [lintegral_periodicHeatENNReal_eq_one hs z, one_mul]
    rw [periodicHeatENNReal_eq_ofReal hv0 z] at hle_enn
    exact (ENNReal.ofReal_le_ofReal_iff (pow_nonneg thetaShortConst_pos.le d)).mp hle_enn

lemma integrableOn_periodicHeatReal {d : ℕ} {v : ℝ≥0} (hv : v ≠ 0) (x : Vec d) :
    IntegrableOn (fun y : Vec d => periodicHeatReal d v (y - x)) (fundamentalCube d) := by
  have hmeas : Measurable (fun y : Vec d => periodicHeatReal d v (y - x)) :=
    (measurable_periodicHeatReal hv).comp (measurable_id.sub measurable_const)
  refine ⟨hmeas.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal]
  · have heq : ∀ y : Vec d, ENNReal.ofReal (periodicHeatReal d v (y - x)) =
        periodicHeatENNReal d v (y - x) := fun y => (periodicHeatENNReal_eq_ofReal hv (y - x)).symm
    simp_rw [heq]
    rw [lintegral_periodicHeatENNReal_eq_one hv x]
    exact ENNReal.one_lt_top
  · exact Filter.Eventually.of_forall fun y => periodicHeatReal_nonneg d v (y - x)

lemma integral_periodicHeatReal_eq_one {d : ℕ} {v : ℝ≥0} (hv : v ≠ 0) (x : Vec d) :
    ∫ y : Vec d in fundamentalCube d, periodicHeatReal d v (y - x) = 1 := by
  have hint := integrableOn_periodicHeatReal hv x
  have h1 := ofReal_integral_eq_lintegral_ofReal hint
    (Filter.Eventually.of_forall fun y => periodicHeatReal_nonneg d v (y - x))
  have heq : ∀ y : Vec d, ENNReal.ofReal (periodicHeatReal d v (y - x)) =
      periodicHeatENNReal d v (y - x) := fun y => (periodicHeatENNReal_eq_ofReal hv (y - x)).symm
  simp_rw [heq] at h1
  rw [lintegral_periodicHeatENNReal_eq_one hv x, ← ENNReal.ofReal_one] at h1
  exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun y => periodicHeatReal_nonneg d v (y - x))
    zero_le_one).mp h1

lemma integral_periodicHeatReal_semigroup {d : ℕ} {s t : ℝ≥0} (hs : s ≠ 0) (ht : t ≠ 0)
    (x y : Vec d) :
    ∫ w : Vec d in fundamentalCube d,
      periodicHeatReal d s (x - w) * periodicHeatReal d t (w - y) =
      periodicHeatReal d (s + t) (x - y) := by
  have hst : s + t ≠ 0 := (add_pos (pos_iff_ne_zero.mpr hs) (pos_iff_ne_zero.mpr ht)).ne'
  have hmeas : Measurable (fun w : Vec d =>
      periodicHeatReal d s (x - w) * periodicHeatReal d t (w - y)) :=
    ((measurable_periodicHeatReal hs).comp (measurable_const.sub measurable_id)).mul
      ((measurable_periodicHeatReal ht).comp (measurable_id.sub measurable_const))
  have hnn : ∀ w : Vec d, 0 ≤ periodicHeatReal d s (x - w) * periodicHeatReal d t (w - y) :=
    fun w => mul_nonneg (periodicHeatReal_nonneg d s _) (periodicHeatReal_nonneg d t _)
  have hprod_enn : ∀ w : Vec d,
      ENNReal.ofReal (periodicHeatReal d s (x - w) * periodicHeatReal d t (w - y)) =
        periodicHeatENNReal d s (x - w) * periodicHeatENNReal d t (w - y) := by
    intro w
    rw [ENNReal.ofReal_mul (periodicHeatReal_nonneg d s _),
      periodicHeatENNReal_eq_ofReal hs, periodicHeatENNReal_eq_ofReal ht]
  have hint : IntegrableOn (fun w : Vec d =>
      periodicHeatReal d s (x - w) * periodicHeatReal d t (w - y)) (fundamentalCube d) := by
    refine ⟨hmeas.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall hnn)]
    simp_rw [hprod_enn]
    rw [lintegral_periodicHeatENNReal_semigroup hs ht x y, periodicHeatENNReal_eq_ofReal hst]
    exact ENNReal.ofReal_lt_top
  have h1 := ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall hnn)
  simp_rw [hprod_enn] at h1
  rw [lintegral_periodicHeatENNReal_semigroup hs ht x y, periodicHeatENNReal_eq_ofReal hst] at h1
  exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg hnn)
    (periodicHeatReal_nonneg d (s + t) _)).mp h1

/-- One-step Doeblin contraction on the centered unit-torus kernel `p_s - 1`. -/
lemma abs_periodicHeatReal_sub_one_step {d : ℕ} {s : ℝ≥0} (hs : s ≠ 0) {M : ℝ}
    (hbound : ∀ w : Vec d, |periodicHeatReal d s w - 1| ≤ M) (z : Vec d) :
    |periodicHeatReal d (1 + s) z - 1| ≤ (1 - thetaDoeblinConst ^ d) * M := by
  have h1s : 1 + s ≠ 0 := (add_pos zero_lt_one (pos_iff_ne_zero.mpr hs)).ne'
  have hsem := integral_periodicHeatReal_semigroup (d := d) one_ne_zero hs z 0
  simp only [sub_zero] at hsem
  have hint_p1 : IntegrableOn (fun w : Vec d => periodicHeatReal d 1 (z - w)) (fundamentalCube d) := by
    have hsym : (fun w : Vec d => periodicHeatReal d 1 (z - w)) =
        fun w => periodicHeatReal d 1 (w - z) := by
      funext w; rw [← periodicHeatReal_neg d 1 (w - z), neg_sub]
    rw [hsym]
    exact integrableOn_periodicHeatReal one_ne_zero z
  have hint_ps : IntegrableOn (fun w : Vec d => periodicHeatReal d s w) (fundamentalCube d) := by
    simpa only [sub_zero] using integrableOn_periodicHeatReal hs (0 : Vec d)
  have hvol1 : (volume : Measure (Vec d)) (fundamentalCube d) = 1 := volume_fundamentalCube d
  have hint_one : IntegrableOn (fun _ : Vec d => (1 : ℝ)) (fundamentalCube d) := by
    refine integrableOn_const ?_
    rw [hvol1]; exact ENNReal.one_ne_top
  have hint_p1_val : ∫ w : Vec d in fundamentalCube d, periodicHeatReal d 1 (z - w) = 1 := by
    have hsym : (fun w : Vec d => periodicHeatReal d 1 (z - w)) =
        fun w => periodicHeatReal d 1 (w - z) := by
      funext w; rw [← periodicHeatReal_neg d 1 (w - z), neg_sub]
    rw [hsym]
    exact integral_periodicHeatReal_eq_one one_ne_zero z
  have hint_ps_val : ∫ w : Vec d in fundamentalCube d, periodicHeatReal d s w = 1 := by
    simpa only [sub_zero] using integral_periodicHeatReal_eq_one hs (0 : Vec d)
  have hint_zero : ∫ w : Vec d in fundamentalCube d, (periodicHeatReal d s w - 1) = 0 := by
    rw [integral_sub hint_ps hint_one, hint_ps_val, setIntegral_const, Measure.real_def, hvol1,
      ENNReal.toReal_one, one_smul, sub_self]
  let c : ℝ := thetaDoeblinConst ^ d
  have hint_prod : IntegrableOn (fun w : Vec d =>
      periodicHeatReal d 1 (z - w) * (periodicHeatReal d s w - 1)) (fundamentalCube d) := by
    have hmeas : Measurable (fun w : Vec d =>
        periodicHeatReal d 1 (z - w) * (periodicHeatReal d s w - 1)) :=
      ((measurable_periodicHeatReal one_ne_zero).comp (measurable_const.sub measurable_id)).mul
        ((measurable_periodicHeatReal hs).sub measurable_const)
    refine Integrable.mono' (hint_p1.mul_const M) hmeas.aestronglyMeasurable ?_
    refine Filter.Eventually.of_forall fun w => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (periodicHeatReal_nonneg d 1 _)]
    exact mul_le_mul_of_nonneg_left (hbound w) (periodicHeatReal_nonneg d 1 _)
  have hint_c : IntegrableOn (fun w : Vec d => c * (periodicHeatReal d s w - 1)) (fundamentalCube d) :=
    (hint_ps.sub hint_one).const_mul c
  have hrepr : periodicHeatReal d (1 + s) z - 1 =
      ∫ w : Vec d in fundamentalCube d,
        (periodicHeatReal d 1 (z - w) - c) * (periodicHeatReal d s w - 1) := by
    have h1 : ∫ w : Vec d in fundamentalCube d,
        (periodicHeatReal d 1 (z - w) - c) * (periodicHeatReal d s w - 1) =
        (∫ w : Vec d in fundamentalCube d,
          periodicHeatReal d 1 (z - w) * (periodicHeatReal d s w - 1)) -
        ∫ w : Vec d in fundamentalCube d, c * (periodicHeatReal d s w - 1) := by
      have hsub : (fun w : Vec d => (periodicHeatReal d 1 (z - w) - c) * (periodicHeatReal d s w - 1)) =
          fun w => periodicHeatReal d 1 (z - w) * (periodicHeatReal d s w - 1) -
            c * (periodicHeatReal d s w - 1) := by funext w; ring
      rw [hsub, integral_sub hint_prod hint_c]
    have h2 : ∫ w : Vec d in fundamentalCube d, c * (periodicHeatReal d s w - 1) = 0 := by
      rw [integral_const_mul, hint_zero, mul_zero]
    have h3 : ∫ w : Vec d in fundamentalCube d,
        periodicHeatReal d 1 (z - w) * (periodicHeatReal d s w - 1) =
        periodicHeatReal d (1 + s) z - 1 := by
      have hprod_ps : IntegrableOn (fun w : Vec d =>
          periodicHeatReal d 1 (z - w) * periodicHeatReal d s w) (fundamentalCube d) := by
        have hsum : (fun w : Vec d => periodicHeatReal d 1 (z - w) * periodicHeatReal d s w) =
            fun w => periodicHeatReal d 1 (z - w) * (periodicHeatReal d s w - 1) +
              periodicHeatReal d 1 (z - w) := by funext w; ring
        rw [hsum]
        exact hint_prod.add hint_p1
      have hsub : (fun w : Vec d => periodicHeatReal d 1 (z - w) * (periodicHeatReal d s w - 1)) =
          fun w => periodicHeatReal d 1 (z - w) * periodicHeatReal d s w -
            periodicHeatReal d 1 (z - w) := by funext w; ring
      rw [hsub, integral_sub hprod_ps hint_p1, hsem, hint_p1_val]
    rw [h1, h2, sub_zero, h3]
  rw [hrepr]
  have hker_nn : ∀ w : Vec d, 0 ≤ periodicHeatReal d 1 (z - w) - c :=
    fun w => sub_nonneg.mpr (periodicHeatReal_one_ge d (z - w))
  have hint_c_const : IntegrableOn (fun _ : Vec d => c) (fundamentalCube d) :=
    integrableOn_const (by rw [hvol1]; exact ENNReal.one_ne_top)
  have hint_ker : IntegrableOn (fun w : Vec d => (periodicHeatReal d 1 (z - w) - c) * M)
      (fundamentalCube d) :=
    (hint_p1.sub hint_c_const).mul_const M
  calc
    |∫ w : Vec d in fundamentalCube d,
        (periodicHeatReal d 1 (z - w) - c) * (periodicHeatReal d s w - 1)|
        ≤ ∫ w : Vec d in fundamentalCube d,
            |(periodicHeatReal d 1 (z - w) - c) * (periodicHeatReal d s w - 1)| :=
          abs_integral_le_integral_abs
    _ ≤ ∫ w : Vec d in fundamentalCube d, (periodicHeatReal d 1 (z - w) - c) * M := by
          refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => abs_nonneg _)
            hint_ker (Filter.Eventually.of_forall fun w => ?_)
          dsimp only
          rw [abs_mul, abs_of_nonneg (hker_nn w)]
          exact mul_le_mul_of_nonneg_left (hbound w) (hker_nn w)
    _ = (∫ w : Vec d in fundamentalCube d, (periodicHeatReal d 1 (z - w) - c)) * M :=
          integral_mul_const M _
    _ = (1 - c) * M := by
          rw [integral_sub hint_p1 hint_c_const, hint_p1_val, setIntegral_const, Measure.real_def,
            hvol1, ENNReal.toReal_one, one_smul]

/-- Iterated Doeblin contraction: for any `1 ≤ u` and `m : ℕ`,
`|periodicHeatReal d (u + m) z - 1| ≤ (1 - thetaDoeblinConst ^ d) ^ m * (thetaShortConst ^ d + 1)`. -/
lemma abs_periodicHeatReal_sub_one_pow {d : ℕ} {u : ℝ≥0} (hu : 1 ≤ u) :
    ∀ (m : ℕ) (z : Vec d),
      |periodicHeatReal d (u + (m : ℝ≥0)) z - 1| ≤
        (1 - thetaDoeblinConst ^ d) ^ m * (thetaShortConst ^ d + 1)
  | 0, z => by
      simp only [Nat.cast_zero, add_zero, pow_zero, one_mul]
      have hle := periodicHeatReal_le_of_one_le hu z
      have hnn := periodicHeatReal_nonneg d u z
      rw [abs_le]
      constructor <;> linarith [pow_nonneg thetaShortConst_pos.le d]
  | m + 1, z => by
      have hpos : (u + (m : ℝ≥0)) ≠ 0 := by
        have : (1 : ℝ≥0) ≤ u + (m : ℝ≥0) := le_trans hu le_self_add
        exact (lt_of_lt_of_le zero_lt_one this).ne'
      have hadd : u + ((m + 1 : ℕ) : ℝ≥0) = 1 + (u + (m : ℝ≥0)) := by
        push_cast; ring
      rw [hadd]
      have hstep := abs_periodicHeatReal_sub_one_step hpos
        (abs_periodicHeatReal_sub_one_pow hu m) z
      calc
        |periodicHeatReal d (1 + (u + (m : ℝ≥0))) z - 1|
            ≤ (1 - thetaDoeblinConst ^ d) *
                ((1 - thetaDoeblinConst ^ d) ^ m * (thetaShortConst ^ d + 1)) := hstep
        _ = (1 - thetaDoeblinConst ^ d) ^ (m + 1) * (thetaShortConst ^ d + 1) := by
              rw [pow_succ']; ring

/-- Explicit dimension-dependent constant `C_d` for Eq. (1) of the auxiliary estimates. -/
def torusHeatConst (d : ℕ) : ℝ :=
  if d = 0 then 2
  else
    let c := thetaDoeblinConst ^ d
    let B := thetaShortConst ^ d + 1
    let α := -Real.log (1 - c)
    max B (B * ((1 - c)⁻¹) ^ 2 * ((d.factorial : ℝ) / α ^ d))

lemma torusHeatConst_pos (d : ℕ) : 0 < torusHeatConst d := by
  unfold torusHeatConst
  split_ifs with hd
  · norm_num
  · have hB : 0 < thetaShortConst ^ d + 1 := by linarith [pow_pos thetaShortConst_pos d]
    exact lt_of_lt_of_le hB (le_max_left _ _)

/-- Eq. (1) pointwise bound on the unit torus for ALL `t > 0` and ALL `z : Vec d`. -/
theorem abs_periodicHeatReal_sub_one_le {d : ℕ} {t : ℝ≥0} (ht : t ≠ 0) (z : Vec d) :
    |periodicHeatReal d t z - 1| ≤ torusHeatConst d * (t : ℝ) ^ (-(d : ℝ) / 2) := by
  by_cases hd0 : d = 0
  · subst hd0
    simp only [periodicHeatReal, Finset.univ_eq_empty, Finset.prod_empty, sub_self, abs_zero]
    exact mul_nonneg (torusHeatConst_pos 0).le (Real.rpow_nonneg (NNReal.coe_nonneg t) _)
  · have ht_pos : (0 : ℝ) < (t : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr ht)
    let c : ℝ := thetaDoeblinConst ^ d
    let B : ℝ := thetaShortConst ^ d + 1
    let α : ℝ := -Real.log (1 - c)
    have hc0 : 0 < c := pow_pos thetaDoeblinConst_pos d
    have hc1 : c < 1 := pow_lt_one₀ thetaDoeblinConst_pos.le thetaDoeblinConst_lt_one hd0
    have h1c_pos : 0 < 1 - c := sub_pos.mpr hc1
    have h1c_lt1 : 1 - c < 1 := by linarith
    have hα_pos : 0 < α := neg_pos.mpr (Real.log_neg h1c_pos h1c_lt1)
    have hB_pos : 0 < B := by dsimp only [B]; linarith [pow_pos thetaShortConst_pos d]
    have hC_def : torusHeatConst d =
        max B (B * ((1 - c)⁻¹) ^ 2 * ((d.factorial : ℝ) / α ^ d)) := by
      unfold torusHeatConst; exact if_neg hd0
    by_cases ht1 : t ≤ 1
    · have hle := periodicHeatReal_le_of_le_one ht ht1 z
      have hnn := periodicHeatReal_nonneg d t z
      have hrpow_ge1 : 1 ≤ (t : ℝ) ^ (-(d : ℝ) / 2) := by
        have ht1' : (t : ℝ) ≤ 1 := ht1
        have hexp : -(d : ℝ) / 2 ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg d)) (by norm_num)
        calc
          (1 : ℝ) = (1 : ℝ) ^ (-(d : ℝ) / 2) := (Real.one_rpow _).symm
          _ ≤ (t : ℝ) ^ (-(d : ℝ) / 2) :=
            Real.rpow_le_rpow_of_nonpos ht_pos ht1' hexp
      have habs : |periodicHeatReal d t z - 1| ≤
          thetaShortConst ^ d * (t : ℝ) ^ (-(d : ℝ) / 2) + 1 := by
        rw [abs_le]
        constructor <;> linarith [pow_nonneg thetaShortConst_pos.le d]
      calc
        |periodicHeatReal d t z - 1|
            ≤ thetaShortConst ^ d * (t : ℝ) ^ (-(d : ℝ) / 2) + 1 := habs
        _ ≤ thetaShortConst ^ d * (t : ℝ) ^ (-(d : ℝ) / 2) + (t : ℝ) ^ (-(d : ℝ) / 2) := by
              linarith
        _ = B * (t : ℝ) ^ (-(d : ℝ) / 2) := by dsimp only [B]; ring
        _ ≤ torusHeatConst d * (t : ℝ) ^ (-(d : ℝ) / 2) := by
              rw [hC_def]
              exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    · have ht_gt1 : (1 : ℝ≥0) < t := lt_of_not_ge ht1
      have ht_ge1 : (1 : ℝ) ≤ (t : ℝ) := ht_gt1.le
      let m : ℕ := Nat.floor (t : ℝ) - 1
      have hfl_ge1 : 1 ≤ Nat.floor (t : ℝ) :=
        Nat.le_floor (show ((1 : ℕ) : ℝ) ≤ (t : ℝ) by simpa using ht_ge1)
      have hm_cast : (m : ℝ) + 1 = (Nat.floor (t : ℝ) : ℝ) := by
        dsimp only [m]
        exact_mod_cast Nat.sub_add_cancel hfl_ge1
      have hm_le : (m : ℝ) + 1 ≤ (t : ℝ) := by
        rw [hm_cast]
        exact Nat.floor_le ht_pos.le
      have ht_lt_m2 : (t : ℝ) < (m : ℝ) + 2 := by
        linarith [Nat.lt_floor_add_one (t : ℝ)]
      let u : ℝ≥0 := t - (m : ℝ≥0)
      have hu1 : (1 : ℝ≥0) ≤ u := by
        change (1 : ℝ) ≤ (u : ℝ)
        have hmt : (m : ℝ≥0) ≤ t := by
          change (m : ℝ) ≤ (t : ℝ); linarith
        rw [NNReal.coe_sub hmt, NNReal.coe_natCast]
        linarith
      have hut : u + (m : ℝ≥0) = t := tsub_add_cancel_of_le (by change (m : ℝ) ≤ (t : ℝ); linarith)
      have hpow := abs_periodicHeatReal_sub_one_pow (d := d) hu1 m z
      rw [hut] at hpow
      have h1c_pow : (1 - c) ^ m ≤ ((1 - c)⁻¹) ^ 2 * Real.exp (-α * (t : ℝ)) := by
        have hpow_eq : (1 - c) ^ m = Real.exp (-α * (m : ℝ)) := by
          rw [← Real.exp_log h1c_pos, ← Real.exp_natCast_mul]
          congr 1; dsimp only [α]; ring
        have hinv_eq : ((1 - c)⁻¹) ^ 2 = Real.exp (2 * α) := by
          have h1 : (1 - c)⁻¹ = Real.exp α := by
            dsimp only [α]
            rw [Real.exp_neg, Real.exp_log h1c_pos]
          rw [h1, ← Real.exp_natCast_mul]
          norm_num
        rw [hpow_eq, hinv_eq, ← Real.exp_add, Real.exp_le_exp]
        nlinarith
      have hexp_bound : Real.exp (-α * (t : ℝ)) ≤
          ((d.factorial : ℝ) / α ^ d) * (t : ℝ) ^ (-(d : ℝ) / 2) := by
        have hfact : (α * (t : ℝ)) ^ d / (d.factorial : ℝ) ≤ Real.exp (α * (t : ℝ)) :=
          Real.pow_div_factorial_le_exp (x := α * (t : ℝ)) (mul_nonneg hα_pos.le ht_pos.le) d
        have hexp_pos : 0 < Real.exp (α * (t : ℝ)) := Real.exp_pos _
        have hfact_pos : (0 : ℝ) < (d.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos d)
        have hat_pos : 0 < (α * (t : ℝ)) ^ d := pow_pos (mul_pos hα_pos ht_pos) d
        have hstep1 : Real.exp (-α * (t : ℝ)) ≤ (d.factorial : ℝ) / (α * (t : ℝ)) ^ d := by
          rw [neg_mul, Real.exp_neg, le_div_iff₀ hat_pos]
          have hmul := mul_le_mul_of_nonneg_left hfact (inv_nonneg.mpr hexp_pos.le)
          rw [inv_mul_cancel₀ hexp_pos.ne'] at hmul
          have h1 : (Real.exp (α * (t : ℝ)))⁻¹ * ((α * (t : ℝ)) ^ d / (d.factorial : ℝ)) *
              (d.factorial : ℝ) ≤ 1 * (d.factorial : ℝ) :=
            mul_le_mul_of_nonneg_right hmul hfact_pos.le
          have h2 : (Real.exp (α * (t : ℝ)))⁻¹ * ((α * (t : ℝ)) ^ d / (d.factorial : ℝ)) *
              (d.factorial : ℝ) = (Real.exp (α * (t : ℝ)))⁻¹ * (α * (t : ℝ)) ^ d := by
            field_simp [hfact_pos.ne']
          linarith
        have ht_rpow : ((t : ℝ) ^ d)⁻¹ ≤ (t : ℝ) ^ (-(d : ℝ) / 2) := by
          rw [← Real.rpow_natCast (t : ℝ) d, ← Real.rpow_neg ht_pos.le]
          refine Real.rpow_le_rpow_of_exponent_le ht_ge1 ?_
          have hd_nn : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
          linarith
        calc
          Real.exp (-α * (t : ℝ))
              ≤ (d.factorial : ℝ) / (α * (t : ℝ)) ^ d := hstep1
          _ = ((d.factorial : ℝ) / α ^ d) * ((t : ℝ) ^ d)⁻¹ := by
                rw [mul_pow, div_mul_eq_div_div, div_eq_mul_inv]
          _ ≤ ((d.factorial : ℝ) / α ^ d) * (t : ℝ) ^ (-(d : ℝ) / 2) :=
                mul_le_mul_of_nonneg_left ht_rpow (by positivity)
      calc
        |periodicHeatReal d t z - 1|
            ≤ (1 - c) ^ m * B := hpow
        _ ≤ (((1 - c)⁻¹) ^ 2 * Real.exp (-α * (t : ℝ))) * B :=
              mul_le_mul_of_nonneg_right h1c_pow hB_pos.le
        _ ≤ (((1 - c)⁻¹) ^ 2 * (((d.factorial : ℝ) / α ^ d) * (t : ℝ) ^ (-(d : ℝ) / 2))) * B := by
              refine mul_le_mul_of_nonneg_right ?_ hB_pos.le
              exact mul_le_mul_of_nonneg_left hexp_bound (by positivity)
        _ = (B * ((1 - c)⁻¹) ^ 2 * ((d.factorial : ℝ) / α ^ d)) * (t : ℝ) ^ (-(d : ℝ) / 2) := by
              ring
        _ ≤ torusHeatConst d * (t : ℝ) ^ (-(d : ℝ) / 2) := by
              rw [hC_def]
              exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

/-- Eq. (1) `L^1` bound on the unit torus: `∫_{[0, 1)^d} |p_t(y - x) - 1| dy ≤ 2`. -/
theorem integral_abs_periodicHeatReal_sub_one_le {d : ℕ} {t : ℝ≥0} (ht : t ≠ 0) (x : Vec d) :
    ∫ y : Vec d in fundamentalCube d, |periodicHeatReal d t (y - x) - 1| ≤ 2 := by
  have hint_p := integrableOn_periodicHeatReal ht x
  have hvol1 : (volume : Measure (Vec d)) (fundamentalCube d) = 1 := volume_fundamentalCube d
  have hint_one : IntegrableOn (fun _ : Vec d => (1 : ℝ)) (fundamentalCube d) :=
    integrableOn_const (by rw [hvol1]; exact ENNReal.one_ne_top)
  calc
    ∫ y : Vec d in fundamentalCube d, |periodicHeatReal d t (y - x) - 1|
        ≤ ∫ y : Vec d in fundamentalCube d, (periodicHeatReal d t (y - x) + 1) := by
          refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => abs_nonneg _)
            (hint_p.add hint_one) (Filter.Eventually.of_forall fun y => ?_)
          have hnn := periodicHeatReal_nonneg d t (y - x)
          rw [abs_le]
          constructor <;> linarith
    _ = (∫ y : Vec d in fundamentalCube d, periodicHeatReal d t (y - x)) +
          ∫ _y : Vec d in fundamentalCube d, (1 : ℝ) := integral_add hint_p hint_one
    _ = 1 + 1 := by
          rw [integral_periodicHeatReal_eq_one ht x, setIntegral_const, Measure.real_def, hvol1,
            ENNReal.toReal_one, one_smul]
    _ = 2 := by norm_num

/-- The torus fundamental cube `[0, L)^d` of side `L`. -/
def torusCube (d : ℕ) (L : ℝ) : Set (Vec d) :=
  {x | ∀ j, 0 ≤ x j ∧ x j < L}

lemma torusCube_eq_smul_fundamentalCube {d : ℕ} {L : ℝ} (hL : 0 < L) :
    torusCube d L = L • fundamentalCube d := by
  ext y
  rw [Set.mem_smul_set_iff_inv_smul_mem₀ hL.ne']
  simp only [torusCube, fundamentalCube, Set.mem_ofPred_eq, Pi.smul_apply, smul_eq_mul]
  constructor
  · intro hy j
    have ⟨h0, h1⟩ := hy j
    exact ⟨mul_nonneg (inv_nonneg.mpr hL.le) h0, by rw [inv_mul_lt_iff₀ hL, mul_one]; exact h1⟩
  · intro hy j
    have ⟨h0, h1⟩ := hy j
    exact ⟨nonneg_of_mul_nonneg_right h0 (inv_pos.mpr hL),
      by rwa [inv_mul_lt_iff₀ hL, mul_one] at h1⟩

lemma measurableSet_torusCube (d : ℕ) (L : ℝ) : MeasurableSet (torusCube d L) := by
  have heq : torusCube d L = Set.univ.pi (fun _ : Fin d => Set.Ico (0 : ℝ) L) := by
    ext x; simp [torusCube, Set.mem_Ico]
  rw [heq]
  exact MeasurableSet.univ_pi fun _ => measurableSet_Ico

lemma volume_torusCube {d : ℕ} {L : ℝ} (hL : 0 ≤ L) :
    (volume : Measure (Vec d)) (torusCube d L) = ENNReal.ofReal (L ^ d) := by
  have heq : torusCube d L = Set.univ.pi (fun _ : Fin d => Set.Ico (0 : ℝ) L) := by
    ext x; simp [torusCube, Set.mem_Ico]
  rw [heq, volume_pi, Measure.pi_pi]
  simp only [Real.volume_Ico, sub_zero, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [ENNReal.ofReal_pow hL]

/-- Periodized heat density on the torus of side `L > 0`. -/
def periodicHeatRealL (d : ℕ) (L : ℝ) (t : ℝ≥0) (z : Vec d) : ℝ :=
  L ^ (-(d : ℝ)) * periodicHeatReal d (t / Real.toNNReal (L ^ 2)) (L⁻¹ • z)

/-- Centered periodic heat kernel `H_t^L(z) = p_t^L(z) - L^(-d)` from the auxiliary estimates §1. -/
def centeredTorusHeat (d : ℕ) (L : ℝ) (t : ℝ≥0) (z : Vec d) : ℝ :=
  periodicHeatRealL d L t z - L ^ (-(d : ℝ))

/-- Eq. (1) pointwise bound on the `L`-torus: `|H_t^L(z)| ≤ C_d * t^(-d/2)`, UNIFORM in `L > 0`. -/
theorem abs_centeredTorusHeat_le {d : ℕ} {L : ℝ} (hL : 0 < L) {t : ℝ≥0} (ht : t ≠ 0) (z : Vec d) :
    |centeredTorusHeat d L t z| ≤ torusHeatConst d * (t : ℝ) ^ (-(d : ℝ) / 2) := by
  have ht_pos : (0 : ℝ) < (t : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr ht)
  let tL : ℝ≥0 := t / Real.toNNReal (L ^ 2)
  have htL_coe : (tL : ℝ) = (t : ℝ) / L ^ 2 := by
    simp [tL, Real.coe_toNNReal (L ^ 2) (sq_nonneg L)]
  have htL_ne : tL ≠ 0 := by
    intro h0
    have : (tL : ℝ) = 0 := congrArg NNReal.toReal h0
    rw [htL_coe] at this
    have hpos : 0 < (t : ℝ) / L ^ 2 := div_pos ht_pos (sq_pos_of_pos hL)
    linarith
  have hfactor : centeredTorusHeat d L t z =
      L ^ (-(d : ℝ)) * (periodicHeatReal d tL (L⁻¹ • z) - 1) := by
    unfold centeredTorusHeat periodicHeatRealL
    ring
  rw [hfactor, abs_mul, abs_of_nonneg (Real.rpow_nonneg hL.le _)]
  have hbound := abs_periodicHeatReal_sub_one_le htL_ne (L⁻¹ • z)
  have hcancel : L ^ (-(d : ℝ)) * ((t : ℝ) / L ^ 2) ^ (-(d : ℝ) / 2) =
      (t : ℝ) ^ (-(d : ℝ) / 2) := by
    rw [Real.div_rpow ht_pos.le (sq_nonneg L),
      ← Real.rpow_natCast L 2, ← Real.rpow_mul hL.le]
    have hexp : ((2 : ℕ) : ℝ) * (-(d : ℝ) / 2) = -(d : ℝ) := by norm_num; ring
    rw [hexp, mul_div_left_comm, div_self (Real.rpow_pos_of_pos hL _).ne', mul_one]
  calc
    L ^ (-(d : ℝ)) * |periodicHeatReal d tL (L⁻¹ • z) - 1|
        ≤ L ^ (-(d : ℝ)) * (torusHeatConst d * (tL : ℝ) ^ (-(d : ℝ) / 2)) :=
          mul_le_mul_of_nonneg_left hbound (Real.rpow_nonneg hL.le _)
    _ = torusHeatConst d * (L ^ (-(d : ℝ)) * ((t : ℝ) / L ^ 2) ^ (-(d : ℝ) / 2)) := by
          rw [htL_coe]; ring
    _ = torusHeatConst d * (t : ℝ) ^ (-(d : ℝ) / 2) := by rw [hcancel]

/-- Eq. (1) `L^1` bound on the `L`-torus: `∫_{[0, L)^d} |H_t^L(y - x)| dy ≤ 2`,
UNIFORM in `L > 0` and `t > 0`. -/
theorem integral_abs_centeredTorusHeat_le {d : ℕ} {L : ℝ} (hL : 0 < L)
    {t : ℝ≥0} (ht : t ≠ 0) (x : Vec d) :
    ∫ y : Vec d in torusCube d L, |centeredTorusHeat d L t (y - x)| ≤ 2 := by
  have ht_pos : (0 : ℝ) < (t : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr ht)
  let tL : ℝ≥0 := t / Real.toNNReal (L ^ 2)
  have htL_coe : (tL : ℝ) = (t : ℝ) / L ^ 2 := by
    simp [tL, Real.coe_toNNReal (L ^ 2) (sq_nonneg L)]
  have htL_ne : tL ≠ 0 := by
    intro h0
    have : (tL : ℝ) = 0 := congrArg NNReal.toReal h0
    rw [htL_coe] at this
    linarith [div_pos ht_pos (sq_pos_of_pos hL)]
  have hcomp := Measure.setIntegral_comp_smul_of_pos (μ := (volume : Measure (Vec d)))
    (fun y : Vec d => |centeredTorusHeat d L t (y - x)|) (fundamentalCube d) hL
  rw [← torusCube_eq_smul_fundamentalCube hL, Module.finrank_fin_fun ℝ, smul_eq_mul] at hcomp
  have hLd_pos : 0 < L ^ d := pow_pos hL d
  have hchange : ∫ y : Vec d in torusCube d L, |centeredTorusHeat d L t (y - x)| =
      L ^ d * ∫ u : Vec d in fundamentalCube d, |centeredTorusHeat d L t (L • u - x)| := by
    rw [hcomp, ← mul_assoc, mul_inv_cancel₀ hLd_pos.ne', one_mul]
  rw [hchange]
  have hpt : ∀ u : Vec d, |centeredTorusHeat d L t (L • u - x)| =
      L ^ (-(d : ℝ)) * |periodicHeatReal d tL (u - L⁻¹ • x) - 1| := by
    intro u
    unfold centeredTorusHeat periodicHeatRealL
    have hsub : L⁻¹ • (L • u - x) = u - L⁻¹ • x := by
      rw [smul_sub, inv_smul_smul₀ hL.ne']
    rw [hsub, show L ^ (-(d : ℝ)) * periodicHeatReal d tL (u - L⁻¹ • x) - L ^ (-(d : ℝ)) =
      L ^ (-(d : ℝ)) * (periodicHeatReal d tL (u - L⁻¹ • x) - 1) by ring,
      abs_mul, abs_of_nonneg (Real.rpow_nonneg hL.le _)]
  simp_rw [hpt]
  rw [integral_const_mul, ← mul_assoc]
  have hpow_cancel : L ^ d * L ^ (-(d : ℝ)) = 1 := by
    rw [← Real.rpow_natCast L d, ← Real.rpow_add hL, add_neg_cancel, Real.rpow_zero]
  rw [hpow_cancel, one_mul]
  exact integral_abs_periodicHeatReal_sub_one_le htL_ne (L⁻¹ • x)

/-- Eq. (2) spatial `min` bound on the `L`-torus for any bounded integrable test `F`. -/
theorem integral_abs_centeredTorusHeat_mul_le_min {d : ℕ} {L : ℝ} (hL : 0 < L)
    {t : ℝ≥0} (ht : t ≠ 0) {F : Vec d → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hF_int : IntegrableOn F (torusCube d L))
    (hFM : ∀ y ∈ torusCube d L, |F y| ≤ M) (x : Vec d) :
    ∫ y : Vec d in torusCube d L, |centeredTorusHeat d L t (y - x) * F y| ≤
      min (2 * M)
        (torusHeatConst d * (∫ y : Vec d in torusCube d L, |F y|) * (t : ℝ) ^ (-(d : ℝ) / 2)) := by
  have ht_pos : (0 : ℝ) < (t : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr ht)
  let tL : ℝ≥0 := t / Real.toNNReal (L ^ 2)
  have htL_coe : (tL : ℝ) = (t : ℝ) / L ^ 2 := by
    simp [tL, Real.coe_toNNReal (L ^ 2) (sq_nonneg L)]
  have htL_ne : tL ≠ 0 := by
    intro h0
    have : (tL : ℝ) = 0 := congrArg NNReal.toReal h0
    rw [htL_coe] at this
    linarith [div_pos ht_pos (sq_pos_of_pos hL)]
  have hH_int : IntegrableOn (fun y : Vec d => |centeredTorusHeat d L t (y - x)|)
      (torusCube d L) := by
    have hH_meas : Measurable (fun y : Vec d => |centeredTorusHeat d L t (y - x)|) := by
      unfold centeredTorusHeat periodicHeatRealL
      exact (measurable_const.mul
        ((measurable_periodicHeatReal htL_ne).comp
          ((measurable_const_smul L⁻¹).comp (measurable_id.sub measurable_const)))).sub
        measurable_const |>.abs
    have hconst_int : IntegrableOn (fun _ : Vec d => torusHeatConst d * (t : ℝ) ^ (-(d : ℝ) / 2))
        (torusCube d L) :=
      integrableOn_const (by rw [volume_torusCube hL.le]; exact ENNReal.ofReal_ne_top)
    refine Integrable.mono' hconst_int hH_meas.aestronglyMeasurable ?_
    refine Filter.Eventually.of_forall fun y => ?_
    rw [Real.norm_eq_abs, abs_abs]
    exact abs_centeredTorusHeat_le hL ht (y - x)
  refine le_min ?_ ?_
  · calc
      ∫ y : Vec d in torusCube d L, |centeredTorusHeat d L t (y - x) * F y|
          ≤ ∫ y : Vec d in torusCube d L, |centeredTorusHeat d L t (y - x)| * M := by
            refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => abs_nonneg _)
              (hH_int.mul_const M) ?_
            filter_upwards [ae_restrict_mem (measurableSet_torusCube d L)] with y hy
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_left (hFM y hy) (abs_nonneg _)
      _ = (∫ y : Vec d in torusCube d L, |centeredTorusHeat d L t (y - x)|) * M :=
            integral_mul_const M _
      _ ≤ 2 * M := mul_le_mul_of_nonneg_right (integral_abs_centeredTorusHeat_le hL ht x) hM
  · let K : ℝ := torusHeatConst d * (t : ℝ) ^ (-(d : ℝ) / 2)
    calc
      ∫ y : Vec d in torusCube d L, |centeredTorusHeat d L t (y - x) * F y|
          ≤ ∫ y : Vec d in torusCube d L, K * |F y| := by
            refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => abs_nonneg _)
              (hF_int.abs.const_mul K) (Filter.Eventually.of_forall fun y => ?_)
            dsimp only
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_right (abs_centeredTorusHeat_le hL ht (y - x)) (abs_nonneg _)
      _ = K * ∫ y : Vec d in torusCube d L, |F y| := integral_const_mul K _
      _ = torusHeatConst d * (∫ y : Vec d in torusCube d L, |F y|) * (t : ℝ) ^ (-(d : ℝ) / 2) := by
            dsimp only [K]; ring

/-- Eq. (2) centered-indicator bound on the `L`-torus: for `A ⊆ [0, L)^d` with
`volume A ≤ ENNReal.ofReal (C * r^d)` and `F = 1_A - |A| / L^d`,
`∫_{[0,L)^d} |H_t^L(y - x) F(y)| dy ≤ 2 * min 1 (torusHeatConst d * C * r^d * t^(-d/2))`. -/
theorem integral_abs_centeredTorusHeat_indicator_le {d : ℕ} {L : ℝ} (hL : 0 < L)
    {t : ℝ≥0} (ht : t ≠ 0) {A : Set (Vec d)} (hA : MeasurableSet A) (hA_sub : A ⊆ torusCube d L)
    {C r : ℝ} (hC : 0 ≤ C) (hr : 0 ≤ r) (hvol : volume A ≤ ENNReal.ofReal (C * r ^ d))
    (x : Vec d) :
    ∫ y : Vec d in torusCube d L,
        |centeredTorusHeat d L t (y - x) *
          (A.indicator (1 : Vec d → ℝ) y - (volume A).toReal / L ^ d)| ≤
      2 * min 1 (torusHeatConst d * C * r ^ d * (t : ℝ) ^ (-(d : ℝ) / 2)) := by
  let pA : ℝ := (volume A).toReal / L ^ d
  have hLd_pos : 0 < L ^ d := pow_pos hL d
  have hvol_le_L : volume A ≤ ENNReal.ofReal (L ^ d) := by
    rw [← volume_torusCube hL.le]
    exact measure_mono hA_sub
  have hvol_ne_top : volume A ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hvol_le_L
  have hvol_toReal_le_L : (volume A).toReal ≤ L ^ d := by
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hvol_le_L
    rwa [ENNReal.toReal_ofReal hLd_pos.le] at this
  have hvol_toReal_le_Cr : (volume A).toReal ≤ C * r ^ d := by
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hvol
    rwa [ENNReal.toReal_ofReal (by positivity)] at this
  have hpA0 : 0 ≤ pA := div_nonneg ENNReal.toReal_nonneg hLd_pos.le
  have hpA1 : pA ≤ 1 := (div_le_one hLd_pos).mpr hvol_toReal_le_L
  have hFM : ∀ y ∈ torusCube d L, |A.indicator (1 : Vec d → ℝ) y - pA| ≤ 1 := by
    intro y _
    by_cases hy : y ∈ A
    · rw [Set.indicator_of_mem hy, Pi.one_apply, abs_le]
      constructor <;> linarith
    · rw [Set.indicator_of_notMem hy, zero_sub, abs_neg, abs_of_nonneg hpA0]
      exact hpA1
  have hF_int : IntegrableOn (fun y : Vec d => A.indicator (1 : Vec d → ℝ) y - pA)
      (torusCube d L) := by
    have hind_int : IntegrableOn (A.indicator (1 : Vec d → ℝ)) (torusCube d L) := by
      have h1 : Integrable (A.indicator (1 : Vec d → ℝ)) :=
        (integrableOn_const hvol_ne_top).integrable_indicator hA
      exact h1.integrableOn
    exact hind_int.sub (integrableOn_const (by rw [volume_torusCube hL.le]; exact ENNReal.ofReal_ne_top))
  have hL1 : ∫ y : Vec d in torusCube d L, |A.indicator (1 : Vec d → ℝ) y - pA| ≤
      2 * (C * r ^ d) := by
    have hind_int : IntegrableOn (A.indicator (1 : Vec d → ℝ)) (torusCube d L) :=
      ((integrableOn_const hvol_ne_top).integrable_indicator hA).integrableOn
    have hpA_int : IntegrableOn (fun _ : Vec d => pA) (torusCube d L) :=
      integrableOn_const (by rw [volume_torusCube hL.le]; exact ENNReal.ofReal_ne_top)
    calc
      ∫ y : Vec d in torusCube d L, |A.indicator (1 : Vec d → ℝ) y - pA|
          ≤ ∫ y : Vec d in torusCube d L, (A.indicator (1 : Vec d → ℝ) y + pA) := by
            refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => abs_nonneg _)
              (hind_int.add hpA_int) (Filter.Eventually.of_forall fun y => ?_)
            have h1 : 0 ≤ A.indicator (1 : Vec d → ℝ) y := by
              by_cases hy : y ∈ A <;> simp [hy]
            rw [abs_le]
            constructor <;> linarith
      _ = (∫ y : Vec d in torusCube d L, A.indicator (1 : Vec d → ℝ) y) +
            ∫ _y : Vec d in torusCube d L, pA := integral_add hind_int hpA_int
      _ = (volume A).toReal + (volume A).toReal := by
            have h1 : ∫ y : Vec d in torusCube d L, A.indicator (1 : Vec d → ℝ) y =
                (volume A).toReal := by
              rw [integral_indicator hA, Measure.restrict_restrict hA,
                Set.inter_eq_left.mpr hA_sub]
              change ∫ _y : Vec d in A, (1 : ℝ) = (volume A).toReal
              rw [setIntegral_const, Measure.real_def, smul_eq_mul, mul_one]
            have h2 : ∫ _y : Vec d in torusCube d L, pA = (volume A).toReal := by
              rw [setIntegral_const, Measure.real_def, volume_torusCube hL.le,
                ENNReal.toReal_ofReal hLd_pos.le, smul_eq_mul]
              dsimp only [pA]
              field_simp [hLd_pos.ne']
            rw [h1, h2]
      _ ≤ 2 * (C * r ^ d) := by linarith
  have hmin := integral_abs_centeredTorusHeat_mul_le_min hL ht zero_le_one hF_int hFM x
  have hstep : min (2 * 1)
      (torusHeatConst d * (∫ y : Vec d in torusCube d L, |A.indicator (1 : Vec d → ℝ) y - pA|) *
        (t : ℝ) ^ (-(d : ℝ) / 2)) ≤
      2 * min 1 (torusHeatConst d * C * r ^ d * (t : ℝ) ^ (-(d : ℝ) / 2)) := by
    rw [mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2)]
    refine min_le_min le_rfl ?_
    have hCpos := torusHeatConst_pos d
    have hmul : torusHeatConst d *
        (∫ y : Vec d in torusCube d L, |A.indicator (1 : Vec d → ℝ) y - pA|) *
          (t : ℝ) ^ (-(d : ℝ) / 2) ≤
        torusHeatConst d * (2 * (C * r ^ d)) * (t : ℝ) ^ (-(d : ℝ) / 2) := by
      gcongr
    linarith
  exact hmin.trans hstep

/-- Complete Eq. (2) `O(r^2)` time integral for the centered `L`-torus heat kernel majorant
in dimension `d > 2`, UNIFORM in `L > 0`. -/
theorem integral_torus_min_bound_le {d : ℕ} (hd : 2 < d) {C r : ℝ} (hC : 0 ≤ C) (hr : 0 < r) :
    ∫ t : ℝ in Set.Ioi (0 : ℝ),
        2 * min 1 (torusHeatConst d * C * r ^ d * t ^ (-(d : ℝ) / 2)) ≤
      2 * (1 + 2 * (torusHeatConst d * C) / ((d : ℝ) - 2)) * r ^ 2 := by
  rw [MeasureTheory.integral_const_mul]
  have hK : 0 ≤ torusHeatConst d * C := mul_nonneg (torusHeatConst_pos d).le hC
  have h := integral_min_one_rpow_le hd hK hr
  conv_rhs => rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 2)

end

end SharpTorus

