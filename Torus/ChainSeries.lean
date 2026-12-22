module

public import Torus.ChainBound
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.Algebra.BigOperators.NatAntidiagonal
public import Torus.Compat

@[expose] public section

/-! The Green composition coefficients multiply as a formal power
series. All equalities are at a finite degree and require no radius
of convergence. -/

namespace SharpTorus
open Finset PowerSeries
noncomputable section

def greenSeries (J : ℕ → ℝ) : PowerSeries ℝ := X * PowerSeries.mk J

def greenTerm (J : ℕ → ℝ) (i : ℕ) : PowerSeries ℝ :=
  C ((i.factorial : ℝ)⁻¹) * greenSeries J ^ i

def expSection (J : ℕ → ℝ) (n : ℕ) : PowerSeries ℝ :=
  ∑ i ∈ range (n+1), greenTerm J i

theorem coeff_greenSeries (J : ℕ → ℝ) (b k : ℕ) :
    coeff k (greenSeries J ^ b) = chainCoeff J b k := by
  induction b generalizing k with
  | zero => rw [pow_zero,coeff_one,chainCoeff]
  | succ b ih =>
    rw [pow_succ',show greenSeries J = X * PowerSeries.mk J from rfl, mul_assoc]
    cases k with
    | zero => simp [chainCoeff]
    | succ k =>
      rw [coeff_succ_X_mul, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      change (∑ i ∈ range (k+1), coeff i (PowerSeries.mk J) * coeff (k-i) (greenSeries J ^ b)) = _
      simp only [coeff_mk,ih,chainCoeff,Nat.add_sub_cancel]

theorem coeff_greenTerm (J : ℕ → ℝ) (i k : ℕ) :
    coeff k (greenTerm J i) = chainCoeff J i k / (i.factorial : ℝ) := by
  rw [greenTerm,coeff_C_mul,coeff_greenSeries,div_eq_inv_mul]

theorem coeff_expSection (J : ℕ → ℝ) {k n : ℕ} (h : k ≤ n) :
    (k.factorial : ℝ) * coeff k (expSection J n) = chainMoment J k := by
  simp only [expSection,map_sum,coeff_greenTerm,chainMoment]
  congr 1
  symm
  refine sum_subset (range_mono (Nat.succ_le_succ h)) ?_
  intro i _ hi
  rw [mem_range] at hi
  rw [chainCoeff_zero J (by omega : k < i),zero_div]

theorem greenSeries_add (J K : ℕ → ℝ) :
    greenSeries (J+K) = greenSeries J + greenSeries K := by
  have he : PowerSeries.mk (J+K) = PowerSeries.mk J + PowerSeries.mk K := by
    ext n
    rw [map_add,coeff_mk,coeff_mk,coeff_mk,Pi.add_apply]
  rw [greenSeries,he,mul_add]
  rfl

theorem choose_factorial_real {i n : ℕ} (hi : i ≤ n) :
    (n.choose i : ℝ) * i.factorial * (n-i).factorial = n.factorial := by
  exact_mod_cast Nat.choose_mul_factorial_mul_factorial hi

theorem greenTerm_add (J K : ℕ → ℝ) (n : ℕ) :
    greenTerm (J+K) n = ∑ i ∈ range (n+1), greenTerm J i * greenTerm K (n-i) := by
  rw [greenTerm,greenSeries_add,add_pow,mul_sum]
  refine sum_congr rfl fun i hi ↦ ?_
  have hi' : i ≤ n := Nat.le_of_lt_succ (mem_range.mp hi)
  have he : (n.factorial : ℝ)⁻¹ * n.choose i =
      (i.factorial : ℝ)⁻¹ * ((n-i).factorial : ℝ)⁻¹ := by
    have hh := choose_factorial_real hi'
    field_simp
    linarith
  have hm := congrArg (C (R := ℝ)) he
  rw [map_mul,map_mul,map_natCast] at hm
  unfold greenTerm
  calc
    _ = (C ((n.factorial : ℝ)⁻¹) * (n.choose i : PowerSeries ℝ)) *
        (greenSeries J ^ i * greenSeries K ^ (n-i)) := by ring
    _ = _ := by rw [hm]; ring

theorem green_triangle (f : ℕ → ℕ → ℝ) (n : ℕ) :
    (∑ t ∈ range (n+1), ∑ i ∈ range (t+1), f i (t-i)) =
      ∑ i ∈ range (n+1), ∑ j ∈ range (n-i+1), f i j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih, sum_range_succ (fun i ↦ f i (n+1-i)),
      sum_range_succ (fun i ↦ ∑ j ∈ range (n+1-i+1), f i j)]
    rw [← add_assoc,← sum_add_distrib]
    apply congrArg₂ (· + ·)
    · refine sum_congr rfl fun i hi ↦ ?_
      have := mem_range.mp hi
      rw [show n+1-i = n-i+1 by omega, ← sum_range_succ]
    · simp

end
end SharpTorus
