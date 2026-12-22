module

public import Torus.ChainCoeff
public import Torus.Compat

@[expose] public section

/-! Factorial bounds for the candidate moments, with the same coefficient
recursion used for the finite-path and periodic expansions. -/

namespace SharpTorus
open MeasureTheory OMA.S_arxiv_2307_10325
open scoped ENNReal
noncomputable section

variable {J : ℕ → ℝ} {C : ℝ} {d : ℕ} {V : Vec d → ℝ≥0∞}

theorem chainCoeff_nonneg (hj : ∀ j, 0 ≤ J j) (b k : ℕ) : 0 ≤ chainCoeff J b k := by
  induction b generalizing k with
  | zero => rw [chainCoeff]; split <;> simp
  | succ b ih =>
    rw [chainCoeff]
    exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (hj j) (ih _)

theorem chain_sum_bound (hc : 0 ≤ C) (k : ℕ) :
    (∑ j ∈ Finset.range k, C^(j+1) * (2*C)^(k-1-j)) ≤ (2*C)^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ', Nat.add_sub_cancel, Nat.sub_zero, zero_add, pow_one]
    have he (j : ℕ) : C^(j+1+1) * (2*C)^(k-(j+1)) =
        C * (C^(j+1) * (2*C)^(k-1-j)) := by
      rw [pow_succ' C (j+1), show k-(j+1) = k-1-j by omega, mul_assoc]
    simp_rw [he]
    rw [← Finset.mul_sum, pow_succ (2*C) k]
    linarith [mul_le_mul_of_nonneg_left ih hc]

theorem chainCoeff_le (hj : ∀ j, 0 ≤ J j) (hc : 0 ≤ C) (hh : ∀ j, J j ≤ C^(j+1))
    (b k : ℕ) : chainCoeff J b k ≤ (2*C)^k := by
  induction b generalizing k with
  | zero =>
    rw [chainCoeff]
    split
    · subst k; simp
    · positivity
  | succ b ih =>
    rw [chainCoeff]
    exact (Finset.sum_le_sum (s := Finset.range k) (fun j _ ↦
      mul_le_mul (hh j) (ih (k-1-j)) (chainCoeff_nonneg hj b _) (by positivity))).trans
      (chain_sum_bound hc k)

theorem chainMoment_le (hj : ∀ j, 0 ≤ J j) (hc : 0 ≤ C) (hh : ∀ j, J j ≤ C^(j+1))
    (k : ℕ) : chainMoment J k ≤ (k.factorial : ℝ) * (4*C)^k := by
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have he (b : ℕ) : chainCoeff J b k / (b.factorial : ℝ) ≤ (2*C)^k :=
    (div_le_self (chainCoeff_nonneg hj b k)
      (by exact_mod_cast Nat.factorial_pos b : (1 : ℝ) ≤ b.factorial)).trans
      (chainCoeff_le hj hc hh b k)
  apply (Finset.sum_le_sum (s := Finset.range (k+1)) (fun b _ ↦ he b)).trans
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_range, show 4*C = 2*(2*C) by ring, mul_pow 2 (2*C) k]
  have ht : k+1 ≤ 2^k := Nat.lt_two_pow_self
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast ht) (by positivity)

def realChain (V : Vec d → ℝ≥0∞) (j : ℕ) := (freeChain V j).toReal

theorem chainMoment_factorial_bound (hd : 3 ≤ d) (hv : Measurable V) {A : Set (Vec d)}
    (hA : MeasurableSet A) (ha : volume A ≠ ∞)
    {b : ℝ≥0∞} (hb : b ≠ ∞) (hV : ∀ x, V x ≤ b * A.indicator 1 x) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k, chainMoment (realChain V) k ≤ (k.factorial : ℝ) * C^k := by
  obtain ⟨C,hC,h⟩ := freeChain_geometric hd hv hA ha hb hV
  refine ⟨4*C.toReal, by positivity, chainMoment_le (fun _ ↦ ENNReal.toReal_nonneg)
    ENNReal.toReal_nonneg (fun j ↦ ?_)⟩
  simpa only [realChain, ENNReal.toReal_pow] using
    ENNReal.toReal_mono (ENNReal.pow_ne_top hC) (h j)

end
end SharpTorus
