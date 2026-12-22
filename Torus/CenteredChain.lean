module

public import Torus.ChainMix
public import Torus.ChainBound
public import Torus.Compat

@[expose] public section

/-! Centering removes the linear term in the exponential moment formula.
All identities use just the coefficients through the requested degree. -/

namespace SharpTorus
open Finset MeasureTheory
noncomputable section

def linearChain (a : ℝ) (i : ℕ) := if i = 0 then a else 0

def centeredChain (J : ℕ → ℝ) := J + linearChain (-J 0)

theorem centeredChain_zero (J : ℕ → ℝ) : centeredChain J 0 = 0 := by
  simp [centeredChain,linearChain]

theorem centeredChain_succ (J : ℕ → ℝ) (k : ℕ) : centeredChain J (k+1) = J (k+1) := by
  simp [centeredChain,linearChain]

theorem chainCoeff_linear (a : ℝ) (b k : ℕ) :
    chainCoeff (linearChain a) b k = if b = k then a^b else 0 := by
  induction b generalizing k with
  | zero => simp [chainCoeff,eq_comm]
  | succ b ih =>
    cases k with
    | zero => simp [chainCoeff]
    | succ k =>
      rw [chainCoeff, sum_eq_single_of_mem 0 (mem_range.mpr (Nat.succ_pos k))]
      · simp [linearChain,ih,pow_succ',mul_ite]
      · intro i _ hi
        simp [linearChain,hi]

theorem chainMoment_linear (a : ℝ) (k : ℕ) : chainMoment (linearChain a) k = a^k := by
  rw [chainMoment,sum_eq_single_of_mem k (mem_range.mpr (Nat.lt_succ_self k)),
    chainCoeff_linear,if_pos rfl,mul_div_cancel₀ _ (by positivity)]
  intro i _ hi
  rw [chainCoeff_linear,if_neg hi,zero_div]

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {f : X → ℝ} {J : ℕ → ℝ}

theorem shift_chain_moments (h : ∀ i, Integrable (fun x ↦ f x ^ i) μ ∧
    (∫ x, f x ^ i ∂μ) = chainMoment J i) (a : ℝ) (k : ℕ) :
    Integrable (fun x ↦ (f x + a) ^ k) μ ∧
      (∫ x, (f x + a) ^ k ∂μ) = chainMoment (J + linearChain a) k := by
  let T (i : ℕ) (x : X) := f x ^ i * a ^ (k-i) * (k.choose i : ℝ)
  have he (x : X) : (f x + a) ^ k = ∑ i ∈ range (k+1), T i x := by rw [add_pow]
  have hi (i) (_ : i ∈ range (k+1)) : Integrable (T i) μ :=
    ((h i).1.mul_const _).mul_const _
  simp_rw [he]
  refine ⟨integrable_finsetSum _ hi,?_⟩
  rw [integral_finsetSum _ hi,chainMoment_add]
  refine sum_congr rfl fun i _ ↦ ?_
  unfold T
  rw [integral_mul_const,integral_mul_const,(h i).2,chainMoment_linear]
  ring

theorem centered_chain_moments (h : ∀ i, Integrable (fun x ↦ f x ^ i) μ ∧
    (∫ x, f x ^ i ∂μ) = chainMoment J i) (k : ℕ) :
    Integrable (fun x ↦ (f x - J 0) ^ k) μ ∧
      (∫ x, (f x - J 0) ^ k ∂μ) = chainMoment (centeredChain J) k :=
  shift_chain_moments h (-J 0) k

end
end SharpTorus
