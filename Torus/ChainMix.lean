module

public import Torus.ChainSeries
public import Torus.Compat

@[expose] public section

/-! An additive limit of Green coefficients gives the binomial
convolution of the corresponding moments. -/

namespace SharpTorus
open Finset PowerSeries Filter
open scoped Topology
noncomputable section

theorem coeff_greenTerm_mul_zero (J K : ℕ → ℝ) {i j n : ℕ} (h : n < i+j) :
    coeff n (greenTerm J i * greenTerm K j) = 0 := by
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine sum_eq_zero fun k hk ↦ ?_
  have := mem_range.mp hk
  rw [coeff_greenTerm,coeff_greenTerm]
  rcases lt_or_ge k i with hi | hi
  · rw [chainCoeff_zero J hi,zero_div,zero_mul]
  · rw [chainCoeff_zero K (by omega : n-k < j),zero_div,mul_zero]

theorem coeff_expSection_add (J K : ℕ → ℝ) (n : ℕ) :
    coeff n (expSection (J+K) n) = coeff n (expSection J n * expSection K n) := by
  simp only [expSection,greenTerm_add,map_sum,sum_mul,mul_sum]
  rw [green_triangle (fun i j ↦ coeff n (greenTerm J i * greenTerm K j))]
  conv_rhs => rw [Finset.sum_comm]
  refine sum_congr rfl fun i _ ↦ sum_subset (range_mono (Nat.succ_le_succ (Nat.sub_le n i))) ?_
  intro j _ hj
  rw [mem_range] at hj
  exact coeff_greenTerm_mul_zero J K (by omega)

theorem chainMoment_add (J K : ℕ → ℝ) (n : ℕ) :
    chainMoment (J+K) n = ∑ i ∈ range (n+1), (n.choose i : ℝ) *
      chainMoment J i * chainMoment K (n-i) := by
  rw [← coeff_expSection (J+K) (le_refl n),coeff_expSection_add,coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,mul_sum]
  refine sum_congr rfl fun i hi ↦ ?_
  have hi' : i ≤ n := Nat.le_of_lt_succ (mem_range.mp hi)
  rw [← coeff_expSection J hi',← coeff_expSection K (Nat.sub_le n i),
      ← choose_factorial_real hi']
  ring

variable {ι : Type*} {l : Filter ι} {J K : ℕ → ℝ} {F : ι → ℕ → ℝ}

theorem tendsto_chainCoeff (h : ∀ i, Tendsto (fun z ↦ F z i) l (𝓝 (J i))) (b k : ℕ) :
    Tendsto (fun z ↦ chainCoeff (F z) b k) l (𝓝 (chainCoeff J b k)) := by
  induction b generalizing k with
  | zero =>
    simp only [chainCoeff]
    exact tendsto_const_nhds
  | succ b ih =>
    simp only [chainCoeff]
    exact tendsto_finsetSum _ fun i _ ↦ (h i).mul (ih _)

theorem tendsto_chainMoment (h : ∀ i, Tendsto (fun z ↦ F z i) l (𝓝 (J i))) (k : ℕ) :
    Tendsto (fun z ↦ chainMoment (F z) k) l (𝓝 (chainMoment J k)) := by
  exact (tendsto_finsetSum (range (k+1)) fun b _ ↦
    (tendsto_chainCoeff h b k).div_const (b.factorial : ℝ)).const_mul (k.factorial : ℝ)

theorem tendsto_chainMoment_add (h : ∀ i, Tendsto (fun z ↦ F z i) l (𝓝 (J i + K i))) (k : ℕ) :
    Tendsto (fun z ↦ chainMoment (F z) k) l
      (𝓝 (∑ i ∈ range (k+1), (k.choose i : ℝ) * chainMoment J i * chainMoment K (k-i))) := by
  rw [← chainMoment_add]
  exact tendsto_chainMoment (J := J+K) h k

end
end SharpTorus
