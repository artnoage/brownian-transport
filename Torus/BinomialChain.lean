module

public import Torus.ChainBound
public import Mathlib.Probability.Distributions.Poisson.PoissonLimitThm
public import Torus.Compat

@[expose] public section

/-! The coefficients for m independent observations whose normalized
positive moments are p times the free chains. -/

namespace SharpTorus
open MeasureTheory ProbabilityTheory Filter
open scoped Topology
noncomputable section

def finiteChain (J : ℕ → ℝ) (p : ℝ) (m k : ℕ) :=
  ∑ b ∈ Finset.range (m+1), (m.choose b : ℝ) * p^b * chainCoeff J b k

theorem finiteChain_zero (J : ℕ → ℝ) (p : ℝ) (k : ℕ) :
    finiteChain J p 0 k = if k = 0 then 1 else 0 := by
  simp [finiteChain, chainCoeff]

theorem pascal_sum (f : ℕ → ℝ) (m : ℕ) :
    (∑ b ∈ Finset.range (m+1+1), ((m+1).choose b : ℝ) * f b) =
      (∑ b ∈ Finset.range (m+1), (m.choose b : ℝ) * f (b+1)) +
      (∑ b ∈ Finset.range (m+1), (m.choose b : ℝ) * f b) := by
  have he : (∑ b ∈ Finset.range (m+1+1), (m.choose b : ℝ) * f b) =
      (∑ b ∈ Finset.range (m+1), (m.choose b : ℝ) * f b) := by
    rw [Finset.sum_range_succ, Nat.choose_eq_zero_of_lt (by omega : m < m+1)]
    simp
  rw [← he, Finset.sum_range_succ', Finset.sum_range_succ' (fun b ↦ (m.choose b : ℝ) * f b)]
  simp only [Nat.choose_succ_succ',Nat.cast_add,add_mul,Finset.sum_add_distrib,
    Nat.choose_zero_right,add_assoc]

theorem finiteChain_succ (J : ℕ → ℝ) (p : ℝ) (m k : ℕ) :
    finiteChain J p (m+1) k =
      (∑ j ∈ Finset.range k, (p * J j) * finiteChain J p m (k-1-j)) +
        finiteChain J p m k := by
  unfold finiteChain
  simp only [mul_assoc]
  rw [pascal_sum (fun b ↦ p^b * chainCoeff J b k) m]
  congr 1
  simp only [chainCoeff, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  ring

theorem tendsto_finiteChain (J : ℕ → ℝ) (k : ℕ) :
    Tendsto (fun n : ℕ ↦ (k.factorial : ℝ) * finiteChain J (n : ℝ)⁻¹ n k)
      atTop (𝓝 (chainMoment J k)) := by
  have h : Tendsto (fun n : ℕ ↦ (n : ℝ) * (n : ℝ)⁻¹) atTop (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact (mul_inv_cancel₀ (by positivity : (n : ℝ) ≠ 0)).symm
  have he : Tendsto (fun n : ℕ ↦ ∑ b ∈ Finset.range (k+1),
        (n.choose b : ℝ) * (n : ℝ)⁻¹ ^ b * chainCoeff J b k)
      atTop (𝓝 (∑ b ∈ Finset.range (k+1), chainCoeff J b k / (b.factorial : ℝ))) := by
    refine tendsto_finsetSum _ (fun b _ ↦ ?_)
    simpa only [one_pow,one_mul,div_eq_mul_inv,mul_comm (chainCoeff J b k)] using
      (tendsto_choose_mul_pow_atTop b h).mul_const (chainCoeff J b k)
  apply (he.const_mul (k.factorial : ℝ)).congr'
  filter_upwards [eventually_ge_atTop k] with n hn
  congr 1
  refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hn)) ?_
  intro b _ hb
  rw [Finset.mem_range] at hb
  rw [chainCoeff_zero J (by omega : k < b), mul_zero]

end
end SharpTorus
