module

public import Torus.BinomialChain
public import Torus.Compat

@[expose] public section

/-! Adding independent paths gives the binomially weighted composition
sum. Integrability is propagated together with the value of each moment. -/

namespace SharpTorus
open MeasureTheory ProbabilityTheory Filter
noncomputable section

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {J : ℕ → ℝ} {p : ℝ} {X : ℕ → Ω → ℝ}

theorem independent_chain_moment (hi : iIndepFun X P) (hm : ∀ i, AEMeasurable (X i) P)
    (hx : ∀ i k, Integrable (fun ω ↦ X i ω ^ (k+1)) P ∧
        (∫ ω, X i ω ^ (k+1) ∂P) = ((k+1).factorial : ℝ) * (p * J k))
    (m k : ℕ) :
    Integrable (fun ω ↦ ((∑ i ∈ Finset.range m, X i) ω)^k) P ∧
      (∫ ω, ((∑ i ∈ Finset.range m, X i) ω)^k ∂P) = (k.factorial : ℝ) * finiteChain J p m k := by
  induction m generalizing k with
  | zero =>
    cases k <;> simp [finiteChain_zero]
  | succ m ih =>
    let S := ∑ i ∈ Finset.range m, X i
    have hh : IndepFun (X m) S P :=
      (hi.indepFun_finsetSum_of_notMem₀ hm (Finset.notMem_range_self (n := m))).symm
    let B (j : ℕ) (ω : Ω) := (X m ω) ^ (j+1) * (S ω) ^ (k-1-j) * (k.choose (j+1) : ℝ)
    have ht (j : ℕ) (hj : j ∈ Finset.range k) : Integrable (B j) P ∧
        (∫ ω, B j ω ∂P) = (k.factorial : ℝ) * ((p * J j) * finiteChain J p m (k-1-j)) := by
      have hxy : IndepFun (fun ω ↦ X m ω ^ (j+1)) (fun ω ↦ S ω ^ (k-1-j)) P :=
        hh.comp (φ := fun x ↦ x^(j+1)) (ψ := fun x ↦ x^(k-1-j))
          (measurable_id.pow_const _) (measurable_id.pow_const _)
      obtain ⟨hu,hu'⟩ := hx m j
      obtain ⟨hv,hv'⟩ := ih (k-1-j)
      refine ⟨(hxy.integrable_mul hu hv).mul_const _, ?_⟩
      have hfac : (k.choose (j+1) : ℝ) * (j+1).factorial * (k-1-j).factorial = k.factorial := by
        rw [show k-1-j = k-(j+1) by omega]
        exact_mod_cast Nat.choose_mul_factorial_mul_factorial (Finset.mem_range.mp hj : j+1 ≤ k)
      unfold B S at *
      rw [integral_mul_const, hxy.integral_fun_mul_eq_mul_integral hu.aestronglyMeasurable
        hv.aestronglyMeasurable, hu', hv', ← hfac]
      ring
    have he (ω : Ω) : ((∑ i ∈ Finset.range (m+1), X i) ω)^k =
        (∑ j ∈ Finset.range k, B j ω) + (S ω)^k := by
      rw [Finset.sum_range_succ, Pi.add_apply, add_comm, add_pow, Finset.sum_range_succ']
      simp only [B, S, Nat.choose_zero_right,Nat.cast_one,mul_one,pow_zero,one_mul,
        Nat.sub_zero]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [show k-(j+1) = k-1-j by omega]
    simp_rw [he]
    have hiB := fun j hj ↦ (ht j hj).1
    have hiS := integrable_finsetSum (Finset.range k) hiB
    refine ⟨hiS.add (ih k).1, ?_⟩
    unfold S
    rw [integral_add hiS (ih k).1, integral_finsetSum _ hiB, (ih k).2, finiteChain_succ,
      mul_add, Finset.mul_sum]
    exact congrArg (· + _) (Finset.sum_congr rfl fun j hj ↦ (ht j hj).2)

end
end SharpTorus
