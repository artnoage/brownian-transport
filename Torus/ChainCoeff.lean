module

public import Torus.FreeChain
public import Torus.Compat

@[expose] public section

/-! The ordered composition sum, indexed by number of blocks and total degree. -/

namespace SharpTorus
open scoped ENNReal
noncomputable section

def chainCoeff (J : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, k => if k = 0 then 1 else 0
  | b+1, k => ∑ j ∈ Finset.range k, J j * chainCoeff J b (k - 1 - j)

def chainMoment (J : ℕ → ℝ) (k : ℕ) :=
  (k.factorial : ℝ) * ∑ b ∈ Finset.range (k+1), chainCoeff J b k / (b.factorial : ℝ)

theorem chainCoeff_zero (J : ℕ → ℝ) {b k : ℕ} (h : k < b) : chainCoeff J b k = 0 := by
  induction b generalizing k with
  | zero => omega
  | succ b ih =>
    rw [chainCoeff]
    apply Finset.sum_eq_zero
    intro j hj
    have := Finset.mem_range.mp hj
    rw [ih (by omega : k - 1 - j < b), mul_zero]

end
end SharpTorus
