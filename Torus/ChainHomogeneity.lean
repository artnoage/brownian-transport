module

public import Torus.CenteredBound
public import Torus.BallWindowLaw
public import Torus.Compat

@[expose] public section

/-! Scaling all the observations by a positive constant scales a Green
coefficient of index j by the (j+1)-st power. This permits rational
linear combinations in a moment formula proved for integer weights. -/

namespace SharpTorus
open Finset MeasureTheory OMA.S_arxiv_2307_10325
open scoped ENNReal
noncomputable section

variable {d : ℕ} {V : Vec d → ℝ≥0∞}

theorem chainTail_mul_const (hv : Measurable V) (b : ℝ≥0∞) (j : ℕ) (x : Vec d) :
    chainTail (fun y ↦ b * V y) j x = b^j * chainTail V j x := by
  induction j generalizing x with
  | zero => simp [chainTail]
  | succ j ih =>
    have he : (fun y ↦ b * V y * chainTail (fun z ↦ b * V z) j y) =
        fun y ↦ b^(j+1) * (V y * chainTail V j y) := by
      funext y
      rw [ih,pow_succ]
      ac_rfl
    simp only [chainTail,he]
    exact greenOp_mul (hv.mul (measurable_chainTail hv j)) _ x

theorem realChain_mul_const (hv : Measurable V) (b : ℝ≥0∞) (j : ℕ) :
    realChain (fun y ↦ b * V y) j = b.toReal^(j+1) * realChain V j := by
  have he : (fun y ↦ b * V y * chainTail (fun z ↦ b * V z) j y) =
      fun y ↦ b^(j+1) * (V y * chainTail V j y) := by
    funext y
    rw [chainTail_mul_const hv,pow_succ]
    ac_rfl
  have hi : freeChain (fun y ↦ b * V y) j = b^(j+1) * freeChain V j := by
    unfold freeChain
    rw [he]
    exact lintegral_const_mul _ (hv.mul (measurable_chainTail hv j))
  rw [realChain,hi,ENNReal.toReal_mul,ENNReal.toReal_pow]
  rfl

theorem chainCoeff_scaled (J : ℕ → ℝ) (a : ℝ) (b k : ℕ) :
    chainCoeff (fun i ↦ a^(i+1) * J i) b k = a^k * chainCoeff J b k := by
  induction b generalizing k with
  | zero =>
    by_cases h : k = 0 <;> simp [chainCoeff,h]
  | succ b ih =>
    rw [chainCoeff,chainCoeff,mul_sum]
    refine sum_congr rfl fun i hi ↦ ?_
    have hl := mem_range.mp hi
    rw [ih,mul_mul_mul_comm,← pow_add,show i+1+(k-1-i) = k by omega]

theorem chainMoment_scaled (J : ℕ → ℝ) (a : ℝ) (k : ℕ) :
    chainMoment (fun i ↦ a^(i+1) * J i) k = a^k * chainMoment J k := by
  simp only [chainMoment,chainCoeff_scaled,mul_div_assoc,← mul_sum]
  ring

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {f : X → ℝ}

theorem scaled_chain_moments (hv : Measurable V)
    (h : ∀ i, Integrable (fun x ↦ f x ^ i) μ ∧ (∫ x, f x ^ i ∂μ) = chainMoment (realChain V) i)
    (b : ℝ≥0∞) (k : ℕ) :
    Integrable (fun x ↦ (b.toReal * f x)^k) μ ∧
      (∫ x, (b.toReal * f x)^k ∂μ) = chainMoment (realChain (fun y ↦ b * V y)) k := by
  have he : realChain (fun y ↦ b * V y) = fun i ↦ b.toReal^(i+1) * realChain V i :=
    funext (realChain_mul_const hv b)
  simp_rw [mul_pow,he,chainMoment_scaled]
  exact ⟨(h k).1.const_mul _, by rw [integral_const_mul,(h k).2]⟩

end
end SharpTorus
