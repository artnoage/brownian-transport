module

public import Torus.CenteredChain
public import Torus.Cube
public import Torus.Compat

@[expose] public section

/-! Uniform centered moments at the variance scale for any observation
with the field moment formula, supported on a set of volume at most r^d. -/

namespace SharpTorus
open Finset MeasureTheory OMA.S_arxiv_2307_10325
open scoped ENNReal
noncomputable section

variable {d : ℕ} {r : ℝ} {V : Vec d → ℝ≥0∞} {A : Set (Vec d)}

def fieldGreenConst (d : ℕ) :=
  max 1 (1 + 2 * (1 * (2 * Real.pi) ^ (-(d : ℝ) / 2)) / ((d : ℝ) - 2))

theorem fieldGreenConst_one (d : ℕ) : 1 ≤ fieldGreenConst d := le_max_left _ _

theorem fieldGreenConst_pos (d : ℕ) : 0 < fieldGreenConst d :=
  zero_lt_one.trans_le (fieldGreenConst_one d)

theorem realChain_volume_bound (hd : 3 ≤ d) (hr : 0 < r)
    (hA : MeasurableSet A) (ha : volume A ≤ ENNReal.ofReal (r ^ d))
    (hv : Measurable V) (hV : ∀ x, V x ≤ A.indicator 1 x) (j : ℕ) :
    realChain V j ≤ r^d * (fieldGreenConst d * r^2)^j := by
  have hh (x : Vec d) : greenOp V x ≤ ENNReal.ofReal (fieldGreenConst d * r^2) := by
    refine (greenOp_mono hV x).trans ?_
    have hl := lintegral_heatOp_indicator_le hd hA zero_le_one hr (by simpa using ha) x
    exact hl.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (le_max_right _ _) (sq_nonneg _)))
  have ht : (∫⁻ x, V x) ≤ ENNReal.ofReal (r^d) :=
    (lintegral_mono hV).trans ((lintegral_indicator_one hA).le.trans ha)
  have he := (freeChain_bound hv hh j).trans (mul_le_mul_left ht _)
  have hc := fieldGreenConst_pos d
  simp only [← ENNReal.ofReal_pow (by positivity : 0 ≤ fieldGreenConst d * r^2),
    ← ENNReal.ofReal_mul (by positivity : 0 ≤ r^d)] at he
  exact (ENNReal.toReal_le_of_le_ofReal (by positivity) he)

theorem centeredChain_volume_bound (hd : 3 ≤ d) (hr : 1 ≤ r)
    (hA : MeasurableSet A) (ha : volume A ≤ ENNReal.ofReal (r ^ d))
    (hv : Measurable V) (hV : ∀ x, V x ≤ A.indicator 1 x) (j : ℕ) :
    centeredChain (realChain V) j ≤ (fieldGreenConst d * Real.sqrt (r^(d+2))) ^ (j+1) := by
  have hr' := zero_lt_one.trans_le hr
  have hc := fieldGreenConst_pos d
  cases j with
  | zero =>
    rw [centeredChain_zero]
    positivity
  | succ j =>
    rw [centeredChain_succ]
    have hs : r^2 ≤ Real.sqrt (r^(d+2)) := by
      apply Real.le_sqrt_of_sq_le
      rw [← pow_mul]
      exact pow_le_pow_right₀ hr (by omega)
    refine (realChain_volume_bound hd hr' hA ha hv hV _).trans ?_
    rw [pow_succ',← mul_assoc,show j+1+1 = 2+j by omega,pow_add]
    refine mul_le_mul ?_ (pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_left hs hc.le) _) (by positivity) (by positivity)
    rw [mul_pow,Real.sq_sqrt (by positivity),pow_add]
    have ht := mul_le_mul_of_nonneg_right (fieldGreenConst_one d) hc.le
    rw [one_mul,← sq] at ht
    calc
      _ = fieldGreenConst d * (r^d * r^2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right ht (by positivity)

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {f : X → ℝ}

theorem field_centered_even_moments (hd : 3 ≤ d) (hr : 1 ≤ r)
    (hA : MeasurableSet A) (ha : volume A ≤ ENNReal.ofReal (r ^ d))
    (hv : Measurable V) (hV : ∀ x, V x ≤ A.indicator 1 x)
    (h : ∀ i, Integrable (fun x ↦ f x ^ i) μ ∧
      (∫ x, f x ^ i ∂μ) = chainMoment (realChain V) i) (m : ℕ) :
    Integrable (fun x ↦ (f x - realChain V 0) ^ (2*m)) μ ∧
      (∫ x, (f x - realChain V 0) ^ (2*m) ∂μ) ≤
        ((2*m).factorial : ℝ) * (4 * fieldGreenConst d)^(2*m) * r^((d+2)*m) := by
  obtain ⟨hi,he⟩ := centered_chain_moments h (2*m)
  have hn : ∀ j, 0 ≤ centeredChain (realChain V) j := by
    rintro (_|j)
    · rw [centeredChain_zero]
    · rw [centeredChain_succ]
      exact ENNReal.toReal_nonneg
  have hc := fieldGreenConst_pos d
  have hr' := zero_lt_one.trans_le hr
  refine ⟨hi,he.trans_le ((chainMoment_le hn (by positivity)
    (centeredChain_volume_bound hd hr hA ha hv hV) (2*m)).trans_eq ?_)⟩
  rw [← mul_assoc (4 : ℝ),mul_pow,← mul_assoc,
    pow_mul (Real.sqrt _),Real.sq_sqrt (by positivity),← pow_mul]

end
end SharpTorus
