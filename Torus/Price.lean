module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Torus.Compat

@[expose] public section

namespace SharpTorus

noncomputable section

/-- Closed-form dyadic recursion bound for uniform upper estimates in the range
`0 < p < (d - 2) / 2`. -/
theorem dyadic_price {d : ℕ} {p v : ℝ} (hp : 0 < p) (hgap : p < ((d : ℝ) - 2) / 2) (hv : 0 ≤ v) :
    ∃ K : ℝ, 0 ≤ K ∧ ∃ F : ℝ → ℝ,
      (∀ R, 1 ≤ R → 0 ≤ F R ∧ F R ≤ K * R ^ d) ∧
      (∀ R, 1 ≤ R → R ≤ 2 → (Real.sqrt d * R) ^ p * R ^ d ≤ F R) ∧
      ∀ r : ℝ, 1 ≤ r →
        (2 : ℝ) ^ d * F r +
          (Real.sqrt d * (2 * r)) ^ p * (2 * Real.sqrt (v * (2 : ℝ) ^ d * (2 * r) ^ d) * r) ≤
        F (2 * r) := by
  let θ : ℝ := p + 1 - (d : ℝ) / 2
  have hθ_neg : θ < 0 := by
    dsimp only [θ]
    linarith
  have h2θ_lt : (2 : ℝ) ^ θ < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1 : ℝ) < 2) hθ_neg
  have hden_pos : 0 < 1 - (2 : ℝ) ^ θ := sub_pos.mpr h2θ_lt
  let A : ℝ := (Real.sqrt (d : ℝ) * 2) ^ p
  have hA_nn : 0 ≤ A := Real.rpow_nonneg (by positivity) p
  let B : ℝ := A * (2 * Real.sqrt v) / (1 - (2 : ℝ) ^ θ)
  have hB_nn : 0 ≤ B := by
    dsimp only [B]
    positivity
  let K : ℝ := B + A
  have hK_nn : 0 ≤ K := add_nonneg hB_nn hA_nn
  let F : ℝ → ℝ := fun R => R ^ d * (K - B * R ^ θ)
  refine ⟨K, hK_nn, F, ?_, ?_, ?_⟩
  · intro R hR1
    have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one hR1
    have hRθ_pos : 0 < R ^ θ := Real.rpow_pos_of_pos hR_pos θ
    have hRθ_le : R ^ θ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hR1 hθ_neg.le
    have hBR_le : B * R ^ θ ≤ B := by
      calc
        B * R ^ θ ≤ B * 1 := mul_le_mul_of_nonneg_left hRθ_le hB_nn
        _ = B := mul_one B
    have hBR_nn : 0 ≤ B * R ^ θ := mul_nonneg hB_nn hRθ_pos.le
    have hRd_nn : 0 ≤ R ^ d := pow_nonneg hR_pos.le d
    dsimp only [F]
    constructor
    · refine mul_nonneg hRd_nn ?_
      dsimp only [K]
      linarith
    · calc
        R ^ d * (K - B * R ^ θ) ≤ R ^ d * K :=
          mul_le_mul_of_nonneg_left (by linarith) hRd_nn
        _ = K * R ^ d := mul_comm _ _
  · intro R hR1 hR2
    have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one hR1
    have hRθ_le : R ^ θ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hR1 hθ_neg.le
    have hBR_le : B * R ^ θ ≤ B := by
      calc
        B * R ^ θ ≤ B * 1 := mul_le_mul_of_nonneg_left hRθ_le hB_nn
        _ = B := mul_one B
    have hA_le : (Real.sqrt (d : ℝ) * R) ^ p ≤ A :=
      Real.rpow_le_rpow (by positivity)
        (mul_le_mul_of_nonneg_left hR2 (Real.sqrt_nonneg _)) hp.le
    have hRd_nn : 0 ≤ R ^ d := pow_nonneg hR_pos.le d
    dsimp only [F]
    calc
      (Real.sqrt (d : ℝ) * R) ^ p * R ^ d
          ≤ A * R ^ d := mul_le_mul_of_nonneg_right hA_le hRd_nn
      _ ≤ (K - B * R ^ θ) * R ^ d := by
            refine mul_le_mul_of_nonneg_right ?_ hRd_nn
            dsimp only [K]
            linarith
      _ = R ^ d * (K - B * R ^ θ) := mul_comm _ _
  · intro r hr1
    have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one hr1
    have hstep_diff :
        F (2 * r) - (2 : ℝ) ^ d * F r =
          A * (2 * Real.sqrt v) * (2 : ℝ) ^ d * (r ^ d * r ^ θ) := by
      dsimp only [F]
      rw [mul_pow, Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hr_pos.le]
      have hB_cancel : B * (1 - (2 : ℝ) ^ θ) = A * (2 * Real.sqrt v) :=
        div_mul_cancel₀ _ hden_pos.ne'
      calc
        (2 : ℝ) ^ d * r ^ d * (K - B * ((2 : ℝ) ^ θ * r ^ θ)) -
            (2 : ℝ) ^ d * (r ^ d * (K - B * r ^ θ))
            = (B * (1 - (2 : ℝ) ^ θ)) * (2 : ℝ) ^ d * (r ^ d * r ^ θ) := by ring
        _ = A * (2 * Real.sqrt v) * (2 : ℝ) ^ d * (r ^ d * r ^ θ) := by rw [hB_cancel]
    have herr_eq :
        (Real.sqrt (d : ℝ) * (2 * r)) ^ p *
            (2 * Real.sqrt (v * (2 : ℝ) ^ d * (2 * r) ^ d) * r) =
          A * (2 * Real.sqrt v) * (2 : ℝ) ^ d * (r ^ d * r ^ θ) := by
      have h1 : (Real.sqrt (d : ℝ) * (2 * r)) ^ p = A * r ^ p := by
        rw [show Real.sqrt (d : ℝ) * (2 * r) = (Real.sqrt (d : ℝ) * 2) * r by ring,
          Real.mul_rpow (by positivity) hr_pos.le]
      have h2 : Real.sqrt (v * (2 : ℝ) ^ d * (2 * r) ^ d) =
          Real.sqrt v * (2 : ℝ) ^ d * r ^ ((d : ℝ) / 2) := by
        have harg : v * (2 : ℝ) ^ d * (2 * r) ^ d = (v * ((2 : ℝ) ^ d) ^ 2) * r ^ d := by
          rw [mul_pow]
          ring
        rw [harg, Real.sqrt_mul (by positivity), Real.sqrt_mul hv,
          Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ d),
          Real.sqrt_eq_rpow (r ^ d), ← Real.rpow_natCast r d, ← Real.rpow_mul hr_pos.le]
        congr 2
        ring
      have hpow_r : r ^ p * (r ^ ((d : ℝ) / 2) * r) = r ^ d * r ^ θ := by
        conv_lhs => arg 2; arg 2; rw [← Real.rpow_one r]
        rw [← Real.rpow_add hr_pos, ← Real.rpow_add hr_pos,
          ← Real.rpow_natCast r d, ← Real.rpow_add hr_pos]
        congr 1
        dsimp only [θ]
        ring
      rw [h1, h2]
      calc
        A * r ^ p * (2 * (Real.sqrt v * (2 : ℝ) ^ d * r ^ ((d : ℝ) / 2)) * r)
            = A * (2 * Real.sqrt v) * (2 : ℝ) ^ d * (r ^ p * (r ^ ((d : ℝ) / 2) * r)) := by ring
        _ = A * (2 * Real.sqrt v) * (2 : ℝ) ^ d * (r ^ d * r ^ θ) := by rw [hpow_r]
    linarith

end

end SharpTorus
