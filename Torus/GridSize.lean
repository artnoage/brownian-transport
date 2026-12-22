module

public import Torus.SampleEdges
public import Torus.Horizon
public import Torus.Compat

@[expose] public section

namespace SharpTorus

open MeasureTheory OMA.S_arxiv_2307_10325

noncomputable section

/-- Exact inverse identity for `lengthAt d x = x ^ (1 / (d - 2))` in dimension `d ≥ 3`. -/
theorem lengthAt_pow_sub_two {d : ℕ} (hd : 3 ≤ d) {x : ℝ} (hx : 0 < x) :
    lengthAt d x ^ (d - 2) = x := by
  have hd_real : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hd2_pos : (0 : ℝ) < (d : ℝ) - 2 := by linarith
  have hcast : ((d - 2 : ℕ) : ℝ) = (d : ℝ) - 2 := Nat.cast_sub (by omega)
  unfold lengthAt
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le, hcast, one_div_mul_cancel hd2_pos.ne',
    Real.rpow_one]

/-- Deterministic small-radius and fine time-grid volume bound for both the ball (`(n, H)`) and
torus (`(1, T)`) lower-bound constructions (`d ≥ 3`). -/
theorem grid_size {d : ℕ} (hd : 3 ≤ d) {α C V : ℝ} (ha : 0 < α) (hC : 0 < C) (hV : 0 < V) :
    ∃ c : ℝ, 0 < c ∧
      ∀ {n : ℕ} {L H : ℝ}, 1 ≤ L → 1 ≤ H → (n : ℝ) * H ≤ C * L ^ (d - 2) →
        (n : ℝ) * ((⌊H / (α * (c / L) ^ 2)⌋₊ : ℝ) + 1) * (4 * (c / L)) ^ d ≤ V / 8 := by
  let c : ℝ := min 1 (min α⁻¹ ((α * V) / (16 * (4 : ℝ) ^ d * C)))
  have hc_pos : 0 < c := by
    dsimp only [c]
    exact lt_min zero_lt_one (lt_min (inv_pos.mpr ha) (by positivity))
  have hc_le_one : c ≤ 1 := min_le_left _ _
  have hc_le_inv : c ≤ α⁻¹ := (min_le_right _ _).trans (min_le_left _ _)
  have hc_le_target : c ≤ (α * V) / (16 * (4 : ℝ) ^ d * C) :=
    (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨c, hc_pos, ?_⟩
  intro n L H hL1 hH1 hnH
  have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one hL1
  have hcL_pos : 0 < c / L := div_pos hc_pos hL_pos
  have hden_pos : 0 < α * (c / L) ^ 2 := mul_pos ha (sq_pos_of_pos hcL_pos)
  have hac2_le_one : α * c ^ 2 ≤ 1 := by
    have hc2_le : c ^ 2 ≤ c := by nlinarith
    have hac_le : α * c ≤ 1 := by
      calc
        α * c ≤ α * α⁻¹ := mul_le_mul_of_nonneg_left hc_le_inv ha.le
        _ = 1 := mul_inv_cancel₀ ha.ne'
    calc
      α * c ^ 2 ≤ α * c := mul_le_mul_of_nonneg_left hc2_le ha.le
      _ ≤ 1 := hac_le
  have hden_le_H : α * (c / L) ^ 2 ≤ H := by
    have hL2 : (1 : ℝ) ≤ L ^ 2 := by nlinarith
    have hdiv_le : α * (c / L) ^ 2 ≤ α * c ^ 2 := by
      rw [div_pow, ← mul_div_assoc]
      exact div_le_self (by positivity) hL2
    linarith
  have hone_le_q : 1 ≤ H / (α * (c / L) ^ 2) := (one_le_div hden_pos).mpr hden_le_H
  have hfloor_le : (⌊H / (α * (c / L) ^ 2)⌋₊ : ℝ) + 1 ≤ 2 * (H / (α * (c / L) ^ 2)) := by
    have hf := Nat.floor_le (le_trans zero_le_one hone_le_q)
    linarith
  have hd_split : d = (d - 2) + 2 := by omega
  have hpow_split : (4 * (c / L)) ^ d = (4 : ℝ) ^ d * (c / L) ^ (d - 2) * (c / L) ^ 2 := by
    rw [mul_pow]
    conv_lhs => arg 2; rw [hd_split, pow_add]
    rw [mul_assoc]
  have hstep1 :
      (n : ℝ) * ((⌊H / (α * (c / L) ^ 2)⌋₊ : ℝ) + 1) * (4 * (c / L)) ^ d ≤
        (n : ℝ) * (2 * (H / (α * (c / L) ^ 2))) * (4 * (c / L)) ^ d := by
    have h4_nn : 0 ≤ (4 * (c / L)) ^ d := by positivity
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hfloor_le (Nat.cast_nonneg n)) h4_nn
  have hcancel :
      (n : ℝ) * (2 * (H / (α * (c / L) ^ 2))) * (4 * (c / L)) ^ d =
        ((n : ℝ) * H) * (2 * (4 : ℝ) ^ d / α) * (c ^ (d - 2) / L ^ (d - 2)) := by
    rw [hpow_split, div_pow c L (d - 2)]
    have hcL2_ne : (c / L) ^ 2 ≠ 0 := (sq_pos_of_pos hcL_pos).ne'
    have hL_ne : L ^ (d - 2) ≠ 0 := (pow_pos hL_pos (d - 2)).ne'
    field_simp [ha.ne', hcL2_ne, hL_ne]
  have hstep2 :
      ((n : ℝ) * H) * (2 * (4 : ℝ) ^ d / α) * (c ^ (d - 2) / L ^ (d - 2)) ≤
        (C * L ^ (d - 2)) * (2 * (4 : ℝ) ^ d / α) * (c ^ (d - 2) / L ^ (d - 2)) := by
    have hfac_nn : 0 ≤ (2 * (4 : ℝ) ^ d / α) * (c ^ (d - 2) / L ^ (d - 2)) := by positivity
    rw [mul_assoc ((n : ℝ) * H), mul_assoc (C * L ^ (d - 2))]
    exact mul_le_mul_of_nonneg_right hnH hfac_nn
  have hcancel_L :
      (C * L ^ (d - 2)) * (2 * (4 : ℝ) ^ d / α) * (c ^ (d - 2) / L ^ (d - 2)) =
        (2 * (4 : ℝ) ^ d * C / α) * c ^ (d - 2) := by
    have hL_ne : L ^ (d - 2) ≠ 0 := (pow_pos hL_pos (d - 2)).ne'
    field_simp [ha.ne', hL_ne]
  have hc_pow_le : c ^ (d - 2) ≤ c := by
    have h1 : c ^ (d - 2) ≤ c ^ 1 := pow_le_pow_of_le_one hc_pos.le hc_le_one (by omega)
    simpa only [pow_one] using h1
  have hstep3 : (2 * (4 : ℝ) ^ d * C / α) * c ^ (d - 2) ≤ V / 8 := by
    calc
      (2 * (4 : ℝ) ^ d * C / α) * c ^ (d - 2)
          ≤ (2 * (4 : ℝ) ^ d * C / α) * c :=
            mul_le_mul_of_nonneg_left hc_pow_le (by positivity)
      _ ≤ (2 * (4 : ℝ) ^ d * C / α) * ((α * V) / (16 * (4 : ℝ) ^ d * C)) :=
            mul_le_mul_of_nonneg_left hc_le_target (by positivity)
      _ = V / 8 := by
            have h4_ne : (4 : ℝ) ^ d ≠ 0 := by positivity
            field_simp [ha.ne', hC.ne', h4_ne]
            ring
  calc
    (n : ℝ) * ((⌊H / (α * (c / L) ^ 2)⌋₊ : ℝ) + 1) * (4 * (c / L)) ^ d
        ≤ (n : ℝ) * (2 * (H / (α * (c / L) ^ 2))) * (4 * (c / L)) ^ d := hstep1
    _ = ((n : ℝ) * H) * (2 * (4 : ℝ) ^ d / α) * (c ^ (d - 2) / L ^ (d - 2)) := hcancel
    _ ≤ (C * L ^ (d - 2)) * (2 * (4 : ℝ) ^ d / α) * (c ^ (d - 2) / L ^ (d - 2)) := hstep2
    _ = (2 * (4 : ℝ) ^ d * C / α) * c ^ (d - 2) := hcancel_L
    _ ≤ V / 8 := hstep3

/-- Specialization of `grid_size` to the torus case `n = 1`, `H = T`, `L = lengthAt d T`, `V = 1`. -/
theorem torus_grid_size {d : ℕ} (hd : 3 ≤ d) {α : ℝ} (ha : 0 < α) :
    ∃ c : ℝ, 0 < c ∧
      ∀ {T : ℝ}, 1 ≤ T →
        ((⌊T / (α * (c / lengthAt d T) ^ 2)⌋₊ : ℝ) + 1) * (4 * (c / lengthAt d T)) ^ d ≤ 1 / 8 := by
  rcases grid_size hd ha zero_lt_one zero_lt_one with ⟨c, hc_pos, hc⟩
  refine ⟨c, hc_pos, fun {T} hT1 => ?_⟩
  have hT_pos : 0 < T := lt_of_lt_of_le zero_lt_one hT1
  have hd_real : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hL1 : 1 ≤ lengthAt d T :=
    Real.one_le_rpow hT1 (one_div_nonneg.mpr (by linarith))
  have hnH : ((1 : ℕ) : ℝ) * T ≤ 1 * lengthAt d T ^ (d - 2) := by
    rw [Nat.cast_one, one_mul, one_mul, lengthAt_pow_sub_two hd hT_pos]
  have h := hc (n := 1) hL1 hT1 hnH
  simpa only [Nat.cast_one, one_mul] using h

/-- Specialization of `grid_size` to the ball case with fixed horizon `H ≥ 1`,
`L = lengthAt d (n / ballCapacity d)`, and `V = (volume (unitBall d)).toReal`. -/
theorem ball_grid_size {d : ℕ} (hd : 3 ≤ d) {α H : ℝ} (ha : 0 < α) (hH : 1 ≤ H) :
    ∃ c : ℝ, 0 < c ∧
      ∀ {n : ℕ}, 1 ≤ lengthAt d ((n : ℝ) / ballCapacity d) →
        (n : ℝ) * ((⌊H / (α * (c / lengthAt d ((n : ℝ) / ballCapacity d)) ^ 2)⌋₊ : ℝ) + 1) *
            (4 * (c / lengthAt d ((n : ℝ) / ballCapacity d))) ^ d ≤
          (volume (unitBall d)).toReal / 8 := by
  have hcap_pos : 0 < ballCapacity d := capacity_pos hd
  have hH_pos : 0 < H := lt_of_lt_of_le zero_lt_one hH
  have hV_pos : 0 < (volume (unitBall d)).toReal :=
    ENNReal.toReal_pos (volume_unitBall_pos d).ne' (volume_unitBall_ne_top d)
  rcases grid_size hd ha (mul_pos hcap_pos hH_pos) hV_pos with ⟨c, hc_pos, hc⟩
  refine ⟨c, hc_pos, fun {n} hL1 => ?_⟩
  have hn_pos : 0 < (n : ℝ) / ballCapacity d := by
    by_contra hle
    push Not at hle
    have hn0 : n = 0 := by
      have h1 : (n : ℝ) ≤ 0 := by
        have := mul_le_mul_of_nonneg_right hle hcap_pos.le
        rwa [div_mul_cancel₀ _ hcap_pos.ne', zero_mul] at this
      exact Nat.eq_zero_of_le_zero (by exact_mod_cast h1)
    subst hn0
    have hd_real : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have hexp_ne : ((d : ℝ) - 2)⁻¹ ≠ 0 := inv_ne_zero (by linarith)
    have hL0 : lengthAt d ((0 : ℕ) / ballCapacity d) = 0 := by
      unfold lengthAt
      simp [Real.zero_rpow hexp_ne]
    linarith
  have hnH : (n : ℝ) * H ≤ ballCapacity d * H * lengthAt d ((n : ℝ) / ballCapacity d) ^ (d - 2) := by
    rw [lengthAt_pow_sub_two hd hn_pos]
    have hcancel : ballCapacity d * H * ((n : ℝ) / ballCapacity d) = (n : ℝ) * H := by
      field_simp [hcap_pos.ne']
    rw [hcancel]
  exact hc hL1 hH hnH

end

end SharpTorus
