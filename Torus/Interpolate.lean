module

public import Torus.Comparison
public import Torus.Compat

@[expose] public section

/-!
# Scalar interpolation between integer side lengths

Routes ranked before the formal proof:

1. **Adjacent integer power horizons + one-sided Lipschitz bound (adopted).**
   For `S_n = n^(d-2)`, choose `n = floor (lengthAt d T)`, so
   `S_n <= T <= S_{n+1}`.  Apply the inequality for `f` between `T` and the
   two adjacent horizons, divide by `T^(exponent d p)`, and estimate the
   added-interval term by `O(n^(p-1))`; the factor ratios
   `(S_n / T)^(exponent d p)` and `(S_{n+1} / T)^(exponent d p)` tend to `1`.
2. **Stationary increments.**  Could control the added interval by a smaller
   copy of the expected cost, but requires a joint-law proof for all shifts
   and is not needed for the scalar statement.
3. **Rescale every box to the integer mesh.**  Requires distortion estimates
   for each Palm observation and is more involved.
-/

namespace SharpTorus
open Filter Topology OMA.S_arxiv_2307_10325
open scoped ENNReal
noncomputable section

variable {d : ℕ} {p c K : ℝ} {f : ℝ → ℝ}

theorem interpolate_power (hd : 3 ≤ d) (hp : 0 < p) (hp1 : p < 1)
    (hK : 0 ≤ K)
    (hstep : ∀ {S T : ℝ}, 0 ≤ S → S ≤ T → f T ≤ f S + K * (T - S))
    (hlim : Tendsto (fun n : ℕ ↦ f ((n : ℝ) ^ (d - 2)) /
      (((n : ℝ) ^ (d - 2)) ^ exponent d p)) atTop (𝓝 c)) :
    Tendsto (fun T : ℝ ↦ f T / T ^ exponent d p) atTop (𝓝 c) := by
  let m : ℕ := d - 2
  let α : ℝ := exponent d p
  change Tendsto (fun T : ℝ ↦ f T / T ^ α) atTop (𝓝 c)

  have hm_ge1 : 1 ≤ m := by dsimp [m]; omega
  have hm_real : (m : ℝ) = (d : ℝ) - 2 := by
    dsimp [m]
    rw [Nat.cast_sub (by omega : 2 ≤ d)]
    norm_num
  have hm_pos : 0 < (m : ℝ) := by
    rw [hm_real]
    have hd' : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hα_eq : α = 1 - p / (m : ℝ) := by
    dsimp [α, exponent]
    rw [hm_real]
  have hα_pos : 0 < α := by
    rw [hα_eq]
    have hm_ge1r : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge1
    have hp_div_le : p / (m : ℝ) ≤ p := by
      rw [div_le_iff₀ hm_pos]
      nlinarith [hp.le, hm_ge1r]
    linarith
  have hα_le : α ≤ 1 := by
    rw [hα_eq]
    have hdiv_nonneg : 0 ≤ p / (m : ℝ) := div_nonneg hp.le hm_pos.le
    linarith
  have hmα_eq : (m : ℝ) * α = (m : ℝ) - p := by
    rw [hα_eq]
    field_simp [hm_pos.ne']

  let nT : ℝ → ℕ := fun T ↦ Nat.floor (lengthAt d T)
  let Sn : ℝ → ℝ := fun T ↦ (nT T : ℝ) ^ m
  let Sn1 : ℝ → ℝ := fun T ↦ ((nT T : ℝ) + 1) ^ m

  have hLtop : Tendsto (fun T : ℝ ↦ lengthAt d T) atTop atTop :=
    lengthAt_tendsto hd
  have hn_top : Tendsto (fun T : ℝ ↦ nT T) atTop atTop := by
    refine tendsto_atTop.mpr ?_
    intro N
    filter_upwards [hLtop.eventually (eventually_ge_atTop (N : ℝ))] with T hT
    exact Nat.le_floor hT
  have hn1_top : Tendsto (fun T : ℝ ↦ nT T + 1) atTop atTop :=
    (tendsto_add_atTop_nat 1).comp hn_top

  have hlim_m : Tendsto (fun n : ℕ ↦ f ((n : ℝ) ^ m) /
      (((n : ℝ) ^ m) ^ α)) atTop (𝓝 c) := by
    simpa [m, α] using hlim
  have hlim_T : Tendsto (fun T : ℝ ↦ f (Sn T) / (Sn T) ^ α) atTop (𝓝 c) := by
    have h := hlim_m.comp hn_top
    simpa [Function.comp_def, Sn] using h
  have hlim_T1 : Tendsto (fun T : ℝ ↦ f (Sn1 T) / (Sn1 T) ^ α) atTop (𝓝 c) := by
    have h := hlim_m.comp hn1_top
    simpa [Function.comp_def, Sn1] using h

  have hSn_le_T : ∀ᶠ T : ℝ in atTop, Sn T ≤ T := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT
    have hTpos : 0 < T := zero_lt_one.trans_le hT
    have hLpos : 0 < lengthAt d T := Real.rpow_pos_of_pos hTpos _
    have hLpow : lengthAt d T ^ m = T := by
      simpa [m] using lengthAt_pow_sub_two hd hTpos
    have hnle : (nT T : ℝ) ≤ lengthAt d T := by
      have h := Nat.floor_le (le_of_lt hLpos)
      simpa [nT] using h
    have hpow := pow_le_pow_left₀ (Nat.cast_nonneg (nT T)) hnle m
    simpa [Sn, hLpow] using hpow

  have hT_le_Sn1 : ∀ᶠ T : ℝ in atTop, T ≤ Sn1 T := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT
    have hTpos : 0 < T := zero_lt_one.trans_le hT
    have hLpos : 0 < lengthAt d T := Real.rpow_pos_of_pos hTpos _
    have hLpow : lengthAt d T ^ m = T := by
      simpa [m] using lengthAt_pow_sub_two hd hTpos
    have hLlt : lengthAt d T < (nT T : ℝ) + 1 := by
      have h := Nat.lt_floor_add_one (lengthAt d T)
      simpa [nT] using h
    have hpow := pow_le_pow_left₀ (le_of_lt hLpos) (le_of_lt hLlt) m
    simpa [Sn1, hLpow] using hpow

  have hnT_ge1 : ∀ᶠ T : ℝ in atTop, 1 ≤ nT T := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT
    have hd2 : 0 ≤ (d : ℝ) - 2 := by
      have hd' : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      linarith
    have hL1 : (1 : ℝ) ≤ lengthAt d T :=
      Real.one_le_rpow hT (one_div_nonneg.mpr hd2)
    have h : (1 : ℕ) ≤ Nat.floor (lengthAt d T) := by
      apply Nat.le_floor
      simpa using hL1
    simpa [nT] using h

  have hSn_pos : ∀ᶠ T : ℝ in atTop, 0 < Sn T := by
    filter_upwards [hnT_ge1] with T hT
    have hnpos : (0 : ℝ) < (nT T : ℝ) := by exact_mod_cast hT
    exact pow_pos hnpos m

  let Cin : ℝ := (m : ℝ) * (2 : ℝ) ^ (m - 1)
  have hCin_nonneg : 0 ≤ Cin := by
    dsimp [Cin]
    positivity

  have hinc_bound : ∀ n : ℕ, 1 ≤ n →
      ((n : ℝ) + 1) ^ m - (n : ℝ) ^ m ≤ Cin * (n : ℝ) ^ (m - 1) := by
    intro n hn
    have hn0 : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
    have hxpos : 0 < (n : ℝ) := by exact_mod_cast (lt_of_lt_of_le zero_lt_one hn)
    have hx1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hy_nn : 0 ≤ (n : ℝ) + 1 := by positivity
    have hdiff_abs : |((n : ℝ) + 1) ^ m - (n : ℝ) ^ m| ≤
        (m : ℝ) * ((n : ℝ) + 1) ^ (m - 1) := by
      have h := abs_pow_sub_pow_le (a := (n : ℝ) + 1) (b := (n : ℝ)) (n := m)
      have hyx : |((n : ℝ) + 1) - (n : ℝ)| = 1 := by norm_num
      have hmax : max |(n : ℝ) + 1| |(n : ℝ)| = (n : ℝ) + 1 := by
        rw [abs_of_nonneg hy_nn, abs_of_nonneg hn0]
        exact max_eq_left (by linarith)
      rw [hyx, hmax, one_mul] at h
      exact h
    have hinc1 : ((n : ℝ) + 1) ^ m - (n : ℝ) ^ m ≤
        (m : ℝ) * ((n : ℝ) + 1) ^ (m - 1) :=
      (le_abs_self _).trans hdiff_abs
    have hy_le_2x : (n : ℝ) + 1 ≤ 2 * (n : ℝ) := by linarith
    have hpow_le := pow_le_pow_left₀ hy_nn hy_le_2x (m - 1)
    rw [mul_pow] at hpow_le
    calc
      ((n : ℝ) + 1) ^ m - (n : ℝ) ^ m
          ≤ (m : ℝ) * ((n : ℝ) + 1) ^ (m - 1) := hinc1
      _ ≤ (m : ℝ) * ((2 : ℝ) ^ (m - 1) * (n : ℝ) ^ (m - 1)) :=
            mul_le_mul_of_nonneg_left hpow_le (Nat.cast_nonneg m)
      _ = Cin * (n : ℝ) ^ (m - 1) := by dsimp [Cin]; ring

  let Dseq : ℕ → ℝ := fun n ↦
    (((n : ℝ) + 1) ^ m - (n : ℝ) ^ m) / (n : ℝ) ^ m
  have hD_bound : ∀ n : ℕ, 1 ≤ n → Dseq n ≤ Cin / (n : ℝ) := by
    intro n hn
    have hxpos : 0 < (n : ℝ) := by exact_mod_cast (lt_of_lt_of_le zero_lt_one hn)
    have hden_pos : 0 < (n : ℝ) ^ m := pow_pos hxpos m
    have h1 : Dseq n ≤ (Cin * (n : ℝ) ^ (m - 1)) / (n : ℝ) ^ m :=
      div_le_div_of_nonneg_right (hinc_bound n hn) hden_pos.le
    have hpowm : (n : ℝ) ^ m = (n : ℝ) ^ (m - 1) * (n : ℝ) := by
      have hm1 : m = (m - 1) + 1 := by omega
      calc
        (n : ℝ) ^ m = (n : ℝ) ^ ((m - 1) + 1) := congrArg (fun k => (n : ℝ) ^ k) hm1
        _ = (n : ℝ) ^ (m - 1) * (n : ℝ) := by rw [pow_succ]
    calc
      Dseq n ≤ (Cin * (n : ℝ) ^ (m - 1)) / (n : ℝ) ^ m := h1
      _ = (Cin * (n : ℝ) ^ (m - 1)) /
            ((n : ℝ) ^ (m - 1) * (n : ℝ)) := by rw [hpowm]
      _ = Cin / (n : ℝ) := by
            field_simp [hxpos.ne', (pow_pos hxpos (m - 1)).ne']

  have hDlim : Tendsto (fun n : ℕ ↦ Cin / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hD_zero : Tendsto Dseq atTop (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ hDlim
    · filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
      have hx0 : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
      have hsub : 0 ≤ ((n : ℝ) + 1) ^ m - (n : ℝ) ^ m :=
        sub_nonneg.mpr (pow_le_pow_left₀ hx0 (by linarith) m)
      exact div_nonneg hsub (pow_nonneg hx0 m)
    · filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
      exact hD_bound n hn

  let Eseq : ℕ → ℝ := fun n ↦
    (((n : ℝ) + 1) ^ m - (n : ℝ) ^ m) / (((n : ℝ) ^ m) ^ α)
  have hden_eq : ∀ n : ℕ, 1 ≤ n →
      (((n : ℝ) ^ m) ^ α) = (n : ℝ) ^ ((m : ℝ) - p) := by
    intro n hn
    have hxpos : 0 < (n : ℝ) := by exact_mod_cast (lt_of_lt_of_le zero_lt_one hn)
    calc
      (((n : ℝ) ^ m) ^ α) = (((n : ℝ) ^ (m : ℝ)) ^ α) := by
        rw [(Real.rpow_natCast (n : ℝ) m).symm]
      _ = (n : ℝ) ^ ((m : ℝ) * α) := by
        rw [Real.rpow_mul hxpos.le]
      _ = (n : ℝ) ^ ((m : ℝ) - p) := by rw [hmα_eq]

  have hE_bound : ∀ n : ℕ, 1 ≤ n →
      Eseq n ≤ Cin * (n : ℝ) ^ (p - 1) := by
    intro n hn
    have hxpos : 0 < (n : ℝ) := by exact_mod_cast (lt_of_lt_of_le zero_lt_one hn)
    have hden_pos : 0 < (((n : ℝ) ^ m) ^ α) :=
      Real.rpow_pos_of_pos (pow_pos hxpos m) α
    have h1 : Eseq n ≤ (Cin * (n : ℝ) ^ (m - 1)) / (((n : ℝ) ^ m) ^ α) :=
      div_le_div_of_nonneg_right (hinc_bound n hn) hden_pos.le
    have hm1cast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ m)]
      norm_num
    have hpowquot : (n : ℝ) ^ (m - 1) / (n : ℝ) ^ ((m : ℝ) - p) =
        (n : ℝ) ^ (p - 1) := by
      rw [← Real.rpow_natCast, hm1cast]
      rw [← Real.rpow_sub hxpos]
      congr 1
      ring
    calc
      Eseq n ≤ (Cin * (n : ℝ) ^ (m - 1)) / (((n : ℝ) ^ m) ^ α) := h1
      _ = (Cin * (n : ℝ) ^ (m - 1)) / (n : ℝ) ^ ((m : ℝ) - p) := by
            rw [hden_eq n hn]
      _ = Cin * ((n : ℝ) ^ (m - 1) / (n : ℝ) ^ ((m : ℝ) - p)) := by
            rw [mul_div_assoc]
      _ = Cin * (n : ℝ) ^ (p - 1) := by rw [hpowquot]

  have hneg_pow : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (p - 1)) atTop (𝓝 0) := by
    have h := (tendsto_rpow_neg_atTop (show 0 < 1 - p by linarith)).comp
      (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ ↦ (n : ℝ)) atTop atTop)
    simpa [Function.comp_def, show -(1 - p) = p - 1 by ring] using h

  have hE_zero : Tendsto Eseq atTop (𝓝 0) := by
    have hlimC : Tendsto (fun n : ℕ ↦ Cin * (n : ℝ) ^ (p - 1)) atTop (𝓝 0) := by
      simpa using hneg_pow.const_mul Cin
    refine squeeze_zero' ?_ ?_ hlimC
    · filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
      have hx0 : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
      have hsub : 0 ≤ ((n : ℝ) + 1) ^ m - (n : ℝ) ^ m :=
        sub_nonneg.mpr (pow_le_pow_left₀ hx0 (by linarith) m)
      exact div_nonneg hsub (Real.rpow_nonneg (pow_nonneg hx0 m) α)
    · filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
      exact hE_bound n hn

  have hET : Tendsto (fun T : ℝ ↦ Eseq (nT T)) atTop (𝓝 0) :=
    hE_zero.comp hn_top

  have herr_T : Tendsto (fun T : ℝ ↦ K * (T - Sn T) / T ^ α) atTop (𝓝 0) := by
    have hboundlim : Tendsto (fun T : ℝ ↦ K * Eseq (nT T)) atTop (𝓝 0) := by
      simpa using hET.const_mul K
    refine squeeze_zero' ?_ ?_ hboundlim
    · filter_upwards [hSn_pos, hSn_le_T, eventually_ge_atTop (1 : ℝ)] with T hpos hle hT
      have hTpos : 0 < T := zero_lt_one.trans_le hT
      exact div_nonneg (mul_nonneg hK (sub_nonneg.mpr hle))
        (Real.rpow_nonneg hTpos.le α)
    · filter_upwards [hnT_ge1, hSn_pos, hSn_le_T, hT_le_Sn1,
        eventually_ge_atTop (1 : ℝ)] with T hn1 hspos hle hle1 hT
      have hTpos : 0 < T := zero_lt_one.trans_le hT
      have hnum : T - Sn T ≤ Sn1 T - Sn T := by linarith
      have hden_le : Sn T ^ α ≤ T ^ α :=
        Real.rpow_le_rpow hspos.le hle hα_pos.le
      have hb_nonneg : 0 ≤ Sn1 T - Sn T :=
        sub_nonneg.mpr
          (pow_le_pow_left₀ (Nat.cast_nonneg (nT T))
            (by linarith : (nT T : ℝ) ≤ (nT T : ℝ) + 1) m)
      have h1 : (T - Sn T) / T ^ α ≤ (Sn1 T - Sn T) / T ^ α :=
        div_le_div_of_nonneg_right hnum (Real.rpow_nonneg hTpos.le α)
      have h2 : (Sn1 T - Sn T) / T ^ α ≤ (Sn1 T - Sn T) / Sn T ^ α :=
        div_le_div_of_nonneg_left hb_nonneg
          (Real.rpow_pos_of_pos hspos α) hden_le
      have h3 : (Sn1 T - Sn T) / Sn T ^ α = Eseq (nT T) := rfl
      have hq : (T - Sn T) / T ^ α ≤ Eseq (nT T) := h1.trans (h2.trans_eq h3)
      have hqK : K * ((T - Sn T) / T ^ α) ≤ K * Eseq (nT T) :=
        mul_le_mul_of_nonneg_left hq hK
      simpa [mul_div_assoc] using hqK

  have herr1_T : Tendsto (fun T : ℝ ↦ K * (Sn1 T - T) / T ^ α) atTop (𝓝 0) := by
    have hboundlim : Tendsto (fun T : ℝ ↦ K * Eseq (nT T)) atTop (𝓝 0) := by
      simpa using hET.const_mul K
    refine squeeze_zero' ?_ ?_ hboundlim
    · filter_upwards [hT_le_Sn1, eventually_ge_atTop (1 : ℝ)] with T hle hT
      have hTpos : 0 < T := zero_lt_one.trans_le hT
      exact div_nonneg (mul_nonneg hK (sub_nonneg.mpr hle))
        (Real.rpow_nonneg hTpos.le α)
    · filter_upwards [hnT_ge1, hSn_pos, hSn_le_T, hT_le_Sn1,
        eventually_ge_atTop (1 : ℝ)] with T hn1 hspos hle hle1 hT
      have hTpos : 0 < T := zero_lt_one.trans_le hT
      have hnum : Sn1 T - T ≤ Sn1 T - Sn T := by linarith
      have hden_le : Sn T ^ α ≤ T ^ α :=
        Real.rpow_le_rpow hspos.le hle hα_pos.le
      have hb_nonneg : 0 ≤ Sn1 T - Sn T :=
        sub_nonneg.mpr
          (pow_le_pow_left₀ (Nat.cast_nonneg (nT T))
            (by linarith : (nT T : ℝ) ≤ (nT T : ℝ) + 1) m)
      have h1 : (Sn1 T - T) / T ^ α ≤ (Sn1 T - Sn T) / T ^ α :=
        div_le_div_of_nonneg_right hnum (Real.rpow_nonneg hTpos.le α)
      have h2 : (Sn1 T - Sn T) / T ^ α ≤ (Sn1 T - Sn T) / Sn T ^ α :=
        div_le_div_of_nonneg_left hb_nonneg
          (Real.rpow_pos_of_pos hspos α) hden_le
      have h3 : (Sn1 T - Sn T) / Sn T ^ α = Eseq (nT T) := rfl
      have hq : (Sn1 T - T) / T ^ α ≤ Eseq (nT T) := h1.trans (h2.trans_eq h3)
      have hqK : K * ((Sn1 T - T) / T ^ α) ≤ K * Eseq (nT T) :=
        mul_le_mul_of_nonneg_left hq hK
      simpa [mul_div_assoc] using hqK

  have hminus_sn : Tendsto (fun T : ℝ ↦ 1 - Sn T / T) atTop (𝓝 0) := by
    have hDT : Tendsto (fun T : ℝ ↦ Dseq (nT T)) atTop (𝓝 0) :=
      hD_zero.comp hn_top
    refine squeeze_zero' ?_ ?_ hDT
    · filter_upwards [hSn_le_T, eventually_ge_atTop (1 : ℝ)] with T hle hT
      have hTpos : 0 < T := zero_lt_one.trans_le hT
      exact sub_nonneg.mpr ((div_le_one hTpos).mpr hle)
    · filter_upwards [hnT_ge1, hSn_pos, hSn_le_T, hT_le_Sn1,
        eventually_ge_atTop (1 : ℝ)] with T hn1 hspos hle hle1 hT
      have hTpos : 0 < T := zero_lt_one.trans_le hT
      have hEq : 1 - Sn T / T = (T - Sn T) / T := by
        field_simp [hTpos.ne']
      rw [hEq]
      have hnum : T - Sn T ≤ Sn1 T - Sn T := by linarith
      have hb_nonneg : 0 ≤ Sn1 T - Sn T :=
        sub_nonneg.mpr
          (pow_le_pow_left₀ (Nat.cast_nonneg (nT T))
            (by linarith : (nT T : ℝ) ≤ (nT T : ℝ) + 1) m)
      have h1 : (T - Sn T) / T ≤ (Sn1 T - Sn T) / T :=
        div_le_div_of_nonneg_right hnum hTpos.le
      have h2 : (Sn1 T - Sn T) / T ≤ (Sn1 T - Sn T) / Sn T :=
        div_le_div_of_nonneg_left hb_nonneg hspos hle
      have h3 : (Sn1 T - Sn T) / Sn T = Dseq (nT T) := rfl
      exact h1.trans (h2.trans_eq h3)

  have hSn_div_T : Tendsto (fun T : ℝ ↦ Sn T / T) atTop (𝓝 1) := by
    have hconst : Tendsto (fun _ : ℝ ↦ (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
    have h := hconst.sub hminus_sn
    simpa using h

  have hminus_sn1 : Tendsto (fun T : ℝ ↦ Sn1 T / T - 1) atTop (𝓝 0) := by
    have hDT : Tendsto (fun T : ℝ ↦ Dseq (nT T)) atTop (𝓝 0) :=
      hD_zero.comp hn_top
    refine squeeze_zero' ?_ ?_ hDT
    · filter_upwards [hT_le_Sn1, eventually_ge_atTop (1 : ℝ)] with T hle hT
      have hTpos : 0 < T := zero_lt_one.trans_le hT
      have hone : 1 ≤ Sn1 T / T := by
        rw [le_div_iff₀ hTpos]
        simpa using hle
      linarith
    · filter_upwards [hnT_ge1, hSn_pos, hSn_le_T, hT_le_Sn1,
        eventually_ge_atTop (1 : ℝ)] with T hn1 hspos hle hle1 hT
      have hTpos : 0 < T := zero_lt_one.trans_le hT
      have hEq : Sn1 T / T - 1 = (Sn1 T - T) / T := by
        field_simp [hTpos.ne']
      rw [hEq]
      have hnum : Sn1 T - T ≤ Sn1 T - Sn T := by linarith
      have hb_nonneg : 0 ≤ Sn1 T - Sn T :=
        sub_nonneg.mpr
          (pow_le_pow_left₀ (Nat.cast_nonneg (nT T))
            (by linarith : (nT T : ℝ) ≤ (nT T : ℝ) + 1) m)
      have h1 : (Sn1 T - T) / T ≤ (Sn1 T - Sn T) / T :=
        div_le_div_of_nonneg_right hnum hTpos.le
      have h2 : (Sn1 T - Sn T) / T ≤ (Sn1 T - Sn T) / Sn T :=
        div_le_div_of_nonneg_left hb_nonneg hspos hle
      have h3 : (Sn1 T - Sn T) / Sn T = Dseq (nT T) := rfl
      exact h1.trans (h2.trans_eq h3)

  have hSn1_div_T : Tendsto (fun T : ℝ ↦ Sn1 T / T) atTop (𝓝 1) := by
    have h := hminus_sn1.add_const 1
    simpa using h

  have hfacSn : Tendsto (fun T : ℝ ↦ (Sn T / T) ^ α) atTop (𝓝 1) := by
    have h := hSn_div_T.rpow_const (p := α) (Or.inl one_ne_zero)
    simpa using h
  have hfacSn1 : Tendsto (fun T : ℝ ↦ (Sn1 T / T) ^ α) atTop (𝓝 1) := by
    have h := hSn1_div_T.rpow_const (p := α) (Or.inl one_ne_zero)
    simpa using h

  have hupper_limit : Tendsto (fun T : ℝ ↦
      (f (Sn T) / (Sn T) ^ α) * (Sn T / T) ^ α +
        K * (T - Sn T) / T ^ α) atTop (𝓝 c) := by
    have h1 := hlim_T.mul hfacSn
    have h2 := h1.add herr_T
    simpa using h2
  have hlower_limit : Tendsto (fun T : ℝ ↦
      (f (Sn1 T) / (Sn1 T) ^ α) * (Sn1 T / T) ^ α -
        K * (Sn1 T - T) / T ^ α) atTop (𝓝 c) := by
    have h1 := hlim_T1.mul hfacSn1
    have h2 := h1.sub herr1_T
    simpa using h2

  have hupper : ∀ᶠ T : ℝ in atTop,
      f T / T ^ α ≤
        (f (Sn T) / (Sn T) ^ α) * (Sn T / T) ^ α +
          K * (T - Sn T) / T ^ α := by
    filter_upwards [hSn_pos, hSn_le_T, eventually_ge_atTop (1 : ℝ)] with T hspos hle hT
    have hTpos : 0 < T := zero_lt_one.trans_le hT
    have hTpow_pos : 0 < T ^ α := Real.rpow_pos_of_pos hTpos α
    have hstepT := hstep (S := Sn T) (T := T) hspos.le hle
    have hdiv := div_le_div_of_nonneg_right hstepT hTpow_pos.le
    have hterm : f (Sn T) / T ^ α =
        (f (Sn T) / (Sn T) ^ α) * (Sn T / T) ^ α := by
      rw [Real.div_rpow hspos.le hTpos.le]
      field_simp [(Real.rpow_pos_of_pos hspos α).ne', hTpow_pos.ne']
    calc
      f T / T ^ α ≤ (f (Sn T) + K * (T - Sn T)) / T ^ α := hdiv
      _ = f (Sn T) / T ^ α + K * (T - Sn T) / T ^ α := by rw [add_div]
      _ = (f (Sn T) / (Sn T) ^ α) * (Sn T / T) ^ α +
            K * (T - Sn T) / T ^ α := by rw [hterm]

  have hlower : ∀ᶠ T : ℝ in atTop,
      (f (Sn1 T) / (Sn1 T) ^ α) * (Sn1 T / T) ^ α -
        K * (Sn1 T - T) / T ^ α ≤ f T / T ^ α := by
    filter_upwards [hSn_pos, hSn_le_T, hT_le_Sn1,
      eventually_ge_atTop (1 : ℝ)] with T hspos hle hle1 hT
    have hTpos : 0 < T := zero_lt_one.trans_le hT
    have hSn1_pos : 0 < Sn1 T := by
      have : 0 < (nT T : ℝ) + 1 := by positivity
      exact pow_pos this m
    have hTpow_pos : 0 < T ^ α := Real.rpow_pos_of_pos hTpos α
    have hstepT := hstep (S := T) (T := Sn1 T) hTpos.le hle1
    have hle' : f (Sn1 T) - K * (Sn1 T - T) ≤ f T := by linarith
    have hdiv := div_le_div_of_nonneg_right hle' hTpow_pos.le
    have hterm : f (Sn1 T) / T ^ α =
        (f (Sn1 T) / (Sn1 T) ^ α) * (Sn1 T / T) ^ α := by
      rw [Real.div_rpow hSn1_pos.le hTpos.le]
      field_simp [(Real.rpow_pos_of_pos hSn1_pos α).ne', hTpow_pos.ne']
    calc
      (f (Sn1 T) / (Sn1 T) ^ α) * (Sn1 T / T) ^ α -
          K * (Sn1 T - T) / T ^ α
          = f (Sn1 T) / T ^ α - K * (Sn1 T - T) / T ^ α := by rw [hterm]
      _ = (f (Sn1 T) - K * (Sn1 T - T)) / T ^ α := by rw [sub_div]
      _ ≤ f T / T ^ α := hdiv

  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower_limit hupper_limit
    hlower hupper

end
end SharpTorus
