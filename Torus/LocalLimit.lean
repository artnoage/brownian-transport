module

public import Torus.PeriodicHeat
public import Torus.Cube
public import Torus.Compat

@[expose] public section

namespace SharpTorus

open Filter MeasureTheory ProbabilityTheory OMA.S_arxiv_2307_10325
open scoped NNReal ENNReal BigOperators Topology

noncomputable section

/-! ### Section 1: Exact 1D image-sum rescaling and explicit Gaussian tail bound -/

/-- Exact 1D Gaussian image-term rescaling:
`L⁻¹ * gaussianPDFReal 0 (t / L^2) (L⁻¹ * u + k) = gaussianPDFReal 0 t (u + k * L)`. -/
lemma gaussianPDFReal_rescaled {L : ℝ} (hL : 0 < L) {t : ℝ≥0} (ht : t ≠ 0) (u k : ℝ) :
    L⁻¹ * gaussianPDFReal 0 (t / Real.toNNReal (L ^ 2)) (L⁻¹ * u + k) =
      gaussianPDFReal 0 t (u + k * L) := by
  have ht_pos : (0 : ℝ) < (t : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr ht)
  have hcoe : ((t / Real.toNNReal (L ^ 2) : ℝ≥0) : ℝ) = (t : ℝ) / L ^ 2 := by
    simp [Real.coe_toNNReal (L ^ 2) (sq_nonneg L)]
  unfold gaussianPDFReal
  simp only [sub_zero, hcoe]
  have hsqrt : L⁻¹ * (Real.sqrt (2 * Real.pi * ((t : ℝ) / L ^ 2)))⁻¹ =
      (Real.sqrt (2 * Real.pi * (t : ℝ)))⁻¹ := by
    have hmul : 2 * Real.pi * ((t : ℝ) / L ^ 2) = (2 * Real.pi * (t : ℝ)) / L ^ 2 := by ring
    rw [hmul, Real.sqrt_div (by positivity), Real.sqrt_sq hL.le, inv_div]
    have hs_pos : 0 < Real.sqrt (2 * Real.pi * (t : ℝ)) := Real.sqrt_pos.mpr (by positivity)
    field_simp [hL.ne', hs_pos.ne']
  have hexp : -(L⁻¹ * u + k) ^ 2 / (2 * ((t : ℝ) / L ^ 2)) =
      -(u + k * L) ^ 2 / (2 * (t : ℝ)) := by
    field_simp [hL.ne', ht_pos.ne']
  rw [← mul_assoc, hsqrt, hexp]

lemma summable_gaussianPDFReal_rescaled {L : ℝ} (hL : 0 < L) {t : ℝ≥0} (ht : t ≠ 0) (u : ℝ) :
    Summable (fun k : ℤ => gaussianPDFReal 0 t (u + (k : ℝ) * L)) := by
  have ht_pos : (0 : ℝ) < (t : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr ht)
  let tL : ℝ≥0 := t / Real.toNNReal (L ^ 2)
  have htL_ne : tL ≠ 0 := by
    intro h0
    have : (tL : ℝ) = 0 := congrArg NNReal.toReal h0
    have hcoe : (tL : ℝ) = (t : ℝ) / L ^ 2 := by
      simp [tL, Real.coe_toNNReal (L ^ 2) (sq_nonneg L)]
    rw [hcoe] at this
    linarith [div_pos ht_pos (sq_pos_of_pos hL)]
  have hbase := (summable_gaussianPDFReal_int htL_ne (L⁻¹ * u)).mul_left L⁻¹
  have heq : (fun k : ℤ => L⁻¹ * gaussianPDFReal 0 tL (L⁻¹ * u + (k : ℝ))) =
      fun k : ℤ => gaussianPDFReal 0 t (u + (k : ℝ) * L) := by
    funext k
    exact gaussianPDFReal_rescaled hL ht u (k : ℝ)
  rwa [heq] at hbase

/-- Exact 1D rescaled theta kernel as an image sum of width-`L` shifts of `gaussianPDFReal 0 t`. -/
lemma thetaReal_rescaled_eq_tsum {L : ℝ} (hL : 0 < L) {t : ℝ≥0} (ht : t ≠ 0) (u : ℝ) :
    L⁻¹ * thetaReal (t / Real.toNNReal (L ^ 2)) (L⁻¹ * u) =
      ∑' k : ℤ, gaussianPDFReal 0 t (u + (k : ℝ) * L) := by
  unfold thetaReal
  rw [← tsum_mul_left]
  refine tsum_congr fun k => gaussianPDFReal_rescaled hL ht u (k : ℝ)

/-- Every rescaled 1D periodic kernel dominates the free 1D Gaussian kernel pointwise (`k = 0` term). -/
lemma thetaReal_rescaled_ge_gaussianPDFReal {L : ℝ} (hL : 0 < L) {t : ℝ≥0} (ht : t ≠ 0) (u : ℝ) :
    gaussianPDFReal 0 t u ≤ L⁻¹ * thetaReal (t / Real.toNNReal (L ^ 2)) (L⁻¹ * u) := by
  rw [thetaReal_rescaled_eq_tsum hL ht u]
  have hsum := summable_gaussianPDFReal_rescaled hL ht u
  have hle := hsum.le_tsum (0 : ℤ) fun k _ => gaussianPDFReal_nonneg 0 t _
  simpa using hle

/-- Explicit 1D exponential tail bound for `L⁻¹ * thetaReal (t / L^2) (L⁻¹ * u) - gaussianPDFReal 0 t u`
uniform on `|u| ≤ M` whenever `2 * M ≤ L` and `8 * t ≤ L^2`. -/
lemma thetaReal_rescaled_sub_le {L M : ℝ} (hL : 0 < L) {t : ℝ≥0} (ht : t ≠ 0)
    (hML : 2 * M ≤ L) (htL : 8 * (t : ℝ) ≤ L ^ 2) {u : ℝ} (hu : |u| ≤ M) :
    L⁻¹ * thetaReal (t / Real.toNNReal (L ^ 2)) (L⁻¹ * u) - gaussianPDFReal 0 t u ≤
      4 * (Real.sqrt (2 * Real.pi * (t : ℝ)))⁻¹ * Real.exp (-L ^ 2 / (8 * (t : ℝ))) := by
  have ht_pos : (0 : ℝ) < (t : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr ht)
  rw [thetaReal_rescaled_eq_tsum hL ht u]
  have hsum_int := summable_gaussianPDFReal_rescaled hL ht u
  let negIdx : ℕ → ℤ := fun n => -((n : ℤ) + 1)
  have hsum_pos : Summable (fun n : ℕ => gaussianPDFReal 0 t (u + (n : ℝ) * L)) :=
    hsum_int.comp_injective Nat.cast_injective
  have hsum_pos_succ : Summable (fun n : ℕ => gaussianPDFReal 0 t (u + ((n + 1 : ℕ) : ℝ) * L)) :=
    hsum_pos.comp_injective Nat.succ_injective
  have hsum_neg : Summable (fun n : ℕ => gaussianPDFReal 0 t (u + (negIdx n : ℝ) * L)) :=
    hsum_int.comp_injective (i := negIdx) fun a b h => by
      dsimp only [negIdx] at h
      omega
  have hsplit_int :
      (∑' k : ℤ, gaussianPDFReal 0 t (u + (k : ℝ) * L)) =
        gaussianPDFReal 0 t u +
          (∑' n : ℕ, gaussianPDFReal 0 t (u + ((n + 1 : ℕ) : ℝ) * L)) +
          ∑' n : ℕ, gaussianPDFReal 0 t (u + (negIdx n : ℝ) * L) := by
    rw [tsum_of_nat_of_neg_add_one (f := fun k : ℤ => gaussianPDFReal 0 t (u + (k : ℝ) * L))
      hsum_pos hsum_neg]
    simp only [Int.cast_natCast]
    rw [← hsum_pos.sum_add_tsum_nat_add 1, Finset.sum_range_one]
    simp only [Nat.cast_zero, zero_mul, add_zero]
    rfl
  rw [hsplit_int]
  have hsub_cancel :
      gaussianPDFReal 0 t u +
          (∑' n : ℕ, gaussianPDFReal 0 t (u + ((n + 1 : ℕ) : ℝ) * L)) +
          (∑' n : ℕ, gaussianPDFReal 0 t (u + (negIdx n : ℝ) * L)) -
        gaussianPDFReal 0 t u =
        (∑' n : ℕ, gaussianPDFReal 0 t (u + ((n + 1 : ℕ) : ℝ) * L)) +
          ∑' n : ℕ, gaussianPDFReal 0 t (u + (negIdx n : ℝ) * L) := by ring
  rw [hsub_cancel]
  let q : ℝ := Real.exp (-L ^ 2 / (8 * (t : ℝ)))
  have hq_nn : 0 ≤ q := Real.exp_nonneg _
  have hq_le_half : q ≤ (1 : ℝ) / 2 := by
    have h1 : -L ^ 2 / (8 * (t : ℝ)) ≤ -1 := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    have hexp_le : q ≤ Real.exp (-1) := Real.exp_le_exp.mpr h1
    have he2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hinv : Real.exp (-1) ≤ (1 : ℝ) / 2 := by
      rw [Real.exp_neg, one_div]
      exact inv_anti₀ (by norm_num) he2
    exact hexp_le.trans hinv
  have hq_lt_one : q < 1 := by linarith
  let pref : ℝ := (Real.sqrt (2 * Real.pi * (t : ℝ)))⁻¹
  have hpref_nn : 0 ≤ pref := by positivity
  have hgeom : Summable (fun n : ℕ => (pref * q) * q ^ n) :=
    (summable_geometric_of_lt_one hq_nn hq_lt_one).mul_left (pref * q)
  have hterm_pos : ∀ n : ℕ,
      gaussianPDFReal 0 t (u + ((n + 1 : ℕ) : ℝ) * L) ≤ (pref * q) * q ^ n := by
    intro n
    have hn1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
    have hu_abs := abs_le.mp hu
    have hge : ((n + 1 : ℕ) : ℝ) * L / 2 ≤ u + ((n + 1 : ℕ) : ℝ) * L := by nlinarith
    have hsq : (((n + 1 : ℕ) : ℝ) * L / 2) ^ 2 ≤ (u + ((n + 1 : ℕ) : ℝ) * L) ^ 2 := by
      have hnn : 0 ≤ ((n + 1 : ℕ) : ℝ) * L / 2 := by positivity
      nlinarith
    have hlin : ((n + 1 : ℕ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ 2 := by nlinarith
    unfold gaussianPDFReal
    rw [sub_zero, mul_assoc pref q, ← pow_succ']
    refine mul_le_mul_of_nonneg_left ?_ hpref_nn
    dsimp only [q]
    rw [← Real.exp_natCast_mul, Real.exp_le_exp]
    have h1 : -(u + ((n + 1 : ℕ) : ℝ) * L) ^ 2 / (2 * (t : ℝ)) ≤
        -(((n + 1 : ℕ) : ℝ) * L / 2) ^ 2 / (2 * (t : ℝ)) :=
      div_le_div_of_nonneg_right (neg_le_neg hsq) (by positivity)
    have h2 : -(((n + 1 : ℕ) : ℝ) * L / 2) ^ 2 / (2 * (t : ℝ)) =
        -(((n + 1 : ℕ) : ℝ) ^ 2 * L ^ 2) / (8 * (t : ℝ)) := by ring
    have h3 : -(((n + 1 : ℕ) : ℝ) ^ 2 * L ^ 2) / (8 * (t : ℝ)) ≤
        ((n + 1 : ℕ) : ℝ) * (-L ^ 2 / (8 * (t : ℝ))) := by
      have hrew : ((n + 1 : ℕ) : ℝ) * (-L ^ 2 / (8 * (t : ℝ))) =
          -(((n + 1 : ℕ) : ℝ) * L ^ 2) / (8 * (t : ℝ)) := by ring
      rw [hrew]
      refine div_le_div_of_nonneg_right (neg_le_neg ?_) (by positivity)
      exact mul_le_mul_of_nonneg_right hlin (sq_nonneg L)
    linarith
  have hterm_neg : ∀ n : ℕ,
      gaussianPDFReal 0 t (u + (negIdx n : ℝ) * L) ≤ (pref * q) * q ^ n := by
    intro n
    have hn1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
    have hu_abs := abs_le.mp hu
    have hneg_val : (negIdx n : ℝ) = -((n + 1 : ℕ) : ℝ) := by dsimp only [negIdx]; push_cast; ring
    rw [hneg_val]
    have hle : u + -((n + 1 : ℕ) : ℝ) * L ≤ -(((n + 1 : ℕ) : ℝ) * L / 2) := by nlinarith
    have hsq : (((n + 1 : ℕ) : ℝ) * L / 2) ^ 2 ≤ (u + -((n + 1 : ℕ) : ℝ) * L) ^ 2 := by
      have hnn : 0 ≤ ((n + 1 : ℕ) : ℝ) * L / 2 := by positivity
      nlinarith
    have hlin : ((n + 1 : ℕ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ 2 := by nlinarith
    unfold gaussianPDFReal
    rw [sub_zero, mul_assoc pref q, ← pow_succ']
    refine mul_le_mul_of_nonneg_left ?_ hpref_nn
    dsimp only [q]
    rw [← Real.exp_natCast_mul, Real.exp_le_exp]
    have h1 : -(u + -((n + 1 : ℕ) : ℝ) * L) ^ 2 / (2 * (t : ℝ)) ≤
        -(((n + 1 : ℕ) : ℝ) * L / 2) ^ 2 / (2 * (t : ℝ)) :=
      div_le_div_of_nonneg_right (neg_le_neg hsq) (by positivity)
    have h2 : -(((n + 1 : ℕ) : ℝ) * L / 2) ^ 2 / (2 * (t : ℝ)) =
        -(((n + 1 : ℕ) : ℝ) ^ 2 * L ^ 2) / (8 * (t : ℝ)) := by ring
    have h3 : -(((n + 1 : ℕ) : ℝ) ^ 2 * L ^ 2) / (8 * (t : ℝ)) ≤
        ((n + 1 : ℕ) : ℝ) * (-L ^ 2 / (8 * (t : ℝ))) := by
      have hrew : ((n + 1 : ℕ) : ℝ) * (-L ^ 2 / (8 * (t : ℝ))) =
          -(((n + 1 : ℕ) : ℝ) * L ^ 2) / (8 * (t : ℝ)) := by ring
      rw [hrew]
      refine div_le_div_of_nonneg_right (neg_le_neg ?_) (by positivity)
      exact mul_le_mul_of_nonneg_right hlin (sq_nonneg L)
    linarith
  have hS1 : ∑' n : ℕ, gaussianPDFReal 0 t (u + ((n + 1 : ℕ) : ℝ) * L) ≤
      (pref * q) * (1 - q)⁻¹ := by
    calc
      ∑' n : ℕ, gaussianPDFReal 0 t (u + ((n + 1 : ℕ) : ℝ) * L)
          ≤ ∑' n : ℕ, (pref * q) * q ^ n := hsum_pos_succ.tsum_le_tsum hterm_pos hgeom
      _ = (pref * q) * ∑' n : ℕ, q ^ n := tsum_mul_left
      _ = (pref * q) * (1 - q)⁻¹ := by rw [tsum_geometric_of_lt_one hq_nn hq_lt_one]
  have hS2 : ∑' n : ℕ, gaussianPDFReal 0 t (u + (negIdx n : ℝ) * L) ≤
      (pref * q) * (1 - q)⁻¹ := by
    calc
      ∑' n : ℕ, gaussianPDFReal 0 t (u + (negIdx n : ℝ) * L)
          ≤ ∑' n : ℕ, (pref * q) * q ^ n := hsum_neg.tsum_le_tsum hterm_neg hgeom
      _ = (pref * q) * ∑' n : ℕ, q ^ n := tsum_mul_left
      _ = (pref * q) * (1 - q)⁻¹ := by rw [tsum_geometric_of_lt_one hq_nn hq_lt_one]
  have hinv_le : (1 - q)⁻¹ ≤ 2 := by
    have hge : (1 : ℝ) / 2 ≤ 1 - q := by linarith
    have := inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 2) hge
    norm_num at this
    exact this
  calc
    (∑' n : ℕ, gaussianPDFReal 0 t (u + ((n + 1 : ℕ) : ℝ) * L)) +
        ∑' n : ℕ, gaussianPDFReal 0 t (u + (negIdx n : ℝ) * L)
        ≤ (pref * q) * (1 - q)⁻¹ + (pref * q) * (1 - q)⁻¹ := add_le_add hS1 hS2
    _ = 2 * (pref * q) * (1 - q)⁻¹ := by ring
    _ ≤ 2 * (pref * q) * 2 := by
          exact mul_le_mul_of_nonneg_left hinv_le (by positivity)
    _ = 4 * pref * q := by ring

/-! ### Section 2: `d`-dimensional product telescoping and quantitative uniform error bounds -/

/-- Elementary telescoping bound for products on `Fin d` when `0 ≤ b j ≤ a j ≤ B` and
`a j - b j ≤ ε`. -/
lemma prod_sub_prod_le :
    ∀ {d : ℕ} {a b : Fin d → ℝ} {B ε : ℝ}, 0 ≤ B → 0 ≤ ε →
      (∀ j : Fin d, 0 ≤ b j ∧ b j ≤ a j ∧ a j ≤ B ∧ a j - b j ≤ ε) →
      0 ≤ (∏ j : Fin d, a j) - (∏ j : Fin d, b j) ∧
        (∏ j : Fin d, a j) - (∏ j : Fin d, b j) ≤ (d : ℝ) * B ^ (d - 1) * ε
  | 0, _, _, _, _, _, _, _ => by simp
  | k + 1, a, b, B, ε, hB, hε, h => by
      have ih := prod_sub_prod_le (d := k) (a := fun j : Fin k => a j.succ)
        (b := fun j : Fin k => b j.succ) hB hε (fun j => h j.succ)
      have ha_prod_le : ∏ j : Fin k, a j.succ ≤ B ^ k := by
        calc
          ∏ j : Fin k, a j.succ ≤ ∏ _j : Fin k, B :=
            Finset.prod_le_prod₀ (fun j _ => le_trans (h j.succ).1 (h j.succ).2.1)
              (fun j _ => (h j.succ).2.2.1)
          _ = B ^ k := by simp
      have ha_prod_nn : 0 ≤ ∏ j : Fin k, a j.succ :=
        Finset.prod_nonneg fun j _ => le_trans (h j.succ).1 (h j.succ).2.1
      have h0 := h 0
      rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
      have hdecomp : a 0 * (∏ j : Fin k, a j.succ) - b 0 * (∏ j : Fin k, b j.succ) =
          (a 0 - b 0) * (∏ j : Fin k, a j.succ) +
            b 0 * ((∏ j : Fin k, a j.succ) - (∏ j : Fin k, b j.succ)) := by ring
      rw [hdecomp]
      constructor
      · exact add_nonneg (mul_nonneg (sub_nonneg.mpr h0.2.1) ha_prod_nn)
          (mul_nonneg h0.1 ih.1)
      · have hterm1 : (a 0 - b 0) * (∏ j : Fin k, a j.succ) ≤ ε * B ^ k :=
          mul_le_mul h0.2.2.2 ha_prod_le ha_prod_nn hε
        have hterm2 : b 0 * ((∏ j : Fin k, a j.succ) - (∏ j : Fin k, b j.succ)) ≤
            B * ((k : ℝ) * B ^ (k - 1) * ε) :=
          mul_le_mul (le_trans h0.2.1 h0.2.2.1) ih.2 ih.1 hB
        have hcombine : ε * B ^ k + B * ((k : ℝ) * B ^ (k - 1) * ε) =
            ((k + 1 : ℕ) : ℝ) * B ^ ((k + 1) - 1) * ε := by
          cases k with
          | zero => simp
          | succ m =>
              simp only [Nat.add_sub_cancel]
              push_cast
              rw [pow_succ']
              ring
        linarith

/-- Product factorization of the rescaled `d`-dimensional periodic torus heat kernel. -/
lemma periodicHeatRealL_eq_prod {d : ℕ} {L : ℝ} (hL : 0 < L) (t : ℝ≥0) (z : Vec d) :
    periodicHeatRealL d L t z =
      ∏ j : Fin d, (L⁻¹ * thetaReal (t / Real.toNNReal (L ^ 2)) (L⁻¹ * z j)) := by
  unfold periodicHeatRealL periodicHeatReal
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hpow : L ^ (-(d : ℝ)) = (L⁻¹) ^ d := by
    rw [Real.rpow_neg hL.le, Real.rpow_natCast, inv_pow]
  rw [hpow]
  rfl

/-- Exact global lower bound: the rescaled periodic heat kernel dominates the free heat kernel
at every `L > 0`, `t ≠ 0`, and `z : Vec d`. -/
theorem heatKernelReal_le_periodicHeatRealL {d : ℕ} {L : ℝ} (hL : 0 < L)
    {t : ℝ≥0} (ht : t ≠ 0) (z : Vec d) :
    heatKernelReal d t z ≤ periodicHeatRealL d L t z := by
  rw [periodicHeatRealL_eq_prod hL t z]
  unfold heatKernelReal
  exact Finset.prod_le_prod₀ (fun j _ => gaussianPDFReal_nonneg 0 t (z j))
    (fun j _ => thetaReal_rescaled_ge_gaussianPDFReal hL ht (z j))

/-- Explicit quantitative super-exponential tail error for `periodicHeatRealL - heatKernelReal`. -/
def localKernelErr (d : ℕ) (L t : ℝ) : ℝ :=
  4 * (d : ℝ) * (3 : ℝ) ^ (d - 1) * (2 * Real.pi * t) ^ (-(d : ℝ) / 2) *
    Real.exp (-L ^ 2 / (8 * t))

lemma localKernelErr_nonneg (d : ℕ) (L : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ localKernelErr d L t := by
  unfold localKernelErr
  have h1 : 0 ≤ (2 * Real.pi * t) ^ (-(d : ℝ) / 2) := Real.rpow_nonneg (by positivity) _
  positivity

/-- Explicit uniform error bound for the uncentered rescaled periodic heat kernel on `|z j| ≤ M`
whenever `2 * M ≤ L` and `8 * t ≤ L^2`. -/
theorem periodicHeatRealL_sub_heatKernelReal_le {d : ℕ} {L M : ℝ} (hL : 0 < L)
    {t : ℝ≥0} (ht : t ≠ 0) (hML : 2 * M ≤ L) (htL : 8 * (t : ℝ) ≤ L ^ 2)
    {z : Vec d} (hz : ∀ j : Fin d, |z j| ≤ M) :
    periodicHeatRealL d L t z - heatKernelReal d t z ≤ localKernelErr d L (t : ℝ) := by
  have ht_pos : (0 : ℝ) < (t : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr ht)
  rw [periodicHeatRealL_eq_prod hL t z]
  unfold heatKernelReal
  let pref : ℝ := (Real.sqrt (2 * Real.pi * (t : ℝ)))⁻¹
  have hpref_nn : 0 ≤ pref := by positivity
  let q : ℝ := Real.exp (-L ^ 2 / (8 * (t : ℝ)))
  have hq_le_half : q ≤ (1 : ℝ) / 2 := by
    have h1 : -L ^ 2 / (8 * (t : ℝ)) ≤ -1 := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    have hexp_le : q ≤ Real.exp (-1) := Real.exp_le_exp.mpr h1
    have he2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hinv : Real.exp (-1) ≤ (1 : ℝ) / 2 := by
      rw [Real.exp_neg, one_div]
      exact inv_anti₀ (by norm_num) he2
    exact hexp_le.trans hinv
  let B : ℝ := 3 * pref
  let ε : ℝ := 4 * pref * q
  have hprod := prod_sub_prod_le
    (a := fun j : Fin d => L⁻¹ * thetaReal (t / Real.toNNReal (L ^ 2)) (L⁻¹ * z j))
    (b := fun j : Fin d => gaussianPDFReal 0 t (z j))
    (B := B) (ε := ε) (by positivity) (by positivity) (fun j => by
      have hge := thetaReal_rescaled_ge_gaussianPDFReal hL ht (z j)
      have hdiff := thetaReal_rescaled_sub_le hL ht hML htL (hz j)
      have hb_le : gaussianPDFReal 0 t (z j) ≤ pref := by
        unfold gaussianPDFReal
        rw [sub_zero]
        have hexp_le1 : Real.exp (-(z j) ^ 2 / (2 * (t : ℝ))) ≤ 1 := by
          rw [Real.exp_le_one_iff]
          exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)
        calc
          pref * Real.exp (-(z j) ^ 2 / (2 * (t : ℝ))) ≤ pref * 1 :=
            mul_le_mul_of_nonneg_left hexp_le1 hpref_nn
          _ = pref := mul_one pref
      refine ⟨gaussianPDFReal_nonneg 0 t (z j), hge, ?_, hdiff⟩
      dsimp only [B]
      have h4q : 4 * pref * q ≤ 2 * pref := by nlinarith
      linarith)
  refine hprod.2.trans_eq ?_
  cases d with
  | zero => simp [localKernelErr]
  | succ k =>
      dsimp only [B, ε, pref, q]
      unfold localKernelErr
      have hpow : (Real.sqrt (2 * Real.pi * (t : ℝ)))⁻¹ ^ (k + 1) =
          (2 * Real.pi * (t : ℝ)) ^ (-(((k + 1 : ℕ) : ℝ)) / 2) :=
        inv_sqrt_pow_eq_rpow (by positivity) (k + 1)
      have hrew : ((k + 1 : ℕ) : ℝ) * (3 * (Real.sqrt (2 * Real.pi * (t : ℝ)))⁻¹) ^ k *
            (4 * (Real.sqrt (2 * Real.pi * (t : ℝ)))⁻¹ * Real.exp (-L ^ 2 / (8 * (t : ℝ)))) =
          4 * ((k + 1 : ℕ) : ℝ) * (3 : ℝ) ^ k *
            ((Real.sqrt (2 * Real.pi * (t : ℝ)))⁻¹) ^ (k + 1) *
            Real.exp (-L ^ 2 / (8 * (t : ℝ))) := by
        rw [mul_pow, pow_succ]
        ring
      simp only [Nat.add_sub_cancel]
      rw [hrew, hpow]

/-- Explicit quantitative uniform error bound for the centered periodic torus heat kernel
`centeredTorusHeat d L t z` against `heatKernelReal d t z` on `|z j| ≤ M` whenever
`2 * M ≤ L` and `8 * t ≤ L^2`. -/
theorem abs_centeredTorusHeat_sub_heatKernelReal_le {d : ℕ} {L M : ℝ} (hL : 0 < L)
    {t : ℝ≥0} (ht : t ≠ 0) (hML : 2 * M ≤ L) (htL : 8 * (t : ℝ) ≤ L ^ 2)
    {z : Vec d} (hz : ∀ j : Fin d, |z j| ≤ M) :
    |centeredTorusHeat d L t z - heatKernelReal d t z| ≤
      localKernelErr d L (t : ℝ) + L ^ (-(d : ℝ)) := by
  have hge := heatKernelReal_le_periodicHeatRealL hL ht z
  have hle := periodicHeatRealL_sub_heatKernelReal_le hL ht hML htL hz
  have hsplit : centeredTorusHeat d L t z - heatKernelReal d t z =
      (periodicHeatRealL d L t z - heatKernelReal d t z) - L ^ (-(d : ℝ)) := by
    unfold centeredTorusHeat
    ring
  rw [hsplit]
  calc
    |(periodicHeatRealL d L t z - heatKernelReal d t z) - L ^ (-(d : ℝ))|
        ≤ |periodicHeatRealL d L t z - heatKernelReal d t z| + |L ^ (-(d : ℝ))| :=
          abs_sub _ _
    _ = (periodicHeatRealL d L t z - heatKernelReal d t z) + L ^ (-(d : ℝ)) := by
          rw [abs_of_nonneg (sub_nonneg.mpr hge), abs_of_nonneg (Real.rpow_nonneg hL.le _)]
    _ ≤ localKernelErr d L (t : ℝ) + L ^ (-(d : ℝ)) := add_le_add hle le_rfl

/-- Joint compact time-space slab error bound: uniform over all `t ∈ [t₀, t₁]` and `|z j| ≤ M`. -/
theorem abs_centeredTorusHeat_sub_heatKernelReal_le_of_slab {d : ℕ} {L M t₀ t₁ : ℝ}
    (hL : 0 < L) (ht₀ : 0 < t₀) (hML : 2 * M ≤ L) (ht₁L : 8 * t₁ ≤ L ^ 2)
    {t : ℝ≥0} (ht_lo : t₀ ≤ (t : ℝ)) (ht_hi : (t : ℝ) ≤ t₁)
    {z : Vec d} (hz : ∀ j : Fin d, |z j| ≤ M) :
    |centeredTorusHeat d L t z - heatKernelReal d t z| ≤
      4 * (d : ℝ) * (3 : ℝ) ^ (d - 1) * (2 * Real.pi * t₀) ^ (-(d : ℝ) / 2) *
          Real.exp (-L ^ 2 / (8 * t₁)) + L ^ (-(d : ℝ)) := by
  have ht_pos : (0 : ℝ) < (t : ℝ) := lt_of_lt_of_le ht₀ ht_lo
  have ht_ne : t ≠ 0 := by
    intro h0
    have : (t : ℝ) = 0 := congrArg NNReal.toReal h0
    linarith
  have ht₁_pos : 0 < t₁ := lt_of_lt_of_le ht_pos ht_hi
  have hbase := abs_centeredTorusHeat_sub_heatKernelReal_le hL ht_ne hML (by linarith) hz
  refine hbase.trans (add_le_add ?_ le_rfl)
  unfold localKernelErr
  have hrpow_le : (2 * Real.pi * (t : ℝ)) ^ (-(d : ℝ) / 2) ≤
      (2 * Real.pi * t₀) ^ (-(d : ℝ) / 2) := by
    have hexp_np : -(d : ℝ) / 2 ≤ 0 := by
      have : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
      linarith
    exact Real.rpow_le_rpow_of_nonpos (by positivity)
      (mul_le_mul_of_nonneg_left ht_lo (by positivity)) hexp_np
  have hexp_le : Real.exp (-L ^ 2 / (8 * (t : ℝ))) ≤ Real.exp (-L ^ 2 / (8 * t₁)) := by
    rw [Real.exp_le_exp, neg_div, neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_left (sq_nonneg L) (by positivity) (by linarith)
  have hpref_nn : 0 ≤ 4 * (d : ℝ) * (3 : ℝ) ^ (d - 1) := by positivity
  calc
    4 * (d : ℝ) * (3 : ℝ) ^ (d - 1) * (2 * Real.pi * (t : ℝ)) ^ (-(d : ℝ) / 2) *
        Real.exp (-L ^ 2 / (8 * (t : ℝ)))
        ≤ 4 * (d : ℝ) * (3 : ℝ) ^ (d - 1) * (2 * Real.pi * t₀) ^ (-(d : ℝ) / 2) *
            Real.exp (-L ^ 2 / (8 * t₁)) := by
          have h1 : (2 * Real.pi * (t : ℝ)) ^ (-(d : ℝ) / 2) * Real.exp (-L ^ 2 / (8 * (t : ℝ))) ≤
              (2 * Real.pi * t₀) ^ (-(d : ℝ) / 2) * Real.exp (-L ^ 2 / (8 * t₁)) :=
            mul_le_mul hrpow_le hexp_le (Real.exp_nonneg _) (Real.rpow_nonneg (by positivity) _)
          have h2 := mul_le_mul_of_nonneg_left h1 hpref_nn
          linarith

/-- Box-difference version: for `x, y ∈ box a R`, `|(y - x) j| ≤ R`, giving uniform error on
`box a R ×ˢ box a R`. -/
lemma abs_centeredTorusHeat_sub_heatKernelReal_box_diff_le {d : ℕ} {L R : ℝ}
    (hL : 0 < L) {t : ℝ≥0} (ht : t ≠ 0) (hRL : 2 * R ≤ L) (htL : 8 * (t : ℝ) ≤ L ^ 2)
    {a x y : Vec d} (hx : x ∈ box a R) (hy : y ∈ box a R) :
    |centeredTorusHeat d L t (y - x) - heatKernelReal d t (y - x)| ≤
      localKernelErr d L (t : ℝ) + L ^ (-(d : ℝ)) := by
  refine abs_centeredTorusHeat_sub_heatKernelReal_le hL ht hRL htL fun j => ?_
  have hx' := mem_box.mp hx j
  have hy' := mem_box.mp hy j
  rw [Pi.sub_apply, abs_le]
  constructor <;> linarith

/-! ### Section 3: Uniform convergence as `L → ∞` (`TendstoUniformlyOn` and pointwise `Tendsto`) -/

lemma tendsto_exp_neg_sq_div_atTop {c : ℝ} (hc : 0 < c) :
    Tendsto (fun L : ℝ => Real.exp (-L ^ 2 / c)) atTop (𝓝 0) := by
  refine Real.tendsto_exp_atBot.comp ?_
  rw [tendsto_atBot]
  intro b
  filter_upwards [eventually_ge_atTop (max 1 (-b * c))] with L hL
  have hL1 : 1 ≤ L := le_trans (le_max_left _ _) hL
  have hLb : -b * c ≤ L := le_trans (le_max_right _ _) hL
  have hsq : L ≤ L ^ 2 := by nlinarith
  rw [div_le_iff₀ hc]
  nlinarith

lemma tendsto_localKernelErr (d : ℕ) {t : ℝ} (ht : 0 < t) :
    Tendsto (fun L : ℝ => localKernelErr d L t) atTop (𝓝 0) := by
  unfold localKernelErr
  have h := (tendsto_exp_neg_sq_div_atTop (by positivity : 0 < 8 * t)).const_mul
    (4 * (d : ℝ) * (3 : ℝ) ^ (d - 1) * (2 * Real.pi * t) ^ (-(d : ℝ) / 2))
  simpa using h

lemma tendsto_localKernelErr_add_inv_pow {d : ℕ} (hd : 1 ≤ d) {t : ℝ} (ht : 0 < t) :
    Tendsto (fun L : ℝ => localKernelErr d L t + L ^ (-(d : ℝ))) atTop (𝓝 0) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hd)
  have h1 := tendsto_localKernelErr d ht
  have h2 : Tendsto (fun L : ℝ => L ^ (-(d : ℝ))) atTop (𝓝 0) :=
    tendsto_rpow_neg_atTop hd_pos
  simpa using h1.add h2

/-- Uniform convergence of the uncentered rescaled periodic heat kernel to the free kernel on any
coordinate-bounded window `{z | ∀ j, |z j| ≤ M}` at fixed positive time `t`. -/
theorem tendstoUniformlyOn_periodicHeatRealL_window {d : ℕ} {t : ℝ≥0} (ht : t ≠ 0) (M : ℝ) :
    TendstoUniformlyOn (fun L : ℝ => fun z : Vec d => periodicHeatRealL d L t z)
      (heatKernelReal d t) atTop {z : Vec d | ∀ j : Fin d, |z j| ≤ M} := by
  have ht_pos : (0 : ℝ) < (t : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr ht)
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hlim := tendsto_localKernelErr d ht_pos
  have hev_err : ∀ᶠ L : ℝ in atTop, localKernelErr d L (t : ℝ) < ε := by
    have hmem : Set.Iio ε ∈ 𝓝 (0 : ℝ) := Iio_mem_nhds hε
    exact hlim.eventually hmem
  filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_ge_atTop (2 * M),
    eventually_ge_atTop (Real.sqrt (8 * (t : ℝ))), hev_err] with L hL hML hsqL herr z hz
  have htL : 8 * (t : ℝ) ≤ L ^ 2 := by
    have hnn : 0 ≤ Real.sqrt (8 * (t : ℝ)) := Real.sqrt_nonneg _
    have hsq := mul_self_le_mul_self hnn hsqL
    rw [Real.mul_self_sqrt (by positivity), ← sq] at hsq
    exact hsq
  rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg
    (sub_nonneg.mpr (heatKernelReal_le_periodicHeatRealL hL ht z))]
  exact (periodicHeatRealL_sub_heatKernelReal_le hL ht hML htL hz).trans_lt herr

/-- Uniform convergence of the centered rescaled periodic heat kernel `centeredTorusHeat d L t`
to `heatKernelReal d t` on any bounded window `{z | ∀ j, |z j| ≤ M}` (`d ≥ 1`, `t ≠ 0`). -/
theorem tendstoUniformlyOn_centeredTorusHeat_window {d : ℕ} (hd : 1 ≤ d)
    {t : ℝ≥0} (ht : t ≠ 0) (M : ℝ) :
    TendstoUniformlyOn (fun L : ℝ => fun z : Vec d => centeredTorusHeat d L t z)
      (heatKernelReal d t) atTop {z : Vec d | ∀ j : Fin d, |z j| ≤ M} := by
  have ht_pos : (0 : ℝ) < (t : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr ht)
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hlim := tendsto_localKernelErr_add_inv_pow hd ht_pos
  have hev_err : ∀ᶠ L : ℝ in atTop, localKernelErr d L (t : ℝ) + L ^ (-(d : ℝ)) < ε := by
    have hmem : Set.Iio ε ∈ 𝓝 (0 : ℝ) := Iio_mem_nhds hε
    exact hlim.eventually hmem
  filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_ge_atTop (2 * M),
    eventually_ge_atTop (Real.sqrt (8 * (t : ℝ))), hev_err] with L hL hML hsqL herr z hz
  have htL : 8 * (t : ℝ) ≤ L ^ 2 := by
    have hnn : 0 ≤ Real.sqrt (8 * (t : ℝ)) := Real.sqrt_nonneg _
    have hsq := mul_self_le_mul_self hnn hsqL
    rw [Real.mul_self_sqrt (by positivity), ← sq] at hsq
    exact hsq
  rw [Real.dist_eq, abs_sub_comm]
  exact (abs_centeredTorusHeat_sub_heatKernelReal_le hL ht hML htL hz).trans_lt herr

/-- Uniform convergence of `centeredTorusHeat d L t` to `heatKernelReal d t` on every closed
Euclidean ball `{z | euclideanNorm z ≤ M}` (`d ≥ 1`, `t ≠ 0`). -/
theorem tendstoUniformlyOn_centeredTorusHeat_norm_le {d : ℕ} (hd : 1 ≤ d)
    {t : ℝ≥0} (ht : t ≠ 0) (M : ℝ) :
    TendstoUniformlyOn (fun L : ℝ => fun z : Vec d => centeredTorusHeat d L t z)
      (heatKernelReal d t) atTop {z : Vec d | euclideanNorm z ≤ M} := by
  refine (tendstoUniformlyOn_centeredTorusHeat_window hd ht M).mono ?_
  intro z hz j
  exact (coordinate_bound z j).trans hz

/-- Uniform convergence of `(x, y) ↦ centeredTorusHeat d L t (y - x)` to
`heatKernelReal d t (y - x)` on `box a R ×ˢ box a R` (`d ≥ 1`, `t ≠ 0`). -/
theorem tendstoUniformlyOn_centeredTorusHeat_box_diff {d : ℕ} (hd : 1 ≤ d)
    {t : ℝ≥0} (ht : t ≠ 0) (a : Vec d) (R : ℝ) :
    TendstoUniformlyOn
      (fun L : ℝ => fun p : Vec d × Vec d => centeredTorusHeat d L t (p.2 - p.1))
      (fun p : Vec d × Vec d => heatKernelReal d t (p.2 - p.1))
      atTop (box a R ×ˢ box a R) := by
  have hcomp := (tendstoUniformlyOn_centeredTorusHeat_window hd ht R).comp
    (fun p : Vec d × Vec d => p.2 - p.1)
  refine hcomp.mono ?_
  rintro ⟨x, y⟩ ⟨hx, hy⟩ j
  have hx' := mem_box.mp hx j
  have hy' := mem_box.mp hy j
  dsimp only
  rw [Pi.sub_apply, abs_le]
  constructor <;> linarith

/-- Joint time-space uniform convergence of `centeredTorusHeat d L t.toNNReal z` to
`heatKernelReal d t.toNNReal z` on every compact positive time-space slab
`Set.Icc t₀ t₁ ×ˢ {z | ∀ j, |z j| ≤ M}` (`d ≥ 1`, `0 < t₀`). -/
theorem tendstoUniformlyOn_centeredTorusHeat_slab {d : ℕ} (hd : 1 ≤ d)
    {t₀ t₁ : ℝ} (ht₀ : 0 < t₀) (ht₀₁ : t₀ ≤ t₁) (M : ℝ) :
    TendstoUniformlyOn
      (fun L : ℝ => fun q : ℝ × Vec d => centeredTorusHeat d L q.1.toNNReal q.2)
      (fun q : ℝ × Vec d => heatKernelReal d q.1.toNNReal q.2)
      atTop (Set.Icc t₀ t₁ ×ˢ {z : Vec d | ∀ j : Fin d, |z j| ≤ M}) := by
  have ht₁_pos : 0 < t₁ := lt_of_lt_of_le ht₀ ht₀₁
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hd)
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  let C0 : ℝ := 4 * (d : ℝ) * (3 : ℝ) ^ (d - 1) * (2 * Real.pi * t₀) ^ (-(d : ℝ) / 2)
  have hlim : Tendsto (fun L : ℝ => C0 * Real.exp (-L ^ 2 / (8 * t₁)) + L ^ (-(d : ℝ)))
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun L : ℝ => C0 * Real.exp (-L ^ 2 / (8 * t₁))) atTop (𝓝 0) := by
      simpa using (tendsto_exp_neg_sq_div_atTop (by positivity : 0 < 8 * t₁)).const_mul C0
    have h2 : Tendsto (fun L : ℝ => L ^ (-(d : ℝ))) atTop (𝓝 0) :=
      tendsto_rpow_neg_atTop hd_pos
    simpa using h1.add h2
  have hev_err : ∀ᶠ L : ℝ in atTop, C0 * Real.exp (-L ^ 2 / (8 * t₁)) + L ^ (-(d : ℝ)) < ε :=
    hlim.eventually (Iio_mem_nhds hε)
  filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_ge_atTop (2 * M),
    eventually_ge_atTop (Real.sqrt (8 * t₁)), hev_err] with L hL hML hsqL herr q hq
  have ht₁L : 8 * t₁ ≤ L ^ 2 := by
    have hnn : 0 ≤ Real.sqrt (8 * t₁) := Real.sqrt_nonneg _
    have hsq := mul_self_le_mul_self hnn hsqL
    rw [Real.mul_self_sqrt (by positivity), ← sq] at hsq
    exact hsq
  have hq1_pos : 0 < q.1 := lt_of_lt_of_le ht₀ hq.1.1
  have hcoe : (q.1.toNNReal : ℝ) = q.1 := Real.coe_toNNReal q.1 hq1_pos.le
  rw [Real.dist_eq, abs_sub_comm]
  have hbound := abs_centeredTorusHeat_sub_heatKernelReal_le_of_slab hL ht₀ hML ht₁L
    (t := q.1.toNNReal) (by rw [hcoe]; exact hq.1.1) (by rw [hcoe]; exact hq.1.2) hq.2
  exact hbound.trans_lt herr

/-- Pointwise convergence of `periodicHeatRealL d L t z` to `heatKernelReal d t z` for every
`z : Vec d` and `t ≠ 0`. -/
theorem tendsto_periodicHeatRealL_pointwise {d : ℕ} {t : ℝ≥0} (ht : t ≠ 0) (z : Vec d) :
    Tendsto (fun L : ℝ => periodicHeatRealL d L t z) atTop (𝓝 (heatKernelReal d t z)) := by
  have hunif := tendstoUniformlyOn_periodicHeatRealL_window (d := d) ht (euclideanNorm z)
  have hz : z ∈ {w : Vec d | ∀ j : Fin d, |w j| ≤ euclideanNorm z} := fun j => coordinate_bound z j
  exact hunif.tendsto_at hz

/-- Pointwise convergence of `centeredTorusHeat d L t z` to `heatKernelReal d t z` for every
`z : Vec d` and `t ≠ 0` (`d ≥ 1`). -/
theorem tendsto_centeredTorusHeat_pointwise {d : ℕ} (hd : 1 ≤ d) {t : ℝ≥0} (ht : t ≠ 0)
    (z : Vec d) :
    Tendsto (fun L : ℝ => centeredTorusHeat d L t z) atTop (𝓝 (heatKernelReal d t z)) := by
  have hunif := tendstoUniformlyOn_centeredTorusHeat_window hd ht (euclideanNorm z)
  have hz : z ∈ {w : Vec d | ∀ j : Fin d, |w j| ≤ euclideanNorm z} := fun j => coordinate_bound z j
  exact hunif.tendsto_at hz

/-! ### Section 4: Uniform-in-`L` integrable domination and block-integral convergence -/

/-- Global pointwise domination of `|centeredTorusHeat d L t z - heatKernelReal d t z|` uniform
over ALL `L > 0`, ALL `t ≠ 0`, and ALL `z : Vec d`. -/
theorem abs_centeredTorusHeat_sub_heatKernelReal_global_le {d : ℕ} {L : ℝ} (hL : 0 < L)
    {t : ℝ≥0} (ht : t ≠ 0) (z : Vec d) :
    |centeredTorusHeat d L t z - heatKernelReal d t z| ≤
      (torusHeatConst d + (2 * Real.pi) ^ (-(d : ℝ) / 2)) * (t : ℝ) ^ (-(d : ℝ) / 2) := by
  have ht_pos : (0 : ℝ) < (t : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr ht)
  have h1 := abs_centeredTorusHeat_le hL ht z
  have h2 : |heatKernelReal d t z| ≤ (2 * Real.pi) ^ (-(d : ℝ) / 2) * (t : ℝ) ^ (-(d : ℝ) / 2) := by
    rw [abs_of_nonneg (heatKernelReal_nonneg d t z), ← two_pi_mul_rpow_neg_half d ht_pos]
    exact heatKernelReal_le ht z
  calc
    |centeredTorusHeat d L t z - heatKernelReal d t z|
        ≤ |centeredTorusHeat d L t z| + |heatKernelReal d t z| := abs_sub _ _
    _ ≤ torusHeatConst d * (t : ℝ) ^ (-(d : ℝ) / 2) +
          (2 * Real.pi) ^ (-(d : ℝ) / 2) * (t : ℝ) ^ (-(d : ℝ) / 2) := add_le_add h1 h2
    _ = (torusHeatConst d + (2 * Real.pi) ^ (-(d : ℝ) / 2)) * (t : ℝ) ^ (-(d : ℝ) / 2) := by ring

lemma integrableOn_abs_centeredTorusHeat_box {d : ℕ} {L : ℝ} (hL : 0 < L)
    {t : ℝ≥0} (ht : t ≠ 0) (a x : Vec d) (R : ℝ) :
    IntegrableOn (fun y : Vec d => |centeredTorusHeat d L t (y - x)|) (box a R) := by
  have ht_pos : (0 : ℝ) < (t : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr ht)
  let tL : ℝ≥0 := t / Real.toNNReal (L ^ 2)
  have htL_ne : tL ≠ 0 := by
    intro h0
    have : (tL : ℝ) = 0 := congrArg NNReal.toReal h0
    have hcoe : (tL : ℝ) = (t : ℝ) / L ^ 2 := by
      simp [tL, Real.coe_toNNReal (L ^ 2) (sq_nonneg L)]
    rw [hcoe] at this
    linarith [div_pos ht_pos (sq_pos_of_pos hL)]
  have hmeas : Measurable (fun y : Vec d => |centeredTorusHeat d L t (y - x)|) := by
    unfold centeredTorusHeat periodicHeatRealL
    exact ((measurable_const.mul
      ((measurable_periodicHeatReal htL_ne).comp
        ((measurable_const_smul L⁻¹).comp (measurable_id.sub measurable_const)))).sub
      measurable_const).abs
  have hconst : IntegrableOn (fun _ : Vec d => torusHeatConst d * (t : ℝ) ^ (-(d : ℝ) / 2))
      (box a R) :=
    integrableOn_const (box_volume_finite a R)
  refine Integrable.mono' hconst hmeas.aestronglyMeasurable ?_
  refine Filter.Eventually.of_forall fun y => ?_
  rw [Real.norm_eq_abs, abs_abs]
  exact abs_centeredTorusHeat_le hL ht (y - x)

/-- Translation-invariant `L^1` bound on ANY cube `box a R` whenever `R ≤ L`:
`∫ y in box a R, |centeredTorusHeat d L t (y - x)| ≤ 2`, with no positivity condition on `a`. -/
theorem integral_abs_centeredTorusHeat_box_le {d : ℕ} {L R : ℝ} (hL : 0 < L) (hRL : R ≤ L)
    {t : ℝ≥0} (ht : t ≠ 0) (a x : Vec d) :
    ∫ y : Vec d in box a R, |centeredTorusHeat d L t (y - x)| ≤ 2 := by
  have hshift_eq : ∫ y : Vec d in box a R, |centeredTorusHeat d L t (y - x)| =
      ∫ u : Vec d in box (0 : Vec d) R, |centeredTorusHeat d L t (u - (x - a))| := by
    rw [← integral_indicator (box_measurable a R), ← integral_indicator (box_measurable 0 R)]
    have hshift := integral_add_right_eq_self (μ := (volume : Measure (Vec d)))
      (fun y : Vec d => (box a R).indicator (fun y => |centeredTorusHeat d L t (y - x)|) y) a
    rw [← hshift]
    refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
    have hmem : u + a ∈ box a R ↔ u ∈ box (0 : Vec d) R := by
      simp only [mem_box, Pi.add_apply, Pi.zero_apply, zero_add]
      refine forall_congr' fun j => ?_
      constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
    dsimp only
    by_cases hu : u ∈ box (0 : Vec d) R
    · rw [Set.indicator_of_mem (hmem.mpr hu), Set.indicator_of_mem hu]
      have harg : u + a - x = u - (x - a) := by abel
      rw [harg]
    · rw [Set.indicator_of_notMem (mt hmem.mp hu), Set.indicator_of_notMem hu]
  rw [hshift_eq]
  have hsub : box (0 : Vec d) R ⊆ torusCube d L := by
    intro u hu j
    have hu' := mem_box.mp hu j
    simp only [Pi.zero_apply, zero_add] at hu'
    exact ⟨hu'.1, lt_of_lt_of_le hu'.2 hRL⟩
  have hboxL : torusCube d L = box (0 : Vec d) L := by
    ext u
    simp [torusCube, mem_box]
  have hintL : IntegrableOn (fun u : Vec d => |centeredTorusHeat d L t (u - (x - a))|)
      (torusCube d L) := by
    rw [hboxL]
    exact integrableOn_abs_centeredTorusHeat_box hL ht 0 (x - a) L
  have hmono : ∫ u : Vec d in box (0 : Vec d) R, |centeredTorusHeat d L t (u - (x - a))| ≤
      ∫ u : Vec d in torusCube d L, |centeredTorusHeat d L t (u - (x - a))| :=
    setIntegral_mono_set hintL (Filter.Eventually.of_forall fun _ => abs_nonneg _)
      (Filter.Eventually.of_forall fun u hu => hsub hu)
  exact hmono.trans (integral_abs_centeredTorusHeat_le hL ht (x - a))

/-- Uniform-in-`L` spatial `min` bound on ANY cube `box a R` (`0 ≤ R ≤ L`) against any bounded
measurable test `V` (`|V| ≤ B` on `box a R`), integrable in `t ∈ (0, ∞)` for `d ≥ 3`. -/
theorem integral_abs_centeredTorusHeat_box_mul_le_min {d : ℕ} {L R B : ℝ}
    (hL : 0 < L) (hR : 0 ≤ R) (hRL : R ≤ L) (hB : 0 ≤ B)
    {t : ℝ≥0} (ht : t ≠ 0) {a : Vec d} {V : Vec d → ℝ}
    (hVB : ∀ y ∈ box a R, |V y| ≤ B) (x : Vec d) :
    ∫ y : Vec d in box a R, |centeredTorusHeat d L t (y - x) * V y| ≤
      B * (2 * min 1 (torusHeatConst d * R ^ d * (t : ℝ) ^ (-(d : ℝ) / 2))) := by
  have ht_pos : (0 : ℝ) < (t : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr ht)
  have hH_int := integrableOn_abs_centeredTorusHeat_box hL ht a x R
  have hb1 : ∫ y : Vec d in box a R, |centeredTorusHeat d L t (y - x) * V y| ≤ 2 * B := by
    calc
      ∫ y : Vec d in box a R, |centeredTorusHeat d L t (y - x) * V y|
          ≤ ∫ y : Vec d in box a R, |centeredTorusHeat d L t (y - x)| * B := by
            refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => abs_nonneg _)
              (hH_int.mul_const B) ?_
            filter_upwards [ae_restrict_mem (box_measurable a R)] with y hy
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_left (hVB y hy) (abs_nonneg _)
      _ = (∫ y : Vec d in box a R, |centeredTorusHeat d L t (y - x)|) * B :=
            integral_mul_const B _
      _ ≤ 2 * B := mul_le_mul_of_nonneg_right
            (integral_abs_centeredTorusHeat_box_le hL hRL ht a x) hB
  have hb2 : ∫ y : Vec d in box a R, |centeredTorusHeat d L t (y - x) * V y| ≤
      B * (torusHeatConst d * R ^ d * (t : ℝ) ^ (-(d : ℝ) / 2)) := by
    let K : ℝ := torusHeatConst d * (t : ℝ) ^ (-(d : ℝ) / 2) * B
    have hK_int : IntegrableOn (fun _ : Vec d => K) (box a R) :=
      integrableOn_const (box_volume_finite a R)
    calc
      ∫ y : Vec d in box a R, |centeredTorusHeat d L t (y - x) * V y|
          ≤ ∫ _y : Vec d in box a R, K := by
            refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => abs_nonneg _)
              hK_int ?_
            filter_upwards [ae_restrict_mem (box_measurable a R)] with y hy
            rw [abs_mul]
            exact mul_le_mul (abs_centeredTorusHeat_le hL ht (y - x)) (hVB y hy)
              (abs_nonneg _) (by have := (torusHeatConst_pos d).le; positivity)
      _ = R ^ d * K := by
            rw [setIntegral_const, box_real_volume a hR, smul_eq_mul]
      _ = B * (torusHeatConst d * R ^ d * (t : ℝ) ^ (-(d : ℝ) / 2)) := by
            dsimp only [K]; ring
  have hK_nn : 0 ≤ torusHeatConst d * R ^ d * (t : ℝ) ^ (-(d : ℝ) / 2) := by
    have := (torusHeatConst_pos d).le; positivity
  rcases le_total 1 (torusHeatConst d * R ^ d * (t : ℝ) ^ (-(d : ℝ) / 2)) with h1 | h1
  · rw [min_eq_left h1, mul_one, mul_comm B 2]
    exact hb1
  · rw [min_eq_right h1]
    have hle : B * (torusHeatConst d * R ^ d * (t : ℝ) ^ (-(d : ℝ) / 2)) ≤
        B * (2 * (torusHeatConst d * R ^ d * (t : ℝ) ^ (-(d : ℝ) / 2))) := by
      have : 0 ≤ B * (torusHeatConst d * R ^ d * (t : ℝ) ^ (-(d : ℝ) / 2)) := by positivity
      linarith
    exact hb2.trans hle

/-- Quantitative uniform-in-`x ∈ box a R` error bound for the spatial kernel operator. -/
theorem integral_centeredTorusHeat_sub_heatKernelReal_box_le {d : ℕ} {L R B : ℝ}
    (hL : 0 < L) (hR : 0 ≤ R) (hRL : 2 * R ≤ L)
    {t : ℝ≥0} (ht : t ≠ 0) (htL : 8 * (t : ℝ) ≤ L ^ 2)
    {a : Vec d} {V : Vec d → ℝ}
    (hV_meas : AEStronglyMeasurable V (volume.restrict (box a R)))
    (hVB : ∀ y ∈ box a R, |V y| ≤ B) {x : Vec d} (hx : x ∈ box a R) :
    |(∫ y : Vec d in box a R, centeredTorusHeat d L t (y - x) * V y) -
        (∫ y : Vec d in box a R, heatKernelReal d t (y - x) * V y)| ≤
      B * R ^ d * (localKernelErr d L (t : ℝ) + L ^ (-(d : ℝ))) := by
  have ht_pos : (0 : ℝ) < (t : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr ht)
  let tL : ℝ≥0 := t / Real.toNNReal (L ^ 2)
  have htL_ne : tL ≠ 0 := by
    intro h0
    have : (tL : ℝ) = 0 := congrArg NNReal.toReal h0
    have hcoe : (tL : ℝ) = (t : ℝ) / L ^ 2 := by
      simp [tL, Real.coe_toNNReal (L ^ 2) (sq_nonneg L)]
    rw [hcoe] at this
    linarith [div_pos ht_pos (sq_pos_of_pos hL)]
  have hH_meas : Measurable (fun y : Vec d => centeredTorusHeat d L t (y - x)) := by
    unfold centeredTorusHeat periodicHeatRealL
    exact (measurable_const.mul
      ((measurable_periodicHeatReal htL_ne).comp
        ((measurable_const_smul L⁻¹).comp (measurable_id.sub measurable_const)))).sub
      measurable_const
  have hP_meas : Measurable (fun y : Vec d => heatKernelReal d t (y - x)) :=
    (measurable_heatKernelReal d t).comp (measurable_id.sub measurable_const)
  have hint_H : IntegrableOn (fun y : Vec d => centeredTorusHeat d L t (y - x) * V y) (box a R) := by
    refine Integrable.mono'
      (integrableOn_const (C := torusHeatConst d * (t : ℝ) ^ (-(d : ℝ) / 2) * B)
        (box_volume_finite a R))
      (hH_meas.aestronglyMeasurable.mul hV_meas) ?_
    filter_upwards [ae_restrict_mem (box_measurable a R)] with y hy
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (abs_centeredTorusHeat_le hL ht (y - x)) (hVB y hy) (abs_nonneg _)
      (by have := (torusHeatConst_pos d).le; positivity)
  have hint_P : IntegrableOn (fun y : Vec d => heatKernelReal d t (y - x) * V y) (box a R) := by
    refine Integrable.mono'
      (integrableOn_const (C := (2 * Real.pi * (t : ℝ)) ^ (-(d : ℝ) / 2) * B)
        (box_volume_finite a R))
      (hP_meas.aestronglyMeasurable.mul hV_meas) ?_
    filter_upwards [ae_restrict_mem (box_measurable a R)] with y hy
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (heatKernelReal_nonneg d t _)]
    exact mul_le_mul (heatKernelReal_le ht (y - x)) (hVB y hy) (abs_nonneg _)
      (Real.rpow_nonneg (by positivity) _)
  rw [← integral_sub hint_H hint_P]
  let E : ℝ := B * (localKernelErr d L (t : ℝ) + L ^ (-(d : ℝ)))
  have hE_int : IntegrableOn (fun _ : Vec d => E) (box a R) :=
    integrableOn_const (box_volume_finite a R)
  calc
    |∫ y : Vec d in box a R,
        (centeredTorusHeat d L t (y - x) * V y - heatKernelReal d t (y - x) * V y)|
        ≤ ∫ y : Vec d in box a R,
            |centeredTorusHeat d L t (y - x) * V y - heatKernelReal d t (y - x) * V y| :=
          abs_integral_le_integral_abs
    _ ≤ ∫ _y : Vec d in box a R, E := by
          refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => abs_nonneg _)
            hE_int ?_
          filter_upwards [ae_restrict_mem (box_measurable a R)] with y hy
          have hfac : centeredTorusHeat d L t (y - x) * V y - heatKernelReal d t (y - x) * V y =
              (centeredTorusHeat d L t (y - x) - heatKernelReal d t (y - x)) * V y := by ring
          dsimp only [E]
          rw [hfac, abs_mul, mul_comm B]
          exact mul_le_mul
            (abs_centeredTorusHeat_sub_heatKernelReal_box_diff_le hL ht hRL htL hx hy)
            (hVB y hy) (abs_nonneg _)
            (add_nonneg (localKernelErr_nonneg d L ht_pos.le) (Real.rpow_nonneg hL.le _))
    _ = B * R ^ d * (localKernelErr d L (t : ℝ) + L ^ (-(d : ℝ))) := by
          rw [setIntegral_const, box_real_volume a hR, smul_eq_mul]
          dsimp only [E]
          ring

/-- Uniform convergence on `x ∈ box a R` of the spatial centered torus kernel operator to the
free heat kernel operator at fixed positive time `t`. -/
theorem tendstoUniformlyOn_integral_centeredTorusHeat_box {d : ℕ} (hd : 1 ≤ d)
    {t : ℝ≥0} (ht : t ≠ 0) {a : Vec d} {R B : ℝ} (hR : 0 ≤ R)
    {V : Vec d → ℝ} (hV_meas : AEStronglyMeasurable V (volume.restrict (box a R)))
    (hVB : ∀ y ∈ box a R, |V y| ≤ B) :
    TendstoUniformlyOn
      (fun L : ℝ => fun x : Vec d => ∫ y : Vec d in box a R, centeredTorusHeat d L t (y - x) * V y)
      (fun x : Vec d => ∫ y : Vec d in box a R, heatKernelReal d t (y - x) * V y)
      atTop (box a R) := by
  have ht_pos : (0 : ℝ) < (t : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr ht)
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hlim : Tendsto (fun L : ℝ => B * R ^ d * (localKernelErr d L (t : ℝ) + L ^ (-(d : ℝ))))
      atTop (𝓝 0) := by
    simpa using (tendsto_localKernelErr_add_inv_pow hd ht_pos).const_mul (B * R ^ d)
  have hev_err : ∀ᶠ L : ℝ in atTop,
      B * R ^ d * (localKernelErr d L (t : ℝ) + L ^ (-(d : ℝ))) < ε :=
    hlim.eventually (Iio_mem_nhds hε)
  filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_ge_atTop (2 * R),
    eventually_ge_atTop (Real.sqrt (8 * (t : ℝ))), hev_err] with L hL hRL hsqL herr x hx
  have htL : 8 * (t : ℝ) ≤ L ^ 2 := by
    have hnn : 0 ≤ Real.sqrt (8 * (t : ℝ)) := Real.sqrt_nonneg _
    have hsq := mul_self_le_mul_self hnn hsqL
    rw [Real.mul_self_sqrt (by positivity), ← sq] at hsq
    exact hsq
  rw [Real.dist_eq, abs_sub_comm]
  exact (integral_centeredTorusHeat_sub_heatKernelReal_box_le hL hR hRL ht htL
    hV_meas hVB hx).trans_lt herr

/-- Two-point centered periodic block integral `B_{2, L}(V; t)` on a window `W`
(the auxiliary estimates §2 and §4). -/
def block2Torus (d : ℕ) (L : ℝ) (t : ℝ≥0) (W : Set (Vec d)) (V : Vec d → ℝ) : ℝ :=
  ∫ x : Vec d in W, V x * ∫ y : Vec d in W, centeredTorusHeat d L t (y - x) * V y

/-- Two-point free heat-kernel block integral `B_2(V; t)` on a window `W`. -/
def block2Free (d : ℕ) (t : ℝ≥0) (W : Set (Vec d)) (V : Vec d → ℝ) : ℝ :=
  ∫ x : Vec d in W, V x * ∫ y : Vec d in W, heatKernelReal d t (y - x) * V y

lemma aestronglyMeasurable_inner_centeredTorusHeat_box {d : ℕ} {L R : ℝ} (hL : 0 < L)
    {t : ℝ≥0} (ht : t ≠ 0) {a : Vec d} {V : Vec d → ℝ}
    (hV_meas : AEStronglyMeasurable V (volume.restrict (box a R))) :
    AEStronglyMeasurable
      (fun x : Vec d => ∫ y : Vec d in box a R, centeredTorusHeat d L t (y - x) * V y)
      (volume.restrict (box a R)) := by
  have ht_pos : (0 : ℝ) < (t : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr ht)
  let tL : ℝ≥0 := t / Real.toNNReal (L ^ 2)
  have htL_ne : tL ≠ 0 := by
    intro h0
    have : (tL : ℝ) = 0 := congrArg NNReal.toReal h0
    have hcoe : (tL : ℝ) = (t : ℝ) / L ^ 2 := by
      simp [tL, Real.coe_toNNReal (L ^ 2) (sq_nonneg L)]
    rw [hcoe] at this
    linarith [div_pos ht_pos (sq_pos_of_pos hL)]
  have hH_meas : Measurable (fun p : Vec d × Vec d => centeredTorusHeat d L t (p.2 - p.1)) := by
    unfold centeredTorusHeat periodicHeatRealL
    exact (measurable_const.mul
      ((measurable_periodicHeatReal htL_ne).comp
        ((measurable_const_smul L⁻¹).comp (measurable_snd.sub measurable_fst)))).sub
      measurable_const
  have hV_snd : AEStronglyMeasurable (fun p : Vec d × Vec d => V p.2)
      ((volume.restrict (box a R)).prod (volume.restrict (box a R))) :=
    hV_meas.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
  exact (hH_meas.aestronglyMeasurable.mul hV_snd).integral_prod_right'

lemma aestronglyMeasurable_inner_heatKernelReal_box {d : ℕ} {R : ℝ}
    (t : ℝ≥0) {a : Vec d} {V : Vec d → ℝ}
    (hV_meas : AEStronglyMeasurable V (volume.restrict (box a R))) :
    AEStronglyMeasurable
      (fun x : Vec d => ∫ y : Vec d in box a R, heatKernelReal d t (y - x) * V y)
      (volume.restrict (box a R)) := by
  have hP_meas : Measurable (fun p : Vec d × Vec d => heatKernelReal d t (p.2 - p.1)) :=
    (measurable_heatKernelReal d t).comp (measurable_snd.sub measurable_fst)
  have hV_snd : AEStronglyMeasurable (fun p : Vec d × Vec d => V p.2)
      ((volume.restrict (box a R)).prod (volume.restrict (box a R))) :=
    hV_meas.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
  exact (hP_meas.aestronglyMeasurable.mul hV_snd).integral_prod_right'

/-- Quantitative fixed-time convergence rate for the two-point block `block2Torus → block2Free`. -/
theorem abs_block2Torus_sub_block2Free_le {d : ℕ} {L R B : ℝ}
    (hL : 0 < L) (hR : 0 ≤ R) (hRL : 2 * R ≤ L) (hB : 0 ≤ B)
    {t : ℝ≥0} (ht : t ≠ 0) (htL : 8 * (t : ℝ) ≤ L ^ 2)
    {a : Vec d} {V : Vec d → ℝ}
    (hV_meas : AEStronglyMeasurable V (volume.restrict (box a R)))
    (hVB : ∀ y ∈ box a R, |V y| ≤ B) :
    |block2Torus d L t (box a R) V - block2Free d t (box a R) V| ≤
      B ^ 2 * (R ^ d) ^ 2 * (localKernelErr d L (t : ℝ) + L ^ (-(d : ℝ))) := by
  have ht_pos : (0 : ℝ) < (t : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr ht)
  have hinner_H := aestronglyMeasurable_inner_centeredTorusHeat_box hL ht hV_meas
  have hinner_P := aestronglyMeasurable_inner_heatKernelReal_box t hV_meas
  have hint_H : IntegrableOn (fun x : Vec d =>
      V x * ∫ y : Vec d in box a R, centeredTorusHeat d L t (y - x) * V y) (box a R) := by
    refine Integrable.mono'
      (integrableOn_const (C := B * (B * (2 * min 1 (torusHeatConst d * R ^ d *
        (t : ℝ) ^ (-(d : ℝ) / 2))))) (box_volume_finite a R))
      (hV_meas.mul hinner_H) ?_
    filter_upwards [ae_restrict_mem (box_measurable a R)] with x hx
    rw [Real.norm_eq_abs, abs_mul]
    have hinner_le : |∫ y : Vec d in box a R, centeredTorusHeat d L t (y - x) * V y| ≤
        B * (2 * min 1 (torusHeatConst d * R ^ d * (t : ℝ) ^ (-(d : ℝ) / 2))) :=
      abs_integral_le_integral_abs.trans
        (integral_abs_centeredTorusHeat_box_mul_le_min hL hR (by linarith) hB ht hVB x)
    exact mul_le_mul (hVB x hx) hinner_le (abs_nonneg _) hB
  have hint_P : IntegrableOn (fun x : Vec d =>
      V x * ∫ y : Vec d in box a R, heatKernelReal d t (y - x) * V y) (box a R) := by
    let C1 : ℝ := (2 * Real.pi * (t : ℝ)) ^ (-(d : ℝ) / 2) * B * R ^ d
    refine Integrable.mono' (integrableOn_const (C := B * C1) (box_volume_finite a R))
      (hV_meas.mul hinner_P) ?_
    filter_upwards [ae_restrict_mem (box_measurable a R)] with x hx
    rw [Real.norm_eq_abs, abs_mul]
    have hinner_le : |∫ y : Vec d in box a R, heatKernelReal d t (y - x) * V y| ≤ C1 := by
      calc
        |∫ y : Vec d in box a R, heatKernelReal d t (y - x) * V y|
            ≤ ∫ y : Vec d in box a R, |heatKernelReal d t (y - x) * V y| :=
              abs_integral_le_integral_abs
        _ ≤ ∫ _y : Vec d in box a R, (2 * Real.pi * (t : ℝ)) ^ (-(d : ℝ) / 2) * B := by
              refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => abs_nonneg _)
                (integrableOn_const (box_volume_finite a R)) ?_
              filter_upwards [ae_restrict_mem (box_measurable a R)] with y hy
              rw [abs_mul, abs_of_nonneg (heatKernelReal_nonneg d t _)]
              exact mul_le_mul (heatKernelReal_le ht (y - x)) (hVB y hy) (abs_nonneg _)
                (Real.rpow_nonneg (by positivity) _)
        _ = C1 := by
              rw [setIntegral_const, box_real_volume a hR, smul_eq_mul]
              dsimp only [C1]; ring
    exact mul_le_mul (hVB x hx) hinner_le (abs_nonneg _) hB
  unfold block2Torus block2Free
  rw [← integral_sub hint_H hint_P]
  let E : ℝ := B ^ 2 * R ^ d * (localKernelErr d L (t : ℝ) + L ^ (-(d : ℝ)))
  calc
    |∫ x : Vec d in box a R,
        (V x * (∫ y : Vec d in box a R, centeredTorusHeat d L t (y - x) * V y) -
          V x * (∫ y : Vec d in box a R, heatKernelReal d t (y - x) * V y))|
        ≤ ∫ x : Vec d in box a R,
            |V x * (∫ y : Vec d in box a R, centeredTorusHeat d L t (y - x) * V y) -
              V x * (∫ y : Vec d in box a R, heatKernelReal d t (y - x) * V y)| :=
          abs_integral_le_integral_abs
    _ ≤ ∫ _x : Vec d in box a R, E := by
          refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => abs_nonneg _)
            (integrableOn_const (box_volume_finite a R)) ?_
          filter_upwards [ae_restrict_mem (box_measurable a R)] with x hx
          rw [← mul_sub, abs_mul]
          have hsub := integral_centeredTorusHeat_sub_heatKernelReal_box_le
            hL hR hRL ht htL hV_meas hVB hx
          have hmul := mul_le_mul (hVB x hx) hsub (abs_nonneg _) hB
          refine hmul.trans_eq ?_
          dsimp only [E]; ring
    _ = B ^ 2 * (R ^ d) ^ 2 * (localKernelErr d L (t : ℝ) + L ^ (-(d : ℝ))) := by
          rw [setIntegral_const, box_real_volume a hR, smul_eq_mul]
          dsimp only [E]; ring

/-- Fixed-time convergence of the two-point block `block2Torus d L t (box a R) V` to
`block2Free d t (box a R) V` as `L → ∞` (`d ≥ 1`, `t ≠ 0`). -/
theorem tendsto_block2Torus_fixed_time {d : ℕ} (hd : 1 ≤ d)
    {t : ℝ≥0} (ht : t ≠ 0) {a : Vec d} {R B : ℝ} (hR : 0 ≤ R) (hB : 0 ≤ B)
    {V : Vec d → ℝ} (hV_meas : AEStronglyMeasurable V (volume.restrict (box a R)))
    (hVB : ∀ y ∈ box a R, |V y| ≤ B) :
    Tendsto (fun L : ℝ => block2Torus d L t (box a R) V) atTop
      (𝓝 (block2Free d t (box a R) V)) := by
  have ht_pos : (0 : ℝ) < (t : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr ht)
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hlim : Tendsto
      (fun L : ℝ => B ^ 2 * (R ^ d) ^ 2 * (localKernelErr d L (t : ℝ) + L ^ (-(d : ℝ))))
      atTop (𝓝 0) := by
    simpa using (tendsto_localKernelErr_add_inv_pow hd ht_pos).const_mul (B ^ 2 * (R ^ d) ^ 2)
  have hev : ∀ᶠ L : ℝ in atTop,
      |block2Torus d L t (box a R) V - block2Free d t (box a R) V| < ε := by
    filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_ge_atTop (2 * R),
      eventually_ge_atTop (Real.sqrt (8 * (t : ℝ))),
      hlim.eventually (Iio_mem_nhds hε)] with L hL hRL hsqL herr
    have htL : 8 * (t : ℝ) ≤ L ^ 2 := by
      have hnn : 0 ≤ Real.sqrt (8 * (t : ℝ)) := Real.sqrt_nonneg _
      have hsq := mul_self_le_mul_self hnn hsqL
      rw [Real.mul_self_sqrt (by positivity), ← sq] at hsq
      exact hsq
    exact (abs_block2Torus_sub_block2Free_le hL hR hRL hB ht htL hV_meas hVB).trans_lt herr
  rcases eventually_atTop.mp hev with ⟨L₀, hL₀⟩
  exact ⟨L₀, fun L hL => by rw [Real.dist_eq]; exact hL₀ L hL⟩

/-- Uniform-in-`L` (for all `L ≥ R`, `L > 0`), `t`-integrable domination of `block2Torus`:
`|block2Torus d L t (box a R) V| ≤ (B^2 * R^d) * (2 * min 1 (torusHeatConst d * R^d * t^(-d/2)))`. -/
theorem abs_block2Torus_le_min {d : ℕ} {L R B : ℝ}
    (hL : 0 < L) (hR : 0 ≤ R) (hRL : R ≤ L) (hB : 0 ≤ B)
    {t : ℝ≥0} (ht : t ≠ 0) {a : Vec d} {V : Vec d → ℝ}
    (hVB : ∀ y ∈ box a R, |V y| ≤ B) :
    |block2Torus d L t (box a R) V| ≤
      (B ^ 2 * R ^ d) * (2 * min 1 (torusHeatConst d * R ^ d * (t : ℝ) ^ (-(d : ℝ) / 2))) := by
  unfold block2Torus
  let M0 : ℝ := B * (B * (2 * min 1 (torusHeatConst d * R ^ d * (t : ℝ) ^ (-(d : ℝ) / 2))))
  calc
    |∫ x : Vec d in box a R, V x * ∫ y : Vec d in box a R, centeredTorusHeat d L t (y - x) * V y|
        ≤ ∫ x : Vec d in box a R,
            |V x * ∫ y : Vec d in box a R, centeredTorusHeat d L t (y - x) * V y| :=
          abs_integral_le_integral_abs
    _ ≤ ∫ _x : Vec d in box a R, M0 := by
          refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => abs_nonneg _)
            (integrableOn_const (box_volume_finite a R)) ?_
          filter_upwards [ae_restrict_mem (box_measurable a R)] with x hx
          rw [abs_mul]
          have hinner : |∫ y : Vec d in box a R, centeredTorusHeat d L t (y - x) * V y| ≤
              B * (2 * min 1 (torusHeatConst d * R ^ d * (t : ℝ) ^ (-(d : ℝ) / 2))) :=
            abs_integral_le_integral_abs.trans
              (integral_abs_centeredTorusHeat_box_mul_le_min hL hR hRL hB ht hVB x)
          exact mul_le_mul (hVB x hx) hinner (abs_nonneg _) hB
    _ = (B ^ 2 * R ^ d) * (2 * min 1 (torusHeatConst d * R ^ d * (t : ℝ) ^ (-(d : ℝ) / 2))) := by
          rw [setIntegral_const, box_real_volume a hR, smul_eq_mul]
          dsimp only [M0]
          ring

lemma aestronglyMeasurable_block2Torus {d : ℕ} {L R : ℝ} (hL : 0 < L)
    {a : Vec d} {V : Vec d → ℝ}
    (hV_meas : AEStronglyMeasurable V (volume.restrict (box a R))) :
    AEStronglyMeasurable (fun t : ℝ => block2Torus d L t.toNNReal (box a R) V)
      (volume.restrict (Set.Ioi (0 : ℝ))) := by
  let μ₁ : Measure ℝ := volume.restrict (Set.Ioi (0 : ℝ))
  let μ₂ : Measure (Vec d) := volume.restrict (box a R)
  let thetaJoint : ℝ × ℝ → ℝ := fun q => (thetaENNReal q.1.toNNReal q.2).toReal
  have htheta_meas : Measurable thetaJoint := by
    refine ENNReal.measurable_toReal.comp ?_
    unfold thetaENNReal
    exact Measurable.tsum fun k : ℤ =>
      measurable_uncurry_gaussianPDF.comp
        (measurable_const.prodMk
          ((continuous_real_toNNReal.measurable.comp measurable_fst).prodMk
            (measurable_snd.add measurable_const)))
  let H_meas : (ℝ × Vec d) × Vec d → ℝ := fun p =>
    L ^ (-(d : ℝ)) *
      (∏ j : Fin d, thetaJoint (p.1.1 / L ^ 2, L⁻¹ * (p.2 - p.1.2) j)) -
      L ^ (-(d : ℝ))
  have hH_meas : Measurable H_meas := by
    refine (measurable_const.mul ?_).sub measurable_const
    refine Finset.measurable_prod Finset.univ fun j _ => ?_
    have harg : Measurable (fun p : (ℝ × Vec d) × Vec d =>
        (p.1.1 / L ^ 2, L⁻¹ * (p.2 - p.1.2) j)) :=
      ((measurable_fst.comp measurable_fst).div_const (L ^ 2)).prodMk
        (measurable_const.mul ((measurable_pi_apply j).comp
          (measurable_snd.sub (measurable_snd.comp measurable_fst))))
    exact htheta_meas.comp harg
  have hV_y : AEStronglyMeasurable (fun p : (ℝ × Vec d) × Vec d => V p.2) ((μ₁.prod μ₂).prod μ₂) :=
    hV_meas.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
  have hinner : AEStronglyMeasurable
      (fun q : ℝ × Vec d => ∫ y : Vec d, H_meas (q, y) * V y ∂μ₂) (μ₁.prod μ₂) :=
    (hH_meas.aestronglyMeasurable.mul hV_y).integral_prod_right'
  have hV_x : AEStronglyMeasurable (fun q : ℝ × Vec d => V q.2) (μ₁.prod μ₂) :=
    hV_meas.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
  have houter : AEStronglyMeasurable
      (fun t : ℝ => ∫ x : Vec d, V x * (∫ y : Vec d, H_meas ((t, x), y) * V y ∂μ₂) ∂μ₂) μ₁ :=
    (hV_x.mul hinner).integral_prod_right'
  refine houter.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht_pos : 0 < t := ht
  have hdiv_eq : t.toNNReal / Real.toNNReal (L ^ 2) = (t / L ^ 2).toNNReal := by
    apply NNReal.eq
    simp [Real.coe_toNNReal t ht_pos.le, Real.coe_toNNReal (L ^ 2) (sq_nonneg L),
      Real.coe_toNNReal (t / L ^ 2) (div_nonneg ht_pos.le (sq_nonneg L))]
  have hdiv_ne : (t / L ^ 2).toNNReal ≠ 0 := by
    intro h0
    have : t / L ^ 2 ≤ 0 := Real.toNNReal_eq_zero.mp h0
    linarith [div_pos ht_pos (sq_pos_of_pos hL)]
  have hH_eq : ∀ x y : Vec d, H_meas ((t, x), y) = centeredTorusHeat d L t.toNNReal (y - x) := by
    intro x y
    unfold centeredTorusHeat periodicHeatRealL periodicHeatReal
    dsimp only [H_meas, thetaJoint]
    rw [hdiv_eq]
    congr 2
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [thetaENNReal_eq_ofReal hdiv_ne, ENNReal.toReal_ofReal (thetaReal_nonneg _ _)]
    rfl
  unfold block2Torus
  change ∫ x : Vec d in box a R, V x * ∫ y : Vec d in box a R, H_meas ((t, x), y) * V y =
    ∫ x : Vec d in box a R, V x * ∫ y : Vec d in box a R, centeredTorusHeat d L t.toNNReal (y - x) * V y
  simp_rw [hH_eq]

/-- Dominated convergence over all positive times `t ∈ (0, ∞)` of the two-point block integral
`∫_0^∞ B_{2, L}(V; t) dt → ∫_0^∞ B_2(V; t) dt` as `L → ∞` (`d ≥ 3`, arbitrary window `box a R`,
bounded measurable `V`). -/
theorem tendsto_integral_block2Torus_Ioi {d : ℕ} (hd : 3 ≤ d)
    (a : Vec d) {R B : ℝ} (hR : 0 < R) (hB : 0 ≤ B)
    {V : Vec d → ℝ} (hV_meas : AEStronglyMeasurable V (volume.restrict (box a R)))
    (hVB : ∀ y ∈ box a R, |V y| ≤ B) :
    Tendsto (fun L : ℝ => ∫ t : ℝ in Set.Ioi (0 : ℝ), block2Torus d L t.toNNReal (box a R) V)
      atTop (𝓝 (∫ t : ℝ in Set.Ioi (0 : ℝ), block2Free d t.toNNReal (box a R) V)) := by
  have hd2 : 2 < d := by omega
  have hd1 : 1 ≤ d := by omega
  let bound : ℝ → ℝ := fun t =>
    (B ^ 2 * R ^ d) * (2 * min 1 (torusHeatConst d * R ^ d * t ^ (-(d : ℝ) / 2)))
  have hbound_int : IntegrableOn bound (Set.Ioi (0 : ℝ)) := by
    have hbase := integrableOn_min_one_rpow hd2 (K := torusHeatConst d)
      (torusHeatConst_pos d).le hR
    have hmul : bound = fun t => (2 * (B ^ 2 * R ^ d)) *
        min 1 (torusHeatConst d * R ^ d * t ^ (-(d : ℝ) / 2)) := by
      funext t
      dsimp only [bound]
      ring
    rw [hmul]
    exact hbase.const_mul _
  refine tendsto_integral_filter_of_dominated_convergence bound ?_ ?_ hbound_int ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
    exact aestronglyMeasurable_block2Torus hL hV_meas
  · filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_ge_atTop R] with L hL hRL
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht_pos : 0 < t := ht
    have ht_ne : t.toNNReal ≠ 0 := by
      intro h0
      have : t ≤ 0 := Real.toNNReal_eq_zero.mp h0
      linarith
    rw [Real.norm_eq_abs]
    have hle := abs_block2Torus_le_min hL hR.le hRL hB ht_ne hVB
    rwa [Real.coe_toNNReal t ht_pos.le] at hle
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht_pos : 0 < t := ht
    have ht_ne : t.toNNReal ≠ 0 := by
      intro h0
      have : t ≤ 0 := Real.toNNReal_eq_zero.mp h0
      linarith
    exact tendsto_block2Torus_fixed_time hd1 ht_ne hR.le hB hV_meas hVB

end

end SharpTorus
