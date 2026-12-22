module

public import Torus.Problem
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.Independence.CharacteristicFunction
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Analysis.Normed.Group.FunctionSeries
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Torus.Compat

@[expose] public section

namespace SharpTorus

open MeasureTheory ProbabilityTheory ProbabilityTheory.BrownianReal Filter OMA.S_arxiv_2307_10325
open scoped ENNReal NNReal Topology BigOperators RealInnerProductSpace Classical

noncomputable section

/-! ### Section 1: Dyadic lengths and Schauder tent functions -/

/-- Length of `[0, t] ∩ [j / 2^n, (j + 1) / 2^n]`. -/
def dyadLen (n j : ℕ) (t : ℝ) : ℝ :=
  max 0 (min t (((j : ℝ) + 1) / (2 : ℝ) ^ n) - (j : ℝ) / (2 : ℝ) ^ n)

lemma dyadLen_nonneg (n j : ℕ) (t : ℝ) : 0 ≤ dyadLen n j t :=
  le_max_left _ _

lemma dyadLen_le_inv_two_pow (n j : ℕ) (t : ℝ) : dyadLen n j t ≤ ((2 : ℝ) ^ n)⁻¹ := by
  unfold dyadLen
  refine max_le (by positivity) ?_
  have h1 : min t (((j : ℝ) + 1) / (2 : ℝ) ^ n) ≤ ((j : ℝ) + 1) / (2 : ℝ) ^ n := min_le_right _ _
  have h2 : ((j : ℝ) + 1) / (2 : ℝ) ^ n - (j : ℝ) / (2 : ℝ) ^ n = ((2 : ℝ) ^ n)⁻¹ := by
    rw [add_div, add_sub_cancel_left, one_div]
  linarith

lemma dyadLen_eq_zero_of_le {n j : ℕ} {t : ℝ} (h : t ≤ (j : ℝ) / (2 : ℝ) ^ n) :
    dyadLen n j t = 0 := by
  unfold dyadLen
  exact max_eq_left (sub_nonpos.mpr ((min_le_left _ _).trans h))

lemma dyadLen_zero (n j : ℕ) : dyadLen n j 0 = 0 :=
  dyadLen_eq_zero_of_le (by positivity)

lemma dyadLen_eq_inv_of_le {n j : ℕ} {t : ℝ} (h : ((j : ℝ) + 1) / (2 : ℝ) ^ n ≤ t) :
    dyadLen n j t = ((2 : ℝ) ^ n)⁻¹ := by
  unfold dyadLen
  rw [min_eq_right h]
  have hsub : ((j : ℝ) + 1) / (2 : ℝ) ^ n - (j : ℝ) / (2 : ℝ) ^ n = ((2 : ℝ) ^ n)⁻¹ := by
    rw [add_div, add_sub_cancel_left, one_div]
  rw [hsub]
  exact max_eq_right (by positivity)

lemma continuous_dyadLen (n j : ℕ) : Continuous (dyadLen n j) := by
  unfold dyadLen
  fun_prop

lemma dyadLen_split (n k : ℕ) (t : ℝ) :
    dyadLen n k t = dyadLen (n + 1) (2 * k) t + dyadLen (n + 1) (2 * k + 1) t := by
  have hL : (k : ℝ) / (2 : ℝ) ^ n = ((2 * k : ℕ) : ℝ) / (2 : ℝ) ^ (n + 1) := by
    push_cast
    rw [pow_succ]
    field_simp
  have hR : ((k : ℝ) + 1) / (2 : ℝ) ^ n = (((2 * k + 1 : ℕ) : ℝ) + 1) / (2 : ℝ) ^ (n + 1) := by
    push_cast
    rw [pow_succ]
    field_simp
    ring
  have hM : (((2 * k : ℕ) : ℝ) + 1) / (2 : ℝ) ^ (n + 1) =
      ((2 * k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (n + 1) := by
    push_cast
    rfl
  set L : ℝ := (k : ℝ) / (2 : ℝ) ^ n
  set M : ℝ := ((2 * k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (n + 1)
  set R : ℝ := ((k : ℝ) + 1) / (2 : ℝ) ^ n
  have hLM : L ≤ M := by
    rw [hL]
    apply div_le_div_of_nonneg_right _ (by positivity)
    push_cast
    linarith
  have hMR : M ≤ R := by
    rw [hR]
    apply div_le_div_of_nonneg_right _ (by positivity)
    push_cast
    linarith
  rcases le_total t M with htM | hMt
  · have hright : dyadLen (n + 1) (2 * k + 1) t = 0 := dyadLen_eq_zero_of_le htM
    rw [hright, add_zero]
    unfold dyadLen
    rw [← hL, hM, min_eq_left (htM.trans hMR), min_eq_left htM]
  · have hleft : dyadLen (n + 1) (2 * k) t = ((2 : ℝ) ^ (n + 1))⁻¹ := by
      apply dyadLen_eq_inv_of_le
      rwa [hM]
    have hML : M - L = ((2 : ℝ) ^ (n + 1))⁻¹ := by
      rw [hL]
      dsimp only [M]
      push_cast
      rw [add_div, add_sub_cancel_left, one_div]
    rw [hleft, ← hML]
    unfold dyadLen
    rw [← hR]
    have hmin : M ≤ min t R := le_min hMt hMR
    rw [max_eq_right (sub_nonneg.mpr (hLM.trans hmin)), max_eq_right (sub_nonneg.mpr hmin)]
    ring

lemma sum_range_two_mul (f : ℕ → ℝ) (m : ℕ) :
    ∑ j ∈ Finset.range (2 * m), f j = ∑ k ∈ Finset.range m, (f (2 * k) + f (2 * k + 1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
      ih, Finset.sum_range_succ, add_assoc]

lemma sum_dyadLen (N : ℕ) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    ∑ j ∈ Finset.range (2 ^ N), dyadLen N j s = s := by
  induction N with
  | zero =>
    simp only [pow_zero, Finset.range_one, Finset.sum_singleton, dyadLen, Nat.cast_zero,
      zero_add, div_one, sub_zero, min_eq_left hs1, max_eq_right hs0]
  | succ N ih =>
    rw [pow_succ', sum_range_two_mul]
    simp_rw [← dyadLen_split]
    exact ih

/-- Level-0 Schauder function, equal to `t` on `[0, 1]`. -/
def schauder0 (t : ℝ) : ℝ := dyadLen 0 0 t

lemma schauder0_zero : schauder0 0 = 0 := dyadLen_zero 0 0

lemma continuous_schauder0 : Continuous schauder0 := continuous_dyadLen 0 0

/-- Level-`n`, index-`k` Schauder tent function on `[0, 1]`. -/
def schauder (n : ℕ) (k : Fin (2 ^ n)) (t : ℝ) : ℝ :=
  Real.sqrt ((2 : ℝ) ^ n) * (dyadLen (n + 1) (2 * k.1) t - dyadLen (n + 1) (2 * k.1 + 1) t)

lemma schauder_zero (n : ℕ) (k : Fin (2 ^ n)) : schauder n k 0 = 0 := by
  simp [schauder, dyadLen_zero]

lemma continuous_schauder (n : ℕ) (k : Fin (2 ^ n)) : Continuous (schauder n k) := by
  unfold schauder
  exact continuous_const.mul ((continuous_dyadLen _ _).sub (continuous_dyadLen _ _))

lemma abs_schauder_le (n : ℕ) (k : Fin (2 ^ n)) (t : ℝ) :
    |schauder n k t| ≤ (2 * Real.sqrt ((2 : ℝ) ^ n))⁻¹ := by
  have ha0 := dyadLen_nonneg (n + 1) (2 * k.1) t
  have ha1 := dyadLen_le_inv_two_pow (n + 1) (2 * k.1) t
  have hb0 := dyadLen_nonneg (n + 1) (2 * k.1 + 1) t
  have hb1 := dyadLen_le_inv_two_pow (n + 1) (2 * k.1 + 1) t
  have hdiff : |dyadLen (n + 1) (2 * k.1) t - dyadLen (n + 1) (2 * k.1 + 1) t| ≤
      ((2 : ℝ) ^ (n + 1))⁻¹ := abs_le.mpr ⟨by linarith, by linarith⟩
  have hsqrt_pos : 0 < Real.sqrt ((2 : ℝ) ^ n) := Real.sqrt_pos.mpr (by positivity)
  have hmul : Real.sqrt ((2 : ℝ) ^ n) * ((2 : ℝ) ^ (n + 1))⁻¹ =
      (2 * Real.sqrt ((2 : ℝ) ^ n))⁻¹ := by
    have hsq : Real.sqrt ((2 : ℝ) ^ n) * Real.sqrt ((2 : ℝ) ^ n) = (2 : ℝ) ^ n :=
      Real.mul_self_sqrt (by positivity)
    refine eq_inv_of_mul_eq_one_right ?_
    calc
      (2 * Real.sqrt ((2 : ℝ) ^ n)) * (Real.sqrt ((2 : ℝ) ^ n) * ((2 : ℝ) ^ (n + 1))⁻¹)
          = 2 * (Real.sqrt ((2 : ℝ) ^ n) * Real.sqrt ((2 : ℝ) ^ n)) * ((2 : ℝ) ^ (n + 1))⁻¹ := by
            ring
      _ = (2 : ℝ) ^ (n + 1) * ((2 : ℝ) ^ (n + 1))⁻¹ := by rw [hsq, pow_succ']
      _ = 1 := mul_inv_cancel₀ (by positivity)
  calc
    |schauder n k t|
        = Real.sqrt ((2 : ℝ) ^ n) *
            |dyadLen (n + 1) (2 * k.1) t - dyadLen (n + 1) (2 * k.1 + 1) t| := by
          unfold schauder
          rw [abs_mul, abs_of_pos hsqrt_pos]
    _ ≤ Real.sqrt ((2 : ℝ) ^ n) * ((2 : ℝ) ^ (n + 1))⁻¹ :=
          mul_le_mul_of_nonneg_left hdiff hsqrt_pos.le
    _ = (2 * Real.sqrt ((2 : ℝ) ^ n))⁻¹ := hmul

lemma schauder_eq_zero_of_not_mem (n : ℕ) (k : Fin (2 ^ n)) (t : ℝ)
    (h : ¬ ((k.1 : ℝ) / (2 : ℝ) ^ n < t ∧ t < ((k.1 : ℝ) + 1) / (2 : ℝ) ^ n)) :
    schauder n k t = 0 := by
  have hL : (k.1 : ℝ) / (2 : ℝ) ^ n = ((2 * k.1 : ℕ) : ℝ) / (2 : ℝ) ^ (n + 1) := by
    push_cast
    rw [pow_succ]
    field_simp
  have hR : ((k.1 : ℝ) + 1) / (2 : ℝ) ^ n = (((2 * k.1 + 1 : ℕ) : ℝ) + 1) / (2 : ℝ) ^ (n + 1) := by
    push_cast
    rw [pow_succ]
    field_simp
    ring
  have hLM : ((2 * k.1 : ℕ) : ℝ) / (2 : ℝ) ^ (n + 1) ≤ ((2 * k.1 + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (n + 1) := by
    apply div_le_div_of_nonneg_right _ (by positivity)
    push_cast
    linarith
  have hMR : (((2 * k.1 : ℕ) : ℝ) + 1) / (2 : ℝ) ^ (n + 1) ≤
      (((2 * k.1 + 1 : ℕ) : ℝ) + 1) / (2 : ℝ) ^ (n + 1) := by
    apply div_le_div_of_nonneg_right _ (by positivity)
    push_cast
    linarith
  by_cases hlt : (k.1 : ℝ) / (2 : ℝ) ^ n < t
  · have hge : ((k.1 : ℝ) + 1) / (2 : ℝ) ^ n ≤ t := le_of_not_gt fun h2 ↦ h ⟨hlt, h2⟩
    rw [hR] at hge
    have h1 := dyadLen_eq_inv_of_le (hMR.trans hge)
    have h2 := dyadLen_eq_inv_of_le hge
    simp [schauder, h1, h2]
  · have hle : t ≤ (k.1 : ℝ) / (2 : ℝ) ^ n := le_of_not_gt hlt
    rw [hL] at hle
    have h1 := dyadLen_eq_zero_of_le hle
    have h2 := dyadLen_eq_zero_of_le (hle.trans hLM)
    simp [schauder, h1, h2]

/-- Partial covariance sum up to Schauder level `N`. -/
def covPartial (N : ℕ) (s t : ℝ) : ℝ :=
  schauder0 s * schauder0 t +
    ∑ n ∈ Finset.range N, ∑ k : Fin (2 ^ n), schauder n k s * schauder n k t

/-- Dyadic inner product at resolution `2^(-N)`. -/
def dyadInner (N : ℕ) (s t : ℝ) : ℝ :=
  (2 : ℝ) ^ N * ∑ j ∈ Finset.range (2 ^ N), dyadLen N j s * dyadLen N j t

lemma covPartial_eq_dyadInner (N : ℕ) (s t : ℝ) : covPartial N s t = dyadInner N s t := by
  induction N with
  | zero =>
    simp [covPartial, dyadInner, schauder0]
  | succ N ih =>
    unfold covPartial at ih ⊢
    rw [Finset.sum_range_succ, ← add_assoc, ih]
    unfold dyadInner
    rw [show (2 : ℕ) ^ (N + 1) = 2 * 2 ^ N by rw [pow_succ'], sum_range_two_mul,
      pow_succ', Finset.mul_sum, Finset.mul_sum]
    rw [← Fin.sum_univ_eq_sum_range (fun k ↦ (2 : ℝ) ^ N * (dyadLen N k s * dyadLen N k t))]
    rw [← Fin.sum_univ_eq_sum_range (fun k ↦ (2 : ℝ) * (2 : ℝ) ^ N *
      (dyadLen (N + 1) (2 * k) s * dyadLen (N + 1) (2 * k) t +
        dyadLen (N + 1) (2 * k + 1) s * dyadLen (N + 1) (2 * k + 1) t))]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [dyadLen_split N k.1 s, dyadLen_split N k.1 t]
    unfold schauder
    have hsq : Real.sqrt ((2 : ℝ) ^ N) * Real.sqrt ((2 : ℝ) ^ N) = (2 : ℝ) ^ N :=
      Real.mul_self_sqrt (by positivity)
    set a₁ := dyadLen (N + 1) (2 * k.1) s
    set b₁ := dyadLen (N + 1) (2 * k.1 + 1) s
    set a₂ := dyadLen (N + 1) (2 * k.1) t
    set b₂ := dyadLen (N + 1) (2 * k.1 + 1) t
    calc
      (2 : ℝ) ^ N * ((a₁ + b₁) * (a₂ + b₂)) +
          Real.sqrt ((2 : ℝ) ^ N) * (a₁ - b₁) * (Real.sqrt ((2 : ℝ) ^ N) * (a₂ - b₂))
          = (2 : ℝ) ^ N * ((a₁ + b₁) * (a₂ + b₂)) +
              (Real.sqrt ((2 : ℝ) ^ N) * Real.sqrt ((2 : ℝ) ^ N)) * ((a₁ - b₁) * (a₂ - b₂)) := by
            ring
      _ = (2 : ℝ) ^ N * ((a₁ + b₁) * (a₂ + b₂)) + (2 : ℝ) ^ N * ((a₁ - b₁) * (a₂ - b₂)) := by
            rw [hsq]
      _ = 2 * (2 : ℝ) ^ N * (a₁ * a₂ + b₁ * b₂) := by ring

lemma abs_dyadInner_sub_le_of_le (N : ℕ) {s t : ℝ} (hs0 : 0 ≤ s) (hst : s ≤ t) (ht1 : t ≤ 1) :
    |dyadInner N s t - s| ≤ ((2 : ℝ) ^ N)⁻¹ := by
  have hs1 : s ≤ 1 := hst.trans ht1
  have hsum := sum_dyadLen N hs0 hs1
  have heq : dyadInner N s t - s =
      ∑ j ∈ Finset.range (2 ^ N),
        dyadLen N j s * ((2 : ℝ) ^ N * dyadLen N j t - 1) := by
    calc
      dyadInner N s t - s
          = (2 : ℝ) ^ N * ∑ j ∈ Finset.range (2 ^ N), dyadLen N j s * dyadLen N j t -
              ∑ j ∈ Finset.range (2 ^ N), dyadLen N j s := by rw [dyadInner, hsum]
      _ = ∑ j ∈ Finset.range (2 ^ N),
            ((2 : ℝ) ^ N * (dyadLen N j s * dyadLen N j t) - dyadLen N j s) := by
            rw [Finset.mul_sum, Finset.sum_sub_distrib]
      _ = ∑ j ∈ Finset.range (2 ^ N),
            dyadLen N j s * ((2 : ℝ) ^ N * dyadLen N j t - 1) :=
            Finset.sum_congr rfl fun j _ ↦ by ring
  rw [heq]
  have hterm_zero : ∀ j : ℕ,
      ¬ ((j : ℝ) / (2 : ℝ) ^ N < s ∧ s < ((j : ℝ) + 1) / (2 : ℝ) ^ N) →
      dyadLen N j s * ((2 : ℝ) ^ N * dyadLen N j t - 1) = 0 := by
    intro j hj
    by_cases hlt : (j : ℝ) / (2 : ℝ) ^ N < s
    · have hge : ((j : ℝ) + 1) / (2 : ℝ) ^ N ≤ s := le_of_not_gt fun h2 ↦ hj ⟨hlt, h2⟩
      rw [dyadLen_eq_inv_of_le (hge.trans hst), mul_inv_cancel₀ (by positivity), sub_self, mul_zero]
    · rw [dyadLen_eq_zero_of_le (le_of_not_gt hlt), zero_mul]
  by_cases hex : ∃ j₀ ∈ Finset.range (2 ^ N),
      (j₀ : ℝ) / (2 : ℝ) ^ N < s ∧ s < ((j₀ : ℝ) + 1) / (2 : ℝ) ^ N
  · rcases hex with ⟨j₀, hj₀, hj₀_lt, hj₀_gt⟩
    have hcollapse :
        ∑ j ∈ Finset.range (2 ^ N), dyadLen N j s * ((2 : ℝ) ^ N * dyadLen N j t - 1) =
          dyadLen N j₀ s * ((2 : ℝ) ^ N * dyadLen N j₀ t - 1) := by
      refine Finset.sum_eq_single j₀ (fun j _ hne ↦ hterm_zero j ?_) (fun h ↦ (h hj₀).elim)
      intro hmem
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hle : ((j : ℝ) + 1) / (2 : ℝ) ^ N ≤ (j₀ : ℝ) / (2 : ℝ) ^ N := by
          apply div_le_div_of_nonneg_right _ (by positivity)
          exact_mod_cast Nat.succ_le_of_lt hlt
        linarith
      · have hle : ((j₀ : ℝ) + 1) / (2 : ℝ) ^ N ≤ (j : ℝ) / (2 : ℝ) ^ N := by
          apply div_le_div_of_nonneg_right _ (by positivity)
          exact_mod_cast Nat.succ_le_of_lt hgt
        linarith
    rw [hcollapse, abs_mul, abs_of_nonneg (dyadLen_nonneg N j₀ s)]
    have h1 : dyadLen N j₀ s ≤ ((2 : ℝ) ^ N)⁻¹ := dyadLen_le_inv_two_pow N j₀ s
    have h2 : |(2 : ℝ) ^ N * dyadLen N j₀ t - 1| ≤ 1 := by
      have hnn : 0 ≤ (2 : ℝ) ^ N * dyadLen N j₀ t :=
        mul_nonneg (by positivity) (dyadLen_nonneg N j₀ t)
      have hle1 : (2 : ℝ) ^ N * dyadLen N j₀ t ≤ 1 := by
        calc
          (2 : ℝ) ^ N * dyadLen N j₀ t ≤ (2 : ℝ) ^ N * ((2 : ℝ) ^ N)⁻¹ :=
            mul_le_mul_of_nonneg_left (dyadLen_le_inv_two_pow N j₀ t) (by positivity)
          _ = 1 := mul_inv_cancel₀ (by positivity)
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    calc
      dyadLen N j₀ s * |(2 : ℝ) ^ N * dyadLen N j₀ t - 1|
          ≤ ((2 : ℝ) ^ N)⁻¹ * 1 :=
            mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
      _ = ((2 : ℝ) ^ N)⁻¹ := mul_one _
  · push Not at hex
    have hzero :
        ∑ j ∈ Finset.range (2 ^ N), dyadLen N j s * ((2 : ℝ) ^ N * dyadLen N j t - 1) = 0 :=
      Finset.sum_eq_zero fun j hj ↦ hterm_zero j fun hmem ↦ (hex j hj hmem.1).not_gt hmem.2
    rw [hzero, abs_zero]
    positivity

lemma tendsto_covPartial {s t : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    Tendsto (fun N ↦ covPartial N s t) atTop (𝓝 (min s t)) := by
  simp_rw [covPartial_eq_dyadInner]
  have hbound : ∀ N, |dyadInner N s t - min s t| ≤ ((2 : ℝ) ^ N)⁻¹ := by
    intro N
    rcases le_total s t with hst | hts
    · rw [min_eq_left hst]
      exact abs_dyadInner_sub_le_of_le N hs.1 hst ht.2
    · rw [min_eq_right hts]
      have hsymm : dyadInner N s t = dyadInner N t s := by
        unfold dyadInner
        congr 1
        exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
      rw [hsymm]
      exact abs_dyadInner_sub_le_of_le N ht.1 hts hs.2
  have hgeom : Tendsto (fun N : ℕ ↦ ((2 : ℝ) ^ N)⁻¹) atTop (𝓝 0) := by
    simpa only [inv_pow] using
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num)
  exact tendsto_iff_norm_sub_tendsto_zero.mpr
    (squeeze_zero (fun _ ↦ norm_nonneg _) (fun N ↦ by simpa [Real.norm_eq_abs] using hbound N)
      hgeom)

/-! ### Section 2: Lévy–Ciesielski Brownian motion on `[0, 1]` -/

/-- Index type for i.i.d. standard Gaussian Haar coefficients on one unit block. -/
abbrev HaarIdx : Type := Unit ⊕ (Σ n : ℕ, Fin (2 ^ n))

/-- Probability space of Haar coefficients for one unit block `[0, 1]`. -/
abbrev BlockSpace : Type := HaarIdx → ℝ

/-- Product standard Gaussian measure on `BlockSpace`. -/
def blockMeasure : Measure BlockSpace :=
  Measure.infinitePi (fun _ : HaarIdx ↦ gaussianReal 0 1)

instance isProbabilityMeasure_blockMeasure : IsProbabilityMeasure blockMeasure := by
  unfold blockMeasure
  infer_instance

/-- Level-`n` Schauder layer at time `t`. -/
def blockLayer (n : ℕ) (t : ℝ) (ω : BlockSpace) : ℝ :=
  ∑ k : Fin (2 ^ n), ω (Sum.inr ⟨n, k⟩) * schauder n k t

/-- Uniform-in-`t` upper bound on `|blockLayer n t ω|`. -/
def layerBound (n : ℕ) (ω : BlockSpace) : ℝ :=
  (2 * Real.sqrt ((2 : ℝ) ^ n))⁻¹ *
    Finset.univ.sup' Finset.univ_nonempty (fun k : Fin (2 ^ n) ↦ |ω (Sum.inr ⟨n, k⟩)|)

lemma layerBound_nonneg (n : ℕ) (ω : BlockSpace) : 0 ≤ layerBound n ω := by
  unfold layerBound
  refine mul_nonneg (by positivity) ?_
  have h0 : (0 : Fin (2 ^ n)) ∈ Finset.univ := Finset.mem_univ _
  exact (abs_nonneg _).trans (Finset.le_sup' (fun k : Fin (2 ^ n) ↦ |ω (Sum.inr ⟨n, k⟩)|) h0)

lemma measurable_layerBound (n : ℕ) : Measurable (layerBound n) := by
  unfold layerBound
  refine measurable_const.mul ?_
  have h := Finset.measurable_sup' (s := (Finset.univ : Finset (Fin (2 ^ n)))) Finset.univ_nonempty
    (f := fun (k : Fin (2 ^ n)) (ω : BlockSpace) ↦ |ω (Sum.inr ⟨n, k⟩)|)
    fun k _ ↦ (measurable_pi_apply (a := (Sum.inr ⟨n, k⟩ : HaarIdx))).abs
  convert h using 1
  ext ω
  simp [Finset.sup'_apply]

lemma continuous_blockLayer (n : ℕ) (ω : BlockSpace) : Continuous (fun t ↦ blockLayer n t ω) := by
  unfold blockLayer
  exact continuous_finsetSum _ fun k _ ↦ continuous_const.mul (continuous_schauder n k)

lemma measurable_blockLayer (n : ℕ) (t : ℝ) : Measurable (blockLayer n t) := by
  unfold blockLayer
  exact Finset.measurable_sum _ fun k _ ↦
    (measurable_pi_apply (a := (Sum.inr ⟨n, k⟩ : HaarIdx))).mul measurable_const

lemma abs_blockLayer_le (n : ℕ) (t : ℝ) (ω : BlockSpace) :
    |blockLayer n t ω| ≤ layerBound n ω := by
  unfold blockLayer
  by_cases hex : ∃ k₀ : Fin (2 ^ n),
      (k₀.1 : ℝ) / (2 : ℝ) ^ n < t ∧ t < ((k₀.1 : ℝ) + 1) / (2 : ℝ) ^ n
  · rcases hex with ⟨k₀, hk₀_lt, hk₀_gt⟩
    have hcollapse :
        ∑ k : Fin (2 ^ n), ω (Sum.inr ⟨n, k⟩) * schauder n k t =
          ω (Sum.inr ⟨n, k₀⟩) * schauder n k₀ t := by
      refine Finset.sum_eq_single k₀ (fun k _ hne ↦ ?_) (fun h ↦ (h (Finset.mem_univ _)).elim)
      have h0 : schauder n k t = 0 := by
        apply schauder_eq_zero_of_not_mem
        intro hmem
        have hne' : k.1 ≠ k₀.1 := fun h ↦ hne (Fin.ext h)
        rcases lt_or_gt_of_ne hne' with hlt | hgt
        · have hle : ((k.1 : ℝ) + 1) / (2 : ℝ) ^ n ≤ (k₀.1 : ℝ) / (2 : ℝ) ^ n := by
            apply div_le_div_of_nonneg_right _ (by positivity)
            exact_mod_cast Nat.succ_le_of_lt hlt
          linarith
        · have hle : ((k₀.1 : ℝ) + 1) / (2 : ℝ) ^ n ≤ (k.1 : ℝ) / (2 : ℝ) ^ n := by
            apply div_le_div_of_nonneg_right _ (by positivity)
            exact_mod_cast Nat.succ_le_of_lt hgt
          linarith
      rw [h0, mul_zero]
    rw [hcollapse, abs_mul, mul_comm]
    unfold layerBound
    exact mul_le_mul (abs_schauder_le n k₀ t)
      (Finset.le_sup' (fun k : Fin (2 ^ n) ↦ |ω (Sum.inr ⟨n, k⟩)|) (Finset.mem_univ k₀))
      (abs_nonneg _) (by positivity)
  · push Not at hex
    have hzero : ∑ k : Fin (2 ^ n), ω (Sum.inr ⟨n, k⟩) * schauder n k t = 0 := by
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      rw [schauder_eq_zero_of_not_mem n k t (fun hmem ↦ (hex k hmem.1).not_gt hmem.2), mul_zero]
    rw [hzero, abs_zero]
    exact layerBound_nonneg n ω

/-- Measurable event where the uniform Schauder layer bounds are summable. -/
def goodSet : Set BlockSpace :=
  {ω | (∑' n : ℕ, ENNReal.ofReal (layerBound n ω)) ≠ ∞}

lemma measurableSet_goodSet : MeasurableSet goodSet := by
  unfold goodSet
  have hm : Measurable (fun ω : BlockSpace ↦ ∑' n : ℕ, ENNReal.ofReal (layerBound n ω)) :=
    Measurable.tsum fun n ↦ ENNReal.measurable_ofReal.comp (measurable_layerBound n)
  exact (measurableSet_eq_fun hm measurable_const).compl

lemma summable_layerBound_of_mem_goodSet {ω : BlockSpace} (hω : ω ∈ goodSet) :
    Summable (fun n : ℕ ↦ layerBound n ω) := by
  refine summable_of_sum_range_le (c := (∑' n : ℕ, ENNReal.ofReal (layerBound n ω)).toReal)
    (fun n ↦ layerBound_nonneg n ω) fun N ↦ ?_
  rw [← ENNReal.toReal_ofReal (Finset.sum_nonneg fun n _ ↦ layerBound_nonneg n ω)]
  refine ENNReal.toReal_mono hω ?_
  rw [ENNReal.ofReal_sum_of_nonneg fun n _ ↦ layerBound_nonneg n ω]
  exact ENNReal.sum_le_tsum (Finset.range N)

lemma elem_linear_le_quartic {a lam : ℝ} (ha : 0 ≤ a) (hlam : 0 < lam) :
    a ≤ lam + lam⁻¹ ^ 3 * a ^ 4 := by
  rcases le_total a lam with h | h
  · have hnn : 0 ≤ lam⁻¹ ^ 3 * a ^ 4 := by positivity
    linarith
  · have h1 : (1 : ℝ) ≤ (a / lam) ^ 3 := one_le_pow₀ ((one_le_div hlam).mpr h)
    have h2 : a ≤ a * (a / lam) ^ 3 := by nlinarith
    have h3 : a * (a / lam) ^ 3 = lam⁻¹ ^ 3 * a ^ 4 := by
      rw [div_eq_mul_inv, mul_pow]
      ring
    linarith

lemma lintegral_pow_four_gaussianReal_lt_top :
    (∫⁻ x : ℝ, ENNReal.ofReal (x ^ 4) ∂gaussianReal 0 1) < ∞ := by
  have hmem : MemLp (id : ℝ → ℝ) 4 (gaussianReal 0 1) := memLp_id_gaussianReal 4
  have hint : Integrable (fun x : ℝ ↦ ‖(id x : ℝ)‖ ^ (4 : ℕ)) (gaussianReal 0 1) :=
    hmem.integrable_norm_pow (by norm_num)
  have hint' : Integrable (fun x : ℝ ↦ x ^ 4) (gaussianReal 0 1) := by
    refine hint.congr (.of_forall fun x ↦ ?_)
    change |x| ^ 4 = x ^ 4
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs, ← pow_mul]
  exact (hasFiniteIntegral_iff_ofReal (.of_forall fun x ↦ by positivity)).mp hint'.hasFiniteIntegral

lemma ae_mem_goodSet : ∀ᵐ ω ∂blockMeasure, ω ∈ goodSet := by
  set C4 : ℝ≥0∞ := ∫⁻ x : ℝ, ENNReal.ofReal (x ^ 4) ∂gaussianReal 0 1
  have hC4_lt : C4 < ∞ := lintegral_pow_four_gaussianReal_lt_top
  have hcoord : ∀ α : HaarIdx,
      (∫⁻ ω, ENNReal.ofReal (ω α ^ 4) ∂blockMeasure) = C4 := by
    intro α
    have hmp := measurePreserving_eval_infinitePi (fun _ : HaarIdx ↦ gaussianReal 0 1) α
    exact hmp.lintegral_comp (ENNReal.measurable_ofReal.comp (measurable_id.pow_const 4))
  have hterm : ∀ n : ℕ,
      (∫⁻ ω, ENNReal.ofReal (layerBound n ω) ∂blockMeasure) ≤
        ENNReal.ofReal ((1 / 2 : ℝ) * ((4 / 3 : ℝ) / Real.sqrt 2) ^ n) +
          ENNReal.ofReal ((1 / 2 : ℝ) * ((27 / 64 : ℝ) * Real.sqrt 2) ^ n) * C4 := by
    intro n
    have hsqrt_pow : Real.sqrt ((2 : ℝ) ^ n) = (Real.sqrt 2) ^ n := by
      induction n with
      | zero => simp
      | succ k ih => rw [pow_succ, Real.sqrt_mul (by positivity), ih, pow_succ]
    set lam : ℝ := (4 / 3 : ℝ) ^ n
    have hlam : 0 < lam := by positivity
    have hpt : ∀ ω : BlockSpace,
        ENNReal.ofReal (layerBound n ω) ≤
          ENNReal.ofReal ((1 / 2 : ℝ) * ((4 / 3 : ℝ) / Real.sqrt 2) ^ n) +
            ENNReal.ofReal ((2 * Real.sqrt ((2 : ℝ) ^ n))⁻¹ * lam⁻¹ ^ 3) *
              ∑ k : Fin (2 ^ n), ENNReal.ofReal (ω (Sum.inr ⟨n, k⟩) ^ 4) := by
      intro ω
      set M := Finset.univ.sup' Finset.univ_nonempty
        (fun k : Fin (2 ^ n) ↦ |ω (Sum.inr ⟨n, k⟩)|) with hM_def
      have hM0 : 0 ≤ M :=
        (abs_nonneg _).trans (Finset.le_sup' (fun k : Fin (2 ^ n) ↦ |ω (Sum.inr ⟨n, k⟩)|)
          (Finset.mem_univ ⟨0, by positivity⟩))
      have hM4 : M ^ 4 ≤ ∑ k : Fin (2 ^ n), ω (Sum.inr ⟨n, k⟩) ^ 4 := by
        obtain ⟨k₀, _, hk₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
          (fun k : Fin (2 ^ n) ↦ |ω (Sum.inr ⟨n, k⟩)|)
        rw [hM_def, hk₀]
        have h4 : |ω (Sum.inr ⟨n, k₀⟩)| ^ 4 = ω (Sum.inr ⟨n, k₀⟩) ^ 4 := by
          rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs, ← pow_mul]
        rw [h4]
        exact Finset.single_le_sum (f := fun k : Fin (2 ^ n) ↦ ω (Sum.inr ⟨n, k⟩) ^ 4)
          (fun k _ ↦ by positivity) (Finset.mem_univ k₀)
      have hstep : layerBound n ω ≤
          (1 / 2 : ℝ) * ((4 / 3 : ℝ) / Real.sqrt 2) ^ n +
            ((2 * Real.sqrt ((2 : ℝ) ^ n))⁻¹ * lam⁻¹ ^ 3) *
              ∑ k : Fin (2 ^ n), ω (Sum.inr ⟨n, k⟩) ^ 4 := by
        have h1 := elem_linear_le_quartic hM0 hlam
        have h2 : M ≤ lam + lam⁻¹ ^ 3 * ∑ k : Fin (2 ^ n), ω (Sum.inr ⟨n, k⟩) ^ 4 :=
          h1.trans (add_le_add_right (mul_le_mul_of_nonneg_left hM4 (by positivity)) lam)
        have h3 : layerBound n ω ≤
            (2 * Real.sqrt ((2 : ℝ) ^ n))⁻¹ * lam +
              ((2 * Real.sqrt ((2 : ℝ) ^ n))⁻¹ * lam⁻¹ ^ 3) *
                ∑ k : Fin (2 ^ n), ω (Sum.inr ⟨n, k⟩) ^ 4 := by
          unfold layerBound
          have := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ (2 * Real.sqrt ((2 : ℝ) ^ n))⁻¹)
          linarith
        have hcoeff : (2 * Real.sqrt ((2 : ℝ) ^ n))⁻¹ * lam =
            (1 / 2 : ℝ) * ((4 / 3 : ℝ) / Real.sqrt 2) ^ n := by
          dsimp only [lam]
          rw [hsqrt_pow, div_pow (4 / 3 : ℝ) (Real.sqrt 2) n, div_eq_mul_inv ((4 / 3 : ℝ) ^ n),
            mul_inv]
          ring
        linarith
      calc
        ENNReal.ofReal (layerBound n ω)
            ≤ ENNReal.ofReal ((1 / 2 : ℝ) * ((4 / 3 : ℝ) / Real.sqrt 2) ^ n +
                ((2 * Real.sqrt ((2 : ℝ) ^ n))⁻¹ * lam⁻¹ ^ 3) *
                  ∑ k : Fin (2 ^ n), ω (Sum.inr ⟨n, k⟩) ^ 4) := ENNReal.ofReal_le_ofReal hstep
        _ = ENNReal.ofReal ((1 / 2 : ℝ) * ((4 / 3 : ℝ) / Real.sqrt 2) ^ n) +
              ENNReal.ofReal (((2 * Real.sqrt ((2 : ℝ) ^ n))⁻¹ * lam⁻¹ ^ 3) *
                ∑ k : Fin (2 ^ n), ω (Sum.inr ⟨n, k⟩) ^ 4) :=
              ENNReal.ofReal_add (by positivity) (by positivity)
        _ = ENNReal.ofReal ((1 / 2 : ℝ) * ((4 / 3 : ℝ) / Real.sqrt 2) ^ n) +
              ENNReal.ofReal ((2 * Real.sqrt ((2 : ℝ) ^ n))⁻¹ * lam⁻¹ ^ 3) *
                ∑ k : Fin (2 ^ n), ENNReal.ofReal (ω (Sum.inr ⟨n, k⟩) ^ 4) := by
              congr 1
              rw [ENNReal.ofReal_mul (by positivity),
                ENNReal.ofReal_sum_of_nonneg (fun k _ ↦ by positivity)]
    have hcoeff2 : (2 * Real.sqrt ((2 : ℝ) ^ n))⁻¹ * lam⁻¹ ^ 3 * (2 : ℝ) ^ n =
        (1 / 2 : ℝ) * ((27 / 64 : ℝ) * Real.sqrt 2) ^ n := by
      dsimp only [lam]
      have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
      have h2eq : (2 : ℝ) ^ n = (Real.sqrt 2) ^ n * (Real.sqrt 2) ^ n := by
        rw [← mul_pow, hsq2]
      have hlam3 : (((4 / 3 : ℝ) ^ n)⁻¹) ^ 3 = (27 / 64 : ℝ) ^ n := by
        rw [← inv_pow, ← pow_mul, mul_comm n 3, pow_mul]
        norm_num
      rw [hsqrt_pow, hlam3, h2eq, mul_pow]
      have hne : (Real.sqrt 2) ^ n ≠ 0 := by positivity
      field_simp [hne]
    have hmeas_sum : Measurable
        (fun ω : BlockSpace ↦ ∑ k : Fin (2 ^ n), ENNReal.ofReal (ω (Sum.inr ⟨n, k⟩) ^ 4)) :=
      Finset.measurable_sum _ fun k _ ↦
        ENNReal.measurable_ofReal.comp ((measurable_pi_apply (a := (Sum.inr ⟨n, k⟩ : HaarIdx))).pow_const 4)
    calc
      ∫⁻ ω, ENNReal.ofReal (layerBound n ω) ∂blockMeasure
          ≤ ∫⁻ ω, (ENNReal.ofReal ((1 / 2 : ℝ) * ((4 / 3 : ℝ) / Real.sqrt 2) ^ n) +
              ENNReal.ofReal ((2 * Real.sqrt ((2 : ℝ) ^ n))⁻¹ * lam⁻¹ ^ 3) *
                ∑ k : Fin (2 ^ n), ENNReal.ofReal (ω (Sum.inr ⟨n, k⟩) ^ 4)) ∂blockMeasure :=
            lintegral_mono hpt
      _ = ENNReal.ofReal ((1 / 2 : ℝ) * ((4 / 3 : ℝ) / Real.sqrt 2) ^ n) +
            ENNReal.ofReal ((2 * Real.sqrt ((2 : ℝ) ^ n))⁻¹ * lam⁻¹ ^ 3) *
              ∑ k : Fin (2 ^ n), ∫⁻ ω, ENNReal.ofReal (ω (Sum.inr ⟨n, k⟩) ^ 4) ∂blockMeasure := by
            rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
              lintegral_const_mul _ hmeas_sum,
              lintegral_finsetSum (f := fun (k : Fin (2 ^ n)) (ω : BlockSpace) ↦
                ENNReal.ofReal (ω (Sum.inr ⟨n, k⟩) ^ 4)) Finset.univ fun k _ ↦
                ENNReal.measurable_ofReal.comp
                  ((measurable_pi_apply (a := (Sum.inr ⟨n, k⟩ : HaarIdx))).pow_const 4)]
      _ = ENNReal.ofReal ((1 / 2 : ℝ) * ((4 / 3 : ℝ) / Real.sqrt 2) ^ n) +
            ENNReal.ofReal ((1 / 2 : ℝ) * ((27 / 64 : ℝ) * Real.sqrt 2) ^ n) * C4 := by
            simp_rw [hcoord]
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              ← mul_assoc, ← ENNReal.ofReal_natCast, Nat.cast_pow, Nat.cast_ofNat,
              ← ENNReal.ofReal_mul (by positivity), hcoeff2]
  have hr1_lt : (4 / 3 : ℝ) / Real.sqrt 2 < 1 := by
    have hsq : ((4 / 3 : ℝ) / Real.sqrt 2) ^ 2 < 1 ^ 2 := by
      rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    nlinarith [div_nonneg (by norm_num : (0 : ℝ) ≤ 4 / 3) (Real.sqrt_nonneg 2)]
  have hr2_lt : (27 / 64 : ℝ) * Real.sqrt 2 < 1 := by
    have hsq : ((27 / 64 : ℝ) * Real.sqrt 2) ^ 2 < 1 ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    nlinarith [mul_nonneg (by norm_num : (0 : ℝ) ≤ 27 / 64) (Real.sqrt_nonneg 2)]
  have hsum1 : Summable (fun n : ℕ ↦ (1 / 2 : ℝ) * ((4 / 3 : ℝ) / Real.sqrt 2) ^ n) :=
    (summable_geometric_of_lt_one (by positivity) hr1_lt).mul_left _
  have hsum2 : Summable (fun n : ℕ ↦ (1 / 2 : ℝ) * ((27 / 64 : ℝ) * Real.sqrt 2) ^ n) :=
    (summable_geometric_of_lt_one (by positivity) hr2_lt).mul_left _
  have hfin : (∫⁻ ω, ∑' n : ℕ, ENNReal.ofReal (layerBound n ω) ∂blockMeasure) < ∞ := by
    rw [lintegral_tsum (f := fun n ω ↦ ENNReal.ofReal (layerBound n ω))
      (fun n ↦ (ENNReal.measurable_ofReal.comp (measurable_layerBound n)).aemeasurable)]
    refine lt_of_le_of_lt (ENNReal.tsum_le_tsum hterm) ?_
    rw [ENNReal.tsum_add, ENNReal.tsum_mul_right]
    refine ENNReal.add_lt_top.mpr ⟨?_, ENNReal.mul_lt_top ?_ hC4_lt⟩
    · rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsum1]
      exact ENNReal.ofReal_lt_top
    · rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsum2]
      exact ENNReal.ofReal_lt_top
  filter_upwards [ae_lt_top (Measurable.tsum fun n ↦
    ENNReal.measurable_ofReal.comp (measurable_layerBound n)) hfin.ne] with ω hω
  exact hω.ne

/-- Finite truncation of the Schauder expansion up to level `N`. -/
def blockPartial (N : ℕ) (t : ℝ) (ω : BlockSpace) : ℝ :=
  ω (Sum.inl ()) * schauder0 t + ∑ n ∈ Finset.range N, blockLayer n t ω

lemma measurable_blockPartial (N : ℕ) (t : ℝ) : Measurable (blockPartial N t) := by
  unfold blockPartial
  exact ((measurable_pi_apply (a := (Sum.inl () : HaarIdx))).mul measurable_const).add
    (Finset.measurable_sum _ fun n _ ↦ measurable_blockLayer n t)

/-- 1D Brownian motion on `[0, 1]` (zero outside `goodSet`), continuous for every `ω`. -/
def blockBM (t : ℝ) (ω : BlockSpace) : ℝ :=
  if ω ∈ goodSet then
    ω (Sum.inl ()) * schauder0 t + ∑' n : ℕ, blockLayer n t ω
  else 0

lemma blockBM_zero (ω : BlockSpace) : blockBM 0 ω = 0 := by
  unfold blockBM
  split_ifs with h
  · have hlay : ∀ n, blockLayer n 0 ω = 0 := fun n ↦ by
      simp [blockLayer, schauder_zero]
    simp [schauder0_zero, hlay]
  · rfl

lemma continuous_blockBM (ω : BlockSpace) : Continuous (fun t ↦ blockBM t ω) := by
  unfold blockBM
  split_ifs with h
  · refine (continuous_const.mul continuous_schauder0).add ?_
    exact continuous_tsum (fun n ↦ continuous_blockLayer n ω)
      (summable_layerBound_of_mem_goodSet h)
      (fun n t ↦ by simpa [Real.norm_eq_abs] using abs_blockLayer_le n t ω)
  · exact continuous_const

lemma tendsto_blockPartial_of_mem_goodSet {ω : BlockSpace} (hω : ω ∈ goodSet) (t : ℝ) :
    Tendsto (fun N ↦ blockPartial N t ω) atTop (𝓝 (blockBM t ω)) := by
  unfold blockPartial blockBM
  rw [if_pos hω]
  have hs : Summable (fun n ↦ blockLayer n t ω) :=
    Summable.of_norm_bounded (summable_layerBound_of_mem_goodSet hω)
      (fun n ↦ by simpa [Real.norm_eq_abs] using abs_blockLayer_le n t ω)
  exact tendsto_const_nhds.add hs.hasSum.tendsto_sum_nat

lemma measurable_blockBM (t : ℝ) : Measurable (blockBM t) := by
  refine measurable_of_tendsto_metrizable
    (f := fun N ω ↦ if ω ∈ goodSet then blockPartial N t ω else 0) ?_ ?_
  · intro N
    exact Measurable.ite measurableSet_goodSet (measurable_blockPartial N t) measurable_const
  · refine tendsto_pi_nhds.mpr fun ω ↦ ?_
    by_cases hω : ω ∈ goodSet
    · simp only [if_pos hω]
      exact tendsto_blockPartial_of_mem_goodSet hω t
    · simp only [if_neg hω, blockBM]
      exact tendsto_const_nhds

/-- Finite set of Haar indices up to level `N`. -/
def haarFinset (N : ℕ) : Finset HaarIdx :=
  insert (Sum.inl ()) ((Finset.range N).biUnion fun n ↦
    Finset.univ.image fun k : Fin (2 ^ n) ↦ Sum.inr ⟨n, k⟩)

lemma sum_haarFinset (N : ℕ) (f : HaarIdx → ℝ) :
    ∑ α ∈ haarFinset N, f α =
      f (Sum.inl ()) + ∑ n ∈ Finset.range N, ∑ k : Fin (2 ^ n), f (Sum.inr ⟨n, k⟩) := by
  unfold haarFinset
  have hnot : (Sum.inl () : HaarIdx) ∉ (Finset.range N).biUnion fun n ↦
      Finset.univ.image fun k : Fin (2 ^ n) ↦ Sum.inr ⟨n, k⟩ := by
    simp
  rw [Finset.sum_insert hnot]
  congr 1
  rw [Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [Finset.sum_image]
    intro a _ b _ hab
    have h1 := Sum.inr.inj hab
    exact eq_of_heq (Sigma.mk.inj_iff.mp h1).2
  · intro n₁ _ n₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at hx1 hx2
    rcases hx1 with ⟨k₁, rfl⟩
    rcases hx2 with ⟨k₂, h2⟩
    exact hne (Sigma.mk.inj_iff.mp (Sum.inr.inj h2)).1.symm

lemma charFun_blockBM_lincomb {ι : Type*} (s : Finset ι) (c u : ι → ℝ)
    (hu : ∀ j ∈ s, u j ∈ Set.Icc (0 : ℝ) 1) :
    (∫ ω, Complex.exp (((∑ j ∈ s, c j * blockBM (u j) ω : ℝ) : ℂ) * Complex.I) ∂blockMeasure) =
      Complex.exp (-(∑ j ∈ s, ∑ k ∈ s, c j * c k * min (u j) (u k) : ℝ) / 2) := by
  let wt : HaarIdx → ℝ := fun α ↦ match α with
    | Sum.inl () => ∑ j ∈ s, c j * schauder0 (u j)
    | Sum.inr ⟨n, k⟩ => ∑ j ∈ s, c j * schauder n k (u j)
  have hpart : ∀ N ω,
      ∑ j ∈ s, c j * blockPartial N (u j) ω = ∑ α ∈ haarFinset N, wt α * ω α := by
    intro N ω
    rw [sum_haarFinset]
    calc
      ∑ j ∈ s, c j * blockPartial N (u j) ω
          = (∑ j ∈ s, c j * (ω (Sum.inl ()) * schauder0 (u j))) +
              ∑ j ∈ s, c j * ∑ n ∈ Finset.range N, blockLayer n (u j) ω := by
            simp_rw [blockPartial, mul_add, Finset.sum_add_distrib]
      _ = wt (Sum.inl ()) * ω (Sum.inl ()) +
            ∑ n ∈ Finset.range N, ∑ k : Fin (2 ^ n),
              wt (Sum.inr ⟨n, k⟩) * ω (Sum.inr ⟨n, k⟩) := by
            congr 1
            · dsimp only [wt]
              rw [Finset.sum_mul]
              exact Finset.sum_congr rfl fun j _ ↦ by ring
            · simp_rw [blockLayer, Finset.mul_sum]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun n _ ↦ ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              dsimp only [wt]
              rw [Finset.sum_mul]
              exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hwt_sq : ∀ N,
      ∑ α ∈ haarFinset N, wt α ^ 2 =
        ∑ j ∈ s, ∑ k ∈ s, c j * c k * covPartial N (u j) (u k) := by
    intro N
    rw [sum_haarFinset]
    have h0 : wt (Sum.inl ()) ^ 2 =
        ∑ j ∈ s, ∑ k ∈ s, c j * c k * (schauder0 (u j) * schauder0 (u k)) := by
      dsimp only [wt]
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    have h1 :
        ∑ n ∈ Finset.range N, ∑ r : Fin (2 ^ n), wt (Sum.inr ⟨n, r⟩) ^ 2 =
          ∑ j ∈ s, ∑ k ∈ s, c j * c k *
            ∑ n ∈ Finset.range N, ∑ r : Fin (2 ^ n), schauder n r (u j) * schauder n r (u k) := by
      calc
        ∑ n ∈ Finset.range N, ∑ r : Fin (2 ^ n), wt (Sum.inr ⟨n, r⟩) ^ 2
            = ∑ n ∈ Finset.range N, ∑ r : Fin (2 ^ n),
                ∑ j ∈ s, ∑ k ∈ s, c j * c k * (schauder n r (u j) * schauder n r (u k)) := by
              refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
              dsimp only [wt]
              rw [sq, Finset.sum_mul]
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun k _ ↦ by ring
        _ = ∑ j ∈ s, ∑ k ∈ s, ∑ n ∈ Finset.range N, ∑ r : Fin (2 ^ n),
              c j * c k * (schauder n r (u j) * schauder n r (u k)) := by
              trans ∑ n ∈ Finset.range N, ∑ j ∈ s, ∑ r : Fin (2 ^ n),
                ∑ k ∈ s, c j * c k * (schauder n r (u j) * schauder n r (u k))
              · exact Finset.sum_congr rfl fun n _ ↦ Finset.sum_comm
              · rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun j _ ↦ ?_
                trans ∑ n ∈ Finset.range N, ∑ k ∈ s, ∑ r : Fin (2 ^ n),
                  c j * c k * (schauder n r (u j) * schauder n r (u k))
                · exact Finset.sum_congr rfl fun n _ ↦ Finset.sum_comm
                · exact Finset.sum_comm
        _ = ∑ j ∈ s, ∑ k ∈ s, c j * c k *
              ∑ n ∈ Finset.range N, ∑ r : Fin (2 ^ n),
                schauder n r (u j) * schauder n r (u k) := by
              refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
              simp_rw [Finset.mul_sum]
    rw [h0, h1]
    simp_rw [covPartial, mul_add, Finset.sum_add_distrib]
  have hcfN : ∀ N,
      (∫ ω, Complex.exp (((∑ j ∈ s, c j * blockPartial N (u j) ω : ℝ) : ℂ) * Complex.I)
        ∂blockMeasure) =
        Complex.exp (-(∑ j ∈ s, ∑ k ∈ s, c j * c k * covPartial N (u j) (u k) : ℝ) / 2) := by
    intro N
    simp_rw [hpart N]
    let X : HaarIdx → BlockSpace → ℝ := fun α ω ↦ wt α * ω α
    have hind : iIndepFun X blockMeasure :=
      iIndepFun_infinitePi (P := fun _ : HaarIdx ↦ gaussianReal 0 1)
        (X := fun α (x : ℝ) ↦ wt α * x) (fun α ↦ measurable_const.mul measurable_id)
    have hprod := (hind.restrict (haarFinset N)).charFun_map_fun_finsetSum_eq_prod (X := X)
      (fun α _ ↦ (measurable_const.mul (measurable_pi_apply (a := α))).aemeasurable)
    have hval :
        charFun (blockMeasure.map fun ω ↦ ∑ α ∈ haarFinset N, X α ω) 1 =
          ∏ α ∈ haarFinset N, charFun (blockMeasure.map (X α)) 1 := by
      simpa only [Finset.prod_apply] using congrFun hprod (1 : ℝ)
    have hlhs :
        charFun (blockMeasure.map fun ω ↦ ∑ α ∈ haarFinset N, X α ω) 1 =
          ∫ ω, Complex.exp (((∑ α ∈ haarFinset N, X α ω : ℝ) : ℂ) * Complex.I)
            ∂blockMeasure := by
      rw [charFun_apply_real, integral_map]
      · simp
      · exact (Finset.measurable_sum _ fun α _ ↦
          measurable_const.mul (measurable_pi_apply (a := α))).aemeasurable
      · fun_prop
    have hfac : ∀ α : HaarIdx,
        charFun (blockMeasure.map (X α)) 1 =
          Complex.exp (-((wt α ^ 2 : ℝ) : ℂ) / 2) := by
      intro α
      change charFun (blockMeasure.map fun ω ↦ wt α * ω α) 1 = _
      rw [charFun_map_mul_comp (measurable_pi_apply (a := α)).aemeasurable]
      have hmap : blockMeasure.map (fun ω : BlockSpace ↦ ω α) = gaussianReal 0 1 :=
        Measure.infinitePi_map_eval (μ := fun _ : HaarIdx ↦ gaussianReal 0 1) α
      rw [hmap, charFun_gaussianReal]
      simp [sq, neg_div]
    calc
      ∫ ω, Complex.exp (((∑ α ∈ haarFinset N, wt α * ω α : ℝ) : ℂ) * Complex.I) ∂blockMeasure
          = charFun (blockMeasure.map fun ω ↦ ∑ α ∈ haarFinset N, X α ω) 1 := hlhs.symm
      _ = ∏ α ∈ haarFinset N, charFun (blockMeasure.map (X α)) 1 := hval
      _ = ∏ α ∈ haarFinset N, Complex.exp (-((wt α ^ 2 : ℝ) : ℂ) / 2) :=
            Finset.prod_congr rfl fun α _ ↦ hfac α
      _ = Complex.exp (-(∑ j ∈ s, ∑ k ∈ s, c j * c k * covPartial N (u j) (u k) : ℝ) / 2) := by
            rw [← Complex.exp_sum, ← Finset.sum_div, Finset.sum_neg_distrib,
              ← Complex.ofReal_sum, hwt_sq N]
  have htend_lhs :
      Tendsto (fun N ↦
        ∫ ω, Complex.exp (((∑ j ∈ s, c j * blockPartial N (u j) ω : ℝ) : ℂ) * Complex.I)
          ∂blockMeasure)
        atTop
        (𝓝 (∫ ω, Complex.exp (((∑ j ∈ s, c j * blockBM (u j) ω : ℝ) : ℂ) * Complex.I)
          ∂blockMeasure)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ)) ?_ (integrable_const 1) ?_ ?_
    · intro N
      have hm : Measurable (fun ω ↦ ∑ j ∈ s, c j * blockPartial N (u j) ω) :=
        Finset.measurable_sum _ fun j _ ↦ measurable_const.mul (measurable_blockPartial N (u j))
      exact ((Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp continuous_id).mul continuous_const)).measurable.comp
        hm).aestronglyMeasurable
    · intro N
      refine .of_forall fun ω ↦ ?_
      rw [Complex.norm_exp_ofReal_mul_I]
    · filter_upwards [ae_mem_goodSet] with ω hω
      refine (Complex.continuous_exp.continuousAt.tendsto).comp ?_
      refine ((Complex.continuous_ofReal.continuousAt.tendsto).comp ?_).mul_const Complex.I
      exact tendsto_finsetSum s fun j _ ↦
        (tendsto_blockPartial_of_mem_goodSet hω (u j)).const_mul (c j)
  have htend_rhs :
      Tendsto (fun N ↦
        Complex.exp (-(∑ j ∈ s, ∑ k ∈ s, c j * c k * covPartial N (u j) (u k) : ℝ) / 2))
        atTop
        (𝓝 (Complex.exp (-(∑ j ∈ s, ∑ k ∈ s, c j * c k * min (u j) (u k) : ℝ) / 2))) := by
    refine (Complex.continuous_exp.continuousAt.tendsto).comp ?_
    refine ((Complex.continuous_ofReal.continuousAt.tendsto).comp ?_).neg.div_const 2
    exact tendsto_finsetSum s fun j hj ↦ tendsto_finsetSum s fun k hk ↦
      (tendsto_covPartial (hu j hj) (hu k hk)).const_mul (c j * c k)
  exact tendsto_nhds_unique htend_lhs (by simpa only [hcfN] using htend_rhs)

/-! ### Section 3: Glued 1D Brownian motion on `ℝ≥0` -/

/-- Space of independent unit-block Brownian motions glued on `[0, ∞)`. -/
abbrev RealBMSpace : Type := ℕ → BlockSpace

/-- Product measure on `RealBMSpace`. -/
def realBMMeasure : Measure RealBMSpace :=
  Measure.infinitePi (fun _ : ℕ ↦ blockMeasure)

instance isProbabilityMeasure_realBMMeasure : IsProbabilityMeasure realBMMeasure := by
  unfold realBMMeasure
  infer_instance

/-- Clamping `t - r` to `[0, 1]`. -/
def unitClip (r : ℕ) (t : ℝ) : ℝ := min 1 (max 0 (t - (r : ℝ)))

lemma unitClip_mem_Icc (r : ℕ) (t : ℝ) : unitClip r t ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩

lemma unitClip_eq_zero_of_le {r : ℕ} {t : ℝ} (h : t ≤ (r : ℝ)) : unitClip r t = 0 := by
  unfold unitClip
  rw [max_eq_left (sub_nonpos.mpr h), min_eq_right zero_le_one]

lemma unitClip_eq_one_of_le {r : ℕ} {t : ℝ} (h : (r : ℝ) + 1 ≤ t) : unitClip r t = 1 := by
  unfold unitClip
  have h1 : 1 ≤ t - (r : ℝ) := by linarith
  rw [max_eq_right (zero_le_one.trans h1), min_eq_left h1]

lemma continuous_unitClip (r : ℕ) : Continuous (unitClip r) := by
  unfold unitClip
  fun_prop

lemma monotone_unitClip (r : ℕ) : Monotone (unitClip r) := by
  intro a b hab
  unfold unitClip
  exact min_le_min_left 1 (max_le_max_left 0 (sub_le_sub_right hab _))

lemma min_unitClip (r : ℕ) (s t : ℝ) :
    min (unitClip r s) (unitClip r t) = unitClip r (min s t) :=
  ((monotone_unitClip r).map_min).symm

lemma sum_unitClip (M : ℕ) {u : ℝ} (hu0 : 0 ≤ u) (huM : u ≤ (M : ℝ)) :
    ∑ r ∈ Finset.range M, unitClip r u = u := by
  induction M generalizing u with
  | zero =>
    simp only [Nat.cast_zero, Finset.range_zero, Finset.sum_empty] at huM ⊢
    linarith
  | succ M ih =>
    rw [Finset.sum_range_succ]
    rcases le_total u (M : ℝ) with hle | hge
    · rw [unitClip_eq_zero_of_le hle, add_zero]
      exact ih hu0 hle
    · have hprev : ∀ r ∈ Finset.range M, unitClip r u = 1 := fun r hr ↦ by
        apply unitClip_eq_one_of_le
        have hrm : (r : ℝ) + 1 ≤ (M : ℝ) := by
          exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.mp hr)
        linarith
      have hsum_prev : ∑ r ∈ Finset.range M, unitClip r u = (M : ℝ) := by
        rw [Finset.sum_congr rfl hprev, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
      have hlast : unitClip M u = u - (M : ℝ) := by
        unfold unitClip
        rw [Nat.cast_succ] at huM
        rw [max_eq_right (sub_nonneg.mpr hge), min_eq_right (by linarith)]
      rw [hsum_prev, hlast]
      ring

/-- Glued 1D Brownian motion on `ℝ≥0`. -/
def gluedBM (t : ℝ≥0) (ω : RealBMSpace) : ℝ :=
  ∑ r ∈ Finset.range (Nat.floor (t : ℝ) + 1), blockBM (unitClip r (t : ℝ)) (ω r)

lemma gluedBM_eq_range (t : ℝ≥0) {M : ℕ} (hM : (t : ℝ) ≤ (M : ℝ)) (ω : RealBMSpace) :
    gluedBM t ω = ∑ r ∈ Finset.range M, blockBM (unitClip r (t : ℝ)) (ω r) := by
  unfold gluedBM
  set K : ℕ := Nat.floor (t : ℝ) + 1
  have hzero : ∀ r : ℕ, (t : ℝ) ≤ (r : ℝ) → blockBM (unitClip r (t : ℝ)) (ω r) = 0 := by
    intro r hr
    rw [unitClip_eq_zero_of_le hr, blockBM_zero]
  rcases le_total K M with hKM | hMK
  · refine Finset.sum_subset (Finset.range_mono hKM) fun r _ hnot ↦ ?_
    have hrK : K ≤ r := Nat.le_of_not_lt (Finset.mem_range.not.mp hnot)
    have hlt : (t : ℝ) < (K : ℝ) := by
      dsimp only [K]
      exact_mod_cast Nat.lt_floor_add_one (t : ℝ)
    exact hzero r (hlt.le.trans (by exact_mod_cast hrK))
  · symm
    refine Finset.sum_subset (Finset.range_mono hMK) fun r _ hnot ↦ ?_
    have hrM : M ≤ r := Nat.le_of_not_lt (Finset.mem_range.not.mp hnot)
    exact hzero r (hM.trans (by exact_mod_cast hrM))

lemma continuous_gluedBM (ω : RealBMSpace) : Continuous (fun t : ℝ≥0 ↦ gluedBM t ω) := by
  rw [continuous_iff_continuousAt]
  intro t₀
  set M : ℕ := Nat.floor (t₀ : ℝ) + 2
  have hlt : (t₀ : ℝ) < (M : ℝ) := by
    have h1 : (t₀ : ℝ) < (Nat.floor (t₀ : ℝ) : ℝ) + 1 := Nat.lt_floor_add_one (t₀ : ℝ)
    dsimp only [M]
    push_cast
    linarith
  have hopen : IsOpen {t : ℝ≥0 | (t : ℝ) < (M : ℝ)} :=
    isOpen_lt NNReal.continuous_coe continuous_const
  have hcont_sum : Continuous (fun t : ℝ≥0 ↦
      ∑ r ∈ Finset.range M, blockBM (unitClip r (t : ℝ)) (ω r)) :=
    continuous_finsetSum _ fun r _ ↦
      (continuous_blockBM (ω r)).comp ((continuous_unitClip r).comp NNReal.continuous_coe)
  refine hcont_sum.continuousAt.congr ?_
  filter_upwards [hopen.mem_nhds hlt] with t ht
  exact (gluedBM_eq_range t (le_of_lt ht) ω).symm

lemma measurable_gluedBM (t : ℝ≥0) : Measurable (gluedBM t) := by
  unfold gluedBM
  exact Finset.measurable_sum _ fun r _ ↦
    (measurable_blockBM _).comp (measurable_pi_apply (a := r))

lemma isPreBrownianReal_gluedBM : IsPreBrownianReal gluedBM realBMMeasure := by
  refine ⟨fun I ↦ ?_⟩
  have hmeas_rest : Measurable (fun ω : RealBMSpace ↦ I.restrict (gluedBM · ω)) :=
    Measurable.of_eval fun t ↦ measurable_gluedBM t.1
  refine ⟨hmeas_rest.aemeasurable, ?_⟩
  have htoLp_meas : Measurable (fun x : I → ℝ ↦ WithLp.toLp 2 x) := by fun_prop
  have hofLp_meas : Measurable (fun x : EuclideanSpace ℝ I ↦ WithLp.ofLp x) := by fun_prop
  have hmap_toLp :
      realBMMeasure.map (fun ω ↦ WithLp.toLp 2 (I.restrict (gluedBM · ω))) =
        multivariateGaussian 0 (covMatrix I) := by
    have : IsProbabilityMeasure
        (realBMMeasure.map (fun ω ↦ WithLp.toLp 2 (I.restrict (gluedBM · ω)))) :=
      SharpTorus.isProbabilityMeasure_map (htoLp_meas.comp hmeas_rest).aemeasurable
    refine Measure.ext_of_charFun (funext fun x ↦ ?_)
    rw [charFun_multivariateGaussian (posSemidef_covMatrix I) x]
    have hM_ex : ∃ M : ℕ, ∀ t : I, (t.1 : ℝ) ≤ (M : ℝ) := by
      by_cases hI : I.Nonempty
      · obtain ⟨M, hM⟩ := exists_nat_ge (I.sup' hI (fun t : ℝ≥0 ↦ (t : ℝ)))
        exact ⟨M, fun t ↦ (Finset.le_sup' (fun s : ℝ≥0 ↦ (s : ℝ)) t.2).trans hM⟩
      · exact ⟨0, fun t ↦ (hI ⟨t.1, t.2⟩).elim⟩
    rcases hM_ex with ⟨M, hM⟩
    let Z : ℕ → RealBMSpace → ℝ := fun r ω ↦
      ∑ t : I, x t * blockBM (unitClip r (t.1 : ℝ)) (ω r)
    have hinner : ∀ ω : RealBMSpace,
        ⟪WithLp.toLp 2 (I.restrict (gluedBM · ω)), x⟫ =
          ∑ r ∈ Finset.range M, Z r ω := by
      intro ω
      rw [PiLp.inner_apply]
      simp only [RCLike.inner_apply, conj_trivial]
      calc
        ∑ t : I, x t * gluedBM t.1 ω
            = ∑ t : I, x t * ∑ r ∈ Finset.range M, blockBM (unitClip r (t.1 : ℝ)) (ω r) := by
              refine Finset.sum_congr rfl fun t _ ↦ ?_
              rw [gluedBM_eq_range t.1 (hM t) ω]
        _ = ∑ r ∈ Finset.range M, Z r ω := by
              dsimp only [Z]
              simp_rw [Finset.mul_sum]
              exact Finset.sum_comm
    have hZ_meas : ∀ r, Measurable (Z r) := fun r ↦
      Finset.measurable_sum _ fun t _ ↦
        measurable_const.mul ((measurable_blockBM _).comp (measurable_pi_apply (a := r)))
    have hcomp_meas : Measurable (fun ω : RealBMSpace ↦ WithLp.toLp 2 (I.restrict (gluedBM · ω))) :=
      htoLp_meas.comp hmeas_rest
    have hlhs :
        charFun (realBMMeasure.map (fun ω ↦ WithLp.toLp 2 (I.restrict (gluedBM · ω)))) x =
          charFun (realBMMeasure.map fun ω ↦ ∑ r ∈ Finset.range M, Z r ω) 1 := by
      rw [charFun_apply, charFun_apply_real, integral_map hcomp_meas.aemeasurable, integral_map]
      · refine integral_congr_ae (.of_forall fun ω ↦ ?_)
        dsimp only
        rw [hinner ω]
        simp
      · exact (Finset.measurable_sum _ fun r _ ↦ hZ_meas r).aemeasurable
      · fun_prop
      · fun_prop
    rw [hlhs]
    have hind : iIndepFun Z realBMMeasure :=
      iIndepFun_infinitePi (P := fun _ : ℕ ↦ blockMeasure)
        (X := fun r (b : BlockSpace) ↦ ∑ t : I, x t * blockBM (unitClip r (t.1 : ℝ)) b)
        (fun r ↦ Finset.measurable_sum _ fun t _ ↦ measurable_const.mul (measurable_blockBM _))
    have hprod :
        charFun (realBMMeasure.map fun ω ↦ ∑ r ∈ Finset.range M, Z r ω) 1 =
          ∏ r ∈ Finset.range M, charFun (realBMMeasure.map (Z r)) 1 := by
      simpa only [Finset.prod_apply] using congrFun
        ((hind.restrict (Finset.range M)).charFun_map_fun_finsetSum_eq_prod
          (fun r _ ↦ (hZ_meas r).aemeasurable)) (1 : ℝ)
    rw [hprod]
    have hfac : ∀ r ∈ Finset.range M,
        charFun (realBMMeasure.map (Z r)) 1 =
          Complex.exp (-(∑ s : I, ∑ t : I,
            x s * x t * unitClip r (min (s.1 : ℝ) (t.1 : ℝ)) : ℝ) / 2) := by
      intro r _
      have hmp := measurePreserving_eval_infinitePi (fun _ : ℕ ↦ blockMeasure) r
      have hf : Measurable (fun b : BlockSpace ↦
          ∑ t : I, x t * blockBM (unitClip r (t.1 : ℝ)) b) :=
        Finset.measurable_sum _ fun t _ ↦ measurable_const.mul (measurable_blockBM _)
      have hmap_eq :
          realBMMeasure.map (Z r) =
            blockMeasure.map (fun b ↦ ∑ t : I, x t * blockBM (unitClip r (t.1 : ℝ)) b) := by
        rw [← hmp.map_eq, Measure.map_map hf hmp.measurable]
        rfl
      rw [hmap_eq, charFun_apply_real, integral_map hf.aemeasurable]
      · simp only [Complex.ofReal_one, one_mul]
        rw [charFun_blockBM_lincomb Finset.univ (fun t : I ↦ x t)
          (fun t : I ↦ unitClip r (t.1 : ℝ)) (fun t _ ↦ unitClip_mem_Icc r (t.1 : ℝ))]
        simp_rw [min_unitClip]
      · fun_prop
    rw [Finset.prod_congr rfl hfac, ← Complex.exp_sum, ← Finset.sum_div,
      Finset.sum_neg_distrib, ← Complex.ofReal_sum]
    have hquad :
        ∑ r ∈ Finset.range M, ∑ s : I, ∑ t : I,
            x s * x t * unitClip r (min (s.1 : ℝ) (t.1 : ℝ)) =
          x.ofLp ⬝ᵥ (covMatrix I).mulVec x.ofLp := by
      rw [Finset.sum_comm]
      calc
        ∑ s : I, ∑ r ∈ Finset.range M, ∑ t : I,
            x s * x t * unitClip r (min (s.1 : ℝ) (t.1 : ℝ))
            = ∑ s : I, ∑ t : I, x s * x t *
                ∑ r ∈ Finset.range M, unitClip r (min (s.1 : ℝ) (t.1 : ℝ)) := by
              refine Finset.sum_congr rfl fun s _ ↦ ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun t _ ↦ (Finset.mul_sum _ _ _).symm
        _ = ∑ s : I, ∑ t : I, x s * x t * min (s.1 : ℝ) (t.1 : ℝ) := by
              refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun t _ ↦ ?_
              congr 1
              exact sum_unitClip M (le_min s.1.2 t.1.2) ((min_le_left _ _).trans (hM s))
        _ = x.ofLp ⬝ᵥ (covMatrix I).mulVec x.ofLp := by
              simp only [dotProduct, Matrix.mulVec, covMatrix_apply, Finset.mul_sum]
              refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun t _ ↦ ?_
              have hmin : (min s.1 t.1 : ℝ≥0) = min (s.1 : ℝ) (t.1 : ℝ) := by
                exact_mod_cast (rfl : (min s.1 t.1 : ℝ≥0) = min s.1 t.1)
              rw [hmin]
              ring
    rw [hquad]
    simp [neg_div]
  have hfinal := congrArg (Measure.map (fun x : EuclideanSpace ℝ I ↦ WithLp.ofLp x)) hmap_toLp
  have hcomp_meas : Measurable (fun ω : RealBMSpace ↦ WithLp.toLp 2 (I.restrict (gluedBM · ω))) :=
    htoLp_meas.comp hmeas_rest
  rw [Measure.map_map hofLp_meas hcomp_meas] at hfinal
  simpa [Function.comp_def, ← (measurePreserving_ofLp_multivariateGaussian I).map_eq] using hfinal

lemma isBrownianReal_gluedBM : IsBrownianReal gluedBM realBMMeasure :=
  ⟨isPreBrownianReal_gluedBM, .of_forall continuous_gluedBM⟩

/-- Existence of a one-dimensional real Brownian motion on a probability space in `Type`. -/
theorem exists_brownianReal :
    ∃ (Ω : Type) (_m : MeasurableSpace Ω) (P : Measure Ω) (B : ℝ≥0 → Ω → ℝ),
      IsProbabilityMeasure P ∧ IsBrownianReal B P :=
  ⟨RealBMSpace, inferInstance, realBMMeasure, gluedBM, inferInstance, isBrownianReal_gluedBM⟩

/-! ### Section 4: Canonical multi-path `BrownianSample` -/

/-- Canonical sample space for `BrownianSample` in dimension `d`. -/
abbrev CanonicalSampleSpace (d : ℕ) : Type :=
  (ℕ → Vec d) × ((ℕ × Fin d) → RealBMSpace)

/-- Canonical product probability measure for initial points (`μ`) and motions (`realBMMeasure`). -/
def canonicalSampleMeasure (d : ℕ) (μ : Measure (Vec d)) [IsProbabilityMeasure μ] :
    Measure (CanonicalSampleSpace d) :=
  (Measure.infinitePi fun _ : ℕ ↦ μ).prod
    (Measure.infinitePi fun _ : ℕ × Fin d ↦ realBMMeasure)

instance isProbabilityMeasure_canonicalSampleMeasure (d : ℕ) (μ : Measure (Vec d))
    [IsProbabilityMeasure μ] : IsProbabilityMeasure (canonicalSampleMeasure d μ) := by
  unfold canonicalSampleMeasure
  infer_instance

/-- Canonical i.i.d. Brownian motions on `CanonicalSampleSpace d`. -/
def canonicalMotion (d : ℕ) : Motion d (CanonicalSampleSpace d) :=
  fun i j t ω ↦ gluedBM t (ω.2 (i, j))

/-- Canonical i.i.d. initial positions on `CanonicalSampleSpace d`. -/
def canonicalInitial (d : ℕ) : ℕ → CanonicalSampleSpace d → Vec d :=
  fun i ω ↦ ω.1 i

lemma isBrownianReal_comp_measurePreserving {Ω₁ Ω₂ : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] {P₁ : Measure Ω₁} {P₂ : Measure Ω₂}
    {f : Ω₁ → Ω₂} (hf : MeasurePreserving f P₁ P₂) {B : ℝ≥0 → Ω₂ → ℝ}
    (hB : IsBrownianReal B P₂) :
    IsBrownianReal (fun t ω ↦ B t (f ω)) P₁ where
  hasLaw I := (hB.hasLaw I).comp hf.hasLaw
  cont := hf.quasiMeasurePreserving.ae hB.cont

lemma iIndepFun_comp_measurePreserving {ι Ω₁ Ω₂ : Type*} {β : ι → Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] [∀ i, MeasurableSpace (β i)]
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} [IsProbabilityMeasure P₁]
    {f : Ω₁ → Ω₂} (hf : MeasurePreserving f P₁ P₂)
    {X : (i : ι) → Ω₂ → β i} (mX : ∀ i, Measurable (X i)) (hX : iIndepFun X P₂) :
    iIndepFun (fun i ω ↦ X i (f ω)) P₁ := by
  have : IsProbabilityMeasure P₂ := hf.map_eq ▸ SharpTorus.isProbabilityMeasure_map hf.measurable.aemeasurable
  rw [iIndepFun_iff_map_fun_eq_infinitePi_map (X := fun i ω ↦ X i (f ω))
    (fun i ↦ (mX i).comp hf.measurable)]
  have hm : Measurable (fun ω₂ : Ω₂ ↦ fun i ↦ X i ω₂) := Measurable.of_eval mX
  have h1 : P₁.map (fun ω₁ i ↦ X i (f ω₁)) = P₂.map (fun ω₂ i ↦ X i ω₂) := by
    rw [← hf.map_eq, Measure.map_map hm hf.measurable]
    rfl
  have h2 : ∀ i, P₁.map (fun ω₁ ↦ X i (f ω₁)) = P₂.map (X i) := fun i ↦ by
    rw [← hf.map_eq, Measure.map_map (mX i) hf.measurable]
    rfl
  rw [h1, (iIndepFun_iff_map_fun_eq_infinitePi_map mX).mp hX]
  simp_rw [h2]

/-- The canonical construction satisfies `BrownianSample` for any dimension `d` and
any probability initial law `μ`. -/
theorem canonical_brownianSample (d : ℕ) (μ : Measure (Vec d)) [IsProbabilityMeasure μ] :
    BrownianSample (canonicalSampleMeasure d μ) (canonicalMotion d) (canonicalInitial d) μ := by
  set PY : Measure (ℕ → Vec d) := Measure.infinitePi fun _ : ℕ ↦ μ
  set PW : Measure ((ℕ × Fin d) → RealBMSpace) :=
    Measure.infinitePi fun _ : ℕ × Fin d ↦ realBMMeasure
  have : IsProbabilityMeasure PY := by dsimp only [PY]; infer_instance
  have : IsProbabilityMeasure PW := by dsimp only [PW]; infer_instance
  have hP_eq : canonicalSampleMeasure d μ = PY.prod PW := rfl
  have hmp_fst : MeasurePreserving Prod.fst (canonicalSampleMeasure d μ) PY :=
    measurePreserving_fst
  have hmp_snd : MeasurePreserving Prod.snd (canonicalSampleMeasure d μ) PW :=
    measurePreserving_snd
  have hbm_meas : Measurable (fun (b : RealBMSpace) (t : ℝ≥0) ↦ gluedBM t b) :=
    Measurable.of_eval fun t ↦ measurable_gluedBM t
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j
    have hmp : MeasurePreserving (fun ω : CanonicalSampleSpace d ↦ ω.2 (i, j))
        (canonicalSampleMeasure d μ) realBMMeasure :=
      (measurePreserving_eval_infinitePi (fun _ : ℕ × Fin d ↦ realBMMeasure) (i, j)).comp hmp_snd
    exact isBrownianReal_comp_measurePreserving hmp isBrownianReal_gluedBM
  · intro i j
    exact .of_forall fun ω ↦ continuous_gluedBM (ω.2 (i, j))
  · have hindW :
        iIndepFun (fun (ij : ℕ × Fin d) (w : (ℕ × Fin d) → RealBMSpace) (t : ℝ≥0) ↦
          gluedBM t (w ij)) PW :=
      iIndepFun_infinitePi (P := fun _ : ℕ × Fin d ↦ realBMMeasure)
        (X := fun _ b t ↦ gluedBM t b) (fun _ ↦ hbm_meas)
    exact iIndepFun_comp_measurePreserving hmp_snd
      (fun ij ↦ hbm_meas.comp (measurable_pi_apply (a := ij))) hindW
  · intro i
    have hmp : MeasurePreserving (canonicalInitial d i) (canonicalSampleMeasure d μ) μ :=
      (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ μ) i).comp hmp_fst
    exact ⟨hmp.measurable.aemeasurable, hmp.map_eq⟩
  · have hindY : iIndepFun (fun (i : ℕ) (y : ℕ → Vec d) ↦ y i) PY :=
      iIndepFun_infinitePi (P := fun _ : ℕ ↦ μ) (X := fun _ x ↦ x) (fun _ ↦ measurable_id)
    exact iIndepFun_comp_measurePreserving hmp_fst (fun i ↦ measurable_pi_apply (a := i)) hindY
  · have hW_meas :
        Measurable (fun (w : (ℕ × Fin d) → RealBMSpace) (i : ℕ) (j : Fin d) (t : ℝ≥0) ↦
          gluedBM t (w (i, j))) :=
      Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦
        Measurable.of_eval fun t ↦ (measurable_gluedBM t).comp (measurable_pi_apply (a := (i, j)))
    rw [hP_eq]
    exact indepFun_prod (X := id)
      (Y := fun (w : (ℕ × Fin d) → RealBMSpace) (i : ℕ) (j : Fin d) (t : ℝ≥0) ↦
        gluedBM t (w (i, j)))
      measurable_id hW_meas

/-- Existence of a `BrownianSample` witness for any dimension `d` and any probability
initial distribution `μ`. -/
theorem exists_brownianSample (d : ℕ) (μ : Measure (Vec d)) [IsProbabilityMeasure μ] :
    ∃ (Ω : Type) (_m : MeasurableSpace Ω) (P : Measure Ω)
      (W : Motion d Ω) (Y : ℕ → Ω → Vec d),
      IsProbabilityMeasure P ∧ BrownianSample P W Y μ :=
  ⟨CanonicalSampleSpace d, inferInstance, canonicalSampleMeasure d μ,
    canonicalMotion d, canonicalInitial d, inferInstance,
    canonical_brownianSample d μ⟩

end

end SharpTorus
