module

public import Torus.LinePush
public import Mathlib.Analysis.Convex.Integral
public import Torus.Compat

@[expose] public section

namespace SharpTorus

open OMA.S_arxiv_2307_10325
open MeasureTheory

open scoped Interval ENNReal NNReal

noncomputable section

/-- Average density on the line `[0,r]`. -/
def lineAverage (g : ℝ → ℝ) (r : ℝ) : ℝ :=
  lineCumulative g r / r

lemma lineAverage_pos {g : ℝ → ℝ} {r : ℝ} (hr : 0 < r)
    (hT : 0 < lineCumulative g r) : 0 < lineAverage g r := by
  unfold lineAverage
  exact div_pos hT hr

lemma lineCumulative_const (c t : ℝ) :
    lineCumulative (fun _ : ℝ => c) t = c * t := by
  unfold lineCumulative
  rw [intervalIntegral.integral_const]
  simp [sub_eq_add_neg, mul_comm]

lemma lineMap_eq_div_average {g : ℝ → ℝ} (hg_nonneg : ∀ x, 0 ≤ g x)
    (hg : Integrable g volume) {r : ℝ} (hr : 0 < r)
    (hT : 0 < lineCumulative g r) {t : ℝ} (ht0 : 0 ≤ t) (htr : t ≤ r) :
    lineMap g r t = lineCumulative g t / lineAverage g r := by
  rw [lineMap_eq_on_Icc hg_nonneg hg hr hT ht0 htr]
  unfold lineAverage
  field_simp [hT.ne', hr.ne']

lemma lineMap_sub_eq_cumulative {g : ℝ → ℝ} (hg_nonneg : ∀ x, 0 ≤ g x)
    (hg : Integrable g volume)
    {r : ℝ} (hr : 0 < r) (hT : 0 < lineCumulative g r)
    {t : ℝ} (ht0 : 0 ≤ t) (htr : t ≤ r) :
    lineMap g r t - t =
      lineCumulative (fun x => g x - lineAverage g r) t / lineAverage g r := by
  have hsub : lineCumulative (fun x => g x - lineAverage g r) t =
      lineCumulative g t - lineCumulative (fun _ : ℝ => lineAverage g r) t := by
    unfold lineCumulative
    rw [intervalIntegral.integral_sub hg.intervalIntegrable
      intervalIntegrable_const]
  have hline : lineMap g r t = lineCumulative g t / lineAverage g r := by
    rw [lineMap_eq_on_Icc hg_nonneg hg hr hT ht0 htr]
    · unfold lineAverage
      field_simp [hT.ne', hr.ne']
  rw [hline, hsub, lineCumulative_const]
  unfold lineAverage
  field_simp [hT.ne', hr.ne']

lemma lineMap_abs_sub_le {g : ℝ → ℝ} (hg_nonneg : ∀ x, 0 ≤ g x)
    (hg : Integrable g volume) {r : ℝ} (hr : 0 < r)
    (hT : 0 < lineCumulative g r)
    (habs : IntegrableOn (fun x => |g x - lineAverage g r|) (Set.Icc 0 r) volume)
    {t : ℝ} (ht0 : 0 ≤ t) (htr : t ≤ r) :
    |lineMap g r t - t| ≤
      (∫ x in Set.Icc 0 r, |g x - lineAverage g r|) / lineAverage g r := by
  have ha : 0 < lineAverage g r := lineAverage_pos hr hT
  have hsub := lineMap_sub_eq_cumulative hg_nonneg hg hr hT ht0 htr
  have hdiff : |lineMap g r t - t| =
      |lineCumulative (fun x => g x - lineAverage g r) t| /
        lineAverage g r := by
    rw [hsub, abs_div, abs_of_pos ha]
  rw [hdiff]
  apply div_le_div_of_nonneg_right ?_ ha.le
  have h1 : |lineCumulative (fun x => g x - lineAverage g r) t| ≤
      ∫ x in (0 : ℝ)..t, |g x - lineAverage g r| := by
    unfold lineCumulative
    exact intervalIntegral.abs_integral_le_integral_abs ht0
  have h2 : ∫ x in (0 : ℝ)..t, |g x - lineAverage g r| ≤
      ∫ x in Set.Icc 0 r, |g x - lineAverage g r| := by
    have hI : IntervalIntegrable (fun x => |g x - lineAverage g r|) volume 0 r := by
      apply MeasureTheory.IntegrableOn.intervalIntegrable
      simpa [Set.uIcc_of_le hr.le] using habs
    rw [← lineCumulative_eq_setIntegral hr.le]
    exact intervalIntegral.integral_mono_interval (c := 0) (d := r)
      le_rfl ht0 htr
      (ae_of_all _ fun x => abs_nonneg (g x - lineAverage g r)) hI
  exact h1.trans h2

lemma lineMap_scalar_cost_le {g : ℝ → ℝ} (hg_nonneg : ∀ x, 0 ≤ g x)
    (hg : Integrable g volume) {r p : ℝ} (hr : 0 < r)
    (hT : 0 < lineCumulative g r) (hp : 0 ≤ p) :
    ∫ t in Set.Icc 0 r, |lineMap g r t - t| ^ p * g t ≤
      ((∫ x in Set.Icc 0 r, |g x - lineAverage g r|) / lineAverage g r) ^ p *
        lineCumulative g r := by
  let a : ℝ := lineAverage g r
  let B : ℝ := (∫ x in Set.Icc 0 r, |g x - a|) / a
  have ha : 0 < a := lineAverage_pos hr hT
  have hvol : volume (Set.Icc (0 : ℝ) r) ≠ ∞ := by
    rw [Real.volume_Icc]
    simp
  have hconst : IntegrableOn (fun _ : ℝ => a) (Set.Icc (0 : ℝ) r) volume :=
    integrableOn_const (C := a) hvol
  have hsub_int : IntegrableOn (fun x => g x - a) (Set.Icc (0 : ℝ) r) volume :=
    hg.integrableOn.sub hconst
  have habs : IntegrableOn (fun x => |g x - a|) (Set.Icc (0 : ℝ) r) volume :=
    hsub_int.abs
  have hB0 : 0 ≤ B := by
    dsimp [B]
    exact div_nonneg (integral_nonneg fun x => abs_nonneg (g x - a)) ha.le
  have hpoint : ∀ t ∈ Set.Icc (0 : ℝ) r,
      |lineMap g r t - t| ^ p * g t ≤ B ^ p * g t := by
    intro t ht
    have h1 := lineMap_abs_sub_le hg_nonneg hg hr hT habs ht.1 ht.2
    have h2 : |lineMap g r t - t| ^ p ≤ B ^ p :=
      Real.rpow_le_rpow (abs_nonneg _) h1 hp
    exact mul_le_mul_of_nonneg_right h2 (hg_nonneg t)
  have hgint : Integrable (fun t : ℝ => B ^ p * g t)
      (volume.restrict (Set.Icc (0 : ℝ) r)) :=
    hg.integrableOn.const_mul (B ^ p)
  have hmono : ∫ t in Set.Icc 0 r, |lineMap g r t - t| ^ p * g t ≤
      ∫ t in Set.Icc 0 r, B ^ p * g t := by
    refine integral_mono_of_nonneg (μ := volume.restrict (Set.Icc 0 r))
      (f := fun t => |lineMap g r t - t| ^ p * g t)
      (g := fun t => B ^ p * g t)
      (ae_of_all _ fun t =>
        mul_nonneg (Real.rpow_nonneg (abs_nonneg _) p) (hg_nonneg t))
      hgint ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact hpoint t ht
  have hrhs : ∫ t in Set.Icc 0 r, B ^ p * g t =
      B ^ p * lineCumulative g r := by
    rw [integral_const_mul]
    rw [← lineCumulative_eq_setIntegral hr.le]
  calc
    ∫ t in Set.Icc 0 r, |lineMap g r t - t| ^ p * g t
        ≤ ∫ t in Set.Icc 0 r, B ^ p * g t := hmono
    _ = B ^ p * lineCumulative g r := hrhs
    _ = ((∫ x in Set.Icc 0 r, |g x - lineAverage g r|) /
          lineAverage g r) ^ p * lineCumulative g r := by
          rfl

lemma integral_rpow_le_Lp {h : ℝ → ℝ} {r p : ℝ} (hr : 0 < r) (hp : 1 ≤ p)
    (h0 : ∀ x, 0 ≤ h x)
    (hint : IntegrableOn h (Set.Icc 0 r) volume)
    (hintp : IntegrableOn (fun x => h x ^ p) (Set.Icc 0 r) volume) :
    (∫ x in Set.Icc 0 r, h x) ^ p ≤
      r ^ (p - 1) * ∫ x in Set.Icc 0 r, h x ^ p := by
  let ν : Measure ℝ := ENNReal.ofReal r⁻¹ • volume.restrict (Set.Icc 0 r)
  have : IsProbabilityMeasure ν := by
    constructor
    change (ENNReal.ofReal r⁻¹ • volume.restrict (Set.Icc 0 r)) Set.univ = 1
    rw [Measure.smul_apply, Measure.restrict_apply_univ, Real.volume_Icc]
    simp only [sub_zero, smul_eq_mul]
    rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hr.le)]
    rw [inv_mul_cancel₀ hr.ne']
    simp
  have hνh : Integrable h ν := by
    dsimp [ν]
    exact hint.smul_measure (by simp)
  have hνhp : Integrable (fun x => h x ^ p) ν := by
    dsimp [ν]
    exact hintp.smul_measure (by simp)
  have hJ := ConvexOn.map_integral_le (μ := ν)
    (s := Set.Ici (0 : ℝ))
    (f := h)
    (g := fun x : ℝ => x ^ p)
    (convexOn_rpow hp)
    ((Real.continuous_rpow_const (le_trans zero_le_one hp)).continuousOn)
    isClosed_Ici
    (ae_of_all ν fun x => h0 x)
    hνh hνhp
  have hIν : ∫ x, h x ∂ν = r⁻¹ * ∫ x in Set.Icc 0 r, h x := by
    dsimp [ν]
    rw [integral_smul_measure]
    simp [ENNReal.toReal_ofReal (inv_nonneg.mpr hr.le), smul_eq_mul]
  have hIpν : ∫ x, h x ^ p ∂ν =
      r⁻¹ * ∫ x in Set.Icc 0 r, h x ^ p := by
    dsimp [ν]
    rw [integral_smul_measure]
    simp [ENNReal.toReal_ofReal (inv_nonneg.mpr hr.le), smul_eq_mul]
  rw [hIν, hIpν] at hJ
  have hI0 : 0 ≤ ∫ x in Set.Icc 0 r, h x :=
    integral_nonneg fun x => h0 x
  rw [Real.mul_rpow (inv_nonneg.mpr hr.le) hI0] at hJ
  have hrp_pos : 0 < r ^ p := Real.rpow_pos_of_pos hr p
  have hmul := mul_le_mul_of_nonneg_left hJ hrp_pos.le
  calc
    (∫ x in Set.Icc 0 r, h x) ^ p
        = (r ^ p * r⁻¹ ^ p) * (∫ x in Set.Icc 0 r, h x) ^ p := by
            rw [← Real.mul_rpow hr.le (inv_nonneg.mpr hr.le)]
            simp [mul_inv_cancel₀ hr.ne']
    _ = r ^ p * (r⁻¹ ^ p * (∫ x in Set.Icc 0 r, h x) ^ p) := by ring
    _ ≤ r ^ p * (r⁻¹ * ∫ x in Set.Icc 0 r, h x ^ p) := hmul
    _ = r ^ (p - 1) * ∫ x in Set.Icc 0 r, h x ^ p := by
            rw [Real.rpow_sub hr p 1, Real.rpow_one]
            field_simp [hr.ne']

lemma lineMap_scalar_cost_le_Lp {g : ℝ → ℝ} (hg_nonneg : ∀ x, 0 ≤ g x)
    (hg : Integrable g volume) {r p : ℝ} (hr : 0 < r)
    (hT : 0 < lineCumulative g r) (hp : 1 ≤ p)
    (habsLp : IntegrableOn
      (fun x => |g x - lineAverage g r| ^ p) (Set.Icc 0 r) volume) :
    ∫ t in Set.Icc 0 r, |lineMap g r t - t| ^ p * g t ≤
      r ^ p * (lineAverage g r) ^ (1 - p) *
        ∫ x in Set.Icc 0 r, |g x - lineAverage g r| ^ p := by
  let a : ℝ := lineAverage g r
  let I : ℝ := ∫ x in Set.Icc 0 r, |g x - a|
  let J : ℝ := ∫ x in Set.Icc 0 r, |g x - a| ^ p
  have ha : 0 < a := lineAverage_pos hr hT
  have hvol : volume (Set.Icc (0 : ℝ) r) ≠ ∞ := by
    rw [Real.volume_Icc]
    simp
  have hconst : IntegrableOn (fun _ : ℝ => a) (Set.Icc (0 : ℝ) r) volume :=
    integrableOn_const (C := a) hvol
  have hsub_int : IntegrableOn (fun x => g x - a) (Set.Icc (0 : ℝ) r) volume :=
    hg.integrableOn.sub hconst
  have habs : IntegrableOn (fun x => |g x - a|) (Set.Icc (0 : ℝ) r) volume :=
    hsub_int.abs
  have hI0 : 0 ≤ I := by
    dsimp [I]
    exact integral_nonneg fun x => abs_nonneg (g x - a)
  have hJ0 : 0 ≤ J := by
    dsimp [J]
    exact integral_nonneg fun x => Real.rpow_nonneg (abs_nonneg (g x - a)) p
  have hbase := lineMap_scalar_cost_le hg_nonneg hg hr hT (le_trans zero_le_one hp)
  have hHolder : I ^ p ≤ r ^ (p - 1) * J := by
    dsimp [I, J]
    exact integral_rpow_le_Lp hr hp (fun x => abs_nonneg (g x - a)) habs habsLp
  have hT_eq : lineCumulative g r = a * r := by
    dsimp [a, lineAverage]
    field_simp [hr.ne']
  have hEq : (I / a) ^ p * lineCumulative g r = I ^ p * a ^ (1 - p) * r := by
    rw [Real.div_rpow hI0 ha.le p, hT_eq, Real.rpow_sub ha 1 p, Real.rpow_one]
    field_simp [ha.ne']
  have hfactor_nonneg : 0 ≤ a ^ (1 - p) * r :=
    mul_nonneg (Real.rpow_nonneg ha.le _) hr.le
  have hstep : I ^ p * a ^ (1 - p) * r ≤
      r ^ (p - 1) * J * a ^ (1 - p) * r := by
    have := mul_le_mul_of_nonneg_right hHolder hfactor_nonneg
    simpa [mul_assoc, mul_left_comm, mul_comm] using this
  have hrpow : r ^ (p - 1) * r = r ^ p := by
    rw [Real.rpow_sub hr p 1, Real.rpow_one]
    field_simp [hr.ne']
  have hfinal : I ^ p * a ^ (1 - p) * r ≤ r ^ p * a ^ (1 - p) * J := by
    calc
      I ^ p * a ^ (1 - p) * r
          ≤ r ^ (p - 1) * J * a ^ (1 - p) * r := hstep
      _ = r ^ p * a ^ (1 - p) * J := by
          rw [← hrpow]
          ring
  calc
    ∫ t in Set.Icc 0 r, |lineMap g r t - t| ^ p * g t
        ≤ (I / a) ^ p * lineCumulative g r := by
            simpa [a, I] using hbase
    _ = I ^ p * a ^ (1 - p) * r := hEq
    _ ≤ r ^ p * a ^ (1 - p) * J := hfinal
    _ = r ^ p * (lineAverage g r) ^ (1 - p) *
          ∫ x in Set.Icc 0 r, |g x - lineAverage g r| ^ p := by
          rfl

end

end SharpTorus
