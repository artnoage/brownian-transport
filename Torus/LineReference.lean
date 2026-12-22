module

public import Torus.LineCost
public import Torus.Compat

@[expose] public section

namespace SharpTorus

open OMA.S_arxiv_2307_10325
open MeasureTheory

open scoped Interval ENNReal NNReal

noncomputable section

/-- Pointwise convex-power inequality `(x+y)^p ≤ 2^(p-1)(x^p+y^p)`. -/
lemma add_rpow_le_two_rpow {x y p : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hp : 1 ≤ p) :
    (x + y) ^ p ≤ 2 ^ (p - 1) * (x ^ p + y ^ p) := by
  have h0 : 0 ≤ (x + y) / 2 := by positivity
  have hmid : ((x + y) / 2) ^ p ≤ (x ^ p + y ^ p) / 2 := by
    have hconv := (convexOn_rpow hp).2 (Set.mem_Ici.mpr hx)
      (Set.mem_Ici.mpr hy) (by norm_num : (0 : ℝ) ≤ (1 : ℝ) / 2)
      (by norm_num : (0 : ℝ) ≤ (1 : ℝ) / 2) (by norm_num : (1 : ℝ) / 2 + 1 / 2 = 1)
    have hconv' := hconv
    simp only [smul_eq_mul] at hconv'
    calc
      ((x + y) / 2) ^ p = (1 / 2 * x + 1 / 2 * y) ^ p := by congr 1; ring
      _ ≤ 1 / 2 * x ^ p + 1 / 2 * y ^ p := hconv'
      _ = (x ^ p + y ^ p) / 2 := by ring
  have hsum : (x + y) ^ p = 2 ^ p * ((x + y) / 2) ^ p := by
    rw [← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) h0]
    congr 1
    ring
  rw [hsum]
  calc
    2 ^ p * ((x + y) / 2) ^ p
        ≤ 2 ^ p * ((x ^ p + y ^ p) / 2) :=
          mul_le_mul_of_nonneg_left hmid (Real.rpow_nonneg (by norm_num) _)
    _ = 2 ^ (p - 1) * (x ^ p + y ^ p) := by
          rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 2) p 1, Real.rpow_one]
          field_simp

/-- Coefficient identity `2^(p-1) * b^(1-p) * (b/2)^p = b/2`. -/
lemma two_rpow_mul_b_rpow_mul_half_rpow {b p : ℝ} (hb : 0 < b) :
    2 ^ (p - 1) * b ^ (1 - p) * (b / 2) ^ p = b / 2 := by
  have h2 : (0 : ℝ) < 2 := by norm_num
  rw [Real.div_rpow hb.le h2.le p,
      Real.rpow_sub hb 1 p, Real.rpow_one,
      Real.rpow_sub h2 p 1, Real.rpow_one]
  have hbp : 0 < b ^ p := Real.rpow_pos_of_pos hb p
  have h2p : 0 < (2 : ℝ) ^ p := Real.rpow_pos_of_pos h2 p
  field_simp [hb.ne', hbp.ne', h2p.ne']

/-- Identity `(b/2)^(1-p) = 2^(p-1) * b^(1-p)`. -/
lemma div_two_rpow_one_sub {b p : ℝ} (hb : 0 < b) :
    (b / 2) ^ (1 - p) = 2 ^ (p - 1) * b ^ (1 - p) := by
  have h2 : (0 : ℝ) < 2 := by norm_num
  rw [Real.div_rpow hb.le h2.le,
      Real.rpow_sub h2 1 p, Real.rpow_one,
      Real.rpow_sub h2 p 1, Real.rpow_one]
  have hbp : 0 < b ^ (1 - p) := Real.rpow_pos_of_pos hb _
  have h2p : 0 < (2 : ℝ) ^ p := Real.rpow_pos_of_pos h2 p
  field_simp [hb.ne', hbp.ne', h2p.ne']

/-- The integral of a constant over `[0,r]` is `c r`. -/
lemma setIntegral_const_Icc {c r : ℝ} (hr : 0 ≤ r) :
    ∫ _ in Set.Icc (0 : ℝ) r, c = c * r := by
  rw [← lineCumulative_eq_setIntegral hr, lineCumulative_const]

lemma lineMap_scalar_diameter_cost_le {g : ℝ → ℝ} (hg_nonneg : ∀ x, 0 ≤ g x)
    (hg : Integrable g volume) {r p : ℝ} (hr : 0 < r) (hp : 0 ≤ p) :
    ∫ t in Set.Icc 0 r, |lineMap g r t - t| ^ p * g t ≤
      r ^ p * lineCumulative g r := by
  have hpoint : ∀ t ∈ Set.Icc (0 : ℝ) r,
      |lineMap g r t - t| ^ p * g t ≤ r ^ p * g t := by
    intro t ht
    have hmem : lineMap g r t ∈ Set.Icc (0 : ℝ) r :=
      lineMap_mem_Icc g r t hr.le
    have habs : |lineMap g r t - t| ≤ r := by
      rw [abs_sub_le_iff]
      constructor <;> linarith [hmem.1, hmem.2, ht.1, ht.2]
    have hpow : |lineMap g r t - t| ^ p ≤ r ^ p :=
      Real.rpow_le_rpow (abs_nonneg _) habs hp
    exact mul_le_mul_of_nonneg_right hpow (hg_nonneg t)
  have hgint : Integrable (fun t : ℝ => r ^ p * g t)
      (volume.restrict (Set.Icc (0 : ℝ) r)) :=
    hg.integrableOn.const_mul (r ^ p)
  have hmono : ∫ t in Set.Icc 0 r, |lineMap g r t - t| ^ p * g t ≤
      ∫ t in Set.Icc 0 r, r ^ p * g t := by
    refine integral_mono_of_nonneg (μ := volume.restrict (Set.Icc (0 : ℝ) r))
      (f := fun t => |lineMap g r t - t| ^ p * g t)
      (g := fun t => r ^ p * g t)
      (ae_of_all _ fun t =>
        mul_nonneg (Real.rpow_nonneg (abs_nonneg _) p) (hg_nonneg t))
      hgint ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact hpoint t ht
  calc
    ∫ t in Set.Icc 0 r, |lineMap g r t - t| ^ p * g t
        ≤ ∫ t in Set.Icc 0 r, r ^ p * g t := hmono
    _ = r ^ p * lineCumulative g r := by
          rw [integral_const_mul, ← lineCumulative_eq_setIntegral hr.le]

lemma average_sub_rpow_le {g : ℝ → ℝ} (hg : Integrable g volume)
    {r b p : ℝ} (hr : 0 < r) (hp : 1 ≤ p)
    (hLp : IntegrableOn (fun x => |g x - b| ^ p) (Set.Icc 0 r) volume) :
    r * |lineAverage g r - b| ^ p ≤
      ∫ x in Set.Icc 0 r, |g x - b| ^ p := by
  have hvol : volume (Set.Icc (0 : ℝ) r) ≠ ∞ := by
    rw [Real.volume_Icc]
    simp
  have hconst : IntegrableOn (fun _ : ℝ => b) (Set.Icc (0 : ℝ) r) volume :=
    integrableOn_const (C := b) hvol
  have hsub_int : IntegrableOn (fun x => g x - b) (Set.Icc (0 : ℝ) r) volume :=
    hg.integrableOn.sub hconst
  have habs_int : IntegrableOn (fun x => |g x - b|) (Set.Icc (0 : ℝ) r) volume :=
    hsub_int.abs
  have hcum_sub : lineCumulative (fun x => g x - b) r =
      lineCumulative g r - b * r := by
    unfold lineCumulative
    have hconst_int : (∫ x in (0 : ℝ)..r, b) = b * r := by
      simpa [lineCumulative] using lineCumulative_const b r
    rw [intervalIntegral.integral_sub hg.intervalIntegrable intervalIntegrable_const,
      hconst_int]
  have hdiff : lineAverage g r - b =
      (∫ x in Set.Icc 0 r, (g x - b)) / r := by
    unfold lineAverage
    have hset_g := lineCumulative_eq_setIntegral (g := g) hr.le
    have hset_sub := lineCumulative_eq_setIntegral (g := fun x => g x - b) hr.le
    rw [hset_g, ← hset_sub, hcum_sub, hset_g]
    field_simp [hr.ne']
  have hI_le : |∫ x in Set.Icc 0 r, (g x - b)| ≤
      ∫ x in Set.Icc 0 r, |g x - b| := by
    have h := intervalIntegral.abs_integral_le_integral_abs
      (μ := volume) (f := fun x => g x - b) hr.le
    have h1 : (∫ x in (0 : ℝ)..r, (g x - b)) =
        ∫ x in Set.Icc 0 r, (g x - b) := by
      simpa [lineCumulative] using
        lineCumulative_eq_setIntegral (g := fun x => g x - b) hr.le
    have h2 : (∫ x in (0 : ℝ)..r, |g x - b|) =
        ∫ x in Set.Icc 0 r, |g x - b| := by
      simpa [lineCumulative] using
        lineCumulative_eq_setIntegral (g := fun x => |g x - b|) hr.le
    rwa [h1, h2] at h
  have habs_bound : |lineAverage g r - b| ≤
      (∫ x in Set.Icc 0 r, |g x - b|) / r := by
    rw [hdiff, abs_div, abs_of_pos hr]
    exact div_le_div_of_nonneg_right hI_le hr.le
  let I : ℝ := ∫ x in Set.Icc 0 r, |g x - b|
  let J : ℝ := ∫ x in Set.Icc 0 r, |g x - b| ^ p
  have hI0 : 0 ≤ I := by
    dsimp [I]
    exact integral_nonneg fun x => abs_nonneg (g x - b)
  have hpow_le : |lineAverage g r - b| ^ p ≤ (I / r) ^ p := by
    dsimp [I]
    exact Real.rpow_le_rpow (abs_nonneg _) habs_bound (le_trans zero_le_one hp)
  have hJensen : I ^ p ≤ r ^ (p - 1) * J := by
    dsimp [I, J]
    exact integral_rpow_le_Lp hr hp (fun x => abs_nonneg (g x - b)) habs_int hLp
  have heq : r * (I / r) ^ p = I ^ p / r ^ (p - 1) := by
    rw [Real.div_rpow hI0 hr.le p, Real.rpow_sub hr p 1, Real.rpow_one]
    field_simp [hr.ne']
  have hpos : 0 < r ^ (p - 1) := Real.rpow_pos_of_pos hr _
  have hleJ : I ^ p / r ^ (p - 1) ≤ J := by
    rw [div_le_iff₀ hpos]
    simpa [mul_comm] using hJensen
  calc
    r * |lineAverage g r - b| ^ p
        ≤ r * (I / r) ^ p := mul_le_mul_of_nonneg_left hpow_le hr.le
    _ = I ^ p / r ^ (p - 1) := heq
    _ ≤ J := hleJ

lemma deviation_integral_rpow_le {g : ℝ → ℝ}
    (hg : Integrable g volume)
    {r b p : ℝ} (hr : 0 < r) (hp : 1 ≤ p)
    (hLp : IntegrableOn (fun x => |g x - b| ^ p) (Set.Icc 0 r) volume) :
    ∫ x in Set.Icc 0 r, |g x - lineAverage g r| ^ p ≤
      2 ^ p * ∫ x in Set.Icc 0 r, |g x - b| ^ p := by
  let a : ℝ := lineAverage g r
  let J : ℝ := ∫ x in Set.Icc 0 r, |g x - b| ^ p
  have hpoint : ∀ x : ℝ,
      |g x - a| ^ p ≤ 2 ^ (p - 1) * (|g x - b| ^ p + |a - b| ^ p) := by
    intro x
    have habs : |g x - a| ≤ |g x - b| + |a - b| := by
      have h := abs_sub (g x - b) (a - b)
      have heq : (g x - b) - (a - b) = g x - a := by ring
      rwa [heq] at h
    have hp0 : 0 ≤ p := le_trans zero_le_one hp
    calc
      |g x - a| ^ p
          ≤ (|g x - b| + |a - b|) ^ p :=
            Real.rpow_le_rpow (abs_nonneg _) habs hp0
      _ ≤ 2 ^ (p - 1) * (|g x - b| ^ p + |a - b| ^ p) :=
            add_rpow_le_two_rpow (abs_nonneg _) (abs_nonneg _) hp
  have hvol : volume (Set.Icc (0 : ℝ) r) ≠ ∞ := by
    rw [Real.volume_Icc]
    simp
  have hconst_ab : IntegrableOn (fun _ : ℝ => |a - b| ^ p) (Set.Icc 0 r) volume :=
    integrableOn_const (C := |a - b| ^ p) hvol
  have hsum_int : IntegrableOn (fun x => |g x - b| ^ p + |a - b| ^ p)
      (Set.Icc 0 r) volume := hLp.add hconst_ab
  have hbound_int : Integrable (fun x : ℝ =>
      2 ^ (p - 1) * (|g x - b| ^ p + |a - b| ^ p))
      (volume.restrict (Set.Icc 0 r)) :=
    hsum_int.const_mul (2 ^ (p - 1))
  have hmono : ∫ x in Set.Icc 0 r, |g x - a| ^ p ≤
      ∫ x in Set.Icc 0 r, 2 ^ (p - 1) * (|g x - b| ^ p + |a - b| ^ p) := by
    refine integral_mono_of_nonneg (μ := volume.restrict (Set.Icc 0 r))
      (f := fun x => |g x - a| ^ p)
      (g := fun x => 2 ^ (p - 1) * (|g x - b| ^ p + |a - b| ^ p))
      (ae_of_all _ fun x => Real.rpow_nonneg (abs_nonneg _) p)
      hbound_int ?_
    exact ae_of_all _ hpoint
  have h_int_bound :
      ∫ x in Set.Icc 0 r, 2 ^ (p - 1) * (|g x - b| ^ p + |a - b| ^ p) =
      2 ^ (p - 1) * (J + |a - b| ^ p * r) := by
    rw [integral_const_mul]
    congr 1
    rw [integral_add hLp hconst_ab]
    rw [setIntegral_const_Icc hr.le]
  have hdev : r * |a - b| ^ p ≤ J := by
    dsimp [J, a]
    exact average_sub_rpow_le hg hr hp hLp
  have hinside : J + |a - b| ^ p * r ≤ 2 * J := by
    have hdev' : |a - b| ^ p * r ≤ J := by
      simpa [mul_comm] using hdev
    linarith
  have h2pow : (2 : ℝ) ^ (p - 1) * 2 = (2 : ℝ) ^ p := by
    rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 2) p 1, Real.rpow_one]
    field_simp
  calc
    ∫ x in Set.Icc 0 r, |g x - a| ^ p
        ≤ ∫ x in Set.Icc 0 r, 2 ^ (p - 1) * (|g x - b| ^ p + |a - b| ^ p) :=
            hmono
    _ = 2 ^ (p - 1) * (J + |a - b| ^ p * r) := h_int_bound
    _ ≤ 2 ^ (p - 1) * (2 * J) := by
          gcongr
    _ = (2 ^ (p - 1) * 2) * J := by ring
    _ = 2 ^ p * J := by rw [h2pow]
    _ = 2 ^ p * ∫ x in Set.Icc 0 r, |g x - b| ^ p := rfl

lemma deviation_integral_rpow_integrable {g : ℝ → ℝ} (hg : Integrable g volume)
    {r b p : ℝ} (_hr : 0 < r) (hp : 1 ≤ p)
    (hLp : IntegrableOn (fun x => |g x - b| ^ p) (Set.Icc 0 r) volume) :
    IntegrableOn (fun x => |g x - lineAverage g r| ^ p)
      (Set.Icc 0 r) volume := by
  let a : ℝ := lineAverage g r
  have hvol : volume (Set.Icc (0 : ℝ) r) ≠ ∞ := by
    rw [Real.volume_Icc]
    simp
  have hconst_ab : IntegrableOn (fun _ : ℝ => |a - b| ^ p) (Set.Icc 0 r) volume :=
    integrableOn_const (C := |a - b| ^ p) hvol
  have hsum_int : IntegrableOn (fun x => |g x - b| ^ p + |a - b| ^ p)
      (Set.Icc 0 r) volume := hLp.add hconst_ab
  have hbound_int : Integrable (fun x : ℝ =>
      2 ^ (p - 1) * (|g x - b| ^ p + |a - b| ^ p))
      (volume.restrict (Set.Icc 0 r)) :=
    hsum_int.const_mul (2 ^ (p - 1))
  have hmeas : AEStronglyMeasurable (fun x : ℝ => |g x - a| ^ p)
      (volume.restrict (Set.Icc 0 r)) := by
    have hcont : Continuous (fun y : ℝ => |y - a| ^ p) :=
      (Real.continuous_rpow_const (le_trans zero_le_one hp)).comp
        (continuous_abs.comp (continuous_id.sub continuous_const))
    exact hcont.comp_aestronglyMeasurable hg.integrableOn.1
  have hpoint : ∀ x : ℝ,
      |g x - a| ^ p ≤ 2 ^ (p - 1) * (|g x - b| ^ p + |a - b| ^ p) := by
    intro x
    have habs : |g x - a| ≤ |g x - b| + |a - b| := by
      have h := abs_sub (g x - b) (a - b)
      have heq : (g x - b) - (a - b) = g x - a := by ring
      rwa [heq] at h
    calc
      |g x - a| ^ p
          ≤ (|g x - b| + |a - b|) ^ p :=
            Real.rpow_le_rpow (abs_nonneg _) habs (le_trans zero_le_one hp)
      _ ≤ 2 ^ (p - 1) * (|g x - b| ^ p + |a - b| ^ p) :=
            add_rpow_le_two_rpow (abs_nonneg _) (abs_nonneg _) hp
  exact Integrable.mono_nonneg hbound_int hmeas
    (ae_of_all _ fun x => Real.rpow_nonneg (abs_nonneg _) p)
    (ae_of_all _ hpoint)

lemma lineCumulative_eq_lineAverage_mul {g : ℝ → ℝ} {r : ℝ} (hr : r ≠ 0) :
    lineCumulative g r = lineAverage g r * r := by
  unfold lineAverage
  field_simp [hr]

lemma lineMap_scalar_reference_le {g : ℝ → ℝ}
    (hg_nonneg : ∀ x, 0 ≤ g x) (hg : Integrable g volume)
    {r b p : ℝ} (hr : 0 < r) (hb : 0 < b) (hp : 1 ≤ p)
    (hLp : IntegrableOn (fun x => |g x - b| ^ p) (Set.Icc 0 r) volume) :
    ∫ t in Set.Icc 0 r, |lineMap g r t - t| ^ p * g t ≤
      2 ^ (2 * p - 1) * r ^ p * b ^ (1 - p) *
        ∫ x in Set.Icc 0 r, |g x - b| ^ p := by
  let a : ℝ := lineAverage g r
  let J : ℝ := ∫ x in Set.Icc 0 r, |g x - b| ^ p
  let Ja : ℝ := ∫ x in Set.Icc 0 r, |g x - a| ^ p
  by_cases hge : b / 2 ≤ a
  · have ha_pos : 0 < a := lt_of_lt_of_le (half_pos hb) hge
    have hT : 0 < lineCumulative g r := by
      have hTeq : lineCumulative g r = a * r := by
        dsimp [a]
        exact lineCumulative_eq_lineAverage_mul hr.ne'
      rw [hTeq]
      positivity
    have hLp_a : IntegrableOn (fun x => |g x - lineAverage g r| ^ p)
        (Set.Icc 0 r) volume :=
      deviation_integral_rpow_integrable hg hr hp hLp
    have hbase := lineMap_scalar_cost_le_Lp hg_nonneg hg hr hT hp hLp_a
    have hdev0 := deviation_integral_rpow_le hg hr hp hLp
    have hdev : Ja ≤ 2 ^ p * J := by
      dsimp [Ja, J]
      exact hdev0
    have hcoeff : a ^ (1 - p) ≤ 2 ^ (p - 1) * b ^ (1 - p) := by
      have hhalf : 0 < b / 2 := half_pos hb
      have h1 : a ^ (1 - p) ≤ (b / 2) ^ (1 - p) :=
        Real.rpow_le_rpow_of_nonpos hhalf hge (by linarith)
      rw [div_two_rpow_one_sub hb] at h1
      exact h1
    have hJa0 : 0 ≤ Ja := by
      dsimp [Ja]
      exact integral_nonneg fun x => Real.rpow_nonneg (abs_nonneg _) p
    have hfac_nonneg : 0 ≤ r ^ p * (2 ^ (p - 1) * b ^ (1 - p)) := by
      have h2p : 0 ≤ (2 : ℝ) ^ (p - 1) := Real.rpow_nonneg (by norm_num) _
      have hbp : 0 ≤ b ^ (1 - p) := Real.rpow_nonneg hb.le _
      exact mul_nonneg (Real.rpow_nonneg hr.le _) (mul_nonneg h2p hbp)
    have h2combine : (2 : ℝ) ^ (p - 1) * 2 ^ p = 2 ^ (2 * p - 1) := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      congr 1
      ring
    calc
      ∫ t in Set.Icc 0 r, |lineMap g r t - t| ^ p * g t
          ≤ r ^ p * a ^ (1 - p) * Ja := by simpa [a, Ja] using hbase
      _ ≤ r ^ p * (2 ^ (p - 1) * b ^ (1 - p)) * Ja := by
            have h1 := mul_le_mul_of_nonneg_right hcoeff hJa0
            have h2 := mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hr.le p)
            calc
              r ^ p * a ^ (1 - p) * Ja = r ^ p * (a ^ (1 - p) * Ja) := by ring
              _ ≤ r ^ p * ((2 ^ (p - 1) * b ^ (1 - p)) * Ja) := h2
              _ = r ^ p * (2 ^ (p - 1) * b ^ (1 - p)) * Ja := by ring
      _ ≤ r ^ p * (2 ^ (p - 1) * b ^ (1 - p)) * (2 ^ p * J) := by
            exact mul_le_mul_of_nonneg_left hdev hfac_nonneg
      _ = 2 ^ (2 * p - 1) * r ^ p * b ^ (1 - p) * J := by
            calc
              r ^ p * (2 ^ (p - 1) * b ^ (1 - p)) * (2 ^ p * J)
                  = (2 ^ (p - 1) * 2 ^ p) * (r ^ p * b ^ (1 - p) * J) := by ring
              _ = 2 ^ (2 * p - 1) * (r ^ p * b ^ (1 - p) * J) := by rw [h2combine]
              _ = 2 ^ (2 * p - 1) * r ^ p * b ^ (1 - p) * J := by ring
      _ = 2 ^ (2 * p - 1) * r ^ p * b ^ (1 - p) *
            ∫ x in Set.Icc 0 r, |g x - b| ^ p := by rfl
  · have ha_lt : a < b / 2 := lt_of_not_ge hge
    have hdiam := lineMap_scalar_diameter_cost_le hg_nonneg hg hr
      (le_trans zero_le_one hp)
    have hdev0 := average_sub_rpow_le hg hr hp hLp
    have hdev : r * |a - b| ^ p ≤ J := by
      dsimp [a, J]
      exact hdev0
    have hhalf_pos : 0 < b / 2 := half_pos hb
    have hbma : b / 2 ≤ |a - b| := by
      have hba_pos : 0 < b - a := by linarith
      rw [abs_sub_comm, abs_of_pos hba_pos]
      linarith
    have hpow_le : (b / 2) ^ p ≤ |a - b| ^ p :=
      Real.rpow_le_rpow hhalf_pos.le hbma (le_trans zero_le_one hp)
    have hJ_lower : r * (b / 2) ^ p ≤ J :=
      le_trans (mul_le_mul_of_nonneg_left hpow_le hr.le) hdev
    have hT_eq : lineCumulative g r = a * r := by
      dsimp [a]
      exact lineCumulative_eq_lineAverage_mul hr.ne'
    have hcoef_nonneg : 0 ≤ 2 ^ (p - 1) * r ^ p * b ^ (1 - p) := by
      have h2p : 0 ≤ (2 : ℝ) ^ (p - 1) := Real.rpow_nonneg (by norm_num) _
      have hbp : 0 ≤ b ^ (1 - p) := Real.rpow_nonneg hb.le _
      have hrp : 0 ≤ r ^ p := Real.rpow_nonneg hr.le _
      exact mul_nonneg (mul_nonneg h2p hrp) hbp
    have hsmall_rhs : r ^ p * lineCumulative g r ≤
        2 ^ (p - 1) * r ^ p * b ^ (1 - p) * J := by
      have hlow := mul_le_mul_of_nonneg_left hJ_lower hcoef_nonneg
      have hcoeff := two_rpow_mul_b_rpow_mul_half_rpow (b := b) (p := p) hb
      have heqprod : 2 ^ (p - 1) * r ^ p * b ^ (1 - p) *
          (r * (b / 2) ^ p) = (r ^ p * r) * (b / 2) := by
        calc
          2 ^ (p - 1) * r ^ p * b ^ (1 - p) * (r * (b / 2) ^ p)
              = (r ^ p * r) * (2 ^ (p - 1) * b ^ (1 - p) * (b / 2) ^ p) := by ring
          _ = (r ^ p * r) * (b / 2) := by rw [hcoeff]
      have ha_le : a ≤ b / 2 := le_of_lt ha_lt
      calc
        r ^ p * lineCumulative g r = r ^ p * (a * r) := by rw [hT_eq]
        _ ≤ r ^ p * ((b / 2) * r) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right ha_le hr.le)
                (Real.rpow_nonneg hr.le _)
        _ = (r ^ p * r) * (b / 2) := by ring
        _ = 2 ^ (p - 1) * r ^ p * b ^ (1 - p) * (r * (b / 2) ^ p) := heqprod.symm
        _ ≤ 2 ^ (p - 1) * r ^ p * b ^ (1 - p) * J := hlow
    have hpowmono : (2 : ℝ) ^ (p - 1) ≤ 2 ^ (2 * p - 1) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (by linarith)
    have hfac_nonneg : 0 ≤ r ^ p * b ^ (1 - p) * J := by
      have hbp : 0 ≤ b ^ (1 - p) := Real.rpow_nonneg hb.le _
      have hJ0 : 0 ≤ J := by
        dsimp [J]
        exact integral_nonneg fun x => Real.rpow_nonneg (abs_nonneg _) p
      exact mul_nonneg (mul_nonneg (Real.rpow_nonneg hr.le _) hbp) hJ0
    have hmono := mul_le_mul_of_nonneg_right hpowmono hfac_nonneg
    have hsmall_target :
        2 ^ (p - 1) * r ^ p * b ^ (1 - p) * J ≤
          2 ^ (2 * p - 1) * r ^ p * b ^ (1 - p) * J := by
      calc
        2 ^ (p - 1) * r ^ p * b ^ (1 - p) * J
            = 2 ^ (p - 1) * (r ^ p * b ^ (1 - p) * J) := by ring
        _ ≤ 2 ^ (2 * p - 1) * (r ^ p * b ^ (1 - p) * J) := hmono
        _ = 2 ^ (2 * p - 1) * r ^ p * b ^ (1 - p) * J := by ring
    calc
      ∫ t in Set.Icc 0 r, |lineMap g r t - t| ^ p * g t
          ≤ r ^ p * lineCumulative g r := hdiam
      _ ≤ 2 ^ (p - 1) * r ^ p * b ^ (1 - p) * J := hsmall_rhs
      _ ≤ 2 ^ (2 * p - 1) * r ^ p * b ^ (1 - p) * J := hsmall_target
      _ = 2 ^ (2 * p - 1) * r ^ p * b ^ (1 - p) *
            ∫ x in Set.Icc 0 r, |g x - b| ^ p := by rfl

end

end SharpTorus
