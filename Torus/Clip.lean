module

public import Torus.LineReference
public import Torus.Compat

@[expose] public section

namespace SharpTorus

open OMA.S_arxiv_2307_10325
open MeasureTheory

open scoped Interval ENNReal NNReal

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]

/-- Positive part `max (h x) 0`. -/
def clipPos (h : Ω → ℝ) (x : Ω) : ℝ := max (h x) 0

/-- Negative part `max (-h x) 0`. -/
def clipNeg (h : Ω → ℝ) (x : Ω) : ℝ := max (-h x) 0

/-- Clipped negative part `min (h⁻) (b/2)`. -/
def clipEll (h : Ω → ℝ) (b : ℝ) (x : Ω) : ℝ := min (clipNeg h x) (b / 2)

/-- Excess `(h⁻ - b/2)_+`. -/
def clipExcess (h : Ω → ℝ) (b : ℝ) (x : Ω) : ℝ :=
  max (clipNeg h x - b / 2) 0

/-- Clipping parameter `theta = ∫ ell / ∫ h⁺`. -/
def clipTheta (μ : Measure Ω) (h : Ω → ℝ) (b : ℝ) : ℝ :=
  (∫ x, clipEll h b x ∂μ) / (∫ x, clipPos h x ∂μ)

/-- Clipped modification `h0 = theta * h⁺ - ell`. -/
def clipH0 (μ : Measure Ω) (h : Ω → ℝ) (b : ℝ) (x : Ω) : ℝ :=
  clipTheta μ h b * clipPos h x - clipEll h b x

omit [MeasurableSpace Ω] in
lemma clipPos_nonneg (h : Ω → ℝ) (x : Ω) : 0 ≤ clipPos h x :=
  le_max_right _ _

omit [MeasurableSpace Ω] in
lemma clipNeg_nonneg (h : Ω → ℝ) (x : Ω) : 0 ≤ clipNeg h x :=
  le_max_right _ _

omit [MeasurableSpace Ω] in
lemma clipPos_sub_clipNeg (h : Ω → ℝ) (x : Ω) :
    clipPos h x - clipNeg h x = h x := by
  unfold clipPos clipNeg
  rcases le_total (h x) 0 with hx | hx
  · rw [max_eq_right hx, max_eq_left (by linarith : 0 ≤ -h x)]
    ring
  · rw [max_eq_left hx, max_eq_right (by linarith : -h x ≤ 0)]
    ring

omit [MeasurableSpace Ω] in
lemma clipPos_add_clipNeg_eq_abs (h : Ω → ℝ) (x : Ω) :
    clipPos h x + clipNeg h x = |h x| := by
  unfold clipPos clipNeg
  rcases le_total (h x) 0 with hx | hx
  · rw [max_eq_right hx, max_eq_left (by linarith : 0 ≤ -h x),
      abs_of_nonpos hx]
    ring
  · rw [max_eq_left hx, max_eq_right (by linarith : -h x ≤ 0),
      abs_of_nonneg hx]
    ring

omit [MeasurableSpace Ω] in
lemma clipNeg_le_abs (h : Ω → ℝ) (x : Ω) :
    clipNeg h x ≤ |h x| := by
  have hpos := clipPos_nonneg h x
  have hsum := clipPos_add_clipNeg_eq_abs h x
  linarith

omit [MeasurableSpace Ω] in
lemma clipPos_le_abs (h : Ω → ℝ) (x : Ω) :
    clipPos h x ≤ |h x| := by
  have hneg := clipNeg_nonneg h x
  have hsum := clipPos_add_clipNeg_eq_abs h x
  linarith

omit [MeasurableSpace Ω] in
lemma clipEll_nonneg {h : Ω → ℝ} {b : ℝ} (hb : 0 < b) (x : Ω) :
    0 ≤ clipEll h b x := by
  unfold clipEll
  exact le_min (clipNeg_nonneg h x) (by linarith [hb])

omit [MeasurableSpace Ω] in
lemma clipEll_le_half (h : Ω → ℝ) (b : ℝ) (x : Ω) :
    clipEll h b x ≤ b / 2 :=
  min_le_right _ _

omit [MeasurableSpace Ω] in
lemma clipEll_le_neg (h : Ω → ℝ) (b : ℝ) (x : Ω) :
    clipEll h b x ≤ clipNeg h x :=
  min_le_left _ _

omit [MeasurableSpace Ω] in
lemma clipExcess_nonneg (h : Ω → ℝ) (b : ℝ) (x : Ω) :
    0 ≤ clipExcess h b x :=
  le_max_right _ _

omit [MeasurableSpace Ω] in
lemma clipExcess_eq_sub (h : Ω → ℝ) (b : ℝ) (x : Ω) :
    clipExcess h b x = clipNeg h x - clipEll h b x := by
  unfold clipExcess clipEll
  rcases le_total (clipNeg h x) (b / 2) with hs | hs
  · rw [min_eq_left hs, max_eq_right (by linarith : clipNeg h x - b / 2 ≤ 0)]
    ring
  · rw [min_eq_right hs, max_eq_left (by linarith : 0 ≤ clipNeg h x - b / 2)]

omit [MeasurableSpace Ω] in
lemma clipExcess_le_neg {h : Ω → ℝ} {b : ℝ} (hb : 0 < b) (x : Ω) :
    clipExcess h b x ≤ clipNeg h x := by
  rw [clipExcess_eq_sub]
  have := clipEll_nonneg (h := h) hb x
  linarith

omit [IsFiniteMeasure μ] in
lemma clipPos_integrable {h : Ω → ℝ} (hh : Integrable h μ) :
    Integrable (clipPos h) μ := by
  change Integrable (fun x : Ω => max (h x) 0) μ
  exact hh.pos_part

omit [IsFiniteMeasure μ] in
lemma clipNeg_integrable {h : Ω → ℝ} (hh : Integrable h μ) :
    Integrable (clipNeg h) μ := by
  change Integrable (fun x : Ω => max (-h x) 0) μ
  exact hh.neg_part

omit [IsFiniteMeasure μ] in
lemma clipEll_integrable {h : Ω → ℝ} (hh : Integrable h μ) {b : ℝ} (hb : 0 < b) :
    Integrable (clipEll h b) μ := by
  have hneg := clipNeg_integrable hh
  have hmeas : AEStronglyMeasurable (clipEll h b) μ := by
    have hcont : Continuous (fun y : ℝ => min (max (-y) 0) (b / 2)) := by fun_prop
    have h1 := hcont.comp_aestronglyMeasurable hh.1
    change AEStronglyMeasurable (fun x : Ω => min (max (-h x) 0) (b / 2)) μ
    exact h1
  exact Integrable.mono_nonneg hneg hmeas
    (ae_of_all _ fun x => clipEll_nonneg hb x)
    (ae_of_all _ fun x => clipEll_le_neg h b x)

lemma clipExcess_integrable {h : Ω → ℝ} (hh : Integrable h μ) (b : ℝ) :
    Integrable (clipExcess h b) μ := by
  have hneg := clipNeg_integrable hh
  have hshift : Integrable (fun x : Ω => clipNeg h x - b / 2) μ :=
    hneg.sub (integrable_const (b / 2))
  have hint := hshift.pos_part
  change Integrable (fun x : Ω => max (clipNeg h x - b / 2) 0) μ
  exact hint

omit [IsFiniteMeasure μ] in
lemma clipTheta_nonneg {h : Ω → ℝ} (_hh : Integrable h μ)
    {b : ℝ} (hb : 0 < b)
    (_hmass : ∫ x, clipPos h x ∂μ = ∫ x, clipNeg h x ∂μ)
    (hH : 0 < ∫ x, clipPos h x ∂μ) :
    0 ≤ clipTheta μ h b := by
  unfold clipTheta
  exact div_nonneg (integral_nonneg fun x => clipEll_nonneg hb x) hH.le

omit [IsFiniteMeasure μ] in
lemma clipTheta_le_one {h : Ω → ℝ} (hh : Integrable h μ)
    {b : ℝ} (hb : 0 < b)
    (hmass : ∫ x, clipPos h x ∂μ = ∫ x, clipNeg h x ∂μ)
    (hH : 0 < ∫ x, clipPos h x ∂μ) :
    clipTheta μ h b ≤ 1 := by
  unfold clipTheta
  rw [div_le_one hH]
  have hneg := clipNeg_integrable hh
  have hell := clipEll_integrable hh hb
  have hle : ∫ x, clipEll h b x ∂μ ≤ ∫ x, clipNeg h x ∂μ :=
    integral_mono hell hneg (fun x => clipEll_le_neg h b x)
  rwa [← hmass] at hle

omit [IsFiniteMeasure μ] in
lemma clipH0_ge_neg_half {h : Ω → ℝ} (hh : Integrable h μ)
    {b : ℝ} (hb : 0 < b)
    (hmass : ∫ x, clipPos h x ∂μ = ∫ x, clipNeg h x ∂μ)
    (hH : 0 < ∫ x, clipPos h x ∂μ) (x : Ω) :
    -b / 2 ≤ clipH0 μ h b x := by
  have hθ0 : 0 ≤ clipTheta μ h b := clipTheta_nonneg hh hb hmass hH
  have hpos := clipPos_nonneg h x
  have hell := clipEll_le_half h b x
  have hprod : 0 ≤ clipTheta μ h b * clipPos h x := mul_nonneg hθ0 hpos
  unfold clipH0
  linarith

omit [IsFiniteMeasure μ] in
lemma clipH0_abs_le_abs_h {h : Ω → ℝ} (hh : Integrable h μ)
    {b : ℝ} (hb : 0 < b)
    (hmass : ∫ x, clipPos h x ∂μ = ∫ x, clipNeg h x ∂μ)
    (hH : 0 < ∫ x, clipPos h x ∂μ) (x : Ω) :
    |clipH0 μ h b x| ≤ |h x| := by
  have hθ0 : 0 ≤ clipTheta μ h b := clipTheta_nonneg hh hb hmass hH
  have hθ1 : clipTheta μ h b ≤ 1 := clipTheta_le_one hh hb hmass hH
  unfold clipH0
  by_cases hx : 0 ≤ h x
  · have hneg0 : clipNeg h x = 0 := by
      unfold clipNeg
      rw [max_eq_right (by linarith : -h x ≤ 0)]
    have hell0 : clipEll h b x = 0 := by
      unfold clipEll
      rw [hneg0, min_eq_left (by linarith [hb])]
    have hpos_eq : clipPos h x = h x := by
      unfold clipPos
      exact max_eq_left hx
    rw [hell0, sub_zero, hpos_eq, abs_of_nonneg (mul_nonneg hθ0 hx),
      abs_of_nonneg hx]
    calc
      clipTheta μ h b * h x ≤ 1 * h x := mul_le_mul_of_nonneg_right hθ1 hx
      _ = h x := one_mul _
  · have hxneg : h x < 0 := lt_of_not_ge hx
    have hxle : h x ≤ 0 := le_of_lt hxneg
    have hpos0 : clipPos h x = 0 := by
      unfold clipPos
      exact max_eq_right hxle
    have hneg_eq : clipNeg h x = -h x := by
      unfold clipNeg
      exact max_eq_left (by linarith)
    rw [hpos0, mul_zero, zero_sub, abs_neg, abs_of_nonneg (clipEll_nonneg hb x),
      abs_of_nonpos hxle]
    simpa [hneg_eq] using clipEll_le_neg h b x

omit [IsFiniteMeasure μ] in
lemma clipH0_integral_zero {h : Ω → ℝ} (hh : Integrable h μ)
    {b : ℝ} (hb : 0 < b)
    (_hmass : ∫ x, clipPos h x ∂μ = ∫ x, clipNeg h x ∂μ)
    (hH : 0 < ∫ x, clipPos h x ∂μ) :
    ∫ x, clipH0 μ h b x ∂μ = 0 := by
  have hpos := clipPos_integrable hh
  have hell := clipEll_integrable hh hb
  have hHne : (∫ x, clipPos h x ∂μ) ≠ 0 := ne_of_gt hH
  unfold clipH0
  rw [integral_sub (hpos.const_mul (clipTheta μ h b)) hell, integral_const_mul]
  unfold clipTheta
  field_simp [hHne]
  ring

omit [IsFiniteMeasure μ] in
lemma clipMass_eq {h : Ω → ℝ} (hh : Integrable h μ)
    {b : ℝ} (hb : 0 < b)
    (hmass : ∫ x, clipPos h x ∂μ = ∫ x, clipNeg h x ∂μ)
    (hH : 0 < ∫ x, clipPos h x ∂μ) :
    ∫ x, clipExcess h b x ∂μ =
      (1 - clipTheta μ h b) * ∫ x, clipPos h x ∂μ := by
  have hneg := clipNeg_integrable hh
  have hell := clipEll_integrable hh hb
  have hfun : clipExcess h b = fun x => clipNeg h x - clipEll h b x := by
    funext x
    exact clipExcess_eq_sub h b x
  rw [hfun, integral_sub hneg hell]
  rw [← hmass]
  unfold clipTheta
  have hHne : (∫ x, clipPos h x ∂μ) ≠ 0 := ne_of_gt hH
  field_simp [hHne]

omit [IsFiniteMeasure μ] in
lemma clipExcess_integral_le_Lp {h : Ω → ℝ}
    {b p : ℝ} (hb : 0 < b) (hp : 1 ≤ p)
    (hLp : Integrable (fun x => |h x| ^ p) μ) :
    ∫ x, clipExcess h b x ∂μ ≤
      (2 / b) ^ (p - 1) * ∫ x, |h x| ^ p ∂μ := by
  have h2b_pos : 0 < 2 / b := by positivity
  have hcoeff_nonneg : 0 ≤ (2 / b) ^ (p - 1) :=
    Real.rpow_nonneg h2b_pos.le _
  have hpoint : ∀ x : Ω,
      clipExcess h b x ≤ (2 / b) ^ (p - 1) * |h x| ^ p := by
    intro x
    by_cases hs : clipNeg h x ≤ b / 2
    · have hzero : clipExcess h b x = 0 := by
        unfold clipExcess
        rw [max_eq_right (by linarith : clipNeg h x - b / 2 ≤ 0)]
      rw [hzero]
      exact mul_nonneg hcoeff_nonneg (Real.rpow_nonneg (abs_nonneg _) p)
    · have hs_gt : b / 2 < clipNeg h x := lt_of_not_ge hs
      let s : ℝ := clipNeg h x
      have hs_pos : 0 < s := lt_of_lt_of_le (half_pos hb) hs_gt.le
      have hbase : clipExcess h b x ≤ s := by
        have h1 : clipExcess h b x = s - b / 2 := by
          dsimp [s]
          unfold clipExcess
          rw [max_eq_left (by linarith : 0 ≤ clipNeg h x - b / 2)]
        rw [h1]
        linarith
      have hhalf : 0 < b / 2 := half_pos hb
      have h1 : (b / 2) ^ (p - 1) ≤ s ^ (p - 1) :=
        Real.rpow_le_rpow hhalf.le hs_gt.le (by linarith)
      have h2 : (b / 2) ^ (p - 1) * s ≤ s ^ p := by
        have hm := mul_le_mul_of_nonneg_right h1 hs_pos.le
        have hpow : s ^ (p - 1) * s = s ^ p := by
          rw [← Real.rpow_add_one hs_pos.ne' (p - 1)]
          congr 1
          ring
        rwa [hpow] at hm
      have h3 : (2 / b) ^ (p - 1) * ((b / 2) ^ (p - 1) * s) = s := by
        have hprod : (2 / b) ^ (p - 1) * (b / 2) ^ (p - 1) = 1 := by
          have hmul : (2 / b) * (b / 2) = 1 := by
            field_simp [hb.ne']
          calc
            (2 / b) ^ (p - 1) * (b / 2) ^ (p - 1)
                = ((2 / b) * (b / 2)) ^ (p - 1) := by
                    rw [Real.mul_rpow h2b_pos.le hhalf.le]
            _ = 1 := by rw [hmul, Real.one_rpow]
        calc
          (2 / b) ^ (p - 1) * ((b / 2) ^ (p - 1) * s)
              = ((2 / b) ^ (p - 1) * (b / 2) ^ (p - 1)) * s := by ring
          _ = 1 * s := by rw [hprod]
          _ = s := one_mul s
      have h4 : s ≤ (2 / b) ^ (p - 1) * s ^ p := by
        have hm := mul_le_mul_of_nonneg_left h2 hcoeff_nonneg
        rwa [h3] at hm
      have hs_abs : s ≤ |h x| := clipNeg_le_abs h x
      have hspow_le : s ^ p ≤ |h x| ^ p :=
        Real.rpow_le_rpow (clipNeg_nonneg h x) hs_abs (le_trans zero_le_one hp)
      exact le_trans hbase
        (le_trans h4 (mul_le_mul_of_nonneg_left hspow_le hcoeff_nonneg))
  have hrhs_int : Integrable (fun x => (2 / b) ^ (p - 1) * |h x| ^ p) μ :=
    hLp.const_mul _
  have hmono : ∫ x, clipExcess h b x ∂μ ≤
      ∫ x, (2 / b) ^ (p - 1) * |h x| ^ p ∂μ :=
    integral_mono_of_nonneg (ae_of_all _ fun x => clipExcess_nonneg h b x)
      hrhs_int (ae_of_all _ hpoint)
  calc
    ∫ x, clipExcess h b x ∂μ
        ≤ ∫ x, (2 / b) ^ (p - 1) * |h x| ^ p ∂μ := hmono
    _ = (2 / b) ^ (p - 1) * ∫ x, |h x| ^ p ∂μ := by
          rw [integral_const_mul]

end

end SharpTorus
