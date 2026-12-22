module

public import Torus.Capture
public import Torus.Compat

@[expose] public section

/-! Average the lower cost inequality before normalizing. This works even
when the total mass of a sample is zero. -/

namespace SharpTorus
open MeasureTheory Filter OMA.S_arxiv_2307_10325
open scoped ENNReal

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  {C : Ω → ℝ} {M G : Ω → ℝ≥0∞} {r p V c L : ℝ}

theorem averaged_lower (hi : Integrable C P) (hn : ∀ ω, 0 ≤ C ω)
    (hv : 0 < V) (hr : 0 < r)
    (hM : (∫⁻ ω, M ω ∂P) = ENNReal.ofReal V)
    (hG : ENNReal.ofReal (V/4) ≤ ∫⁻ ω, G ω ∂P)
    (h : ∀ᵐ ω ∂P, ENNReal.ofReal (r^p) * G ω ≤
      ENNReal.ofReal (C ω) + ENNReal.ofReal (r^p) * (M ω / 8)) :
    r ^ p * (V / 8) ≤ ∫ ω, C ω ∂P := by
  have hc : 0 ≤ ∫ ω, C ω ∂P := integral_nonneg hn
  have hw : 0 ≤ r ^ p := Real.rpow_nonneg hr.le _
  have ht := lintegral_mono_ae h
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_add_left' hi.aemeasurable.ennreal_ofReal,
    ← ofReal_integral_eq_lintegral_ofReal hi (.of_forall hn),
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at ht
  have hdiv : (∫⁻ ω, M ω / 8 ∂P) = ENNReal.ofReal (V / 8) := by
    simp_rw [div_eq_mul_inv (M _)]
    rw [lintegral_mul_const' _ _ (by norm_num), hM, ENNReal.ofReal_div_of_pos (by norm_num)]
    norm_num [div_eq_mul_inv]
  have hu := (mul_le_mul_right hG (ENNReal.ofReal (r ^ p))).trans ht
  rw [hdiv, ← ENNReal.ofReal_mul hw, ← ENNReal.ofReal_mul hw,
    ← ENNReal.ofReal_add hc (by positivity)] at hu
  have := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hu
  linarith

theorem normalized_lower {a : ℝ} (hc : 0 < c) (hl : 0 < L) (hv : 0 < V)
    (h : (c/L) ^ p * (V/8) ≤ a) : c ^ p / 8 ≤ L ^ p * a / V := by
  have he : 0 < L ^ p := Real.rpow_pos_of_pos hl _
  apply le_div_iff₀ hv |>.mpr
  rw [Real.div_rpow hc.le hl.le] at h
  rw [div_mul_eq_mul_div, div_le_iff₀ he] at h
  linarith

end SharpTorus
