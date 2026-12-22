module

public import Torus.Retained
public import Torus.Compat

@[expose] public section

/-! A localized displacement cost, evaluated at either endpoint. -/

namespace SharpTorus
open MeasureTheory ProbabilityTheory Filter OMA.S_arxiv_2307_10325
open scoped ENNReal NNReal Topology
noncomputable section

variable {d : ℕ} {r p : ℝ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {π : Ω → Measure (Vec d × Vec d)} {ρ : Measure (Vec d)}
  {g : Vec d → ℝ} {S : Set (Vec d × Vec d)}

def displacement (u : Vec d × Vec d) := u.2 - u.1

theorem measurable_displacement : Measurable (@displacement d) :=
  measurable_snd.sub measurable_fst

def endpointPay (S : Set (Vec d × Vec d)) (g : Vec d → ℝ) (π : Measure (Vec d × Vec d)) :=
  ∫ u in S, g (displacement u) ∂π

theorem endpointPay_nonneg (hg : ∀ z, 0 ≤ g z) (π : Measure (Vec d × Vec d)) :
    0 ≤ endpointPay S g π := integral_nonneg (fun _ ↦ hg _)

theorem StationaryMean.endpoint_lintegral (hm : StationaryMean P π ρ)
    (hs : MeasurableSet S) (hr : 0 < r)
    (he : ∀ z, volume ((fun x ↦ (x,x+z)) ⁻¹' S) = volume (box (0 : Vec d) r))
    (hg : Measurable g) (hn : ∀ z, 0 ≤ g z) (hi : Integrable g ρ) :
    (∫⁻ ω, ∫⁻ u in S, ENNReal.ofReal (g (displacement u)) ∂π ω ∂P) =
      ENNReal.ofReal (r ^ d * ∫ z, g z ∂ρ) := by
  let F := S.indicator (fun u ↦ ENNReal.ofReal (g (displacement u)))
  have ht := hm F ((hg.comp measurable_displacement).ennreal_ofReal.indicator hs)
  have hc (z : Vec d) : (∫⁻ x, F (x,x+z)) =
      ENNReal.ofReal (r ^ d) * ENNReal.ofReal (g z) := by
    have hu : Measurable (fun x : Vec d ↦ (x,x+z)) := by fun_prop
    have ha : (fun x ↦ F (x,x+z)) = ((fun x ↦ (x,x+z)) ⁻¹' S).indicator
        (fun _ ↦ ENNReal.ofReal (g z)) := by
      funext x
      by_cases hx : (x,x+z) ∈ S
      · rw [Set.indicator_of_mem (show x ∈ (fun x ↦ (x,x+z)) ⁻¹' S from hx)]
        simp [F,Set.indicator_of_mem hx,displacement]
      · rw [Set.indicator_of_notMem (show x ∉ (fun x ↦ (x,x+z)) ⁻¹' S from hx)]
        exact Set.indicator_of_notMem hx _
    rw [ha,lintegral_indicator_const (hu hs),he,box_volume,ENNReal.ofReal_pow hr.le,mul_comm]
  rw [ENNReal.ofReal_mul (pow_nonneg hr.le _),
    ofReal_integral_eq_lintegral_ofReal hi (.of_forall hn),← lintegral_const_mul _
      hg.ennreal_ofReal]
  simp_rw [hc] at ht
  simp only [F,lintegral_indicator hs] at ht
  exact ht

theorem StationaryMean.endpoint_integral (hm : StationaryMean P π ρ) (hπ : Measurable π)
    (hs : MeasurableSet S) (hr : 0 < r)
    (he : ∀ z, volume ((fun x ↦ (x,x+z)) ⁻¹' S) = volume (box (0 : Vec d) r))
    (hg : Measurable g) (hn : ∀ z, 0 ≤ g z) (hi : Integrable g ρ) :
    (∀ᵐ ω ∂P, IntegrableOn (fun u ↦ g (displacement u)) S (π ω)) ∧
    Integrable (fun ω ↦ endpointPay S g (π ω)) P ∧
    (∫ ω, endpointPay S g (π ω) ∂P) = r ^ d * ∫ z, g z ∂ρ := by
  let H := fun ω ↦ ∫⁻ u in S, ENNReal.ofReal (g (displacement u)) ∂π ω
  have hh : Measurable H :=
    (Measure.measurable_lintegral (hg.comp measurable_displacement).ennreal_ofReal).comp
      ((measurable_restrictTo hs).comp hπ)
  have hv : (∫⁻ ω, H ω ∂P) = ENNReal.ofReal (r ^ d * ∫ z, g z ∂ρ) :=
    hm.endpoint_lintegral hs hr he hg hn hi
  have hf := ae_lt_top hh (hv.trans_ne ENNReal.ofReal_ne_top)
  have ha : ∀ᵐ ω ∂P, IntegrableOn (fun u ↦ g (displacement u)) S (π ω) :=
    hf.mono fun _ hw ↦ ⟨(hg.comp measurable_displacement).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (.of_forall fun _ ↦ hn _)).mpr hw⟩
  have hv' : (fun ω ↦ endpointPay S g (π ω)) =ᵐ[P] fun ω ↦ (H ω).toReal := by
    filter_upwards [ha] with ω ho
    exact integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ ↦ hn _) ho.aestronglyMeasurable
  have hnn := fun ω ↦ endpointPay_nonneg (S := S) hn (π ω)
  have hl : (∫⁻ ω, ENNReal.ofReal (endpointPay S g (π ω)) ∂P) =
      ENNReal.ofReal (r ^ d * ∫ z, g z ∂ρ) := by
    apply Eq.trans _ hv
    exact lintegral_congr_ae (ha.mono fun _ ho ↦
      ofReal_integral_eq_lintegral_ofReal ho (.of_forall fun _ ↦ hn _))
  have hi' : Integrable (fun ω ↦ endpointPay S g (π ω)) P :=
    ⟨hh.ennreal_toReal.aestronglyMeasurable.congr hv'.symm,
      (hasFiniteIntegral_iff_ofReal (.of_forall hnn)).mpr (hl.trans_lt ENNReal.ofReal_lt_top)⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hi' (.of_forall hnn)] at hl
  exact ⟨ha,hi',(ENNReal.ofReal_eq_ofReal_iff (integral_nonneg hnn)
    (mul_nonneg (pow_nonneg hr.le _) (integral_nonneg hn))).mp hl⟩

end
end SharpTorus
