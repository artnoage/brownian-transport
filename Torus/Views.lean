module

public import Torus.Anneal
public import Torus.FlatLift
public import Torus.Compat

@[expose] public section

/-! Marginalization of the averaged plan commutes with observing a marked endpoint. -/

namespace SharpTorus
open MeasureTheory Filter OMA.S_arxiv_2307_10325
open scoped ENNReal

variable {Ω X Y Z U : Type*} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]
  [MeasurableSpace Z] [MeasurableSpace U] {P : Measure Ω}
  {π : Ω → Measure X} {μ : Ω → Measure Y} {V : ℝ} {tag : Ω × X → Z}

theorem edgeAverage_marginal (hm : Measurable π) (hf : ∀ᵐ ω ∂P, IsFiniteMeasure (π ω))
    (ht : Measurable tag) {g : X → Y} (hg : Measurable g)
    {f : Ω × Y → U} (hh : Measurable f) {v : Z → U} (hv : Measurable v)
    (he : ∀ᵐ ω ∂P, (π ω).map g = μ ω)
    (he' : ∀ᵐ ω ∂P, ∀ᵐ x ∂π ω, v (tag (ω,x)) = f (ω,g x)) :
    (edgeAverage P π tag V).map v = edgeAverage P μ f V := by
  let ξ (ω) := (π ω).map g
  have hξ : Measurable ξ := (Measure.measurable_map g hg).comp hm
  have hfin : ∀ᵐ ω ∂P, IsFiniteMeasure (ξ ω) := by
    filter_upwards [hf] with ω hω
    unfold ξ
    infer_instance
  have hid : sampled P μ = sampled P ξ := by
    unfold sampled
    exact Measure.bind_congr_right (he.mono fun ω hω ↦ by simp only [ξ, hω])
  have heq : edgeAverage P μ f V = edgeAverage P ξ f V := by rw [edgeAverage, hid, edgeAverage]
  rw [heq]
  ext s hs
  let F := s.indicator (fun _ ↦ (1 : ℝ≥0∞))
  have hF : Measurable F := measurable_const.indicator hs
  have H : (∫⁻ y, F y ∂(edgeAverage P π tag V).map v) =
      ∫⁻ y, F y ∂edgeAverage P ξ f V := by
    rw [lintegral_map hF hv, edgeAverage_lintegral (F := fun a ↦ F (v a)) hm hf ht (hF.comp hv),
      edgeAverage_lintegral hξ hfin hh hF]
    apply congrArg ((ENNReal.ofReal V)⁻¹ * ·)
    refine lintegral_congr_ae (he'.mono fun ω hω ↦ ?_)
    have hF' : Measurable (fun y ↦ F (f (ω,y))) :=
      (hF.comp hh).comp measurable_prodMk_left
    dsimp only [ξ]
    rw [lintegral_map hF' hg]
    exact lintegral_congr_ae (hω.mono fun _ he' ↦ congrArg F he')
  simpa only [F, lintegral_indicator_const hs, one_mul] using H

end SharpTorus
