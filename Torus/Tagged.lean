module

public import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
public import Mathlib.MeasureTheory.Integral.Lebesgue.Map
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
public import Torus.Compat

@[expose] public section

/-! Reconstruction of the incoming marginal from the law of a sampled edge.
The index type can be the integer lattice. No continuity of the shifts is used. -/

namespace SharpTorus
open Filter MeasureTheory MeasurableSpace
open scoped ENNReal

variable {E I : Type*} [MeasurableSpace E] [Countable I] [AddGroup I]
  {P : Measure E} [IsFiniteMeasure P] {τ : I → E → E}

/-- Testing the destination environment under a sampled edge. -/
def TaggedBalance (P : Measure E) (τ : I → E → E)
    (row : I → E → ℝ≥0∞) (target : E → ℝ≥0∞) : Prop :=
  ∀ f : E → ℝ≥0∞, Measurable f →
    (∑' z, ∫⁻ e, f (τ z e) * row z e ∂P) = ∫⁻ e, f e * target e ∂P

/-- All incoming edges to cell zero have the prescribed mass, almost surely.
The test function is evaluated at the destination before applying shift invariance. -/
theorem incoming_ae_eq (hτ : ∀ z, MeasurePreserving (τ z) P P)
    (hinv : ∀ z e, τ z (τ (-z) e) = e)
    {row : I → E → ℝ≥0∞} (hr : ∀ z, Measurable (row z))
    {target : E → ℝ≥0∞} (ht : Measurable target)
    (hb : TaggedBalance P τ row target) :
    (fun e ↦ ∑' z, row z (τ (-z) e)) =ᵐ[P] target := by
  have hm (z : I) : Measurable (fun e ↦ row z (τ (-z) e)) :=
    (hr z).comp (hτ (-z)).measurable
  refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite (Measurable.tsum hm) ht ?_
  intro s hs _
  let f := s.indicator (fun _ : E ↦ (1 : ℝ≥0∞))
  have hf : Measurable f := measurable_const.indicator hs
  have hchange (z : I) :
      (∫⁻ e in s, row z (τ (-z) e) ∂P) = ∫⁻ e, f (τ z e) * row z e ∂P := by
    have hm' : Measurable (fun e ↦ f (τ z e) * row z e) :=
      (hf.comp (hτ z).measurable).mul (hr z)
    rw [← (hτ (-z)).lintegral_comp hm', ← lintegral_indicator hs]
    refine lintegral_congr fun e ↦ ?_
    rw [hinv]
    by_cases h : e ∈ s <;> simp [f, h]
  rw [lintegral_tsum (fun z ↦ (hm z).aemeasurable)]
  simp_rw [hchange]
  rw [hb f hf, ← lintegral_indicator hs]
  refine lintegral_congr fun e ↦ ?_
  by_cases h : e ∈ s <;> simp [f, h]

/-- Countable determining tests suffice for equality of the *measure* on every destination cell.
Only the prescribed target must be known to be finite in advance. -/
theorem incoming_measures {K : Type*} [m : MeasurableSpace K]
    (hτ : ∀ z, MeasurePreserving (τ z) P P)
    (hinv : ∀ z e, τ z (τ (-z) e) = e)
    (C : Set (Set K)) (hc : C.Countable) (hgen : m = generateFrom C)
    (hpi : IsPiSystem C)
    (row : I → E → Measure K) (target : E → Measure K)
    (hfin : ∀ᵐ e ∂P, IsFiniteMeasure (target e))
    (hr : ∀ z s, MeasurableSet s → Measurable (fun e ↦ row z e s))
    (ht : ∀ s, MeasurableSet s → Measurable (fun e ↦ target e s))
    (hb : ∀ s, MeasurableSet s →
      TaggedBalance P τ (fun z e ↦ row z e s) (fun e ↦ target e s)) :
    ∀ᵐ e ∂P, ∀ j : I, Measure.sum (fun z ↦ row z (τ (-z) (τ j e))) = target (τ j e) := by
  let incoming (e : E) := Measure.sum (fun z ↦ row z (τ (-z) e))
  have htest (s : Set K) (hs : MeasurableSet s) :
      ∀ᵐ e ∂P, incoming e s = target e s := by
    filter_upwards [incoming_ae_eq hτ hinv (fun z ↦ hr z s hs) (ht s hs) (hb s hs)]
      with e he
    exact (Measure.sum_apply _ hs).trans he
  have heq : ∀ᵐ e ∂P, incoming e = target e := by
    have hc' : ∀ᵐ e ∂P, ∀ s ∈ C, incoming e s = target e s := by
      refine (ae_ball_iff hc).mpr fun s hs ↦ htest s ?_
      exact (show generateFrom C ≤ m from hgen.ge) s (measurableSet_generateFrom hs)
    filter_upwards [hfin, hc', htest Set.univ MeasurableSet.univ] with e he hc₀ hu
    let : IsFiniteMeasure (target e) := he
    exact (ext_of_generate_finite C hgen hpi (fun s hs ↦ (hc₀ s hs).symm) hu.symm).symm
  exact ae_all_iff.mpr fun j ↦ (hτ j).quasiMeasurePreserving.tendsto_ae.eventually heq

end SharpTorus
