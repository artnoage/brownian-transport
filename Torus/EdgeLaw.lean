module

public import Torus.Tagged
public import Mathlib.Probability.Kernel.Disintegration.StandardBorel
public import Torus.Compat

@[expose] public section

/-! Broadening edge balance from tests to genuine joint laws. -/

namespace SharpTorus
open MeasureTheory MeasurableSpace ProbabilityTheory
open scoped ENNReal

variable {E I K : Type*} [MeasurableSpace E] [MeasurableSpace I] [m : MeasurableSpace K]
  [Countable I] [MeasurableSingletonClass I]
  {τ : I → E → E} {P : Measure E} [IsFiniteMeasure P]

/-- View the environment from the destination cell, keeping the offset in that cell. -/
def destView (τ : I → E → E) (x : E × I × K) : E × K := (τ x.2.1 x.1, x.2.2)

theorem measurable_destView (hτ : ∀ i, Measurable (τ i)) :
    Measurable (destView (K := K) τ) := by
  have hm : Measurable (fun x : E × I ↦ τ x.2 x.1) :=
    measurable_from_prod_countable_left hτ
  exact (hm.comp (measurable_fst.prodMk measurable_snd.fst)).prodMk measurable_snd.snd

/-- The submeasure sent to offset sets in a single fixed destination cell. -/
noncomputable def edgeSlice (κ : Kernel E (I × K)) (z : I) (e : E) : Measure K :=
  ((κ e).restrict ({z} ×ˢ Set.univ)).snd

omit [Countable I] [MeasurableSingletonClass I] in
theorem edgeSlice_apply (κ : Kernel E (I × K)) (z : I) (e : E) {s : Set K}
    (hs : MeasurableSet s) : edgeSlice κ z e s = κ e ({z} ×ˢ s) := by
  unfold edgeSlice
  rw [Measure.snd_apply hs, Measure.restrict_apply (measurable_snd hs)]
  congr 1
  ext x
  simp [and_comm]

/-- Split the integral over the mark space by the discrete destination. -/
theorem split_destination (ν : Measure (I × K)) (a : I → ℝ≥0∞)
    {s : Set K} (hs : MeasurableSet s) :
    (∫⁻ y : I × K, s.indicator (fun _ ↦ a y.1) y.2 ∂ν) =
      ∑' z, a z * ν ({z} ×ˢ s) := by
  classical
  let F (z : I) := ({z} ×ˢ s).indicator (fun _ ↦ a z)
  have hm (z : I) : Measurable (F z) :=
    measurable_const.indicator ((measurableSet_singleton z).prod hs)
  have he (y : I × K) : s.indicator (fun _ ↦ a y.1) y.2 = ∑' z, F z y := by
    rw [tsum_eq_single y.1]
    · by_cases h : y.2 ∈ s <;> simp [F, h]
    · intro z hz
      simp [F, Ne.symm hz]
  simp_rw [he]
  rw [lintegral_tsum (fun z ↦ (hm z).aemeasurable)]
  exact tsum_congr fun z ↦ lintegral_indicator_const ((measurableSet_singleton z).prod hs) _

/-- The two pushforward laws of a sampled edge imply all destination tests. -/
theorem balance_of_destView (hτ : ∀ i, Measurable (τ i))
    (κ : Kernel E (I × K)) [IsMarkovKernel κ] (ν : Kernel E K) [IsSFiniteKernel ν]
    (hdest : (P ⊗ₘ κ).map (destView τ) = P ⊗ₘ ν) {s : Set K} (hs : MeasurableSet s) :
    TaggedBalance P τ (fun z e ↦ edgeSlice κ z e s) (fun e ↦ ν e s) := by
  intro f hf
  let g (x : E × K) := s.indicator (fun _ ↦ f x.1) x.2
  have hg : Measurable g := by
    have hg' := (hf.comp (measurable_fst (β := K))).indicator (measurable_snd hs)
    exact hg'
  have hview := measurable_destView (K := K) hτ
  have h : (∫⁻ x, g (destView τ x) ∂(P ⊗ₘ κ)) = ∫⁻ x, g x ∂(P ⊗ₘ ν) := by
    rw [← lintegral_map hg hview, hdest]
  have hcomp : Measurable (fun x ↦ g (destView τ x)) := hg.comp hview
  rw [Measure.lintegral_compProd hcomp, Measure.lintegral_compProd hg] at h
  change (∫⁻ e, ∫⁻ y : I × K, s.indicator (fun _ ↦ f (τ y.1 e)) y.2 ∂κ e ∂P) =
    ∫⁻ e, ∫⁻ v, s.indicator (fun _ ↦ f e) v ∂ν e ∂P at h
  have hme (z : I) : Measurable (fun e ↦ f (τ z e) * κ e ({z} ×ˢ s)) :=
    (hf.comp (hτ z)).mul (κ.measurable_coe ((measurableSet_singleton z).prod hs))
  have hi (e : E) : (∫⁻ y : I × K, s.indicator (fun _ ↦ f (τ y.1 e)) y.2 ∂κ e) =
      ∑' z, f (τ z e) * κ e ({z} ×ˢ s) :=
    split_destination (κ e) (fun z ↦ f (τ z e)) hs
  simp_rw [hi, lintegral_indicator_const hs] at h
  rw [lintegral_tsum (fun z ↦ (hme z).aemeasurable)] at h
  simp_rw [edgeSlice_apply _ _ _ hs]
  exact h

/-- Existence of an outgoing kernel whose incoming measures agree simultaneously on all cells.
The input is one joint edge law, with the two marked marginals of the extraction argument. -/
theorem kernel_of_edge_law [AddGroup I] [StandardBorelSpace (I × K)] [Nonempty (I × K)]
    (hτ : ∀ z, MeasurePreserving (τ z) P P) (hinv : ∀ z e, τ z (τ (-z) e) = e)
    (C : Set (Set K)) (hc : C.Countable) (hgen : m = generateFrom C)
    (hpi : IsPiSystem C) (ν : Kernel E K) [IsSFiniteKernel ν]
    (hfin : ∀ᵐ e ∂P, IsFiniteMeasure (ν e))
    (θ : Measure (E × I × K)) [IsFiniteMeasure θ]
    (hsrc : θ.fst = P) (hdst : θ.map (destView τ) = P ⊗ₘ ν) :
    ∃ κ : Kernel E (I × K), IsMarkovKernel κ ∧ P ⊗ₘ κ = θ ∧
      ∀ᵐ e ∂P, ∀ j : I,
        Measure.sum (fun z ↦ edgeSlice κ z (τ (-z) (τ j e))) = ν (τ j e) := by
  have hdis : P ⊗ₘ θ.condKernel = θ := by
    rw [← hsrc]
    exact θ.disintegrate θ.condKernel
  refine ⟨θ.condKernel, inferInstance, hdis,
    incoming_measures hτ hinv C hc hgen hpi _ ν hfin ?_ (fun _ hs ↦ ν.measurable_coe hs) ?_⟩
  · intro z s hs
    simp_rw [edgeSlice_apply _ _ _ hs]
    exact θ.condKernel.measurable_coe ((measurableSet_singleton z).prod hs)
  · intro s hs
    exact balance_of_destView (fun z ↦ (hτ z).measurable) θ.condKernel ν
      (by rw [hdis, hdst]) hs

end SharpTorus
