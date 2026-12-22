module

public import Torus.EdgeLaw
public import Mathlib.MeasureTheory.SetAlgebra
public import Mathlib.Probability.Kernel.CompProdEqIff
public import Mathlib.Probability.Kernel.Composition.Lemmas
public import Torus.Compat

@[expose] public section

/-! Restore the source offset in the marked law before taking the conditional plan. -/

namespace SharpTorus
open MeasureTheory MeasurableSpace ProbabilityTheory
open scoped ENNReal

variable {E I K : Type*} [MeasurableSpace E] [MeasurableSpace I] [m : MeasurableSpace K]
  {τ : I → E → E} {P : Measure E} [IsFiniteMeasure P]

def origin (x : E × K × I × K) : E × K := (x.1, x.2.1)

def arrival (τ : I → E → E) (x : E × K × I × K) : E × K := (τ x.2.2.1 x.1, x.2.2.2)

theorem measurable_origin : Measurable (origin (E := E) (K := K) (I := I)) :=
  measurable_fst.prodMk measurable_snd.fst

variable [Countable I] [MeasurableSingletonClass I] [AddGroup I]
  [StandardBorelSpace K] [Nonempty K]

/-- Joint law of a random edge with uniform source and prescribed occupation at arrival. -/
theorem conditional_rows
    (hτ : ∀ z, MeasurePreserving (τ z) P P) (hinv : ∀ z e, τ z (τ (-z) e) = e)
    (u : Measure K) [IsProbabilityMeasure u] (ν : Kernel E K) [IsSFiniteKernel ν]
    (hfin : ∀ᵐ e ∂P, IsFiniteMeasure (ν e))
    (θ : Measure (E × K × I × K)) [IsFiniteMeasure θ]
    (hsrc : θ.map origin = P.prod u) (hdst : θ.map (arrival τ) = P ⊗ₘ ν) :
    ∃ κ : Kernel E (K × I × K), IsMarkovKernel κ ∧ P ⊗ₘ κ = θ ∧
      ∀ᵐ e ∂P, ∀ j : I, (κ (τ j e)).fst = u ∧
        Measure.sum (fun z ↦ edgeSlice κ.snd z (τ (-z) (τ j e))) = ν (τ j e) := by
  have he : θ.fst = P := by
    have H := congrArg Measure.fst hsrc
    rw [Measure.fst, Measure.map_map measurable_fst measurable_origin,
      ← Measure.compProd_const, Measure.fst_compProd] at H
    exact H
  let κ := θ.condKernel
  have hdis : P ⊗ₘ κ = θ := by
    rw [← he]
    exact θ.disintegrate θ.condKernel
  have hrow : P ⊗ₘ κ.fst = P ⊗ₘ (Kernel.const E u) := by
    rw [Kernel.fst_eq, Measure.compProd_map measurable_fst, hdis, Measure.compProd_const]
    exact hsrc
  have hcol : (P ⊗ₘ κ.snd).map (destView τ) = P ⊗ₘ ν := by
    rw [Kernel.snd_eq, Measure.compProd_map measurable_snd, hdis, Measure.map_map
      (measurable_destView (fun z ↦ (hτ z).measurable)) (measurable_id.prodMap measurable_snd)]
    exact hdst
  have horig : ∀ᵐ e ∂P, ∀ j : I, (κ (τ j e)).fst = u := by
    have hu := Kernel.ae_eq_of_compProd_eq hrow
    exact ae_all_iff.mpr fun j ↦ (hτ j).quasiMeasurePreserving.tendsto_ae.eventually hu
  let C := generateSetAlgebra (countableGeneratingSet K)
  have hc : C.Countable := countable_generateSetAlgebra countable_countableGeneratingSet
  have hgen : m = generateFrom C := by
    rw [show C = _ from rfl, generateFrom_generateSetAlgebra_eq, generateFrom_countableGeneratingSet]
  have hpi : IsPiSystem C := fun _ h _ h' _ ↦ isSetAlgebra_generateSetAlgebra.inter_mem h h'
  have hin : ∀ᵐ e ∂P, ∀ j : I,
      Measure.sum (fun z ↦ edgeSlice κ.snd z (τ (-z) (τ j e))) = ν (τ j e) := by
    refine incoming_measures hτ hinv C hc hgen hpi _ ν hfin ?_
      (fun _ hs ↦ ν.measurable_coe hs) ?_
    · intro z s hs
      simp_rw [edgeSlice_apply _ _ _ hs]
      exact κ.snd.measurable_coe ((measurableSet_singleton z).prod hs)
    · intro s hs
      exact balance_of_destView (fun z ↦ (hτ z).measurable) κ.snd ν hcol hs
  refine ⟨κ, inferInstance, hdis, ?_⟩
  filter_upwards [horig, hin] with e hu hv using fun j ↦ ⟨hu j, hv j⟩

end SharpTorus
