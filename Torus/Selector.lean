module

public import Torus.Projection
public import Mathlib.Topology.MetricSpace.HausdorffAlexandroff
public import Torus.Compat

@[expose] public section

/-! Selection on a compact domain via the least feasible Cantor parameter. -/

namespace SharpTorus
open MeasureTheory TopologicalSpace Filter
open scoped ENNReal Topology BoundedContinuousFunction
noncomputable section

variable {X Y A : Type*} [MeasurableSpace A]

theorem cantor_lift [TopologicalSpace Y] [T2Space Y] [MeasurableSpace Y]
    [OpensMeasurableSpace Y] {f : cantorSet → Y} (hf : Continuous f)
    {g : A → Y} (hg : Measurable g) (h : ∀ a, ∃ t, f t = g a) :
    ∃ t : A → cantorSet, Measurable t ∧ ∀ a, f (t a) = g a := by
  let : CompactSpace cantorSet := isCompact_iff_compactSpace.mp isCompact_cantorSet
  have H (a : A) : ∃ t : cantorSet, f t = g a ∧
      ∀ u : cantorSet, f u = g a → (t : ℝ) ≤ u := by
    obtain ⟨t, ht, hmin⟩ := (isClosed_eq hf (continuous_const (y := g a))).isCompact.exists_isMinOn
      (show {u | f u = g a}.Nonempty from h a)
      (continuous_subtypeVal (p := fun x ↦ x ∈ cantorSet)).continuousOn
    exact ⟨t, ht, fun _ hu ↦ hmin hu⟩
  choose t ht hmin using H
  have hm : Measurable fun a ↦ (t a : ℝ) := by
    refine measurable_of_Iic fun r ↦ ?_
    let C := {u : cantorSet | (u : ℝ) ≤ r}
    have hc : IsCompact C := (isClosed_le continuous_subtypeVal continuous_const).isCompact
    have hh := hg (hc.image hf).isClosed.measurableSet
    convert hh using 1
    ext a
    constructor
    · exact fun ha ↦ ⟨t a, ha, ht a⟩
    · rintro ⟨u, hu, he⟩
      exact (hmin a u he).trans hu
  exact ⟨t, hm.subtype_mk, ht⟩

theorem measurable_finite_curve [MetricSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X]
    {f : cantorSet → FiniteMeasure X} (hf : Continuous f) :
    Measurable (fun t ↦ (f t : Measure X)) := by
  refine Measurable.measure_of_isPiSystem closedTest_gen closedTest_pi ?basic ?mass
  case mass =>
    have H := (FiniteMeasure.continuous_integral_boundedContinuousFunction
      (1 : X →ᵇ ℝ)).comp hf
    have h' : Continuous (fun t ↦ (f t : Measure X).real Set.univ) := by
      simpa [Function.comp_def, Measure.real] using H
    simpa [Measure.real] using h'.measurable.ennreal_ofReal
  case basic =>
    rintro _ ⟨s, rfl⟩
    refine measurable_of_tendsto_metrizable
      (f := fun n t ↦ testCode (f t : Measure X) s n) ?_ ?_
    · intro n
      exact ((FiniteMeasure.continuous_lintegral_boundedContinuousFunction (testFun s n)).comp hf).measurable
    · exact tendsto_pi_nhds.mpr fun t ↦
        tendsto_lintegral_thickenedIndicator_of_isClosed (f t : Measure X)
          (closedTest_closed s) (fun _ ↦ Nat.one_div_pos_of_nat)
          tendsto_one_div_add_atTop_nhds_zero_nat

theorem select_finite_measure [MetricSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] [TopologicalSpace Y] [T2Space Y]
    [MeasurableSpace Y] [OpensMeasurableSpace Y]
    {C : Set (FiniteMeasure X)} (hC : IsCompact C) (hC' : C.Nonempty)
    {f : FiniteMeasure X → Y} (hf : ContinuousOn f C)
    {g : A → Y} (hg : Measurable g) (h : ∀ a, g a ∈ f '' C) :
    ∃ μ : A → FiniteMeasure X, Measurable (fun a ↦ (μ a : Measure X)) ∧
      ∀ a, μ a ∈ C ∧ f (μ a) = g a := by
  let : CompactSpace C := isCompact_iff_compactSpace.mp hC
  let : Nonempty C := hC'.to_subtype
  have hc : Continuous (fun p : C ↦ testCode (p.val : Measure X)) :=
    continuous_testCode.comp continuous_subtypeVal
  have hi : Function.Injective (fun p : C ↦ testCode (p.val : Measure X)) :=
    fun _ _ he ↦ Subtype.ext (FiniteMeasure.toMeasure_injective (testCode_injective he))
  let : MetrizableSpace C := (hc.isClosedEmbedding hi).isEmbedding.metrizableSpace
  let : MetricSpace C := TopologicalSpace.metrizableSpaceMetric C
  obtain ⟨b, hb, hsurj⟩ := exists_nat_bool_continuous_surjective_of_compact C
  let q := b ∘ cantorSetHomeomorphNatToBool
  have hq : Continuous q := hb.comp cantorSetHomeomorphNatToBool.continuous
  have hr : Function.Surjective q := hsurj.comp cantorSetHomeomorphNatToBool.surjective
  have hc' : Continuous (fun t ↦ f (q t).val) := hf.domRestrict.comp hq
  have H (a : A) : ∃ t, f (q t).val = g a := by
    obtain ⟨x, hx, he⟩ := h a
    obtain ⟨t, ht⟩ := hr ⟨x, hx⟩
    exact ⟨t, by rw [ht]; exact he⟩
  obtain ⟨t, ht, he⟩ := cantor_lift hc' hg H
  exact ⟨fun a ↦ (q (t a)).val,
    (measurable_finite_curve (continuous_subtypeVal.comp hq)).comp ht,
    fun a ↦ ⟨(q (t a)).property, he a⟩⟩

end
end SharpTorus
