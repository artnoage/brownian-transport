module

public import Torus.Remaining
public import Torus.RowDrift
public import Torus.Compat

@[expose] public section

/-! Disintegration in a finite source box. All the constructions in this
file are for a fixed plan. The order of each edge is (occupation, uniform). -/

namespace SharpTorus
open MeasureTheory ProbabilityTheory Filter OMA.S_arxiv_2307_10325
open scoped ENNReal NNReal Topology
noncomputable section

variable {d : ℕ} {r : ℝ} {π : Measure (Vec d × Vec d)}
  {Q S : Set (Vec d)} {η : Vec d → ℝ} {κ : Kernel (Vec d) (Vec d)}

def sourceSlice (π : Measure (Vec d × Vec d)) (Q : Set (Vec d)) :=
  π.restrict (Prod.snd ⁻¹' Q)

theorem slice_snd (hπ : π.snd = volume) (hQ : MeasurableSet Q) :
    (sourceSlice π Q).snd = volume.restrict Q := by
  rw [← hπ,Measure.snd,Measure.snd,Measure.restrict_map measurable_snd hQ]
  rfl

theorem finite_sourceSlice (hπ : π.snd = volume) (hQ : MeasurableSet Q)
    (hf : volume Q ≠ ∞) : IsFiniteMeasure (sourceSlice π Q) := by
  constructor
  rw [sourceSlice,Measure.restrict_apply_univ,← Measure.snd_apply hQ,hπ]
  exact lt_top_iff_ne_top.mpr hf

def SourceKernel (π : Measure (Vec d × Vec d)) (Q : Set (Vec d))
    (κ : Kernel (Vec d) (Vec d)) : Prop :=
  volume.restrict Q ⊗ₘ κ = (sourceSlice π Q).map Prod.swap

theorem exists_sourceKernel (hπ : π.snd = volume) (hQ : MeasurableSet Q)
    (hf : volume Q ≠ ∞) : ∃ κ, IsMarkovKernel κ ∧ SourceKernel π Q κ := by
  have := finite_sourceSlice hπ hQ hf
  let μ := (sourceSlice π Q).map Prod.swap
  have he : μ.fst = volume.restrict Q := Measure.fst_map_swap.trans (slice_snd hπ hQ)
  refine ⟨μ.condKernel,inferInstance,?_⟩
  unfold SourceKernel
  rw [← he]
  exact μ.disintegrate μ.condKernel

theorem int_bdd_real {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {f : X → ℝ} {C : ℝ} (hf : Measurable f) (hb : ∀ x, |f x| ≤ C) :
    Integrable f μ :=
  (integrable_const C).mono' hf.aestronglyMeasurable
    (Eventually.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact hb x)

theorem SourceKernel.integral [IsMarkovKernel κ] (h : SourceKernel π Q κ)
    (hf : volume Q ≠ ∞)
    (hs : MeasurableSet S) (hsQ : S ⊆ Q)
    {g : Vec d × Vec d → ℝ} {C : ℝ} (hg : Measurable g) (hb : ∀ z, |g z| ≤ C) :
    (∫ z in Prod.snd ⁻¹' S, g z ∂π) = ∫ x in S, ∫ y, g (y,x) ∂κ x := by
  have : IsFiniteMeasure (volume.restrict Q) := ⟨by
    rw [Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.mpr hf⟩
  let F := (Prod.snd ⁻¹' S).indicator g
  have hm : Measurable F := hg.indicator (hs.preimage measurable_snd)
  have hi : Integrable (F ∘ Prod.swap) (volume.restrict Q ⊗ₘ κ) := by
    refine int_bdd_real (C := C) (hm.comp measurable_swap) fun z ↦ ?_
    simp only [Function.comp_apply,F,Set.indicator]
    split
    · exact hb _
    · exact (abs_zero.le.trans ((abs_nonneg _).trans (hb z)) : |(0 : ℝ)| ≤ C)
  have he := Measure.integral_compProd hi
  have hv : ∀ x, (∫ y, (F ∘ Prod.swap) (x,y) ∂κ x) =
      S.indicator (fun x ↦ ∫ y, g (y,x) ∂κ x) x := by
    intro x
    by_cases hx : x ∈ S <;> simp [F,Set.indicator,hx]
  simp_rw [hv] at he
  rw [show (volume.restrict Q ⊗ₘ κ) = _ from h,
    integral_map measurable_swap.aemeasurable (hm.comp measurable_swap).aestronglyMeasurable,
    integral_indicator hs,Measure.restrict_restrict_of_subset hsQ] at he
  change (∫ z, (Prod.snd ⁻¹' S).indicator g z ∂π.restrict (Prod.snd ⁻¹' Q)) = _ at he
  rw [integral_indicator (hs.preimage measurable_snd),
    Measure.restrict_restrict_of_subset (Set.preimage_mono hsQ)] at he
  exact he

end
end SharpTorus
