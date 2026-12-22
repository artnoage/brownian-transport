module

public import Torus.SourceMean
public import Torus.Compat

@[expose] public section

/-! Marginals of the retained and incoming pieces. -/

namespace SharpTorus
open MeasureTheory ProbabilityTheory Filter OMA.S_arxiv_2307_10325
open scoped ENNReal NNReal Topology
noncomputable section

variable {d : ℕ} {r : ℝ} {π : Measure (Vec d × Vec d)}
  {Q : Set (Vec d)} {η : Vec d → ℝ} {κ : Kernel (Vec d) (Vec d)}

def retained (π : Measure (Vec d × Vec d)) (Q : Set (Vec d)) (η : Vec d → ℝ) :=
  (sourceSlice π Q).withDensity (fun z ↦ ENNReal.ofReal (η z.1))

def unusedWeight (η : Vec d → ℝ) (x : Vec d) := 1 - η x

theorem UnitWeight.unused (h : UnitWeight η) : UnitWeight (unusedWeight η) :=
  ⟨measurable_const.sub h.meas,fun x ↦ sub_nonneg.mpr (h.le x),
    fun x ↦ sub_le_self _ (h.nonneg x)⟩

theorem UnitWeight.recover {X : Type*} [MeasurableSpace X] (h : UnitWeight η)
    (μ : Measure X) {f : X → Vec d} (hf : Measurable f) :
    μ.withDensity (fun z ↦ ENNReal.ofReal (η (f z))) +
    μ.withDensity (fun z ↦ ENNReal.ofReal (unusedWeight η (f z))) = μ := by
  have he : (fun z ↦ ENNReal.ofReal (η (f z))) +
      (fun z ↦ ENNReal.ofReal (unusedWeight η (f z))) = (1 : X → ℝ≥0∞) := by
    funext z
    rw [Pi.add_apply,← ENNReal.ofReal_add (h.nonneg _) (h.unused.nonneg _)]
    simp [unusedWeight]
  rw [← withDensity_add_left (show Measurable (fun z ↦ ENNReal.ofReal (η (f z))) from
    ENNReal.measurable_ofReal.comp (h.meas.comp hf)),he,withDensity_one]

theorem retained_le (π : Measure (Vec d × Vec d)) (Q : Set (Vec d)) (h : UnitWeight η) :
    retained π Q η ≤ sourceSlice π Q :=
  le_trans (by intro S; rw [Measure.add_apply]; exact le_self_add)
    (h.recover (sourceSlice π Q) measurable_fst).le

theorem retained_fst (π : Measure (Vec d × Vec d)) (Q : Set (Vec d)) (h : UnitWeight η) :
    (retained π Q η).fst = (sourceSlice π Q).fst.withDensity
      (fun y ↦ ENNReal.ofReal (η y)) := by
  ext S hs
  rw [Measure.fst_apply hs,retained,withDensity_apply _ (hs.preimage measurable_fst),
    withDensity_apply _ hs,Measure.fst,Measure.restrict_map measurable_fst hs,
    lintegral_map (f := fun x ↦ ENNReal.ofReal (η x)) (ENNReal.measurable_ofReal.comp h.meas)
      measurable_fst]

theorem retained_cover (π : Measure (Vec d × Vec d)) (hQ : MeasurableSet Q)
    (h : UnitWeight η) (hs : ∀ x ∉ Q, η x = 0) :
    (retained π Q η).fst + (retained π Qᶜ η).fst +
      (π.fst.withDensity (fun x ↦ ENNReal.ofReal (unusedWeight η x))).restrict Q =
      π.fst.restrict Q := by
  have hp : (sourceSlice π Q).fst + (sourceSlice π Qᶜ).fst = π.fst := by
    rw [← Measure.fst_add,sourceSlice,sourceSlice,Set.preimage_compl,
      Measure.restrict_add_restrict_compl (hQ.preimage measurable_snd)]
  rw [retained_fst π Q h,retained_fst π Qᶜ h,← withDensity_add_measure,hp]
  have hw : (π.fst.withDensity (fun x ↦ ENNReal.ofReal (η x))).restrict Q =
      π.fst.withDensity (fun x ↦ ENNReal.ofReal (η x)) := by
    ext S hS
    rw [Measure.restrict_apply hS,withDensity_apply _ (hS.inter hQ),withDensity_apply _ hS,
      Set.inter_comm,← Measure.restrict_restrict hQ,← lintegral_indicator hQ]
    apply lintegral_congr
    intro x
    by_cases hx : x ∈ Q
    · exact Set.indicator_of_mem hx _
    · simp [hx,hs x hx]
  have hu := congrArg (fun μ : Measure (Vec d) ↦ μ.restrict Q) (h.recover π.fst measurable_id)
  dsimp only [id_eq] at hu
  rw [Measure.restrict_add,hw] at hu
  exact hu

theorem SourceKernel.retained_snd [IsMarkovKernel κ] (h : SourceKernel π (box 0 r) κ)
    (hπ : π.snd = volume) (hη : UnitWeight η) :
    (retained π (box 0 r) η).snd = boxDensity 0 r (sourceMean κ η) := by
  let Q : Set (Vec d) := box 0 r
  have hQ : MeasurableSet Q := box_measurable _ _
  have hf : volume Q ≠ ∞ := box_volume_finite _ _
  have := finite_sourceSlice hπ hQ hf
  have : IsFiniteMeasure (volume.restrict Q) := ⟨by
    rw [Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.mpr hf⟩
  ext S hs
  let g : Vec d × Vec d → ℝ := fun z ↦ η z.1
  have hg : Measurable g := hη.meas.comp measurable_fst
  have hi : IntegrableOn g (Prod.snd ⁻¹' S) (sourceSlice π Q) :=
    (int_bdd_real hg (fun z ↦ hη.abs_le_one z.1)).integrableOn
  have hj : IntegrableOn (sourceMean κ η) S (volume.restrict Q) :=
    ((hη.mean κ).int (μ := volume.restrict Q)).integrableOn
  rw [Measure.snd_apply hs,retained,boxDensity,withDensity_apply _ (hs.preimage measurable_snd),
    withDensity_apply _ hs,← ofReal_integral_eq_lintegral_ofReal hi
      (.of_forall fun z ↦ hη.nonneg z.1),
    ← ofReal_integral_eq_lintegral_ofReal hj (.of_forall (hη.mean κ).nonneg)]
  unfold sourceSlice
  rw [Measure.restrict_restrict (hs.preimage measurable_snd),← Set.preimage_inter,
    Measure.restrict_restrict hs]
  exact congrArg ENNReal.ofReal (h.integral hf (hs.inter hQ) Set.inter_subset_right hg
    (fun z ↦ hη.abs_le_one z.1))

end
end SharpTorus
