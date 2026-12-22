module

public import Torus.SourceDensity
public import Torus.Compat

@[expose] public section

/-! A density with exactly the target mass. Its matching cost is bounded by
the retained energy, the residual cost and the long-jump charge. -/

namespace SharpTorus
open MeasureTheory ProbabilityTheory Filter OMA.S_arxiv_2307_10325
open scoped ENNReal NNReal Topology
noncomputable section

variable {d : ℕ} {r p γ : ℝ} {π : Measure (Vec d × Vec d)}
  {η v : Vec d → ℝ} {κ : Kernel (Vec d) (Vec d)}

def incomingDensity (r : ℝ) (π : Measure (Vec d × Vec d)) (η : Vec d → ℝ) :=
  ((retained π (box 0 r)ᶜ η) Set.univ).toReal / r^d

def cutSource (r : ℝ) (π : Measure (Vec d × Vec d))
    (κ : Kernel (Vec d) (Vec d)) (η v : Vec d → ℝ) (x : Vec d) :=
  sourceMean κ η x + incomingDensity r π η + v x

def remainingPart (r : ℝ) (μ : Measure (Vec d)) (η : Vec d → ℝ) :=
  (μ.withDensity (fun x ↦ ENNReal.ofReal (unusedWeight η x))).restrict (box 0 r)

variable [IsMarkovKernel κ]

theorem incomingDensity_nonneg (hr : 0 < r) : 0 ≤ incomingDensity r π η :=
  div_nonneg ENNReal.toReal_nonneg (pow_nonneg hr.le _)

theorem cutSource_density (π : Measure (Vec d × Vec d))
    (κ : Kernel (Vec d) (Vec d)) [IsMarkovKernel κ] (hr : 0 < r)
    (hη : UnitWeight η) (hv : SourceDensity v) : SourceDensity (cutSource r π κ η v) :=
  ((hη.mean κ).density.plus (SourceDensity.const d (incomingDensity_nonneg hr))).plus hv

theorem cutSource_match (hr : 0 < r) (hp : 0 < p) (hη : InteriorWeight r γ η)
    (hπ : π.snd = volume) (hf : π.fst (box 0 r) ≠ ∞)
    (hi : Integrable (fun z ↦ euclideanNorm (displacement z) ^ p) (sourceSlice π (box 0 r)))
    (hk : SourceKernel π (box 0 r) κ) (hv : SourceDensity v)
    (hm : remainingPart r π.fst η Set.univ = boxDensity 0 r v Set.univ) :
    (∫ x in box 0 r, cutSource r π κ η v x) = (π.fst (box 0 r)).toReal ∧
    transportCost p euclid (π.fst.restrict (box 0 r)) (boxDensity 0 r (cutSource r π κ η v)) ≤
      insideEnergy p r π + transportCost p euclid (remainingPart r π.fst η) (boxDensity 0 r v)
        + outsideCharge p γ r π := by
  let Q : Set (Vec d) := box 0 r
  let σ := retained π Q η
  let τ := retained π Qᶜ η
  let b := incomingDensity r π η
  have hb : SourceDensity (fun _ : Vec d ↦ b) := SourceDensity.const d (incomingDensity_nonneg hr)
  have hf' := (hη.toUnitWeight.mean κ).density
  have hu := cutSource_density π κ hr hη.toUnitWeight hv
  have : IsFiniteMeasure (π.fst.restrict Q) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.mpr hf⟩
  have := hu.finite 0 r
  have hl : σ.fst + τ.fst + remainingPart r π.fst η = π.fst.restrict Q :=
    retained_cover π (box_measurable 0 r) hη.toUnitWeight hη.vanish
  have hr' : σ.snd + boxDensity 0 r (fun _ ↦ b) + boxDensity 0 r v =
      boxDensity 0 r (cutSource r π κ η v) := by
    rw [show σ.snd = boxDensity 0 r (sourceMean κ η) from hk.retained_snd hπ hη.toUnitWeight,
      ← hf'.add_measure hb,← (hf'.plus hb).add_measure hv]
    rfl
  have ht : τ Set.univ ≠ ∞ := by
    rw [← Measure.fst_univ]
    exact ((component_le hl).2.2 _).trans_lt (measure_lt_top _ _) |>.ne
  have hm' : τ.fst Set.univ = boxDensity 0 r (fun _ ↦ b) Set.univ :=
    Measure.fst_univ.trans (boxDensity_flat hr ht).symm
  have hσ : Integrable (fun z ↦ euclid z.1 z.2 ^ p) σ := by
    simp_rw [euclid_displacement]
    exact hi.mono_measure (retained_le _ _ hη.toUnitWeight)
  obtain ⟨he,hc⟩ := fill_plan hr hp (ae_restrict_mem (box_measurable 0 r))
    (ae_boxDensity _ _ _) hl hr' hm' hm hσ
  constructor
  · rw [Measure.restrict_apply_univ,hu.mass] at he
    rw [he,ENNReal.toReal_ofReal (integral_nonneg hu.nonneg)]
  · refine hc.trans (add_le_add (add_le_add (retained_energy_le hη.toUnitWeight hi)
      le_rfl) ?_)
    rw [measureReal_def,Measure.fst_univ]
    exact hη.cost_le hr hf

end
end SharpTorus
