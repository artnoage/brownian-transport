module

public import Torus.SourceSlice
public import Torus.Compat

@[expose] public section

/-! Conditional averaging of a cutoff against a plan.
The source discrepancy has an exact block average and a Jensen bound. -/

namespace SharpTorus
open MeasureTheory ProbabilityTheory Filter OMA.S_arxiv_2307_10325
open scoped ENNReal NNReal Topology
noncomputable section

variable {d : ℕ} {p : ℝ} {π : Measure (Vec d × Vec d)}
  {Q S : Set (Vec d)} {η : Vec d → ℝ} {κ : Kernel (Vec d) (Vec d)}

structure UnitWeight (η : Vec d → ℝ) : Prop where
  meas : Measurable η
  nonneg : ∀ x, 0 ≤ η x
  le : ∀ x, η x ≤ 1

theorem UnitWeight.abs_le_one (h : UnitWeight η) (x : Vec d) : |η x| ≤ 1 := by
  rw [abs_of_nonneg (h.nonneg x)]
  exact h.le x

theorem UnitWeight.int (h : UnitWeight η) {μ : Measure (Vec d)} [IsFiniteMeasure μ] :
    Integrable η μ := int_bdd_real h.meas h.abs_le_one

theorem UnitWeight.diff {f : Vec d → ℝ} (h : UnitWeight η) (h' : UnitWeight f)
    (x y : Vec d) : |η x - f y| ≤ 1 := abs_le.mpr
  ⟨by linarith [h.nonneg x,h'.le y],by linarith [h.le x,h'.nonneg y]⟩

theorem UnitWeight.powDiff {f : Vec d → ℝ} (h : UnitWeight η) (h' : UnitWeight f)
    (hp : 0 ≤ p) (x y : Vec d) : abs (|η x - f y| ^ p) ≤ 1 := by
  rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
  exact Real.rpow_le_one (abs_nonneg _) (h.diff h' x y) hp

def sourceMean (κ : Kernel (Vec d) (Vec d)) (η : Vec d → ℝ) (x : Vec d) : ℝ :=
  ∫ y, η y ∂κ x

variable [IsMarkovKernel κ]

theorem UnitWeight.mean (h : UnitWeight η) (κ : Kernel (Vec d) (Vec d))
    [IsMarkovKernel κ] : UnitWeight (sourceMean κ η) := by
  refine ⟨h.meas.stronglyMeasurable.integral_kernel.measurable,
    fun x ↦ integral_nonneg h.nonneg,fun x ↦ ?_⟩
  simpa [sourceMean] using integral_mono (h.int (μ := κ x)) (integrable_const (1 : ℝ)) h.le

theorem UnitWeight.mean_sub (h : UnitWeight η) (x : Vec d) :
    (∫ y, η y - η x ∂κ x) = sourceMean κ η x - η x := by
  rw [integral_sub h.int (integrable_const _)]
  simp [sourceMean]

theorem SourceKernel.discrepancy (h : SourceKernel π Q κ) (hf : volume Q ≠ ∞)
    (hs : MeasurableSet S) (hsQ : S ⊆ Q) (hη : UnitWeight η) :
    (∫ x in S, sourceMean κ η x - η x) = ∫ z in Prod.snd ⁻¹' S, η z.1 - η z.2 ∂π := by
  rw [h.integral (g := fun z ↦ η z.1 - η z.2) hf hs hsQ ((hη.meas.comp measurable_fst).sub (hη.meas.comp measurable_snd))
    (fun z ↦ hη.diff hη z.1 z.2)]
  exact integral_congr_ae (Eventually.of_forall fun x ↦ (hη.mean_sub (κ := κ) x).symm)

theorem UnitWeight.jensen (h : UnitWeight η) (hp : 1 ≤ p) (x : Vec d) :
    |sourceMean κ η x - η x| ^ p ≤ ∫ y, |η y - η x| ^ p ∂κ x := by
  have hp0 := zero_le_one.trans hp
  have hc := (Real.continuous_rpow_const hp0).comp continuous_abs
  have hi : Integrable (fun y ↦ η y - η x) (κ x) :=
    h.int.sub (integrable_const _)
  have he := (convexOn_abs_rpow hp).map_integral_le hc.continuousOn isClosed_univ
    (Eventually.of_forall fun _ ↦ Set.mem_univ _) hi
    (int_bdd_real (hc.measurable.comp (h.meas.sub measurable_const))
      (fun y ↦ h.powDiff h hp0 y x))
  rw [h.mean_sub] at he
  exact he

theorem SourceKernel.jensen (h : SourceKernel π Q κ) (hf : volume Q ≠ ∞)
    (hQ : MeasurableSet Q) (hη : UnitWeight η) (hp : 1 ≤ p) :
    (∫ x in Q, |sourceMean κ η x - η x| ^ p) ≤
      ∫ z in Prod.snd ⁻¹' Q, |η z.1 - η z.2| ^ p ∂π := by
  have : IsFiniteMeasure (volume.restrict Q) := ⟨by
    rw [Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.mpr hf⟩
  have hp0 := zero_le_one.trans hp
  have hc := ((Real.continuous_rpow_const hp0).comp continuous_abs).measurable
  have hm := hc.comp ((hη.meas.comp (measurable_fst (β := Vec d))).sub
    (hη.meas.comp measurable_snd))
  rw [h.integral (g := fun z ↦ |η z.1 - η z.2| ^ p) hf hQ subset_rfl hm (fun z ↦ hη.powDiff hη hp0 z.1 z.2)]
  have hi : Integrable (fun z : Vec d × Vec d ↦ |η z.2 - η z.1| ^ p)
      (volume.restrict Q ⊗ₘ κ) :=
    int_bdd_real (hm.comp measurable_swap) (fun z ↦ hη.powDiff hη hp0 z.2 z.1)
  exact integral_mono (int_bdd_real (hc.comp ((hη.mean κ).meas.sub hη.meas))
    (fun x ↦ (hη.mean κ).powDiff hη hp0 x x)) hi.integral_compProd (hη.jensen hp)

end
end SharpTorus
