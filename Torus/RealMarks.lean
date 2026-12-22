module

public import Torus.RealHorizon
public import Torus.Compat

@[expose] public section

/-! For a fixed mark map, uniform observations are independent of time.
The terminal interval adds a positive measure to the unnormalized target. -/

namespace SharpTorus
open MeasureTheory ProbabilityTheory Filter OMA.S_arxiv_2307_10325
open scoped ENNReal Topology BoundedContinuousFunction
noncomputable section

variable {d : ℕ} {S T : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  {W : Motion d Ω} {Y : ℕ → Ω → Vec d}
  {Z : Type} [MeasurableSpace Z] {f : Ω × Vec d → Z} {F : Z → ℝ≥0∞}

theorem seenUniform_torus_integral (h : BrownianSample P W Y (phase d))
    (ht : 0 < T) (hf : Measurable f) (hF : Measurable F) :
    (∫⁻ y, F y ∂seenUniform P (torusOccupation W Y T) (fundamentalCube d) f T) =
      ∫⁻ ω, ∫⁻ x, F (f (ω,x)) ∂phase d ∂P := by
  let ξ := ENNReal.ofReal T • phase d
  have hξ : IsFiniteMeasure ξ := Measure.smul_finite _ ENNReal.ofReal_ne_top
  have he : seenUniform P (torusOccupation W Y T) (fundamentalCube d) f T =
      edgeAverage P (fun _ ↦ ξ) f T := by
    unfold seenUniform edgeAverage sampled
    congr 2
    apply Measure.bind_congr_right
    filter_upwards [ae_torusOccupation_fundamentalCube_eq_of_sample h T] with ω hw
    have hv : volume (fundamentalCube d) = 1 := by simp [← box_fundamental, box_volume]
    rw [hw,hv,div_one]
    rfl
  rw [he,edgeAverage_lintegral measurable_const (.of_forall fun _ ↦ hξ) hf hF,
    ← lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr ht).ne')]
  refine lintegral_congr fun ω ↦ ?_
  dsimp only [ξ]
  rw [lintegral_smul_measure,smul_eq_mul,← mul_assoc,ENNReal.inv_mul_cancel
    (ENNReal.ofReal_pos.mpr ht).ne' ENNReal.ofReal_ne_top,one_mul]

theorem seenUniform_torus_time (h : BrownianSample P W Y (phase d))
    (hs : 0 < S) (ht : 0 < T) (hf : Measurable f) :
    seenUniform P (torusOccupation W Y S) (fundamentalCube d) f S =
      seenUniform P (torusOccupation W Y T) (fundamentalCube d) f T := by
  ext B hB
  have hF : Measurable (B.indicator (fun _ ↦ (1 : ℝ≥0∞))) := measurable_const.indicator hB
  simpa only [lintegral_indicator_const hB,one_mul] using
    (seenUniform_torus_integral h hs hf hF).trans (seenUniform_torus_integral h ht hf hF).symm

theorem seenTarget_torus_integral (h : BrownianSample P W Y (phase d))
    (T : ℝ) (hf : Measurable f) (hF : Measurable F) :
    (∫⁻ y, F y ∂seenTarget P (torusOccupation W Y T) (fundamentalCube d) f T) =
      (ENNReal.ofReal T)⁻¹ * ∫⁻ ω, ∫⁻ x in fundamentalCube d,
        F (f (ω,x)) ∂torusOccupation W Y T ω ∂P := by
  have hm := (measurable_restrictTo (measurableSet_fundamentalCube d)).comp_aemeasurable
    (brownianSample_aemeasurable_torusOccupation h T)
  refine edgeAverage_ae hm ?_ hf hF
  filter_upwards [ae_torusOccupation_fundamentalCube_ne_top_of_sample h T] with ω hw
  exact ⟨by simpa only [Function.comp_apply,Measure.restrict_apply_univ,lt_top_iff_ne_top] using hw⟩

theorem seenTarget_torus_prob (h : BrownianSample P W Y (phase d))
    (ht : 0 < T) (hf : Measurable f) :
    IsProbabilityMeasure (seenTarget P (torusOccupation W Y T) (fundamentalCube d) f T) := by
  have := brownianSample_isProbabilityMeasure h
  have hh := seenTarget_torus_integral h T hf (F := fun _ ↦ 1) measurable_const
  have he : (∫⁻ ω, torusOccupation W Y T ω (fundamentalCube d) ∂P) = ENNReal.ofReal T := by
    rw [lintegral_congr_ae (ae_torusOccupation_fundamentalCube_eq_of_sample h T)]
    simp
  simp only [lintegral_one,Measure.restrict_apply_univ,he,ENNReal.inv_mul_cancel
    (ENNReal.ofReal_pos.mpr ht).ne' ENNReal.ofReal_ne_top] at hh
  exact ⟨hh⟩

theorem torusOccupation_monotone_ae (h : BrownianSample P W Y (phase d)) (hst : S ≤ T) :
    ∀ᵐ ω ∂P, torusOccupation W Y S ω ≤ torusOccupation W Y T ω := by
  filter_upwards [brownianSample_ae_continuous_all h] with ω hω
  have hm : Measurable (fun (t : ℝ) j ↦ Int.fract (path W Y 0 ω t j)) :=
    Measurable.of_eval fun j ↦ measurable_fract.comp
      (measurable_const.add ((hω 0 j).measurable.comp continuous_real_toNNReal.measurable))
  refine Measure.le_iff.mpr fun B hB ↦ ?_
  rw [torusOccupation,torusOccupation,Measure.map_apply hm hB,Measure.map_apply hm hB]
  exact Measure.restrict_mono (Set.Icc_subset_Icc le_rfl hst) le_rfl _

theorem seenTarget_torus_domination (h : BrownianSample P W Y (phase d))
    (hs : 0 < S) (hst : S ≤ T) (hf : Measurable f) :
    ENNReal.ofReal (S / T) • seenTarget P (torusOccupation W Y S) (fundamentalCube d) f S ≤
      seenTarget P (torusOccupation W Y T) (fundamentalCube d) f T := by
  refine Measure.le_iff.mpr fun B hB ↦ ?_
  let G := B.indicator (fun _ ↦ (1 : ℝ≥0∞))
  have hg : Measurable G := measurable_const.indicator hB
  have hB' (μ : Measure Z) : μ B = ∫⁻ z, G z ∂μ := by simp [G,hB]
  rw [Measure.smul_apply,smul_eq_mul,hB',hB',seenTarget_torus_integral h S hf hg,
    seenTarget_torus_integral h T hf hg,← mul_assoc]
  have hr : ENNReal.ofReal (S / T) * (ENNReal.ofReal S)⁻¹ = (ENNReal.ofReal T)⁻¹ := by
    rw [ENNReal.ofReal_div_of_pos (hs.trans_le hst),div_eq_mul_inv,mul_right_comm,
      ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr hs).ne' ENNReal.ofReal_ne_top,one_mul]
  rw [hr]
  refine mul_le_mul_right (lintegral_mono_ae ?_) _
  filter_upwards [torusOccupation_monotone_ae h hst] with ω hw
  exact lintegral_mono' (Measure.restrict_mono le_rfl hw) le_rfl

end
end SharpTorus
