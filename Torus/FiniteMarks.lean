module

public import Torus.ScaleAverage
public import Torus.Compat

@[expose] public section

/-! Exact finite endpoint laws, measured with the normalization used by
the optimizer. The random field and the in-cell offset are kept jointly. -/

namespace SharpTorus
open MeasureTheory ProbabilityTheory Filter OMA.S_arxiv_2307_10325
open scoped ENNReal Topology
noncomputable section

variable {d n : ℕ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  {W : Motion d Ω} {Y : ℕ → Ω → Vec d}

theorem edgeAverage_ae {X U : Type} [MeasurableSpace X] [MeasurableSpace U]
    {π : Ω → Measure X} {V : ℝ} (hm : AEMeasurable π P)
    (hf : ∀ᵐ ω ∂P, IsFiniteMeasure (π ω)) {tag : Ω × X → U} (ht : Measurable tag)
    {F : U → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ y, F y ∂edgeAverage P π tag V) =
      (ENNReal.ofReal V)⁻¹ * ∫⁻ ω, ∫⁻ x, F (tag (ω, x)) ∂π ω ∂P := by
  have he : sampled P π = sampled P (hm.mk π) := by
    exact Measure.bind_congr_right (hm.ae_eq_mk.mono fun ω hw ↦ by simp only [hw])
  have ht' : ∀ᵐ ω ∂P, IsFiniteMeasure (hm.mk π ω) := by
    filter_upwards [hf, hm.ae_eq_mk] with ω hw hh
    rwa [← hh]
  have h : edgeAverage P π tag V = edgeAverage P (hm.mk π) tag V := by rw [edgeAverage, he, edgeAverage]
  rw [h, edgeAverage_lintegral hm.measurable_mk ht' ht hF]
  refine congrArg (_ * ·) (lintegral_congr_ae ?_)
  filter_upwards [hm.ae_eq_mk] with ω hw
  rw [hw]

def gridMark (h : BrownianSample P W Y (phase d)) (n : ℕ) (w : Ω × Vec d) :=
  (atOrigin n (torusField h n) w, place (frac ((n : ℝ) • w.2)))

theorem measurable_gridMark (h : BrownianSample P W Y (phase d)) (n : ℕ) :
    Measurable (gridMark h n) :=
  (measurable_atOrigin (measurable_torusField h n) n).prodMk
    (measurable_place.comp (measurable_frac.comp (measurable_snd.const_smul (n : ℝ))))

def markTest (e : CellSpace d) (F : CellSpace d × UnitCell d → ℝ≥0∞) (i : Grid d)
    (k : UnitCell d) := F (cellShift i e, k)

theorem measurable_markTest (e : CellSpace d) {F : CellSpace d × UnitCell d → ℝ≥0∞}
    (hF : Measurable F) : Measurable (Function.uncurry (markTest e F)) :=
  hF.comp (((measurable_of_countable (fun i ↦ cellShift i e)).comp
    measurable_fst).prodMk measurable_snd)

theorem cellPart_torusWindow (hd : 3 ≤ d) (h : BrownianSample P W Y (phase d))
    (hn : 0 < n) :
    ∀ᵐ ω ∂P, ∀ i, residue n i = i →
      cellKernel d (cellShift i (repeatField n (torusField h n ω))) =
        cellPart (blowUp n (torusOccupation W Y (gridTime d n) ω)) i := by
  have ht : 0 < gridTime d n := by unfold gridTime; positivity
  have hh := torus_partition_law hd h ht
  dsimp only at hh
  rw [lengthAt_gridTime hd] at hh
  have hf := (hh.mass (box_measurable _ _) le_rfl (box_volume_finite _ _)).1
  filter_upwards [hf, (brownianSample_aemeasurable_torusOccupation h
    (gridTime d n)).ae_eq_mk] with ω hw he
  intro i hi
  change decodeCell (testCode (cellPart (torusWindow h n ω) (residue n (0+i)))) = _
  rw [zero_add, hi, decodeCell_code]
  have hs : box (embedCell i) 1 ⊆ box 0 (n : ℝ) := by
    simpa only [hi] using residue_box hn i
  rw [cellPart, torusWindow, ← he, finiteRestriction, if_neg hw,
    Measure.restrict_restrict_of_subset hs]
  rfl

variable [IsProbabilityMeasure P]

theorem uniform_gridMark (h : BrownianSample P W Y (phase d)) (hn : 0 < n) :
    seenUniform P (torusOccupation W Y (gridTime d n)) (fundamentalCube d)
      (gridMark h n) (gridTime d n) =
      (torusFieldLaw h n : Measure (CellSpace d)).prod (cellUniform d) := by
  let T := gridTime d n
  have ht : 0 < T := by unfold T gridTime; positivity
  let ξ := ENNReal.ofReal T • phase d
  have hξ : IsFiniteMeasure ξ := Measure.smul_finite _ ENNReal.ofReal_ne_top
  have he : seenUniform P (torusOccupation W Y T) (fundamentalCube d)
      (gridMark h n) T = edgeAverage P (fun _ ↦ ξ) (gridMark h n) T := by
    unfold seenUniform edgeAverage sampled
    congr 2
    apply Measure.bind_congr_right
    filter_upwards [ae_torusOccupation_fundamentalCube_eq_of_sample h T] with ω hw
    have hv : volume (fundamentalCube d) = 1 := by simp [← box_fundamental, box_volume]
    rw [hw, hv, div_one]
    rfl
  rw [he]
  ext B hB
  let F := B.indicator (fun _ ↦ (1 : ℝ≥0∞))
  have hf : Measurable F := measurable_const.indicator hB
  have H : (∫⁻ y, F y ∂edgeAverage P (fun _ ↦ ξ) (gridMark h n) T) =
      ∫⁻ y, F y ∂(torusFieldLaw h n : Measure (CellSpace d)).prod (cellUniform d) := by
    rw [edgeAverage_lintegral measurable_const (.of_forall fun _ ↦ hξ)
      (measurable_gridMark h n) hf, lintegral_prod _ hf.aemeasurable]
    have hm : Measurable (fun e ↦ ∫⁻ k, F (e,k) ∂cellUniform d) := hf.lintegral_prod_right'
    have hor := measurable_atOrigin (measurable_torusField h n) n
    change _ = ∫⁻ e, (∫⁻ k, F (e,k) ∂cellUniform d) ∂(P.prod (phase d)).map
      (atOrigin n (torusField h n))
    have hg : Measurable (fun w ↦ ∫⁻ k, F (atOrigin n (torusField h n) w,k) ∂cellUniform d) :=
      hm.comp hor
    rw [lintegral_map hm hor, lintegral_prod _ hg.aemeasurable,
      ← lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr ht).ne')]
    refine lintegral_congr fun ω ↦ ?_
    dsimp only [ξ]
    rw [lintegral_smul_measure, smul_eq_mul, ← mul_assoc, ENNReal.inv_mul_cancel
      (ENNReal.ofReal_pos.mpr ht).ne' ENNReal.ofReal_ne_top, one_mul]
    exact uniform_average hn _ (measurable_markTest (repeatField n (torusField h n ω)) hf)
  simpa only [F, lintegral_indicator_const hB, one_mul] using H

theorem target_gridMark (hd : 3 ≤ d) (h : BrownianSample P W Y (phase d)) (hn : 0 < n) :
    seenTarget P (torusOccupation W Y (gridTime d n)) (fundamentalCube d)
      (gridMark h n) (gridTime d n) =
      (torusFieldLaw h n : Measure (CellSpace d)) ⊗ₘ cellKernel d := by
  let T := gridTime d n
  have ht : 0 < T := by unfold T gridTime; positivity
  let μ := fun ω ↦ (torusOccupation W Y T ω).restrict (fundamentalCube d)
  have hm : AEMeasurable μ P := (measurable_restrictTo (measurableSet_fundamentalCube d)).comp_aemeasurable
    (brownianSample_aemeasurable_torusOccupation h T)
  have hfin : ∀ᵐ ω ∂P, IsFiniteMeasure (μ ω) := by
    filter_upwards [ae_torusOccupation_fundamentalCube_ne_top h T] with ω hw
    exact ⟨by simpa only [μ, Measure.restrict_apply_univ, lt_top_iff_ne_top] using hw⟩
  ext B hB
  let F := B.indicator (fun _ ↦ (1 : ℝ≥0∞))
  have hf : Measurable F := measurable_const.indicator hB
  have H : (∫⁻ y, F y ∂edgeAverage P μ (gridMark h n) T) =
      ∫⁻ y, F y ∂(torusFieldLaw h n : Measure (CellSpace d)) ⊗ₘ cellKernel d := by
    rw [edgeAverage_ae hm hfin (measurable_gridMark h n) hf, Measure.lintegral_compProd hf]
    have hg : Measurable (fun e ↦ ∫⁻ k, F (e,k) ∂cellKernel d e) :=
      hf.lintegral_kernel_prod_right'
    have hor := measurable_atOrigin (measurable_torusField h n) n
    change _ = ∫⁻ e, (∫⁻ k, F (e,k) ∂cellKernel d e) ∂(P.prod (phase d)).map
      (atOrigin n (torusField h n))
    have hg' : Measurable (fun w ↦ ∫⁻ k, F (atOrigin n (torusField h n) w,k)
        ∂cellKernel d (atOrigin n (torusField h n) w)) := hg.comp hor
    rw [lintegral_map hg hor, lintegral_prod _ hg'.aemeasurable,
      ← lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr ht).ne')]
    refine lintegral_congr_ae ?_
    filter_upwards [cellPart_torusWindow hd h hn] with ω hw
    exact target_average hd hn (torusOccupation W Y T ω)
      (fun i ↦ cellKernel d (cellShift i (repeatField n (torusField h n ω)))) _
      (measurable_markTest (repeatField n (torusField h n ω)) hf) hw
  simpa only [F, lintegral_indicator_const hB, one_mul, seenTarget, μ, T] using H

end
end SharpTorus
