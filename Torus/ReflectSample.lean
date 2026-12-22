module

public import Torus.BallWindow
public import Torus.Compat

@[expose] public section

/-! Reflection of the Brownian sample and of its finite scaled ball window. -/

namespace SharpTorus
open MeasureTheory ProbabilityTheory Filter OMA.S_arxiv_2307_10325
open scoped ENNReal NNReal Topology
noncomputable section

variable {d n : ℕ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  {W : Motion d Ω} {Y : ℕ → Ω → Vec d}

theorem negate_ballInitial (d : ℕ) :
    (ballInitial d).map Neg.neg = ballInitial d := by
  have ht : MeasurePreserving Neg.neg (heatMeasure d 1) (heatMeasure d 1) := by
    refine measurePreserving_pi (fun _ : Fin d ↦ gaussianReal 0 1)
      (fun _ : Fin d ↦ gaussianReal 0 1) (f := fun _ x ↦ -x) (fun i ↦ ⟨measurable_neg,?_⟩)
    rw [gaussianReal_map_neg,neg_zero]
  have he : Neg.neg ∘ (unitProj (d := d)) = unitProj ∘ Neg.neg := by
    funext x j
    simp [unitProj,euclideanNorm_neg,neg_div]
  rw [ballInitial_eq_map_unitProj,Measure.map_map measurable_neg (measurable_unitProj d),
    he,← Measure.map_map (measurable_unitProj d) measurable_neg,ht.map_eq]

theorem reflected_sample (h : BrownianSample P W Y (ballInitial d)) :
    BrownianSample P (-W) (-Y) (ballInitial d) := by
  refine ⟨fun i j ↦ (h.1 i j).neg, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j
    filter_upwards [h.2.1 i j] with ω hω
    exact hω.neg
  · exact h.2.2.1.comp (fun _ ↦ Neg.neg) (fun _ ↦ measurable_neg)
  · intro i
    obtain ⟨hm,he⟩ := h.2.2.2.1 i
    refine ⟨hm.neg,?_⟩
    change P.map (Neg.neg ∘ Y i) = _
    rw [← AEMeasurable.map_map_of_aemeasurable measurable_neg.aemeasurable hm,he,
      negate_ballInitial]
  · exact h.2.2.2.2.1.comp (fun _ ↦ Neg.neg) (fun _ ↦ measurable_neg)
  · exact h.2.2.2.2.2.comp measurable_neg measurable_neg

theorem reflected_occupation (h : BrownianSample P W Y (ballInitial d)) (n : ℕ) :
    ∀ᵐ ω ∂P, ballOccupation (-W) (-Y) n ω = (ballOccupation W Y n ω).map Neg.neg := by
  filter_upwards [ae_all_iff.mpr (fun i ↦ ae_all_iff.mpr (h.2.1 i))] with ω hω
  ext s hs
  rw [Measure.map_apply measurable_neg hs,ballOccupation,ballOccupation,
    Measure.finsetSum_apply,Measure.finsetSum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hm : Measurable (path W Y i ω) := by
    refine Measurable.of_eval fun j ↦ ?_
    exact measurable_const.add ((hω i j).measurable.comp continuous_real_toNNReal.measurable)
  have he : path (-W) (-Y) i ω = Neg.neg ∘ path W Y i ω := by
    funext t j
    simp [path,add_comm]
  rw [he,← Measure.map_map measurable_neg hm,Measure.map_apply measurable_neg hs]

theorem reflected_blowUp (μ : Measure (Vec d)) (L : ℝ) :
    blowUp L (μ.map Neg.neg) = (blowUp L μ).map Neg.neg := by
  rw [blowUp,blowUp,Measure.map_smul _ measurable_neg.aemeasurable,Measure.map_map (measurable_const_smul L) measurable_neg,
    Measure.map_map measurable_neg (measurable_const_smul L)]
  simp [Function.comp_def]

theorem reflected_window (hd : 3 ≤ d) (h : BrownianSample P W Y (ballInitial d)) (hn : 0 < n) :
    ∀ᵐ ω ∂P, ballWindow (reflected_sample h) n ω = (ballWindow h n ω).map Neg.neg := by
  have he : Neg.neg ⁻¹' openBallAt d (ballLength d n) = openBallAt d (ballLength d n) := by
    ext x
    simp [openBallAt,euclideanNorm_neg]
  filter_upwards [ballWindow_ae_eq_restrict_on_ball hd h hn,
    ballWindow_ae_eq_restrict_on_ball hd (reflected_sample h) hn,
    reflected_occupation h n] with ω ha hb hc
  rw [ha,hb,hc,reflected_blowUp,Measure.restrict_map measurable_neg (measurableSet_openBallAt _ _),he]

end
end SharpTorus
