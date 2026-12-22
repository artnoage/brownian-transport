module

public import Torus.SamplePlans
public import Torus.Compat

@[expose] public section

/-! The two real integrals appearing in the conjecture are genuine finite expectations. -/

namespace SharpTorus
open MeasureTheory OMA.S_arxiv_2307_10325 Filter
open scoped ENNReal

variable {d : ℕ} {S K : Set (Vec d)} {p : ℝ} {dist : Vec d → Vec d → ℝ}
  {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  {W : Motion d Ω} {Y : ℕ → Ω → Vec d}

theorem integrable_uniformCost_of_mass (hK : IsCompact K) (hs : MeasurableSet S) (hsub : S ⊆ K)
    (hpos : volume S ≠ 0) (hp : 0 < p)
    (hc : Continuous (fun z : Vec d × Vec d ↦ dist z.1 z.2)) (hn : ∀ x y, 0 ≤ dist x y)
    {μ : Ω → Measure (Vec d)} (hm : AEMeasurable μ P) (hfin : ∀ᵐ ω ∂P, μ ω S ≠ ∞)
    (hi : Integrable (fun ω ↦ (μ ω S).toReal) P) :
    Integrable (fun ω ↦ uniformCost p dist S (μ ω)) P := by
  obtain ⟨D, hD⟩ := (hK.prod hK).bddAbove_image hc.continuousOn
  have hb : ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ D :=
    fun x hx y hy ↦ hD ⟨(x,y), ⟨hsub hx, hsub hy⟩, rfl⟩
  have hv : volume S ≠ ∞ := measure_ne_top_of_subset hsub hK.measure_lt_top.ne
  obtain ⟨F, hF, he⟩ := measurable_uniform_version hK hs hsub hpos hp hc hn
  have hg : AEStronglyMeasurable (fun ω ↦ uniformCost p dist S (μ ω)) P :=
    (hF.comp_aemeasurable hm).aestronglyMeasurable.congr
      (hfin.mono (fun ω hω ↦ he (μ ω) hω))
  refine (hi.const_mul (D ^ p)).mono' hg ?_
  filter_upwards [hfin] with ω hω
  rw [Real.norm_eq_abs, abs_of_nonneg (uniformCost_nonneg p hn S _)]
  let m := μ ω S / volume S
  have hmass : (μ ω).restrict S Set.univ = (m • volume.restrict S) Set.univ := by
    simp only [m, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ,
      ENNReal.div_mul_cancel hpos hv]
  let : IsFiniteMeasure ((μ ω).restrict S) := ⟨by simpa using hω.lt_top⟩
  let : IsFiniteMeasure (m • volume.restrict S) := ⟨hmass.symm.trans_lt (measure_lt_top _ _)⟩
  have H := transportCost_le_subplan (π := 0) hmass (by simp; exact bot_le) (by simp; exact bot_le) hn hp.le
    (hc.measurable.pow_const p) hs (ae_restrict_mem hs)
    (Measure.ae_smul_measure (ae_restrict_mem hs) m) hb
  simpa [uniformCost, m] using H

theorem integrable_ball_cost (hp : 0 < p) (hd : 3 ≤ d)
    (hs : BrownianSample P W Y (ballInitial d)) (n : ℕ) :
    Integrable (fun ω ↦ uniformCost p euclid (unitBall d) (ballOccupation W Y n ω)) P := by
  have hn : (unitBall d).Nonempty := ⟨0, by simp [unitBall, euclideanNorm]⟩
  have hm := brownianSample_aemeasurable_ballOccupation hs n
  exact integrable_uniformCost_of_mass (isCompact_univ_pi fun _ ↦ isCompact_Icc)
    (measurableSet_unitBall d) (unitBall_subset_cube d) ((isOpen_unitBall d).measure_pos volume hn).ne'
    hp (continuous_euclideanNorm.comp (continuous_fst.sub continuous_snd))
    (fun x y ↦ euclideanNorm_nonneg (x-y)) hm (ae_ballOccupation_unitBall_ne_top hd hs n)
    (integrable_toReal_of_lintegral_ne_top
      ((Measure.measurable_coe (measurableSet_unitBall d)).comp_aemeasurable hm)
      (lintegral_ballOccupation_unitBall_lt_top hd hs n).ne)

theorem integrable_torus_cost [IsProbabilityMeasure P] (hp : 0 < p)
    (hs : BrownianSample P W Y (phase d)) (T : ℝ) :
    Integrable (fun ω ↦ uniformCost p flatDistance (fundamentalCube d)
      (torusOccupation W Y T ω)) P := by
  have hm : MeasurableSet (fundamentalCube d) := box_fundamental ▸ box_measurable (0 : Vec d) 1
  have hsub : fundamentalCube d ⊆ Set.univ.pi (fun _ : Fin d => Set.Icc (0 : ℝ) 1) :=
    fun _ h i _ ↦ ⟨(h i).1, (h i).2.le⟩
  refine integrable_uniformCost_of_mass (isCompact_univ_pi fun _ ↦ isCompact_Icc) hm hsub
    (by simp [← box_fundamental, box_volume]) hp continuous_flatDistance flatDistance_nonneg
    (brownianSample_aemeasurable_torusOccupation hs T)
    (ae_torusOccupation_fundamentalCube_ne_top hs T) ?_
  exact (integrable_const (ENNReal.ofReal T).toReal).congr
    ((ae_torusOccupation_fundamentalCube_eq_of_sample hs T).mono
      (fun _ h ↦ congrArg ENNReal.toReal h.symm))

end SharpTorus
