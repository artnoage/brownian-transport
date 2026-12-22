module

public import Torus.Comparison
public import Torus.Compat

@[expose] public section

/-! A one-sided bound on the unnormalized torus expectation. An old
optimal plan remains a subplan after the occupation horizon increases. -/

namespace SharpTorus
open MeasureTheory Filter OMA.S_arxiv_2307_10325
open scoped ENNReal NNReal
noncomputable section

variable {d : ℕ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  {W : Motion d Ω} {Y : ℕ → Ω → Vec d} {p S T : ℝ}

def torusMean (p : ℝ) (P : Measure Ω) (W : Motion d Ω) (Y : ℕ → Ω → Vec d) (T : ℝ) :=
  ∫ ω, uniformCost p flatDistance (fundamentalCube d) (torusOccupation W Y T ω) ∂P

theorem torusMean_step (h : BrownianSample P W Y (phase d)) (hp : 0 < p)
    (hs : 0 ≤ S) (hst : S ≤ T) :
    torusMean p P W Y T ≤ torusMean p P W Y S + (Real.sqrt d) ^ p * (T-S) := by
  let := brownianSample_isProbabilityMeasure h
  obtain ⟨π, _, hπ⟩ := torus_optimizer hp h S
  let A := fundamentalCube d
  have ha : MeasurableSet A := measurableSet_fundamentalCube d
  have hv : volume A = 1 := by simp [A, ← box_fundamental, box_volume]
  have hb : ∀ x ∈ A, ∀ y ∈ A, flatDistance x y ≤ Real.sqrt d := by
    intro x hx y hy
    have hu : A = box (0 : Vec d) 1 := box_fundamental.symm
    rw [hu] at hx hy
    simpa only [flatAt, flatDistance, mul_one] using (flatAt_le_euclid zero_le_one x y).trans
      (box_diameter _ zero_le_one _ hx _ hy)
  have he := integral_add (integrable_torus_cost hp h S)
    (integrable_const (μ := P) ((Real.sqrt d)^p * (T-S)))
  rw [integral_const, probReal_univ, one_smul] at he
  refine le_trans (integral_mono_ae (integrable_torus_cost hp h T)
    ((integrable_torus_cost hp h S).add (integrable_const _)) ?_) he.le
  filter_upwards [hπ, brownianSample_ae_continuous_all h] with ω ho hω
  let μ := torusOccupation W Y T ω
  let ν := torusOccupation W Y S ω
  have htμ : μ A = ENNReal.ofReal T := torusOccupation_fundamentalCube W Y T ω (hω 0)
  have hsν : ν A = ENNReal.ofReal S := torusOccupation_fundamentalCube W Y S ω (hω 0)
  have hle : ν ≤ μ := by
    have hm : Measurable (fun (t : ℝ) j => Int.fract (path W Y 0 ω t j)) :=
      Measurable.of_eval fun j ↦ measurable_fract.comp
        (measurable_const.add ((hω 0 j).measurable.comp continuous_real_toNNReal.measurable))
    refine Measure.le_iff.mpr fun B hB ↦ ?_
    dsimp only [ν, μ, torusOccupation]
    rw [Measure.map_apply hm hB, Measure.map_apply hm hB]
    exact Measure.restrict_mono (Set.Icc_subset_Icc le_rfl hst) le_rfl _
  have hx : (π ω).fst ≤ μ.restrict A := by
    rw [ho.1]
    exact Measure.restrict_mono le_rfl hle
  have hy : (π ω).snd ≤ (μ A / volume A) • volume.restrict A := by
    rw [ho.2.1]
    change (ν A / volume A) • volume.restrict A ≤ _
    rw [hv, div_one, div_one]
    refine Measure.le_iff.mpr fun B _ ↦ ?_
    simp only [Measure.smul_apply, smul_eq_mul]
    exact mul_le_mul_left (hle A) _
  have heq : μ.restrict A Set.univ = ((μ A / volume A) • volume.restrict A) Set.univ := by
    simp [Measure.smul_apply, hv]
  have hm : π ω Set.univ = ENNReal.ofReal S := by
    have ha' : (π ω).fst Set.univ = ν.restrict A Set.univ := congrArg (· Set.univ) ho.1
    rw [Measure.restrict_apply_univ, hsν] at ha'
    rw [Measure.fst, Measure.map_apply measurable_fst MeasurableSet.univ] at ha'
    exact ha'
  let : IsFiniteMeasure (π ω) := ⟨hm.trans_lt ENNReal.ofReal_lt_top⟩
  let : IsFiniteMeasure (μ.restrict A) :=
    ⟨by rw [Measure.restrict_apply_univ, htμ]; exact ENNReal.ofReal_lt_top⟩
  let : IsFiniteMeasure ((μ A / volume A) • volume.restrict A) :=
    ⟨heq.symm.trans_lt (measure_lt_top _ _)⟩
  have H := transportCost_le_subplan heq hx hy flatDistance_nonneg hp.le
    (continuous_flatDistance.measurable.pow_const p) ha (ae_restrict_mem ha)
    (Measure.ae_smul_measure (ae_restrict_mem ha) _) hb
  have hdiff : (μ.restrict A Set.univ - π ω Set.univ).toReal = T - S := by
    rw [Measure.restrict_apply_univ, htμ, hm, ENNReal.toReal_sub_of_le
      (ENNReal.ofReal_le_ofReal hst) ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hs, ENNReal.toReal_ofReal (hs.trans hst)]
  rw [ho.2.2, hdiff] at H
  exact H

end
end SharpTorus
