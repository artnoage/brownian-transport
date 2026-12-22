module

public import Torus.Rescale
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Torus.Compat

@[expose] public section

/-! Scale the two marginals of uniformCost together, including the random mass. -/

namespace SharpTorus
open MeasureTheory OMA.S_arxiv_2307_10325
open scoped ENNReal
noncomputable section

variable {d : ℕ} {S T : Set (Vec d)} {L : ℝ} {μ : Measure (Vec d)}
  {D D' : Vec d → Vec d → ℝ}

theorem blowUp_restrict (ht : MeasurableSet T) (hpre : (L • ·) ⁻¹' T = S) :
    (blowUp L μ).restrict T = blowUp L (μ.restrict S) := by
  rw [blowUp, Measure.restrict_smul, Measure.restrict_map (measurable_const_smul L) ht,
    hpre, blowUp]

theorem blowUp_reference (hL : 0 < L) (ht : MeasurableSet T) (hpre : (L • ·) ⁻¹' T = S)
    (hs : volume S ≠ 0) (hs' : volume S ≠ ∞) :
    (blowUp L μ T / volume T) • volume.restrict T =
      blowUp L ((μ S / volume S) • volume.restrict S) := by
  obtain ⟨c, hc, hmap⟩ : ∃ c : ℝ≥0∞, c ≠ 0 ∧
      (volume : Measure (Vec d)).map (L • ·) = c • volume :=
    ⟨_, ENNReal.ofReal_ne_zero_iff.mpr (by positivity), Measure.map_addHaar_smul volume hL.ne'⟩
  have hvol : volume S = c * volume T := by
    rw [← hpre, ← Measure.map_apply (measurable_const_smul L) ht, hmap,
      Measure.smul_apply, smul_eq_mul]
  have hv : volume T ≠ 0 := by intro h; exact hs (hvol.trans (by rw [h, mul_zero]))
  have hv' : volume T ≠ ∞ := by intro h; exact hs' (hvol.trans (by rw [h, ENNReal.mul_top hc]))
  have hr : (volume.restrict S).map (L • ·) = c • volume.restrict T := by
    rw [← hpre, ← Measure.restrict_map (measurable_const_smul L) ht, hmap,
      Measure.restrict_smul]
  rw [blowUp, Measure.smul_apply, smul_eq_mul, Measure.map_apply (measurable_const_smul L) ht,
    hpre, blowUp, Measure.map_smul _ (measurable_const_smul L).aemeasurable, hr, smul_smul, smul_smul]
  congr 1
  symm
  rw [ENNReal.eq_div_iff hv hv']
  calc
    _ = ENNReal.ofReal (L^2) * (μ S / volume S * (c * volume T)) := by ac_rfl
    _ = _ := by rw [← hvol, ENNReal.div_mul_cancel hs hs']

theorem uniform_blowUp (hL : 0 < L) (ht : MeasurableSet T) (hpre : (L • ·) ⁻¹' T = S)
    (hs : volume S ≠ 0) (hs' : volume S ≠ ∞) (hfin : μ S ≠ ∞) (p : ℝ)
    (hn : ∀ x y, 0 ≤ D x y) (hn' : ∀ x y, 0 ≤ D' x y)
    (hm : Measurable (fun z : Vec d × Vec d ↦ D z.1 z.2))
    (hm' : Measurable (fun z : Vec d × Vec d ↦ D' z.1 z.2))
    (hscale : ∀ x y, D' (L • x) (L • y) = L * D x y) :
    uniformCost p D' T (blowUp L μ) = L ^ (p + 2) * uniformCost p D S μ := by
  let m := μ S / volume S
  have hmass : μ.restrict S Set.univ = (m • volume.restrict S) Set.univ := by
    simp only [m, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ,
      ENNReal.div_mul_cancel hs hs']
  let : IsFiniteMeasure (μ.restrict S) := ⟨by simpa using hfin.lt_top⟩
  let : IsFiniteMeasure (m • volume.restrict S) := ⟨hmass.symm.trans_lt (measure_lt_top _ _)⟩
  unfold uniformCost
  rw [blowUp_restrict ht hpre, blowUp_reference hL ht hpre hs hs']
  exact transport_blowUp hL hmass p hn hn' hm hm' hscale

def openBallAt (d : ℕ) (L : ℝ) := {x : Vec d | euclideanNorm x < L}

theorem ball_blowUp (hL : 0 < L) (hfin : μ (unitBall d) ≠ ∞) (p : ℝ) :
    uniformCost p euclid (openBallAt d L) (blowUp L μ) =
      L ^ (p + 2) * uniformCost p euclid (unitBall d) μ := by
  have hs : (unitBall d).Nonempty := ⟨0, by simp [unitBall, euclideanNorm]⟩
  have ht : MeasurableSet (openBallAt d L) :=
    measurableSet_lt continuous_euclideanNorm.measurable measurable_const
  have hpre : (L • ·) ⁻¹' openBallAt d L = unitBall d := by
    ext x
    change euclideanNorm (L • x) < L ↔ euclideanNorm x < 1
    rw [euclideanNorm_smul_pos hL, mul_lt_iff_lt_one_right hL]
  have hm : Measurable (fun z : Vec d × Vec d ↦ euclid z.1 z.2) :=
    continuous_euclideanNorm.measurable.comp (measurable_fst.sub measurable_snd)
  have hn : ∀ x y : Vec d, 0 ≤ euclid x y := fun x y ↦ euclideanNorm_nonneg (x-y)
  exact uniform_blowUp hL ht hpre ((isOpen_unitBall d).measure_pos volume hs).ne'
    (volume_unitBall_ne_top d) hfin p hn hn hm hm (fun x y ↦ by
      unfold euclid
      rw [← smul_sub, euclideanNorm_smul_pos hL])

theorem torus_blowUp (hL : 0 < L) (hfin : μ (fundamentalCube d) ≠ ∞) (p : ℝ) :
    uniformCost p (flatAt L) (box 0 L) (blowUp L μ) =
      L ^ (p + 2) * uniformCost p flatDistance (fundamentalCube d) μ := by
  have hpre : (L • ·) ⁻¹' box (0 : Vec d) L = fundamentalCube d := by
    ext x
    simp only [Set.mem_preimage, mem_box, Pi.zero_apply, Pi.smul_apply, smul_eq_mul,
      zero_add, mul_nonneg_iff_of_pos_left hL, mul_lt_iff_lt_one_right hL]
    rfl
  have hv : volume (fundamentalCube d) = 1 := by simp [← box_fundamental, box_volume]
  have hc : Continuous (fun z : Vec d × Vec d ↦ flatAt L z.1 z.2) := by
    unfold flatAt euclideanNorm
    fun_prop
  exact uniform_blowUp hL (box_measurable 0 L) hpre (by simp [hv]) (by simp [hv]) hfin p
    flatDistance_nonneg (fun _ _ ↦ euclideanNorm_nonneg _)
    continuous_flatDistance.measurable hc.measurable (flatAt_smul hL)

end
end SharpTorus
