module

public import Torus.TimeScale
public import Torus.Tiling
public import Torus.Compat

@[expose] public section

/-! Actual moments of the blown-up torus occupation over a fixed time
interval. The time budget in the enlarged torus is L² times the original
horizon. The initial density in the enlarged cube is the reciprocal volume. -/

namespace SharpTorus
open MeasureTheory ProbabilityTheory Filter OMA.S_arxiv_2307_10325
open scoped ENNReal NNReal
noncomputable section

variable {d : ℕ} {V : Vec d → ℝ≥0∞} {L : ℝ}
  {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  {W : Motion d Ω} {Y : ℕ → Ω → Vec d}

def periodicLift (L : ℝ) (V : Vec d → ℝ≥0∞) (x : Vec d) :=
  V (L • wrapCube (L⁻¹ • x))

theorem measurable_periodicLift (hv : Measurable V) (L : ℝ) :
    Measurable (periodicLift L V) :=
  hv.comp ((measurable_const_smul L).comp
    ((measurable_wrapCube d).comp (measurable_const_smul L⁻¹)))

theorem phase_dilate (hl : 0 < L) (hv : Measurable V) :
    (∫⁻ x, V (L • x) ∂phase d) =
      ENNReal.ofReal ((L^d)⁻¹) * ∫⁻ x in box (0 : Vec d) L, V x := by
  have hh (x : Vec d) : L • x ∈ box (0 : Vec d) L ↔ x ∈ fundamentalCube d := by
    simp only [mem_box, Pi.zero_apply, Pi.smul_apply, smul_eq_mul, zero_add,
      mul_nonneg_iff_of_pos_left hl,mul_lt_iff_lt_one_right hl]
    rfl
  have hm : MeasurableSet (fundamentalCube d) := by
    rw [← box_fundamental]
    exact box_measurable _ _
  rw [phase, ← lintegral_indicator hm, ← lintegral_indicator (box_measurable _ _),
    ← lintegral_scale_space (hv.indicator (box_measurable _ _)) hl]
  refine lintegral_congr fun x ↦ ?_
  by_cases hx : x ∈ fundamentalCube d
  · rw [Set.indicator_of_mem hx,Set.indicator_of_mem ((hh x).mpr hx)]
  · rw [Set.indicator_of_notMem hx,Set.indicator_of_notMem (mt (hh x).mp hx)]

theorem torus_path_moment (hl : 0 < L) (hS : BrownianSample P W Y (phase d))
    (hv : Measurable V) (k : ℕ) (T : ℝ) :
    (∫⁻ ω, (∫⁻ x, V x ∂blowUp L (torusOccupation W Y T ω)) ^ k ∂P) =
      (k.factorial : ℝ≥0∞) * (ENNReal.ofReal ((L^d)⁻¹) *
        ∫⁻ x in box (0 : Vec d) L, timeTail (periodicLift L V) k (L^2*T) x) := by
  have hg := measurable_periodicLift hv L
  have H := singleOccupation_finite_moment hS 0 (measurable_scaleTest hg L) k T
  simp_rw [timeTail_scale hl hg] at H
  rw [phase_dilate hl (measurable_timeTail_at hg _ _)] at H
  refine Eq.trans ?_ H
  refine lintegral_congr_ae ?_
  filter_upwards [path_version_eq hS 0] with ω hw
  have hm : Measurable (path W Y 0 ω) := by
    rw [← hw]
    exact (measurable_jointPath hS 0).comp measurable_prodMk_right
  have he : torusOccupation W Y T ω =
      (Measure.map (path W Y 0 ω) (volume.restrict (Set.Icc (0 : ℝ) T))).map wrapCube := by
    rw [Measure.map_map (measurable_wrapCube d) hm]
    rfl
  rw [he,lintegral_blowUp_scaleTest hv,lintegral_map (measurable_scaleTest hv L)
    (measurable_wrapCube d)]
  simp only [scaleTest,periodicLift,inv_smul_smul₀ hl.ne']

end
end SharpTorus
