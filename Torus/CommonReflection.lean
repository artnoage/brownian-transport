module

public import Torus.MirrorContinuity
public import Torus.UniqueField
public import Torus.Compat

@[expose] public section

/-! Reflection symmetry of the limiting field. The unit shift accounts
for the reversal of a half-open cell about the origin. -/

namespace SharpTorus
open MeasureTheory ProbabilityTheory Filter OMA.S_arxiv_2307_10325
open scoped ENNReal NNReal Topology
noncomputable section

variable {d n : ℕ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {W : Motion d Ω} {Y : ℕ → Ω → Vec d}
  {R : ProbabilityMeasure (CellSpace d)}

omit [IsProbabilityMeasure P] in
theorem ballRoot_zero (h : BrownianSample P W Y (ballInitial d)) (n : ℕ) (ω : Ω) :
    ballRoot h n 0 ω = ballField h n ω := by
  have he : label (0 : Vec d) = 0 := by ext i; simp [label]
  rw [ballRoot,smul_zero,he,cellShift_zero]

theorem reflected_ballRootLaw (hd : 3 ≤ d) (h : BrownianSample P W Y (ballInitial d))
    (hn : 0 < n) :
    (ballRootLaw h n 0 : Measure (CellSpace d)).map (cellShift 1 ∘ mirrorField) =
      (ballRootLaw (reflected_sample h) n 0 : Measure (CellSpace d)) := by
  change (P.map (ballRoot h n 0)).map _ = P.map _
  rw [Measure.map_map ((continuous_cellShift 1).measurable.comp measurable_mirrorField)
    (measurable_ballRoot h n 0)]
  refine Measure.map_congr ?_
  filter_upwards [mirror_ballField hd h hn] with ω hw
  simp only [Function.comp_apply,ballRoot_zero,hw]

theorem CommonField.reflection (u : CommonField R) (hd : 3 ≤ d) :
    MeasurePreserving mirrorField (R : Measure (CellSpace d)) (R : Measure (CellSpace d)) := by
  let h := canonical_brownianSample d (ballInitial d)
  let f := cellShift (1 : Grid d) ∘ mirrorField
  have hm : Measurable f := (continuous_cellShift 1).measurable.comp measurable_mirrorField
  have hc : ContinuousOn f (validFields d) :=
    (continuous_cellShift 1).comp_continuousOn continuousOn_mirrorField
  have h0 : (0 : Vec d) ∈ unitBall d := by simp [unitBall,euclideanNorm]
  have hl := tendsto_on_validFields hm hc (u.ball h 0 h0)
    (fun n ↦ ballRootLaw_valid h n 0) u.properties.valid
  have hq : Tendsto (fun n ↦ ballRootLaw (reflected_sample h) n 0) atTop
      (𝓝 (R.map f)) := by
    refine hl.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact ProbabilityMeasure.toMeasure_injective (reflected_ballRootLaw hd h hn)
  have he : (R : Measure (CellSpace d)).map f = (R : Measure (CellSpace d)) :=
    congrArg ProbabilityMeasure.toMeasure (tendsto_nhds_unique hq (u.ball (reflected_sample h) 0 h0))
  refine ⟨measurable_mirrorField,?_⟩
  have ht := congrArg (Measure.map (cellShift (-1 : Grid d))) he
  rw [Measure.map_map (continuous_cellShift _).measurable hm,
    (u.properties.invariant (-1)).map_eq] at ht
  simpa only [f,Function.comp_def,cellShift_add,neg_add_cancel,cellShift_zero] using ht

end
end SharpTorus
