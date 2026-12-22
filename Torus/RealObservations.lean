module

public import Torus.RealMarks
public import Torus.UniqueField
public import Torus.Compat

@[expose] public section

/-! All marked endpoint observations extend to real horizons. The mark
uses the most recent complete grid horizon, whereas the endpoints are
sampled from the full, actual occupation at the requested time. -/

namespace SharpTorus
open MeasureTheory ProbabilityTheory Filter OMA.S_arxiv_2307_10325
open scoped ENNReal Topology BoundedContinuousFunction
noncomputable section

variable {d : ℕ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  {W : Motion d Ω} {Y : ℕ → Ω → Vec d}
  {M : CellModel d} {R : ProbabilityMeasure (CellSpace d)}

theorem GridObservations.real_time (g : GridObservations M P W Y) (hd : 3 ≤ d)
    (h : BrownianSample P W Y (phase d)) : TorusObservations M P W Y := by
  obtain ⟨k,e,hk,hk',he,hh⟩ := g
  have hm := meshCount_tendsto hd
  refine ⟨k,fun T ↦ e (meshCount d T),hk,hk',hm.eventually he,hh.intensity,?_,?_⟩
  · intro F
    apply ((hh.source F).comp hm).congr'
    filter_upwards [eventually_ge_atTop (1 : ℝ),hm.eventually he,
      hm.eventually (eventually_gt_atTop 0)] with T ht hen hn
    have hs : 0 < gridTime d (meshCount d T) := by unfold gridTime; positivity
    have hf := measurable_observe (M := M) hen.1 hk (meshCount d T)
    exact congrArg (fun μ ↦ ∫ z, F z ∂μ) (seenUniform_torus_time h hs (zero_lt_one.trans_le ht) hf)
  · intro F
    refine smaller_mass_limit (gridTime_ratio hd) ?_ F ((hh.target F).comp hm)
    filter_upwards [eventually_ge_atTop (1 : ℝ),hm.eventually he,
      hm.eventually (eventually_gt_atTop 0)] with T ht hen hn
    have hs : 0 < gridTime d (meshCount d T) := by unfold gridTime; positivity
    have hf := measurable_observe (M := M) hen.1 hk (meshCount d T)
    exact ⟨seenTarget_torus_prob h hs hf,seenTarget_torus_prob h (zero_lt_one.trans_le ht) hf,
      seenTarget_torus_domination h hs (gridTime_meshCount_le hd ht) hf⟩

def CommonField.model (u : CommonField R) : CellModel d :=
  compactModel (R : Measure (CellSpace d)) u.properties.invariant u.random

theorem CommonField.torus_observations (u : CommonField R) (hd : 3 ≤ d)
    (h : BrownianSample P W Y (phase d)) : TorusObservations u.model P W Y := by
  have := brownianSample_isProbabilityMeasure h
  exact (grid_observations_of_field hd h (u.torus h) u.properties.invariant u.random).real_time hd h

end
end SharpTorus
