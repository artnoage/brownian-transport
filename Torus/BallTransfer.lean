module

public import Torus.LimitAt
public import Torus.BallTarget
public import Torus.Compat

@[expose] public section

/-! Connect the pointwise field law to the two global ball observables.
Here the source averaging identity and the occupation averaging identity
are separated to keep the random normalization explicit. -/

namespace SharpTorus
open MeasureTheory ProbabilityTheory Filter OMA.S_arxiv_2307_10325
open scoped ENNReal Topology BoundedContinuousFunction
noncomputable section

variable {d : ℕ} {p : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  {W : Motion d Ω} {Y : ℕ → Ω → Vec d} {R : ProbabilityMeasure (CellSpace d)}

theorem CommonField.ball_of_source (u : CommonField R) (hd : 3 ≤ d)
    [IsProbabilityMeasure P] (h : BrownianSample P W Y (ballInitial d))
    (hf : BallSourceLimit h R → ∀ F : (CellSpace d × UnitCell d) →ᵇ ℝ,
      Tendsto (fun n ↦ ∫ z, F z ∂seenUniform P (ballOccupation W Y n) (unitBall d)
        (ballTag h n) (ballMass d n)) atTop
        (𝓝 (∫ z, F z ∂(R : Measure (CellSpace d)).prod (cellUniform d)))) :
    BallObservations u.model P W Y := by
  obtain ⟨hb,ht⟩ := ball_root_marks hd h (u.ball h)
  have := u.properties.target
  exact ⟨place,ballField h,measurable_place,fun _ hu ↦ place_val hu,
    .of_forall (measurable_ballField h),u.properties.target,hf hb,ballTarget_tendsto hd h ht⟩

theorem CommonField.ball_energy (u : CommonField R) (hd : Allowed d p) (hp : 0 < p)
    (h : BrownianSample P W Y (ballInitial d)) (hb : BallObservations u.model P W Y)
    (hu : IsCoboundedUnder (· ≥ ·) atTop (ballSeq p P W Y)) :
    FieldTransport u.model p (liminf (ballSeq p P W Y) atTop) := by
  have he : ballPerVolume p P W Y =ᶠ[atTop] ballSeq p P W Y :=
    (eventually_gt_atTop (0 : ℕ)).mono fun _ hn ↦ ball_volume_formula hd.dim h p hn
  exact (hb.edges hd.dim hp h).transport_at_liminf hp he
    (.of_forall (ballSeq_nonneg hd P W Y)) hu

theorem CommonField.sublinear_of_ball (u : CommonField R) (hd : Allowed d p)
    (hp : 0 < p) (hp' : p < 1)
    (h : BrownianSample P W Y (ballInitial d)) (hb : BallObservations u.model P W Y) :
    CommonLimitAt d p := by
  let ht := canonical_brownianSample d (phase d)
  obtain ⟨S,s⟩ := exists_selected_field hd hp hp' ht
  have he : S = R := (unique_common_field hd.dim).unique (s.commonField hd.dim) u
  subst S
  exact s.common_of_ball_observations hd hp hp' h hb

end
end SharpTorus
