module

public import Torus.MarkLimit
public import Torus.TimeIncrement
public import Torus.Interpolate
public import Torus.Compat

@[expose] public section

/-! Conditional comparison from a countable family of fixed scales and
ordinary weak convergence of the fields at integer torus sides. -/

namespace SharpTorus
open MeasureTheory Filter OMA.S_arxiv_2307_10325
open scoped Topology
noncomputable section

variable {d : ℕ} {p : ℝ} {M : CellModel d} {Ω Ξ : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ]
  {P : Measure Ω} {W : Motion d Ω} {Y : ℕ → Ω → Vec d}
  {Q : Measure Ξ} {V : Motion d Ξ} {X : ℕ → Ξ → Vec d}

theorem torus_from_integer {c : ℝ} (hd : 3 ≤ d) (hp : 0 < p) (hp' : p < 1)
    (ht : BrownianSample Q V X (phase d))
    (h : Tendsto (torusSeq p Q V X ∘ gridTime d) atTop (𝓝 c)) :
    Tendsto (torusSeq p Q V X) atTop (𝓝 c) :=
  interpolate_power (f := torusMean p Q V X) hd hp hp' (Real.rpow_nonneg (Real.sqrt_nonneg d) p)
    (fun hs hst ↦ torusMean_step ht hp hs hst) h

theorem compare_integer (hd : Allowed d p) (hp : 0 < p) (hp' : p < 1)
    (hs : BrownianSample P W Y (ballInitial d)) (ht : BrownianSample Q V X (phase d))
    (hb : BallObservations M P W Y) (hq : GridObservations M Q V X)
    (hi : BallRational M p P W Y) (hj : GridBoxes M p Q V X) :
    ∃ c : ℝ, 0 < c ∧ Tendsto (ballSeq p P W Y) atTop (𝓝 c) ∧
      Tendsto (torusSeq p Q V X) atTop (𝓝 c) := by
  have hg := sublinear_gap hp hp' hd
  have B := finite_ball_of_windows hd hs (M := M)
    ⟨hi.levels hd hp hg hs, hb.edges hd.dim hp hs⟩
  have A := grid_model hd hp hg ht hq hj
  obtain ⟨c,hc,hB,hA⟩ := common_limit_lt_one hp hp' hd (.of_forall (ballSeq_nonneg hd P W Y))
    (.of_forall fun n ↦ torusSeq_nonneg p Q V X (gridTime d n) (pow_nonneg (Nat.cast_nonneg n) _))
    B A
  exact ⟨c,hc,hB,torus_from_integer hd.dim hp hp' ht hA⟩

theorem compare_from_field [IsProbabilityMeasure Q] (hd : Allowed d p) (hp : 0 < p) (hp' : p < 1)
    (hs : BrownianSample P W Y (ballInitial d)) (ht : BrownianSample Q V X (phase d))
    {R : ProbabilityMeasure (CellSpace d)} (hR : FieldProperties R)
    (hn : NonLebesgue (R : Measure (CellSpace d)))
    (hw : Tendsto (torusFieldLaw ht) atTop (𝓝 R))
    (hb : BallObservations (compactModel R hR.invariant hn) P W Y)
    (hi : BallRational (compactModel R hR.invariant hn) p P W Y)
    (hj : GridBoxes (compactModel R hR.invariant hn) p Q V X) :
    ∃ c : ℝ, 0 < c ∧ Tendsto (ballSeq p P W Y) atTop (𝓝 c) ∧
      Tendsto (torusSeq p Q V X) atTop (𝓝 c) :=
  compare_integer hd hp hp' hs ht hb (grid_observations_of_field hd.dim ht hw hR.invariant hn)
    hi hj

end
end SharpTorus
