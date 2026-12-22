module

public import Torus.LocalCosts
public import Torus.Synthesis
public import Torus.Compat

@[expose] public section

/-! Conditional comparison and proof obligations, separated by the
variance threshold. See Bounds and Positive for unconditional conclusions. -/

namespace SharpTorus
open MeasureTheory Filter OMA.S_arxiv_2307_10325 OMA.R_arxiv_2307_10325_R1
open scoped Topology

variable {d : ℕ} {p : ℝ} {M : CellModel d} {Ω Ξ : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ]
  {P : Measure Ω} {W : Motion d Ω} {Y : ℕ → Ω → Vec d}
  {Q : Measure Ξ} {V : Motion d Ξ} {X : ℕ → Ξ → Vec d}

/-- At fixed dimension below the variance threshold the only upper bound
assumed concerns full boxes at fixed scales. -/
theorem comparison_from_local_costs (hd : Allowed d p) (hp : 0 < p)
    (hg : p < ((d : ℝ)-2)/2) (hc : M.Correction p)
    (hs : BrownianSample P W Y (ballInitial d)) (ht : BrownianSample Q V X (phase d))
    (hb : BallObservations M P W Y) (hq : TorusObservations M Q V X)
    (hi : BallInterior M p P W Y) (hj : TorusInterior M p Q V X) :
    ∃ c : ℝ, 0 < c ∧ Tendsto (ballSeq p P W Y) atTop (𝓝 c) ∧
      Tendsto (torusSeq p Q V X) atTop (𝓝 c) := by
  have := brownianSample_isProbabilityMeasure ht
  have H := finite_ball_of_windows hd hs (M := M)
    ⟨hi.levels hd hp hg hs, hb.edges hd.dim hp hs⟩
  have H' := finite_torus_of_windows hd ht (M := M)
    ⟨hj.levels hd hp hg ht, hq.edges hd.dim hp ht⟩
  exact ⟨_, Real.rpow_pos_of_pos (H.bounds hp hd hc).pos _,
    H.converges hp hd hc (.of_forall (ballSeq_nonneg hd P W Y)), H'.converges hp hd hc
      ((eventually_ge_atTop (0 : ℝ)).mono (torusSeq_nonneg p Q V X))⟩

/-- All allowed powers below one, including the entire range in dimensions
three and four. No assumption on multiscale merging or repair remains. -/
theorem comparison_from_local_costs_lt_one (hd : Allowed d p) (hp : 0 < p) (hp' : p < 1)
    (hs : BrownianSample P W Y (ballInitial d)) (ht : BrownianSample Q V X (phase d))
    (hb : BallObservations M P W Y) (hq : TorusObservations M Q V X)
    (hi : BallInterior M p P W Y) (hj : TorusInterior M p Q V X) :
    ∃ c : ℝ, 0 < c ∧ Tendsto (ballSeq p P W Y) atTop (𝓝 c) ∧
      Tendsto (torusSeq p Q V X) atTop (𝓝 c) :=
  comparison_from_local_costs hd hp (sublinear_gap hp hp' hd) (M.correction_of_lt_one hp')
    hs ht hb hq hi hj

/-- Remaining inputs for the exact public goal. For the high powers the
more expensive scale estimate is retained. The correction property is
automatic below one. -/
def LocalInputs : Prop :=
  ∀ (d : ℕ) (p : ℝ), 0 < p → Allowed d p →
  ∃ M : CellModel d, M.Correction p ∧
    (∃ (Ω : Type) (_m : MeasurableSpace Ω) (P : Measure Ω) (W : Motion d Ω) (Y : ℕ → Ω → Vec d),
      IsProbabilityMeasure P ∧ BrownianSample P W Y (ballInitial d) ∧ BallObservations M P W Y ∧
        if p < ((d : ℝ)-2)/2 then BallInterior M p P W Y
        else TowerUpper d p (M.profile p) atTop (root p ∘ ballPerVolume p P W Y)) ∧
    (∃ (Ω : Type) (_m : MeasurableSpace Ω) (P : Measure Ω) (W : Motion d Ω) (Y : ℕ → Ω → Vec d),
      IsProbabilityMeasure P ∧ BrownianSample P W Y (phase d) ∧ TorusObservations M P W Y ∧
        if p < ((d : ℝ)-2)/2 then TorusInterior M p P W Y
        else TowerUpper d p (M.profile p) atTop (root p ∘ torusPerVolume p P W Y))

theorem LocalInputs.observations (h : LocalInputs) : ObservationInputs := by
  intro d p hp hd
  obtain ⟨M, hc, ⟨Ω, m, P, W, Y, hP, hs, hb, hl⟩,
    ⟨Ξ, m', Q, V, X, hQ, ht, htor, hr⟩⟩ := h d p hp hd
  refine ⟨M, hc, ⟨Ω, m, P, W, Y, hP, hs, hb, ?_⟩, ⟨Ξ, m', Q, V, X, hQ, ht, htor, ?_⟩⟩
  · split at hl
    · exact hl.levels hd hp (by assumption) hs
    · exact hl
  · split at hr
    · exact hr.levels hd hp (by assumption) ht
    · exact hr

theorem goal_of_local_inputs (h : LocalInputs) : Goal :=
  goal_of_observations h.observations

theorem r1_of_local_inputs (h : LocalInputs) : H1 ∧ H2 ∧ H3 :=
  r1_of_observations h.observations

end SharpTorus
