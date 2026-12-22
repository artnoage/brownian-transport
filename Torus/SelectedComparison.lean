module

public import Torus.SelectedField
public import Torus.DiscreteComparison
public import Torus.Compat

@[expose] public section

/-! Local sufficient conditions for the original common limit below power one.
All torus lower bounds are supplied by the selected field. The torus needs
only a comparison on its full interior boxes at fixed rational sides. -/

namespace SharpTorus
open MeasureTheory Filter OMA.S_arxiv_2307_10325
open scoped Topology
noncomputable section

variable {d : ℕ} {p : ℝ} {Ω Ξ : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ]
  {P : Measure Ω} {W : Motion d Ω} {Y : ℕ → Ω → Vec d}
  {Q : Measure Ξ} [IsProbabilityMeasure Q] {V : Motion d Ξ} {X : ℕ → Ξ → Vec d}
  {h : BrownianSample Q V X (phase d)} {R : ProbabilityMeasure (CellSpace d)}

theorem SelectedField.torus (s : SelectedField p h R)
    (hd : Allowed d p) (hp : 0 < p) (hp' : p < 1)
    (hj : GridBoxes s.model p Q V X) :
    Tendsto (torusSeq p Q V X) atTop (𝓝 (limsup (s.model.profile p) atTop)) := by
  have hg := sublinear_gap hp hp' hd
  have hq : TorusRational (gridTime d) s.model p Q V X := by
    unfold TorusRational
    simp only [lengthAt_gridTime hd.dim]
    exact hj
  have hu := (hq.levels (gridTime_tendsto hd.dim) hd hp hg h).merge hp hd
  have hb := (s.plan hd.dim hp hp').bounded hp hd
  apply torus_from_integer hd.dim hp hp' h
  refine tendsto_order.mpr ⟨fun a ha ↦ ?_, fun b hB ↦ ?_⟩
  · exact eventually_lt_of_lt_liminf (ha.trans_le (s.lower hd.dim hp hp'))
      (gridCost_bounded_below p Q V X)
  · filter_upwards [hu.upper_of_bounded hp hd hb hB, eventually_gt_atTop (0 : ℕ)] with n hn hn'
    have ht := zero_lt_one.trans_le (gridTime_one (d := d) hn')
    simpa only [Function.comp_apply, root, max_eq_left hp'.le, inv_one, Real.rpow_one,
      torus_volume_formula hd.dim h p ht] using hn

theorem SelectedField.torus_limit_pos (s : SelectedField p h R)
    (hd : Allowed d p) (hp : 0 < p) (hp' : p < 1) (hj : GridBoxes s.model p Q V X) :
    0 < limsup (s.model.profile p) atTop := by
  obtain ⟨c, hc, hl⟩ := torus_positive hd.dim
  exact lt_of_lt_of_le (by positivity : 0 < c ^ p / 8)
    (ge_of_tendsto (s.torus hd hp hp' hj)
      ((eventually_ge_atTop (1 : ℝ)).mono fun _ ht ↦ hl h hp ht))

theorem SelectedField.compare (s : SelectedField p h R)
    (hd : Allowed d p) (hp : 0 < p) (hp' : p < 1)
    (hs : BrownianSample P W Y (ballInitial d))
    (hb : BallObservations s.model P W Y)
    (hi : BallRational s.model p P W Y) (hj : GridBoxes s.model p Q V X) :
    ∃ c : ℝ, 0 < c ∧ Tendsto (ballSeq p P W Y) atTop (𝓝 c) ∧
      Tendsto (torusSeq p Q V X) atTop (𝓝 c) := by
  have H := finite_ball_of_windows hd hs (M := s.model)
    ⟨hi.levels hd hp (sublinear_gap hp hp' hd) hs, hb.edges hd.dim hp hs⟩
  refine ⟨_, s.torus_limit_pos hd hp hp' hj, ?_, s.torus hd hp hp' hj⟩
  simpa only [max_eq_left hp'.le, Real.rpow_one] using
    H.converges hp hd (s.model.correction_of_lt_one hp') (.of_forall (ballSeq_nonneg hd P W Y))

/-- The selected torus fields exist. The remaining three hypotheses concern
only observations on the ball and rational-side local expected costs.
One representative of each sample law suffices. -/
theorem selected_comparison_all_samples (hd : Allowed d p) (hp : 0 < p) (hp' : p < 1)
    (hs : BrownianSample P W Y (ballInitial d)) (ht : BrownianSample Q V X (phase d))
    (hl : ∃ (R : ProbabilityMeasure (CellSpace d)) (s : SelectedField p ht R),
      BallObservations s.model P W Y ∧ BallRational s.model p P W Y ∧ GridBoxes s.model p Q V X) :
    ∃ c : ℝ, 0 < c ∧
      (∀ {A : Type} [MeasurableSpace A] {L : Measure A} {U : Motion d A} {Z : ℕ → A → Vec d},
        BrownianSample L U Z (ballInitial d) → Tendsto (ballSeq p L U Z) atTop (𝓝 c)) ∧
      (∀ {A : Type} [MeasurableSpace A] {L : Measure A} {U : Motion d A} {Z : ℕ → A → Vec d},
        BrownianSample L U Z (phase d) → Tendsto (torusSeq p L U Z) atTop (𝓝 c)) := by
  obtain ⟨R,s,hb,hi,hj⟩ := hl
  obtain ⟨c,hc,hB,hQ⟩ := s.compare hd hp hp' hs hb hi hj
  refine ⟨c,hc,?_,?_⟩
  · intro A _ L U Z hA
    rw [ball_cost_sequence_unique hp hd.dim hA hs]
    exact hB
  · intro A _ L U Z hA
    rw [torus_cost_sequence_unique hp hA ht]
    exact hQ

end
end SharpTorus
