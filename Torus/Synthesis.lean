module

public import Torus.Observable
public import Torus.Compat

@[expose] public section

/-! Conditional proof of the pinned statements. The local laws are stated on
single observations of the occupation and volume, with no transport-plan input. -/

namespace SharpTorus
open MeasureTheory Filter OMA.S_arxiv_2307_10325 OMA.R_arxiv_2307_10325_R1
open scoped Topology

def ObservationInputs : Prop :=
  ∀ (d : ℕ) (p : ℝ), 0 < p → Allowed d p →
  ∃ M : CellModel d, M.Correction p ∧
    (∃ (Ω : Type) (_m : MeasurableSpace Ω) (P : Measure Ω) (W : Motion d Ω) (Y : ℕ → Ω → Vec d),
      IsProbabilityMeasure P ∧ BrownianSample P W Y (ballInitial d) ∧ BallObservations M P W Y ∧
      TowerUpper d p (M.profile p) atTop (root p ∘ ballPerVolume p P W Y)) ∧
    (∃ (Ω : Type) (_m : MeasurableSpace Ω) (P : Measure Ω) (W : Motion d Ω) (Y : ℕ → Ω → Vec d),
      IsProbabilityMeasure P ∧ BrownianSample P W Y (phase d) ∧ TorusObservations M P W Y ∧
      TowerUpper d p (M.profile p) atTop (root p ∘ torusPerVolume p P W Y))

theorem ObservationInputs.windows (h : ObservationInputs) : WindowInputs := by
  intro d p hp hd
  obtain ⟨M, hc, ⟨Ω, m, P, W, Y, hP, hs, hb, hl⟩,
    ⟨Ξ, m', Q, V, X, hQ, ht, htor, hr⟩⟩ := h d p hp hd
  exact ⟨M, hc, ⟨Ω, m, P, W, Y, hP, hs, hl, hb.edges hd.dim hp hs⟩,
    ⟨Ξ, m', Q, V, X, hQ, ht, hr, htor.edges hd.dim hp ht⟩⟩

theorem goal_of_observations (h : ObservationInputs) : Goal := goal_of_windows h.windows

theorem r1_of_observations (h : ObservationInputs) : H1 ∧ H2 ∧ H3 := r1_of_windows h.windows

theorem comparison_below_one {d : ℕ} {p : ℝ} {M : CellModel d}
    {Ω Ξ : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {P : Measure Ω} {W : Motion d Ω} {Y : ℕ → Ω → Vec d}
    {Q : Measure Ξ} [IsProbabilityMeasure Q] {V : Motion d Ξ} {X : ℕ → Ξ → Vec d}
    (hp : 0 < p) (hp1 : p < 1) (hd : Allowed d p)
    (hs : BrownianSample P W Y (ballInitial d)) (ht : BrownianSample Q V X (phase d))
    (hb : BallObservations M P W Y) (hq : TorusObservations M Q V X)
    (hl : TowerUpper d p (M.profile p) atTop (root p ∘ ballPerVolume p P W Y))
    (hr : TowerUpper d p (M.profile p) atTop (root p ∘ torusPerVolume p Q V X)) :
    ∃ c : ℝ, 0 < c ∧ Tendsto (ballSeq p P W Y) atTop (𝓝 c) ∧
      Tendsto (torusSeq p Q V X) atTop (𝓝 c) :=
  sublinear_comparison hp hp1 hd hs ht ⟨hl, hb.edges hd.dim hp hs⟩ ⟨hr, hq.edges hd.dim hp ht⟩

end SharpTorus
