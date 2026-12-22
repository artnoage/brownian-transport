module

public import Torus.Endpoint
public import Torus.Compat

@[expose] public section

/-! Conditional conclusion. The open part is stated in terms of windows at unit
intensity, finite scale merge estimates and the high-power correction. -/

namespace SharpTorus
open MeasureTheory Filter OMA.S_arxiv_2307_10325 OMA.R_arxiv_2307_10325_R1
open scoped Topology

variable {d : ℕ} {p : ℝ} {M : CellModel d} {Ω : Type} [MeasurableSpace Ω]
  {P : Measure Ω} {W : Motion d Ω} {Y : ℕ → Ω → Vec d}

theorem finite_ball_of_windows (hd : Allowed d p) (hS : BrownianSample P W Y (ballInitial d))
    (h : WindowEstimates M p atTop (ballPerVolume p P W Y)) :
    FiniteModel M p atTop (ballSeq p P W Y) := by
  have he : ballPerVolume p P W Y =ᶠ[atTop] ballSeq p P W Y :=
    (eventually_gt_atTop (0 : ℕ)).mono fun _ hn ↦ ball_volume_formula hd.dim hS p hn
  exact (h.congr he).finite_model (.of_forall (ballSeq_nonneg hd P W Y))

theorem finite_torus_of_windows (hd : Allowed d p) (hS : BrownianSample P W Y (phase d))
    (h : WindowEstimates M p atTop (torusPerVolume p P W Y)) :
    FiniteModel M p atTop (torusSeq p P W Y) := by
  have he : torusPerVolume p P W Y =ᶠ[atTop] torusSeq p P W Y :=
    (eventually_gt_atTop (0 : ℝ)).mono fun _ ht ↦ torus_volume_formula hd.dim hS p ht
  exact (h.congr he).finite_model
    ((eventually_ge_atTop (0 : ℝ)).mono (torusSeq_nonneg p P W Y))

/-- The outstanding analytic assertions. Each model needs only one representative
sample space. The conditional correction is automatic below p = 1. -/
def WindowInputs : Prop :=
  ∀ (d : ℕ) (p : ℝ), 0 < p → Allowed d p →
  ∃ M : CellModel d, M.Correction p ∧
    (∃ (Ω : Type) (_m : MeasurableSpace Ω) (P : Measure Ω) (W : Motion d Ω) (Y : ℕ → Ω → Vec d),
      IsProbabilityMeasure P ∧ BrownianSample P W Y (ballInitial d) ∧
      WindowEstimates M p atTop (ballPerVolume p P W Y)) ∧
    (∃ (Ω : Type) (_m : MeasurableSpace Ω) (P : Measure Ω) (W : Motion d Ω) (Y : ℕ → Ω → Vec d),
      IsProbabilityMeasure P ∧ BrownianSample P W Y (phase d) ∧
      WindowEstimates M p atTop (torusPerVolume p P W Y))

theorem WindowInputs.grid (h : WindowInputs) : GridEstimates := by
  intro d p hp hd
  obtain ⟨M, hc, ⟨Ω, m, P, W, Y, hP, hs, hb⟩, ⟨Ξ, m', Q, V, X, hQ, ht, htor⟩⟩ := h d p hp hd
  exact ⟨M, hc, ⟨Ω, m, P, W, Y, hP, hs, finite_ball_of_windows hd hs hb⟩,
    ⟨Ξ, m', Q, V, X, hQ, ht, finite_torus_of_windows hd ht htor⟩⟩

theorem goal_of_windows (h : WindowInputs) : Goal := goal_of_grid_estimates h.grid

theorem r1_of_windows (h : WindowInputs) : H1 ∧ H2 ∧ H3 := r1_of_grid_estimates h.grid

/-- At fixed d,p below one no correction hypothesis is needed. The two samples
may be on entirely different spaces. -/
theorem sublinear_comparison {Ξ : Type} [MeasurableSpace Ξ]
    {Q : Measure Ξ} {V : Motion d Ξ} {X : ℕ → Ξ → Vec d}
    (hp : 0 < p) (hp1 : p < 1) (hd : Allowed d p)
    (hs : BrownianSample P W Y (ballInitial d)) (ht : BrownianSample Q V X (phase d))
    (hb : WindowEstimates M p atTop (ballPerVolume p P W Y))
    (hq : WindowEstimates M p atTop (torusPerVolume p Q V X)) :
    ∃ c : ℝ, 0 < c ∧ Tendsto (ballSeq p P W Y) atTop (𝓝 c) ∧
      Tendsto (torusSeq p Q V X) atTop (𝓝 c) :=
  common_limit_lt_one hp hp1 hd (.of_forall (ballSeq_nonneg hd P W Y))
    ((eventually_ge_atTop (0 : ℝ)).mono (torusSeq_nonneg p Q V X))
    (finite_ball_of_windows hd hs hb) (finite_torus_of_windows hd ht hq)

end SharpTorus
