module

public import Torus.Environment
public import Torus.Tower
public import Torus.Brownian
public import Torus.Compat

@[expose] public section

/-! Conditional bridge from one representative of each occupation law to the public
problem on arbitrary probability spaces. The outstanding finite-volume assertions are
kept separate from the checked compactness, repair and transfer arguments. -/

namespace SharpTorus
open MeasureTheory ProbabilityTheory Filter OMA.S_arxiv_2307_10325 OMA.R_arxiv_2307_10325_R1
open scoped ENNReal Topology
noncomputable section

variable {d : ℕ} {p : ℝ} {M : CellModel d} {ι : Type*} {l : Filter ι} {f : ι → ℝ}

/-- The two facts to prove about finite models at each d,p. -/
structure FiniteModel (M : CellModel d) (p : ℝ) (l : Filter ι) (f : ι → ℝ) : Prop where
  levels : TowerUpper d p (M.profile p) l (root p ∘ f)
  edges : ∀ b : ℝ, (∀ a : ℝ, b < a → ∃ᶠ i in l, root p (f i) < a) → M.Approximants p b

theorem FiniteModel.compactness (h : FiniteModel M p l f) (hp : 0 < p) (hc : M.Correction p) :
    CompactnessInput d p (M.profile p) l (root p ∘ f) :=
  fun b hb ↦ (h.edges b hb).limit hp hc

theorem FiniteModel.bounds [l.NeBot] (h : FiniteModel M p l f) (hp : 0 < p)
    (hd : Allowed d p) (hc : M.Correction p) : CubeBounds (M.profile p) := by
  have he := h.compactness hp hc
  exact profile_bounds_of_model hp hd (M.profile_nonneg p)
    (bounded_of_tower hp hd h.levels he) (h.levels.merge hp hd) he

theorem FiniteModel.converges [l.NeBot] (h : FiniteModel M p l f) (hp : 0 < p)
    (hd : Allowed d p) (hc : M.Correction p) (hf : ∀ᶠ i in l, 0 ≤ f i) :
    Tendsto f l (𝓝 ((limsup (M.profile p) atTop) ^ max 1 p)) :=
  cost_convergence hp hd (h.bounds hp hd hc) hf (h.levels.merge hp hd)
    ((h.compactness hp hc).extraction hp hd)

/-- Any two nonnegative sequences satisfying the cell estimates for the same
environment tend to the same strictly positive limit when p is below one. -/
theorem common_limit_lt_one {ι' : Type*} {l' : Filter ι'} [l.NeBot] [l'.NeBot]
    {g : ι' → ℝ} (hp : 0 < p) (hp1 : p < 1) (hd : Allowed d p)
    (hf : ∀ᶠ i in l, 0 ≤ f i) (hg : ∀ᶠ i in l', 0 ≤ g i)
    (h : FiniteModel M p l f) (h' : FiniteModel M p l' g) :
    ∃ c : ℝ, 0 < c ∧ Tendsto f l (𝓝 c) ∧ Tendsto g l' (𝓝 c) := by
  have hc := M.correction_of_lt_one hp1
  exact ⟨_, Real.rpow_pos_of_pos (h.bounds hp hd hc).pos _, h.converges hp hd hc hf,
    h'.converges hp hd hc hg⟩

/-- It suffices to supply one ball and one torus representative. Neither convergence
of the original sequences nor the value or positivity of a constant is an input. -/
def BallData (M : CellModel d) (p : ℝ) : Prop :=
  ∃ (Ω : Type) (_m : MeasurableSpace Ω) (P : Measure Ω) (W : Motion d Ω) (Y : ℕ → Ω → Vec d),
    IsProbabilityMeasure P ∧ BrownianSample P W Y (ballInitial d) ∧
    (∀ n, AEStronglyMeasurable (uniformCost p euclid (unitBall d))
      (P.map (ballOccupation W Y n))) ∧ FiniteModel M p atTop (ballSeq p P W Y)

def TorusData (M : CellModel d) (p : ℝ) : Prop :=
  ∃ (Ω : Type) (_m : MeasurableSpace Ω) (P : Measure Ω) (W : Motion d Ω) (Y : ℕ → Ω → Vec d),
    IsProbabilityMeasure P ∧ BrownianSample P W Y (phase d) ∧
    (∀ T, AEStronglyMeasurable (uniformCost p flatDistance (fundamentalCube d))
      (P.map (torusOccupation W Y T))) ∧ FiniteModel M p atTop (torusSeq p P W Y)

theorem estimates_of_cells (hp : 0 < p) (hd : Allowed d p) (hc : M.Correction p)
    (hb : BallData M p) (ht : TorusData M p) : ModelEstimates d p (M.profile p) := by
  obtain ⟨Ω, _, P, W, Y, _, hs, hm, hf⟩ := hb
  obtain ⟨Ω', _, P', W', Y', _, hs', hm', hf'⟩ := ht
  refine ⟨hf.bounds hp hd hc, ?_, ?_⟩
  · intro Ξ _ Q _ V X h
    have he : ballSeq p P W Y = ballSeq p Q V X := by
      funext n
      unfold ballSeq
      exact congrArg (· / _) (brownianSample_integral_ballOccupation_eq hs h n (hm n))
    rw [← he]
    exact ⟨hf.levels.merge hp hd, (hf.compactness hp hc).extraction hp hd⟩
  · intro Ξ _ Q _ V X h
    have he : torusSeq p P' W' Y' = torusSeq p Q V X := by
      funext T
      unfold torusSeq
      exact congrArg (· / _) (brownianSample_integral_torusOccupation_eq hs' h T (hm' T))
    rw [← he]
    exact ⟨hf'.levels.merge hp hd, (hf'.compactness hp hc).extraction hp hd⟩

/-- The outstanding model-specific proof obligations. -/
def CellInputs : Prop :=
  ∀ (d : ℕ) (p : ℝ), 0 < p → Allowed d p →
    ∃ M : CellModel d, M.Correction p ∧ BallData M p ∧ TorusData M p

theorem CellInputs.estimates (h : CellInputs) : FiniteScaleInputs := by
  intro d p hp hd
  obtain ⟨M, hc, hb, ht⟩ := h d p hp hd
  exact ⟨_, estimates_of_cells hp hd hc hb ht⟩

theorem goal_of_cell_inputs (h : CellInputs) : Goal := goal_of_estimates h.estimates

theorem r1_of_cell_inputs (h : CellInputs) : H1 ∧ H2 ∧ H3 :=
  ⟨h1_of_estimates h.estimates, h2_of_estimates h.estimates, h3_of_estimates h.estimates⟩

end
end SharpTorus
