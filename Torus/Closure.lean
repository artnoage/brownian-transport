module

public import Torus.StationaryMass
public import Torus.Assembly
public import Torus.Compat

@[expose] public section

/-! Reduction from weak limits with finite energy. In the concave range the stationary
repair is discharged in Lean. In the convex range the source correction is still needed. -/

namespace SharpTorus
open MeasureTheory Filter OMA.S_arxiv_2307_10325
open scoped ENNReal Topology

variable {d : ℕ} {p b : ℝ} {G : ℝ → ℝ} {ι : Type*} {l : Filter ι} {f : ι → ℝ}

/-- The stationary law is allowed to live on a new probability space. Its cost need only
be bounded by the chosen threshold, since mass at large displacements may lose energy. -/
def LimitingPlan (d : ℕ) (p : ℝ) (G : ℝ → ℝ) (b : ℝ) : Prop :=
  ∃ (E : Type) (_m : MeasurableSpace E) (P : Measure E)
    (π : E → Measure (Vec d × Vec d)) (ρ : Measure (Vec d)),
    IsProbabilityMeasure P ∧ IsProbabilityMeasure ρ ∧ Measurable π ∧ StationaryMean P π ρ ∧
    (∀ᵐ ω ∂P, (π ω).snd = volume) ∧ (¬ ∀ᵐ ω ∂P, (π ω).fst = volume) ∧
    Integrable (fun z ↦ euclideanNorm z ^ p) ρ ∧
    (∀ R : ℝ, 0 < R → G R = root p (cubeMean p P π R)) ∧
    root p (∫ z, euclideanNorm z ^ p ∂ρ) ≤ b ∧
    (1 ≤ p → SmoothRepair G (root p (∫ z, euclideanNorm z ^ p ∂ρ)))

theorem LimitingPlan.positive (h : LimitingPlan d p G b) (hp : 0 < p) : 0 < b := by
  obtain ⟨_, _, _, _, _, _, _, hπ, hm, hs, hn, hi, _, hb, _⟩ := h
  exact lt_of_lt_of_le (Real.rpow_pos_of_pos (hm.energy_pos hπ hp hi hs hn) _) hb

/-- Only need a limiting competitor when the costs can come arbitrarily close to b from above. -/
def CompactnessInput (d : ℕ) (p : ℝ) (G : ℝ → ℝ) (l : Filter ι) (f : ι → ℝ) : Prop :=
  ∀ b : ℝ, (∀ a : ℝ, b < a → ∃ᶠ i in l, f i < a) → LimitingPlan d p G b

theorem CompactnessInput.extraction (h : CompactnessInput d p G l f)
    (hp : 0 < p) (hd : Allowed d p) : ExtractionBound p G l f := by
  intro b hfreq
  obtain ⟨E, m, P, π, ρ, _, hρ, hπ, hm, hs, _, hi, hg, hb, hsm⟩ :=
    h b (fun _ ha ↦ hfreq.mono fun _ hx ↦ hx.trans_lt ha)
  refine ⟨_, hb, ?_⟩
  rcases lt_or_ge p 1 with hp1 | hp1
  · left
    refine ⟨hp1, ?_⟩
    obtain ⟨η, A, hprob, he, hrepair⟩ :=
      hm.cube_lower hπ (le_trans (by decide : 1 ≤ 3) hd.dim) hp hp1 hi hs
    refine ⟨η, A, hprob, he, ?_⟩
    filter_upwards [hrepair, eventually_gt_atTop (0 : ℝ)] with R hR hr
    rw [hg _ hr]
    simpa only [root, max_eq_left hp1.le, inv_one, Real.rpow_one] using hR
  · exact Or.inr ⟨hp1, hsm hp1⟩

/-- If the profile had limsup at most zero, merging would force the model costs down to
zero. Extracting at threshold zero then contradicts the nontriviality of the limiting law. -/
theorem profile_bounds_of_model [l.NeBot] (hp : 0 < p) (hd : Allowed d p)
    (hn : ∀ R, 0 ≤ G R) (hb : IsBoundedUnder (· ≤ ·) atTop G)
    (hu : MergeBound d p G l f) (hl : CompactnessInput d p G l f) : CubeBounds G := by
  have hc : 0 < limsup G atTop := by
    by_contra! h
    have hex := hl 0 (fun _ ha ↦ (hu.upper_of_bounded hp hd hb (h.trans_lt ha)).frequently)
    exact (lt_irrefl 0) (hex.positive hp)
  obtain ⟨a, ha, ha'⟩ := exists_between hc
  exact ⟨hn, hb, a, ha, ((le_limsup_iff (isCoboundedUnder_le_of_le atTop hn) hb).mp
    le_rfl a ha').mono fun _ hx ↦ hx.le⟩

/-- These inputs concern a common cube profile, finite-domain upper estimates and
subsequential limits. Neither a positive constant nor a model convergence is a field. -/
structure ModelInputs (d : ℕ) (p : ℝ) (G : ℝ → ℝ) : Prop where
  nonneg : ∀ R, 0 ≤ G R
  bounded : IsBoundedUnder (· ≤ ·) atTop G
  ball : ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : Motion d Ω) (Y : ℕ → Ω → Vec d), BrownianSample P W Y (ballInitial d) →
      MergeBound d p G atTop (root p ∘ ballSeq p P W Y) ∧
      CompactnessInput d p G atTop (root p ∘ ballSeq p P W Y)
  torus : ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : Motion d Ω) (Y : ℕ → Ω → Vec d),
    BrownianSample P W Y (volume.restrict (fundamentalCube d)) →
      MergeBound d p G atTop (root p ∘ torusSeq p P W Y) ∧
      CompactnessInput d p G atTop (root p ∘ torusSeq p P W Y)

/-- This is the current frontier. -/
def BrownianInputs : Prop :=
  ∀ (d : ℕ) (p : ℝ), 0 < p → Allowed d p → ∃ G : ℝ → ℝ, ModelInputs d p G

theorem ModelInputs.estimates (h : ModelInputs d p G) (hp : 0 < p) (hd : Allowed d p)
    (hc : CubeBounds G) : ModelEstimates d p G := by
  refine ⟨hc, ?_, ?_⟩
  · intro Ω _ P _ W Y hs
    obtain ⟨hu, hl⟩ := h.ball Ω P W Y hs
    exact ⟨hu, hl.extraction hp hd⟩
  · intro Ω _ P _ W Y hs
    obtain ⟨hu, hl⟩ := h.torus Ω P W Y hs
    exact ⟨hu, hl.extraction hp hd⟩

/-- If no ball sample exists the original universal statement is vacuous. In every
inhabited case positivity is deduced before choosing the common constant. -/
theorem goal_of_brownian_inputs (inputs : BrownianInputs) : Goal := by
  intro d p hp hd
  obtain ⟨G, h⟩ := inputs d p hp hd
  by_cases hc : CubeBounds G
  · have he := h.estimates hp hd hc
    refine ⟨_, Real.rpow_pos_of_pos hc.pos (max 1 p), ?_⟩
    intro Ω _ P _ W₁ W₂ Y₁ Y₂ h₁ h₂
    exact ⟨he.ball_limit hp hd P W₁ Y₁ h₁, he.torus_limit hp hd P W₂ Y₂ h₂⟩
  · refine ⟨1, zero_lt_one, ?_⟩
    intro Ω _ P _ W₁ W₂ Y₁ Y₂ h₁ _
    obtain ⟨hu, hl⟩ := h.ball Ω P W₁ Y₁ h₁
    exact (hc (profile_bounds_of_model hp hd h.nonneg h.bounded hu hl)).elim

end SharpTorus
