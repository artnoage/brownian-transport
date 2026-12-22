module

public import Torus.MarkLimit
public import Torus.Compat

@[expose] public section

/-! Extract a stationary transport from an actual joint subsequential
limit of the torus field and the cost. No infinite-volume optimizer
or convergence of optimal plans is assumed. -/

namespace SharpTorus
open MeasureTheory ProbabilityTheory Filter OMA.S_arxiv_2307_10325
open scoped ENNReal Topology BoundedContinuousFunction
noncomputable section

variable {d : ℕ} {p b : ℝ} {M : CellModel d}

theorem approximants_of_recorded {A B : ℕ → Measure (M.E × M.K)} {f : ℕ → ℝ}
    (ht : EndpointTests M atTop A B) (hr : ∀ i, Recorded M p (A i) (B i) (f i))
    (hb : 0 ≤ b) (hf : Tendsto f atTop (𝓝 (b ^ max 1 p))) :
    M.Approximants p b := by
  unfold Recorded at hr
  choose θ hθ using hr
  refine ⟨hb, θ, ⟨M.P.prod M.u, inferInstance⟩, ⟨M.P ⊗ₘ M.ν, ht.intensity⟩, f,
    rfl, rfl, ?_, ?_, hf, fun i ↦ (hθ i).2.2.1, fun i ↦ (hθ i).2.2.2⟩
  · apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
    intro F
    exact (ht.source F).congr fun i ↦ by
      simp only [ProbabilityMeasure.toMeasure_map, (hθ i).1]
  · apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
    intro F
    exact (ht.target F).congr fun i ↦ by
      simp only [ProbabilityMeasure.toMeasure_map, (hθ i).2.1]

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {W : Motion d Ω} {Y : ℕ → Ω → Vec d}
  {a : ℕ → ℕ} {R : ProbabilityMeasure (CellSpace d)}

theorem gridTime_one {n : ℕ} (hn : 0 < n) : 1 ≤ gridTime d n :=
  one_le_pow₀ (by exact_mod_cast (show 1 ≤ n from hn))

def gridCost (p : ℝ) (P : Measure Ω) (W : Motion d Ω) (Y : ℕ → Ω → Vec d) (n : ℕ) :=
  torusSeq p P W Y (gridTime d n)

theorem gridCost_nonneg (p : ℝ) (P : Measure Ω) (W : Motion d Ω)
    (Y : ℕ → Ω → Vec d) (n : ℕ) : 0 ≤ gridCost p P W Y n :=
  torusSeq_nonneg _ _ _ _ _ (pow_nonneg (Nat.cast_nonneg n) _)

theorem grid_approximants (hd : 3 ≤ d) (hp : 0 < p) (h : BrownianSample P W Y (phase d))
    (ha : ∀ n, 0 < a n) (ht : Tendsto (torusFieldLaw h ∘ a) atTop (𝓝 R))
    (hb : 0 ≤ b) (hf : Tendsto (gridCost p P W Y ∘ a) atTop (𝓝 (b ^ max 1 p)))
    (hs : ShiftInvariant (R : Measure (CellSpace d)))
    (hn : NonLebesgue (R : Measure (CellSpace d))) :
    (compactModel (d := d) (R : Measure (CellSpace d)) hs hn).Approximants p b := by
  let L := compactModel (d := d) (R : Measure (CellSpace d)) hs hn
  have hR := torusField_limit hd h ha ht
  have hm := torus_marks_limit hd h ha ht
  let A (i : ℕ) := seenUniform P (torusOccupation W Y (gridTime d (a i))) (fundamentalCube d)
    (gridMark h (a i)) (gridTime d (a i))
  let B (i : ℕ) := seenTarget P (torusOccupation W Y (gridTime d (a i))) (fundamentalCube d)
    (gridMark h (a i)) (gridTime d (a i))
  have he : EndpointTests L atTop A B :=
    ⟨hR.target, fun F ↦ (hm F).1, fun F ↦ (hm F).2⟩
  refine approximants_of_recorded he ?_ hb hf
  intro i
  let e (ω : Ω) := repeatField (a i) (torusField h (a i) ω)
  have he' : Measurable e := (measurable_repeatField _).comp (measurable_torusField h _)
  have hper : CellPeriodic L (meshCount d (gridTime d (a i))) e := by
    rw [meshCount_gridTime hd]
    exact fun ω z ↦ repeatField_periodic (a i) (torusField h (a i) ω) z
  have hr := torus_recorded (M := L) (k := place) hd hp h (gridTime_one (ha i)) he'
    measurable_place (fun _ hx ↦ place_val hx) hper
  rw [meshCount_gridTime hd] at hr
  exact hr

theorem grid_limiting_plan (hd : 3 ≤ d) (hp : 0 < p) (hp' : p < 1)
    (h : BrownianSample P W Y (phase d)) (ha : ∀ n, 0 < a n)
    (ht : Tendsto (torusFieldLaw h ∘ a) atTop (𝓝 R))
    (hf : Tendsto (gridCost p P W Y ∘ a) atTop (𝓝 b))
    (hs : ShiftInvariant (R : Measure (CellSpace d)))
    (hn : NonLebesgue (R : Measure (CellSpace d))) :
    LimitingPlan d p ((compactModel (d := d) (R : Measure (CellSpace d)) hs hn).profile p) b := by
  have hb : 0 ≤ b := ge_of_tendsto hf (.of_forall fun i ↦ gridCost_nonneg p P W Y (a i))
  have hf' : Tendsto (gridCost p P W Y ∘ a) atTop (𝓝 (b ^ max 1 p)) := by
    rwa [max_eq_left hp'.le, Real.rpow_one]
  exact (grid_approximants hd hp h ha ht hb hf' hs hn).limit hp
    ((compactModel (d := d) (R : Measure (CellSpace d)) hs hn).correction_of_lt_one hp')

end
end SharpTorus
