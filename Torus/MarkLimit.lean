module

public import Torus.FiniteMarks
public import Torus.FieldLimit
public import Torus.WeightedLimit
public import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
public import Torus.Compat

@[expose] public section

/-! Weak limits of the two ends of the observed optimal transport.
The field need only converge along the chosen sequence of side lengths. -/

namespace SharpTorus
open MeasureTheory ProbabilityTheory Filter OMA.S_arxiv_2307_10325
open scoped ENNReal Topology BoundedContinuousFunction
noncomputable section

variable {d : ℕ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {W : Motion d Ω} {Y : ℕ → Ω → Vec d}
  {a : ℕ → ℕ} {R : ProbabilityMeasure (CellSpace d)}

def MarkLimits (h : BrownianSample P W Y (phase d)) (a : ℕ → ℕ)
    (R : ProbabilityMeasure (CellSpace d)) : Prop :=
  ∀ F : (CellSpace d × UnitCell d) →ᵇ ℝ,
    Tendsto (fun n ↦ ∫ x, F x ∂seenUniform P (torusOccupation W Y (gridTime d (a n)))
      (fundamentalCube d) (gridMark h (a n)) (gridTime d (a n))) atTop
      (𝓝 (∫ x, F x ∂(R : Measure (CellSpace d)).prod (cellUniform d))) ∧
    Tendsto (fun n ↦ ∫ x, F x ∂seenTarget P (torusOccupation W Y (gridTime d (a n)))
      (fundamentalCube d) (gridMark h (a n)) (gridTime d (a n))) atTop
      (𝓝 (∫ x, F x ∂(R : Measure (CellSpace d)) ⊗ₘ cellKernel d))

theorem torus_marks_limit (hd : 3 ≤ d) (h : BrownianSample P W Y (phase d))
    (ha : ∀ n, 0 < a n) (ht : Tendsto (torusFieldLaw h ∘ a) atTop (𝓝 R)) :
    MarkLimits h a R := by
  intro F
  constructor
  · let u : ProbabilityMeasure (UnitCell d) := ⟨cellUniform d, inferInstance⟩
    have hu : Tendsto (fun n ↦ (torusFieldLaw h (a n)).prod u) atTop (𝓝 (R.prod u)) :=
      ProbabilityMeasure.continuous_prod.continuousAt.tendsto.comp
        (ht.prodMk_nhds (tendsto_const_nhds (x := u)))
    simp_rw [uniform_gridMark h (ha _)]
    exact ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hu F
  · simp_rw [target_gridMark hd h (ha _)]
    exact weighted_limit_integral ht (fun n ↦ torusFieldLaw_valid h (a n))
      (show fieldBound d ≠ ∞ from ENNReal.ofReal_ne_top)
      (fun n j ↦ torusFieldLaw_second hd h (ha n) j) F

theorem torus_marked_subsequence (hd : 3 ≤ d) (h : BrownianSample P W Y (phase d))
    (ha : ∀ n, 0 < a n) :
    ∃ (R : ProbabilityMeasure (CellSpace d)) (φ : ℕ → ℕ), StrictMono φ ∧
      Tendsto (torusFieldLaw h ∘ (a ∘ φ)) atTop (𝓝 R) ∧ FieldProperties R ∧
      MarkLimits h (a ∘ φ) R := by
  obtain ⟨R, φ, hφ, ht, hR⟩ := torusField_subsequence hd h ha
  exact ⟨R, φ, hφ, ht, hR, torus_marks_limit hd h (fun n ↦ ha (φ n)) ht⟩

theorem grid_observations_of_field (hd : 3 ≤ d) (h : BrownianSample P W Y (phase d))
    (ht : Tendsto (torusFieldLaw h) atTop (𝓝 R))
    (hs : ShiftInvariant (R : Measure (CellSpace d))) (hn : NonLebesgue (R : Measure (CellSpace d))) :
    GridObservations (compactModel R hs hn) P W Y := by
  let b := fun i : ℕ ↦ max 1 i
  have he : b =ᶠ[atTop] id := (eventually_ge_atTop (1 : ℕ)).mono fun _ hi ↦ max_eq_right hi
  have hb : ∀ i, 0 < b i := fun i ↦ le_max_left 1 i
  have hu : Tendsto (torusFieldLaw h ∘ b) atTop (𝓝 R) :=
    ht.comp (tendsto_id.congr' he.symm)
  have hR := torusField_limit hd h hb hu
  have hm := torus_marks_limit hd h hb hu
  refine ⟨place, fun n ω ↦ repeatField n (torusField h n ω), measurable_place,
    fun _ hu ↦ place_val hu, .of_forall fun n ↦ ⟨(measurable_repeatField n).comp
      (measurable_torusField h n), fun ω z ↦ repeatField_periodic n (torusField h n ω) z⟩,
    hR.target, ?_, ?_⟩
  · intro F
    apply (hm F).1.congr'
    filter_upwards [he] with n hen
    rw [hen]
    rfl
  · intro F
    apply (hm F).2.congr'
    filter_upwards [he] with n hen
    rw [hen]
    rfl

end
end SharpTorus
