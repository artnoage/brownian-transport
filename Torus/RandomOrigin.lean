module

public import Torus.CellEncoding
public import Torus.Compat

@[expose] public section

/-! The cell containing an independent uniform point is a uniform random
origin for the finite torus. This gives invariance before taking limits. -/

namespace SharpTorus
open MeasureTheory ProbabilityTheory Filter OMA.S_arxiv_2307_10325
open scoped ENNReal Topology
noncomputable section

variable {d n : ℕ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}

def atOrigin (n : ℕ) (e : Ω → CellSpace d) (w : Ω × Vec d) : CellSpace d :=
  cellShift (label ((n : ℝ) • w.2)) (repeatField n (e w.1))

theorem measurable_atOrigin {e : Ω → CellSpace d} (he : Measurable e) (n : ℕ) :
    Measurable (atOrigin n e) := by
  have ht : Continuous (Function.uncurry (cellShift (d := d))) :=
    continuous_prod_of_discrete_left.mpr continuous_cellShift
  exact ht.measurable.comp
    ((measurable_label.comp (measurable_snd.const_smul (n : ℝ))).prodMk
      ((measurable_repeatField n).comp (he.comp measurable_fst)))

theorem shifted_label (hn : 0 < n) (x : Vec d) (i : Grid d) :
    let y := x + (n : ℝ)⁻¹ • embedCell i
    label ((n : ℝ) • wrapCube y) =
      i + label ((n : ℝ) • x) + n • (-label y) := by
  intro y
  have hn' : (n : ℝ) ≠ 0 := by positivity
  ext j
  have hy : (n : ℝ) * y j = (n : ℝ) * x j + (i j : ℝ) := by
    simp only [y, Pi.add_apply, Pi.smul_apply, smul_eq_mul, embedCell]
    field_simp
  have he : (n : ℝ) * Int.fract (y j) =
      (n : ℝ) * x j + (i j : ℝ) - (((n : ℤ) * ⌊y j⌋ : ℤ) : ℝ) := by
    rw [Int.fract, mul_sub, hy]
    simp
  simp only [label, wrapCube, Pi.smul_apply, Pi.add_apply, Pi.neg_apply, smul_eq_mul,
    he, Int.floor_sub_intCast, Int.floor_add_intCast]
  rw [nsmul_eq_mul]
  ring

omit [MeasurableSpace Ω] in
theorem atOrigin_shift (hn : 0 < n) (e : Ω → CellSpace d) (w : Ω × Vec d) (i : Grid d) :
    cellShift i (atOrigin n e w) =
      atOrigin n e (w.1, wrapCube (w.2 + (n : ℝ)⁻¹ • embedCell i)) := by
  simp only [atOrigin, cellShift_add, shifted_label hn]
  conv_rhs => rw [← cellShift_add, repeatField_periodic]

def originLaw [IsProbabilityMeasure P] {e : Ω → CellSpace d} (he : Measurable e) (n : ℕ) :
    ProbabilityMeasure (CellSpace d) :=
  ⟨(P.prod (phase d)).map (atOrigin n e),
    SharpTorus.isProbabilityMeasure_map (measurable_atOrigin he n).aemeasurable⟩

theorem originLaw_invariant [IsProbabilityMeasure P] {e : Ω → CellSpace d}
    (he : Measurable e) (hn : 0 < n) :
    ShiftInvariant (originLaw (P := P) he n : Measure (CellSpace d)) := by
  intro i
  have ht : MeasurePreserving (fun x ↦ wrapCube (x + (n : ℝ)⁻¹ • embedCell i))
      (phase d) (phase d) := measurePreserving_wrapCube_add _
  have h := (MeasurePreserving.id P).prod ht
  have hm := (continuous_cellShift i).measurable
  refine ⟨hm, ?_⟩
  change ((P.prod (phase d)).map (atOrigin n e)).map _ = _
  rw [Measure.map_map hm (measurable_atOrigin he n)]
  have heq : cellShift i ∘ atOrigin n e =
      atOrigin n e ∘ Prod.map id (fun x ↦ wrapCube (x + (n : ℝ)⁻¹ • embedCell i)) :=
    funext fun w ↦ atOrigin_shift hn e w i
  rw [heq, ← Measure.map_map (measurable_atOrigin he n) h.measurable, h.map_eq]
  rfl

end
end SharpTorus
