module

public import Torus.BoundaryLimit
public import Torus.Compat

@[expose] public section

/-! The only input here is cancellation of finite lists of explicit cutoff differences. -/

namespace SharpTorus
open MeasureTheory ProbabilityTheory Filter OMA.S_arxiv_2307_10325
open scoped ENNReal NNReal Topology ContDiff
noncomputable section

variable {d : ℕ} {R : ProbabilityMeasure (CellSpace d)} {p : ℝ} {κ : CellRows d}

theorem CommonField.cutPlan (u : CommonField R) [IsMarkovKernel κ]
    (hb : RowBalance (R : Measure (CellSpace d)) cellShift (cellUniform d) (cellKernel d) κ)
    (hi : Integrable (edgeCost Subtype.val p) ((R : Measure (CellSpace d)) ⊗ₘ κ)) :
    CutPlan R p (glued Subtype.val cellShift κ) (fieldJumps R κ) ∧
    planEnergy (fieldJumps R κ) p =
      ∫ x, edgeCost Subtype.val p x ∂((R : Measure (CellSpace d)) ⊗ₘ κ) := by
  have hj : Measurable (fun x : CellSpace d × CellEdge d ↦ jump Subtype.val x.2) :=
    (measurable_jump measurable_subtype_coe).comp measurable_snd
  have hg : Measurable (fun z : Vec d ↦ euclideanNorm z ^ p) :=
    continuous_euclideanNorm.measurable.pow_const _
  exact ⟨⟨measurable_glued u.model.locate.measurable (fun i ↦ (u.model.shift i).measurable),
      CellModel.marginals (M := u.model) hb,
      stationary_glued u.model.locate.measurable u.model.shift,
      (integrable_map_measure hg.aestronglyMeasurable hj.aemeasurable).mpr hi⟩,
    integral_map hj.aemeasurable hg.aestronglyMeasurable⟩

def SymmetricCancellation (R : ProbabilityMeasure (CellSpace d)) (p : ℝ) : Prop :=
  ∀ (κ : CellRows d) [IsMarkovKernel κ],
    RowBalance (R : Measure (CellSpace d)) cellShift (cellUniform d) (cellKernel d) κ →
    Integrable (edgeCost Subtype.val p) ((R : Measure (CellSpace d)) ⊗ₘ κ) →
    (fieldJumps R κ).map Neg.neg = fieldJumps R κ →
    CancellingCuts R p (glued Subtype.val cellShift κ)

theorem CommonField.correction_of_cancellation (u : CommonField R)
    (hd : 5 ≤ d) (hp : 1 ≤ p) (h : SymmetricCancellation R p) :
    u.SymmetricCorrection p := by
  intro κ hκ hb hi hj
  obtain ⟨hc,he⟩ := u.cutPlan hb hi
  rw [← he]
  exact hc.smooth_of_cancel u hd hp (h κ hb hi hj)

end
end SharpTorus
