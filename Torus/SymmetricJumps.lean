module

public import Torus.MirrorRows
public import Torus.Compat

@[expose] public section

/-! Symmetrization at the level of marked rows produces an exactly
symmetric displacement law on Euclidean space. -/

namespace SharpTorus
open MeasureTheory ProbabilityTheory Filter OMA.S_arxiv_2307_10325
open scoped ENNReal NNReal Topology
noncomputable section

variable {d : ℕ} {R : ProbabilityMeasure (CellSpace d)} {κ : CellRows d}

def fieldJumps (R : ProbabilityMeasure (CellSpace d)) (κ : CellRows d) [IsMarkovKernel κ] :=
  jumpLaw (R : Measure (CellSpace d)) κ Subtype.val

def symmRows (κ : CellRows d) := midRows κ (mirrorRows κ)

instance symmRows_isMarkovKernel (κ : CellRows d) [IsMarkovKernel κ] : IsMarkovKernel (symmRows κ) :=
  inferInstanceAs (IsMarkovKernel (midRows κ (mirrorRows κ)))

theorem symmRows_balance (u : CommonField R) (hd : 3 ≤ d)
    (h : RowBalance (R : Measure (CellSpace d)) cellShift (cellUniform d) (cellKernel d) κ) :
    RowBalance (R : Measure (CellSpace d)) cellShift (cellUniform d) (cellKernel d) (symmRows κ) :=
  h.mid (mirror_balance u hd h)

variable [IsMarkovKernel κ]

theorem fieldJumps_apply (R : ProbabilityMeasure (CellSpace d))
    (κ : CellRows d) [IsMarkovKernel κ] {s : Set (Vec d)} (hs : MeasurableSet s) :
    fieldJumps R κ s = ∫⁻ e, κ e (jump Subtype.val ⁻¹' s) ∂(R : Measure (CellSpace d)) := by
  have hj : Measurable (fun x : CellSpace d × CellEdge d ↦ jump Subtype.val x.2) :=
    (measurable_jump measurable_subtype_coe).comp measurable_snd
  rw [fieldJumps,jumpLaw,Measure.map_apply hj hs,Measure.compProd_apply (hj hs)]
  rfl

theorem fieldJumps_mid (R : ProbabilityMeasure (CellSpace d))
    (κ η : CellRows d) [IsMarkovKernel κ] [IsMarkovKernel η] :
    fieldJumps R (midRows κ η) = halfSum (fieldJumps R κ) (fieldJumps R η) := by
  ext s hs
  have hj : Measurable (jump (d := d) (Subtype.val : UnitCell d → Vec d)) :=
    measurable_jump measurable_subtype_coe
  rw [halfSum_apply,fieldJumps_apply _ _ hs,fieldJumps_apply _ _ hs,fieldJumps_apply _ _ hs]
  simp only [midRows_apply,halfSum_apply]
  have hm : Measurable (fun e ↦ (2 : ℝ≥0∞)⁻¹ * κ e (jump Subtype.val ⁻¹' s)) :=
    measurable_const.mul (κ.measurable_coe (hj hs))
  rw [lintegral_add_left hm,
    lintegral_const_mul _ (κ.measurable_coe (hj hs)),lintegral_const_mul _ (η.measurable_coe (hj hs))]

theorem fieldJumps_mirror (u : CommonField R) (hd : 3 ≤ d)
    (κ : CellRows d) [IsMarkovKernel κ] :
    fieldJumps R (mirrorRows κ) = (fieldJumps R κ).map Neg.neg := by
  ext s hs
  have hj : Measurable (jump (d := d) (Subtype.val : UnitCell d → Vec d)) :=
    measurable_jump measurable_subtype_coe
  have h := u.reflection hd
  rw [fieldJumps_apply _ _ hs,Measure.map_apply measurable_neg hs,
    fieldJumps_apply _ _ (measurable_neg hs)]
  have he : mirrorEdge ⁻¹' (jump Subtype.val ⁻¹' s) = jump Subtype.val ⁻¹' (Neg.neg ⁻¹' s) := by
    ext x
    simp [mirrorEdge_jump]
  simp_rw [mirrorRows_apply,Measure.map_apply measurable_mirrorEdge (hj hs), he]
  rw [← lintegral_map (κ.measurable_coe (hj (measurable_neg hs))) h.measurable,h.map_eq]

theorem fieldJumps_symm (u : CommonField R) (hd : 3 ≤ d)
    (κ : CellRows d) [IsMarkovKernel κ] :
    fieldJumps R (symmRows κ) = halfSum (fieldJumps R κ) ((fieldJumps R κ).map Neg.neg) := by
  exact (fieldJumps_mid R κ (mirrorRows κ)).trans (congrArg (halfSum (fieldJumps R κ))
    (fieldJumps_mirror u hd κ))

theorem fieldJumps_symmetric (u : CommonField R) (hd : 3 ≤ d)
    (κ : CellRows d) [IsMarkovKernel κ] :
    (fieldJumps R (symmRows κ)).map Neg.neg = fieldJumps R (symmRows κ) := by
  rw [fieldJumps_symm u hd,halfSum_map _ _ measurable_neg,
    Measure.map_map measurable_neg measurable_neg,show Neg.neg ∘ (Neg.neg : Vec d → Vec d) = id by
      funext x; simp,Measure.map_id,halfSum,halfSum,add_comm]

end
end SharpTorus
