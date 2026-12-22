module

public import Torus.SymmetricJumps
public import Torus.Higher
public import Torus.Compat

@[expose] public section

/-! A stationary competitor with an exactly symmetric jump law and
exactly the same expected p-th power cost. -/

namespace SharpTorus
open MeasureTheory ProbabilityTheory Filter OMA.S_arxiv_2307_10325 OMA.R_arxiv_2307_10325_R1
open scoped ENNReal NNReal Topology
noncomputable section

variable {d : ℕ} {R : ProbabilityMeasure (CellSpace d)} {κ : CellRows d} {p : ℝ}

theorem even_halfSum_integral {μ : Measure (Vec d)} {g : Vec d → ℝ}
    (hm : Measurable g) (hg : Integrable g μ) (he : ∀ z, g (-z) = g z) :
    Integrable g (halfSum μ (μ.map Neg.neg)) ∧
      (∫ z, g z ∂halfSum μ (μ.map Neg.neg)) = ∫ z, g z ∂μ := by
  have hn : Integrable g (μ.map Neg.neg) := by
    rw [integrable_map_measure hm.aestronglyMeasurable measurable_neg.aemeasurable]
    simpa only [Function.comp_def,he] using hg
  have h₂ : (2 : ℝ≥0∞)⁻¹ ≠ ∞ := by simp
  refine ⟨(hg.smul_measure h₂).add_measure (hn.smul_measure h₂),?_⟩
  rw [halfSum,integral_add_measure (hg.smul_measure h₂) (hn.smul_measure h₂),
    integral_smul_measure,integral_smul_measure,integral_map measurable_neg.aemeasurable
      hm.aestronglyMeasurable]
  simp only [he,smul_eq_mul,← add_mul,← ENNReal.toReal_add h₂ h₂,ENNReal.inv_two_add_inv_two,
    ENNReal.toReal_one,one_mul]

theorem symmRows_energy (u : CommonField R) (hd : 3 ≤ d) [IsMarkovKernel κ]
    (hi : Integrable (edgeCost Subtype.val p) ((R : Measure (CellSpace d)) ⊗ₘ κ)) :
    Integrable (edgeCost Subtype.val p) ((R : Measure (CellSpace d)) ⊗ₘ symmRows κ) ∧
      (∫ x, edgeCost Subtype.val p x ∂((R : Measure (CellSpace d)) ⊗ₘ symmRows κ)) =
        ∫ x, edgeCost Subtype.val p x ∂((R : Measure (CellSpace d)) ⊗ₘ κ) := by
  let g := fun z : Vec d ↦ euclideanNorm z ^ p
  let j := fun x : CellSpace d × CellEdge d ↦ jump Subtype.val x.2
  have hj : Measurable j := (measurable_jump measurable_subtype_coe).comp measurable_snd
  have hm : Measurable g := continuous_euclideanNorm.measurable.pow_const _
  have hg : Integrable g (fieldJumps R κ) :=
    (integrable_map_measure hm.aestronglyMeasurable hj.aemeasurable).mpr hi
  have hf := even_halfSum_integral hm hg (fun z ↦ by simp only [g,euclideanNorm_neg])
  rw [← fieldJumps_symm u hd] at hf
  have hl (η : CellRows d) [IsMarkovKernel η] :
      (∫ z, g z ∂fieldJumps R η) =
        ∫ x, edgeCost Subtype.val p x ∂((R : Measure (CellSpace d)) ⊗ₘ η) :=
    integral_map hj.aemeasurable hm.aestronglyMeasurable
  exact ⟨(integrable_map_measure hm.aestronglyMeasurable hj.aemeasurable).mp hf.1,
    (hl _).symm.trans (hf.2.trans (hl _))⟩

def CommonField.SymmetricCorrection (u : CommonField R) (p : ℝ) : Prop :=
  ∀ (κ : CellRows d) [IsMarkovKernel κ],
    RowBalance (R : Measure (CellSpace d)) cellShift (cellUniform d) (cellKernel d) κ →
    Integrable (edgeCost Subtype.val p) ((R : Measure (CellSpace d)) ⊗ₘ κ) →
    (fieldJumps R κ).map Neg.neg = fieldJumps R κ →
    SmoothRepair (u.model.profile p)
      (root p (∫ x, edgeCost Subtype.val p x ∂((R : Measure (CellSpace d)) ⊗ₘ κ)))

theorem CommonField.correction_of_symmetric (u : CommonField R) (hd : 3 ≤ d)
    (h : u.SymmetricCorrection p) : u.model.Correction p := by
  intro _ κ hκ hb hi
  let η : CellRows d := κ
  have : IsMarkovKernel η := hκ
  obtain ⟨hg,he⟩ := symmRows_energy u hd (κ := η) (p := p) hi
  have hc := h (symmRows η) (symmRows_balance u hd hb) hg (fieldJumps_symmetric u hd η)
  rw [he] at hc
  exact hc

end
end SharpTorus
