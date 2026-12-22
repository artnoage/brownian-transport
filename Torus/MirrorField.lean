module

public import Torus.ReflectCell
public import Torus.Compat

@[expose] public section

/-! Reflection of an encoded field preserves the offset law and reverses
the shift action. -/

namespace SharpTorus
open MeasureTheory ProbabilityTheory Filter OMA.S_arxiv_2307_10325
open scoped ENNReal NNReal Topology
noncomputable section

variable {d n : ℕ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  {W : Motion d Ω} {Y : ℕ → Ω → Vec d}

theorem cellPart_neg {μ : Measure (Vec d)} (hμ : ∀ᵐ x ∂μ, x ∈ interiorSites d) (i : Grid d) :
    cellPart (μ.map Neg.neg) i = (cellPart μ (-i-1)).map mirrorOffset := by
  have he : Neg.neg ⁻¹' box (embedCell i) 1 =ᵐ[μ] box (embedCell (-i-1)) 1 := by
    filter_upwards [hμ] with x hx
    change -x ∈ box (embedCell i) 1 ↔ x ∈ box (embedCell (-i-1)) 1
    rw [grid_partition,grid_partition]
    change label (-x) = i ↔ label x = -i-1
    rw [(mirror_site hx).1]
    constructor
    · intro h
      rw [← h]
      abel
    · intro h
      rw [h]
      abel
  rw [cellPart,cellPart, Measure.restrict_map measurable_neg (box_measurable _ _),
    Measure.restrict_congr_set he, Measure.map_map (measurable_place.comp measurable_frac)
      measurable_neg,Measure.map_map continuous_mirrorOffset.measurable
      (measurable_place.comp measurable_frac)]
  exact Measure.map_congr ((ae_restrict_of_ae hμ).mono fun _ hx ↦ (mirror_site hx).2)

theorem mirrorOffset_uniform (d : ℕ) :
    (cellUniform d).map mirrorOffset = cellUniform d := by
  have h := cellPart_neg (volume_interiorSites d) 0
  rw [Measure.map_neg_eq_self,cellPart_volume,cellPart_volume] at h
  exact h.symm

def mirrorField (e : CellSpace d) : CellSpace d :=
  fun i ↦ testCode ((decodeCell (e (-i))).map mirrorOffset)

theorem measurable_mirrorField : Measurable (mirrorField (d := d)) :=
  Measurable.of_eval fun i ↦ measurable_testCode.comp
    ((Measure.measurable_map _ continuous_mirrorOffset.measurable).comp
      (measurable_decodeCell.comp (measurable_pi_apply (-i))))

theorem mirrorField_shift (i : Grid d) (e : CellSpace d) :
    mirrorField (cellShift i e) = cellShift (-i) (mirrorField e) := by
  funext j
  simp only [mirrorField,cellShift,neg_add,neg_neg]

theorem mirrorField_kernel (e : CellSpace d) :
    cellKernel d (mirrorField e) = (cellKernel d e).map mirrorOffset := by
  change decodeCell (testCode ((decodeCell (e (-0))).map mirrorOffset)) =
    (decodeCell (e 0)).map mirrorOffset
  rw [neg_zero,decodeCell_code]

theorem mirrorField_encode {μ : Measure (Vec d)} [IsFiniteMeasure μ]
    (hμ : ∀ᵐ x ∂μ, x ∈ interiorSites d) :
    encodeField (μ.map Neg.neg) = cellShift 1 (mirrorField (encodeField μ)) := by
  funext i
  simp only [encodeField,cellShift,mirrorField,cellPart_neg hμ,decodeCell_code,
    neg_add,sub_eq_add_neg]

theorem mirror_ballField (hd : 3 ≤ d) (h : BrownianSample P W Y (ballInitial d)) (hn : 0 < n) :
    ∀ᵐ ω ∂P, ballField (reflected_sample h) n ω = cellShift 1 (mirrorField (ballField h n ω)) := by
  filter_upwards [reflected_window hd h hn,ballWindow_interiorSites hd h hn] with ω he ht
  simp only [ballField,Function.comp_apply,he,mirrorField_encode ht]

end
end SharpTorus
