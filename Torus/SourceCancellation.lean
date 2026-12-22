module

public import Torus.GridCancellation
public import Torus.SourceExpansion
public import Torus.Compat

@[expose] public section

/-! The cutoff error for each fixed grid cell is the scaled Taylor difference
on its target box. The number of cells is fixed during passage to the limit. -/

namespace SharpTorus
open MeasureTheory ProbabilityTheory Filter OMA.S_arxiv_2307_10325
open scoped ENNReal NNReal Topology ContDiff
noncomputable section

variable {d k : ℕ} {R : ProbabilityMeasure (CellSpace d)} {p : ℝ}

theorem difference_eq_expansion (κ : CellRows d) (η : Vec d → ℝ) (r : ℝ)
    (hk : 0 < k) (i : Fin d → Fin k) (z : CellSpace d × Vec d) :
    scaledDifference r k (scaleCutoff η r) (glued Subtype.val cellShift κ z) i =
      sourceExpansionTerm κ η (subCubeCorner 1 k i) (k : ℝ) r z := by
  rw [scaledDifference, subCube, subCubeCorner_scale r hk i, sourceExpansionTerm, mul_div_assoc]
  rfl

theorem CommonField.symmetric_cancellation (u : CommonField R)
    (hd : 5 ≤ d) (hp : 1 ≤ p) : SymmetricCancellation R p := by
  intro κ hκ hb hi hj
  apply cancellingCuts_of_boxes
  intro δ hδ hu k hk i F
  have he : δ < 1 := by linarith
  have h0 (x : Vec d) : 0 ≤ innerCutoff d δ x := (innerCutoff_bounds hδ he x).1
  have h1 (x : Vec d) : innerCutoff d δ x ≤ 1 :=
    (innerCutoff_bounds hδ he x).2.trans (sub_le_self 1 hδ.le)
  have ha : 0 < (k : ℝ) := Nat.cast_pos.mpr hk
  have hs := innerCutoff_smooth d δ
  dsimp only [F]
  simp_rw [difference_eq_expansion κ _ _ hk]
  refine ⟨fun r hr ↦ sourceExpansionTerm_rpow_integrable hs.continuous h0 h1 _ ha hr
    (zero_le_one.trans hp), ?_⟩
  exact sourceExpansionTerm_tendsto u (by omega) hp hi hj _ hs (innerCutoff_compact d hδ)
    h0 h1 _ ha hb

end
end SharpTorus
