module

public import Torus.RowCorrection
public import Torus.Compat

@[expose] public section

/-! No rate depending on the grid size is needed for the cutoff averages. -/

namespace SharpTorus
open MeasureTheory ProbabilityTheory Filter OMA.S_arxiv_2307_10325
open scoped ENNReal NNReal Topology ContDiff
noncomputable section

variable {d : ℕ} {R : ProbabilityMeasure (CellSpace d)} {p : ℝ}
  {π : CellSpace d × Vec d → Measure (Vec d × Vec d)}

theorem cancellingCuts_of_boxes
    (h : ∀ δ : ℝ, 0 < δ → δ < 1/4 → ∀ k : ℕ, 0 < k → ∀ i : Fin d → Fin k,
      let F := fun r z ↦ |scaledDifference r k (scaleCutoff (innerCutoff d δ) r) (π z) i| ^ p
      (∀ r : ℝ, 0 < r → Integrable (F r) (fieldProb R)) ∧
        Tendsto (fun r ↦ ∫ z, F r z ∂fieldProb R) atTop (𝓝 0)) :
    CancellingCuts R p π := by
  intro δ hδ hu k hk f
  let F := fun (i : Fin d → Fin k) r z ↦
    |scaledDifference r k (scaleCutoff (innerCutoff d δ) r) (π z) i| ^ p
  have hi (r : ℝ) (hr : 0 < r) (i : Fin d → Fin k) : Integrable (F i r) (fieldProb R) :=
    (h δ hδ hu k hk i).1 r hr
  have ht (i : Fin d → Fin k) :
      Tendsto (fun r ↦ ∫ z, F i r z ∂fieldProb R) atTop (𝓝 0) := (h δ hδ hu k hk i).2
  constructor
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    exact (integrable_finsetSum Finset.univ fun i _ ↦ hi r hr i).div_const _
  · have hs := (tendsto_finsetSum Finset.univ fun i _ ↦ ht i).div_const ((k : ℝ)^d)
    simp only [Finset.sum_const_zero,zero_div] at hs
    refine hs.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    change _ = ∫ z, (∑ i, F i r z) / (k : ℝ)^d ∂fieldProb R
    rw [integral_div,integral_finsetSum _ (fun i _ ↦ hi r hr i)]

end
end SharpTorus
