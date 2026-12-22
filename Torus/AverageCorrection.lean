module

public import Torus.MeanPrices
public import Torus.Compat

@[expose] public section

/-! A finite-side annealed estimate with an independent grid for the unused weight. -/

namespace SharpTorus
open MeasureTheory ProbabilityTheory Filter OMA.S_arxiv_2307_10325
open scoped ENNReal NNReal Topology
noncomputable section

variable {d n k : ℕ} {R : ProbabilityMeasure (CellSpace d)} {r p γ L : ℝ} {w η : Vec d → ℝ}
  {π : CellSpace d × Vec d → Measure (Vec d × Vec d)} {ρ : Measure (Vec d)}

theorem CommonField.profile_average (u : CommonField R) (p : ℝ) (hr : 0 < r) :
    u.model.profile p r = root p (∫ z, uniformCost p euclid (box 0 r) (fieldMeasure d z) / r^d
        ∂fieldProb R) := by
  rw [CellModel.profile,if_pos hr,integral_div]
  rfl

theorem residualCost_nonneg (hr : 0 < r) (p : ℝ) (n : ℕ) (w : Vec d → ℝ) (μ : Measure (Vec d)) :
    0 ≤ residualCost p r n w μ :=
  div_nonneg (Finset.sum_nonneg fun _ _ ↦ weightedCost_nonneg _ euclid_nonneg_pair _ _ _)
    (pow_nonneg hr.le _)

theorem ratioError_nonneg (hr : 0 < r) (p : ℝ) (n : ℕ) (w : Vec d → ℝ) (μ : Measure (Vec d)) :
    0 ≤ ratioError p r n w μ := by unfold ratioError; positivity

theorem sourcePrice_mono {a e b b' : ℝ} (h : b ≤ b') :
    sourcePrice d p L k e a b ≤ sourcePrice d p L k e a b' :=
  mul_le_mul_of_nonneg_left
    (add_le_add (div_le_div_of_nonneg_right (add_le_add le_rfl h) (by positivity))
      (add_le_add le_rfl h)) (mul_nonneg (twoScaleConst_nonneg _ _) (splitFactor_pos _).le)

theorem CutPlan.average_correction (h : CutPlan R p π ρ) (u : CommonField R)
    (hd : 5 ≤ d) (hp : 1 ≤ p) (hr : 0 < r) (hk : 0 < k) (hn : 0 < n)
    (hs : 1 ≤ r / (n : ℝ)) (hγ : 0 < γ) (hL : 0 ≤ L)
    (hη : InteriorWeight r γ η) (hl : ∀ y x, r * |η y - η x| ≤ L * euclideanNorm (x-y))
    (hc : Continuous (unusedWeight η)) (hg : ComparableGrid r n (unusedWeight η))
    (ha : Integrable (fun z ↦ blockDiscrepancy p r k η (π z)) (fieldProb R)) :
    u.model.profile p r ≤
      root p (planEnergy ρ p + fieldBlockConst d p * (weightMass (unusedWeight η) (box 0 r) / r^d) +
        ∫ x, incomingCharge p γ r x ∂ρ) +
      root p (sourcePrice d p L k (planEnergy ρ p)
        (∫ z, blockDiscrepancy p r k η (π z) ∂fieldProb R) (residualRate d p n r) +
        (∫ z, thinCharge p r (fieldMeasure d z) ∂fieldProb R)) := by
  have hp0 := zero_lt_one.trans_le hp
  have hd3 : 3 ≤ d := by omega
  let w := unusedWeight η
  let A := fun z ↦ residualCost p r n w (weightedField w z)
  let B := fun z ↦ ratioError p r n w (weightedField w z)
  let W := fun z ↦ primaryPrice p γ r (π z) (A z)
  let V := fun z ↦ repairPrice p L r k η (π z) (B z)
  let U := fun z ↦ uniformCost p euclid (box 0 r) (fieldMeasure d z) / r^d
  have hA (z) : 0 ≤ A z := residualCost_nonneg hr _ _ _ _
  have hB (z) : 0 ≤ B z := ratioError_nonneg hr _ _ _ _
  have hW (z) : 0 ≤ W z := primaryPrice_nonneg hr (hA z)
  have hV (z) : 0 ≤ V z := (thinCharge_nonneg hr).trans (le_repairPrice hr hL (hB z))
  have hU (z) : 0 ≤ U z :=
    div_nonneg (uniformCost_nonneg p euclid_nonneg_pair _ _) (pow_nonneg hr.le _)
  obtain ⟨hAi,hAb⟩ := u.residual_mean hd hp hr hn hs hη.toUnitWeight.unused hc hg
  obtain ⟨hBi,hBb⟩ := u.ratio_mean hd3 hp0 hr hn hs hc hg
  obtain ⟨hWi,hWe⟩ := h.primary_mean hr hp0 hγ hAi
  obtain ⟨hVi,hVe⟩ := h.repair_mean u hr hp0 L hBi ha
  have hj : ∀ᵐ z ∂fieldProb R, root p (U z) ≤ root p (W z) + root p (V z) := by
    filter_upwards [h.endpoints,u.finite_on_box hd3 0 r,
      (h.mean.inside h.meas hp0 hr h.energy).1,
      u.residual_match_ae hd3 hr hn hp0 hη.toUnitWeight hg] with z hz hf hi hm
    have hc' : ResidualMatch p r η (π z).fst (A z) (B z) := hz.1.symm ▸ hm
    have he := local_correction hr hk hp hL hη hl hz.2 (by rw [hz.1]; exact hf)
      hi (hA z) (hB z) hc'
    rw [hz.1] at he
    exact he
  have hm : root p (∫ z, U z ∂fieldProb R) ≤
      root p (∫ z, W z ∂fieldProb R) + root p (∫ z, V z ∂fieldProb R) := by
    simp only [root,max_eq_right hp] at hj ⊢
    exact integral_rpow_inv_le_add hp hU hW hV (u.cost_integrable hd3 hr hp0) hWi hVi hj
  rw [u.profile_average p hr]
  refine hm.trans (add_le_add (root_le_of_le (integral_nonneg hW) ?_)
    (root_le_of_le (integral_nonneg hV) ?_))
  · exact hWe.trans_le (add_le_add (add_le_add le_rfl hAb) le_rfl)
  · exact hVe.trans_le (add_le_add (sourcePrice_mono hBb) le_rfl)

end
end SharpTorus
