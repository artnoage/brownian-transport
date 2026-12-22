module

public import Torus.RepairLimits
public import Torus.Compat

@[expose] public section

/-! The boundary comparison from signed cutoff cancellation. -/

namespace SharpTorus
open MeasureTheory ProbabilityTheory Filter OMA.S_arxiv_2307_10325
open scoped ENNReal NNReal Topology ContDiff
noncomputable section

variable {d n k : ℕ} {R : ProbabilityMeasure (CellSpace d)} {r p δ L : ℝ}
  {π : CellSpace d × Vec d → Measure (Vec d × Vec d)} {ρ : Measure (Vec d)}

theorem CutPlan.compare_eventually (h : CutPlan R p π ρ) (u : CommonField R)
    (hd : 5 ≤ d) (hp : 1 ≤ p) (hc : CancellingCuts R p π) (hδ : 0 < δ) (hu : δ < 1/4)
    (hL : 0 ≤ L) (hn : 0 < n) (hk : 0 < k)
    (hg : ∀ r : ℝ, 0 < r →
      let f := scaleCutoff (innerCutoff d δ) r
      (∀ y x, r * |f y - f x| ≤ L * euclideanNorm (x-y)) ∧
      Continuous (unusedWeight f) ∧ ComparableGrid r n (unusedWeight f)) :
    ∀ᶠ r in atTop, u.model.profile p r ≤ comparisonBound R ρ p δ L n k π r := by
  filter_upwards [eventually_ge_atTop (n : ℝ),(hc δ hδ hu k hk).1] with r hr hi
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hr' := hn'.trans_le hr
  have hs : 1 ≤ r / (n : ℝ) := (one_le_div hn').mpr hr
  obtain ⟨hl,hw,hg'⟩ := hg r hr'
  have hη := scaledCutoff_interior d hr' hδ (by linarith)
  have ht := h.average_correction u hd hp hr' hk hn hs hδ hL hη hl hw hg' hi
  let w := unusedWeight (scaleCutoff (innerCutoff d δ) r)
  have hw' : 0 ≤ weightMass w (box 0 r) / r^d :=
    div_nonneg (integral_nonneg hη.toUnitWeight.unused.nonneg) (pow_nonneg hr'.le _)
  have he : fieldBlockConst d p * (weightMass w (box 0 r) / r^d) ≤
      |fieldBlockConst d p| * unusedFraction d δ :=
    mul_le_mul (le_abs_self _) (unusedFraction_bound d hr' hδ hu) hw' (abs_nonneg _)
  have hA := (u.residual_mean hd hp hr' hn hs hη.toUnitWeight.unused hw hg').2
  have hnA := (integral_nonneg fun z ↦ residualCost_nonneg hr' p n w (weightedField w z)).trans hA
  have he0 : 0 ≤ planEnergy ρ p :=
    integral_nonneg fun z ↦ Real.rpow_nonneg (euclideanNorm_nonneg z) _
  exact ht.trans (add_le_add (root_le_of_le
    (add_nonneg (add_nonneg he0 hnA) (integral_nonneg (incomingCharge_nonneg hr')))
    (add_le_add (add_le_add le_rfl he) le_rfl)) le_rfl)

theorem CutPlan.smooth_of_cancel (h : CutPlan R p π ρ) (u : CommonField R)
    (hd : 5 ≤ d) (hp : 1 ≤ p) (hc : CancellingCuts R p π) :
    SmoothRepair (u.model.profile p) (root p (planEnergy ρ p)) := by
  intro ε hε
  let e := planEnergy ρ p
  have hdlt := (primaryLimit_tendsto d p e).eventually
    (gt_mem_nhds (show root p e < root p e + ε/3 by linarith))
  have ht0 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < δ := self_mem_nhdsWithin
  have ht1 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ < 1/4 :=
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (by norm_num : (0 : ℝ) < 1/4))
  obtain ⟨δ,⟨hδ,hu⟩,hmain⟩ := ((ht0.and ht1).and hdlt).exists
  obtain ⟨L,n,hL,hn,hg⟩ := cutoff_grid hδ (by linarith) d
  have hp0 := zero_lt_one.trans_le hp
  have hklt := (sourcePrice_limit d hp0 L e).eventually
    (gt_mem_nhds (show (0 : ℝ) < ε/3 by linarith))
  obtain ⟨k,hk,hprice⟩ := ((eventually_gt_atTop (0 : ℕ)).and hklt).exists
  have ht := h.comparison_limit u hd hp0 hc hδ hu L n hk
  have hl : root p (primaryLimit d p e δ) + root p (sourcePrice d p L k e 0 0) <
      root p e + ε := by
    change root p (primaryLimit d p e δ) < root p e + ε/3 at hmain
    change root p (sourcePrice d p L k e 0 0) < ε/3 at hprice
    linarith
  refine ⟨0,Eventually.of_forall fun j ↦ ⟨fun _ ↦ 0,tendsto_const_nhds,?_⟩⟩
  filter_upwards [h.compare_eventually u hd hp hc hδ hu hL hn hk hg,
    ht.eventually (gt_mem_nhds hl)] with r h1 h2
  rw [zero_div,add_zero,add_zero]
  exact h1.trans h2.le

end
end SharpTorus
