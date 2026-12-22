module

public import Torus.CutTriangle
public import Torus.Compat

@[expose] public section

/-! Local comparison suitable for averaging. Neither a disintegration nor an
optimal plan for a modified density needs to be selected across samples. -/

namespace SharpTorus
open MeasureTheory ProbabilityTheory Filter OMA.S_arxiv_2307_10325
open scoped ENNReal NNReal Topology
noncomputable section

variable {d k : ℕ} {r p L γ A B : ℝ} {μ : Measure (Vec d)}
  {π : Measure (Vec d × Vec d)} {η : Vec d → ℝ}

def ResidualMatch (p r : ℝ) (η : Vec d → ℝ) (μ : Measure (Vec d)) (A B : ℝ) : Prop :=
  ∃ v, SourceDensity v ∧
    remainingPart r μ η Set.univ = boxDensity 0 r v Set.univ ∧
    transportCost p euclid (remainingPart r μ η) (boxDensity 0 r v) / r^d ≤ A ∧
    weightedError p r η v ≤ B

def primaryPrice (p γ r : ℝ) (π : Measure (Vec d × Vec d)) (A : ℝ) :=
  insideEnergy p r π / r^d + A + outsideCharge p γ r π / r^d

def repairPrice (p L r : ℝ) (k : ℕ) (η : Vec d → ℝ) (π : Measure (Vec d × Vec d))
    (B : ℝ) :=
  sourcePrice d p L k (insideEnergy p r π / r^d) (blockDiscrepancy p r k η π) B +
    thinCharge p r π.fst

theorem primaryPrice_nonneg (hr : 0 < r) (ha : 0 ≤ A) :
    0 ≤ primaryPrice p γ r π A := by
  have he : 0 ≤ insideEnergy p r π :=
    endpointPay_nonneg (fun z ↦ Real.rpow_nonneg (euclideanNorm_nonneg z) p) _
  have ht : 0 ≤ outsideCharge p γ r π := endpointPay_nonneg (incomingCharge_nonneg hr) _
  unfold primaryPrice
  positivity

theorem sourcePrice_nonneg (hL : 0 ≤ L) {e a : ℝ} (he : 0 ≤ e)
    (ha : 0 ≤ a) (hb : 0 ≤ B) : 0 ≤ sourcePrice d p L k e a B := by
  have := twoScaleConst_nonneg d p
  have := splitFactor_pos p
  unfold sourcePrice
  positivity

theorem le_repairPrice (hr : 0 < r) (hL : 0 ≤ L) (hb : 0 ≤ B) :
    thinCharge p r π.fst ≤ repairPrice p L r k η π B := by
  refine le_add_of_nonneg_left (sourcePrice_nonneg hL ?_ ?_ hb)
  · exact div_nonneg (endpointPay_nonneg
      (fun z ↦ Real.rpow_nonneg (euclideanNorm_nonneg z) p) _) (pow_nonneg hr.le _)
  · exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
      (pow_nonneg (Nat.cast_nonneg _) _)

theorem local_correction (hr : 0 < r) (hk : 0 < k) (hp : 1 ≤ p) (hL : 0 ≤ L)
    (hη : InteriorWeight r γ η) (hl : ∀ y x, r * |η y - η x| ≤ L * euclideanNorm (x-y))
    (hπ : π.snd = volume) (hf : π.fst (box 0 r) ≠ ∞)
    (hi : Integrable (fun z ↦ euclideanNorm (displacement z) ^ p) (sourceSlice π (box 0 r)))
    (ha : 0 ≤ A) (hb : 0 ≤ B) (hres : ResidualMatch p r η π.fst A B) :
    root p (uniformCost p euclid (box 0 r) π.fst / r^d) ≤
      root p (primaryPrice p γ r π A) + root p (repairPrice p L r k η π B) := by
  have hp0 := zero_lt_one.trans_le hp
  have hv := pow_pos hr d
  by_cases hm : (π.fst (box 0 r)).toReal < r^d/2
  · have hn := div_nonneg (uniformCost_nonneg p euclid_nonneg_pair (box 0 r) π.fst) hv.le
    exact (root_le_of_le hn ((thinCharge_bound hr hp0 hf hm).trans
      (le_repairPrice hr hL hb))).trans (le_add_of_nonneg_left
        (Real.rpow_nonneg (primaryPrice_nonneg hr ha) _))
  obtain ⟨v,hv',hm',hc,hw⟩ := hres
  obtain ⟨κ,hκ,hs⟩ := exists_sourceKernel hπ (box_measurable 0 r) (box_volume_finite 0 r)
  have hd := cutSource_density π κ hr hη.toUnitWeight hv'
  obtain ⟨he,hc'⟩ := cutSource_match hr hp0 hη hπ hf hi hs hv' hm'
  have ht := density_triangle hr hp0 hd hf he
  have h1 := transportCost_nonneg p euclid_nonneg_pair (π.fst.restrict (box 0 r))
    (boxDensity 0 r (cutSource r π κ η v))
  have h2 := uniformCost_nonneg p euclid_nonneg_pair (box 0 r) (boxDensity 0 r (cutSource r π κ η v))
  refine (root_triangle_div (uniformCost_nonneg p euclid_nonneg_pair _ _) h1 h2 hv.le ht).trans
    (add_le_add (root_le_of_le (div_nonneg h1 hv.le) ?_) (root_le_of_le (div_nonneg h2 hv.le) ?_))
  · refine (div_le_div_of_nonneg_right hc' hv.le).trans ?_
    rw [add_div,add_div,primaryPrice]
    exact add_le_add (add_le_add le_rfl hc) le_rfl
  · have hgood : 1/2 ≤ (∫ x in box 0 r, cutSource r π κ η v x) / r^d := by
      rw [he,le_div_iff₀ hv,one_div,inv_mul_eq_div]
      exact le_of_not_gt hm
    refine (cutSource_repair hr hk hp hL hη.toUnitWeight hl hi hs hv' hgood).trans
      (le_trans ?_ (le_add_of_nonneg_right (thinCharge_nonneg hr)))
    unfold sourcePrice
    exact mul_le_mul_of_nonneg_left
      (add_le_add (div_le_div_of_nonneg_right (add_le_add le_rfl hw) (by positivity))
        (add_le_add le_rfl hw)) (mul_nonneg (twoScaleConst_nonneg _ _) (splitFactor_pos _).le)

end
end SharpTorus
