module

public import Torus.ResidualMean
public import Torus.FieldTail
public import Torus.Compat

@[expose] public section

/-! Two vanishing errors in the averaged boundary comparison. -/

namespace SharpTorus
open MeasureTheory ProbabilityTheory Filter OMA.S_arxiv_2307_10325
open scoped ENNReal NNReal Topology
noncomputable section

variable {d n : ℕ} {R : ProbabilityMeasure (CellSpace d)} {r p : ℝ} {w : Vec d → ℝ}

def residualRate (d : ℕ) (p : ℝ) (n : ℕ) (r : ℝ) :=
  r^p * (fieldRatioConst d p * (r/(n : ℝ))^(-(((d : ℝ)-2)/2)*p))

theorem CommonField.ratio_mean (u : CommonField R) (hd : 3 ≤ d) (hp : 0 < p)
    (hr : 0 < r) (hn : 0 < n) (hs : 1 ≤ r / (n : ℝ))
    (hc : Continuous w) (hg : ComparableGrid r n w) :
    Integrable (fun z ↦ ratioError p r n w (weightedField w z)) (fieldProb R) ∧
    (∫ z, ratioError p r n w (weightedField w z) ∂fieldProb R) ≤ residualRate d p n r := by
  let F := fun (i : Fin d → Fin n) z ↦ |weightedRatio w (subCube r n i) (weightedField w z) - 1|^p
  let C := fieldRatioConst d p * (r/(n : ℝ))^(-(((d : ℝ)-2)/2)*p)
  have he (i) : Integrable (F i) (fieldProb R) ∧ (∫ z, F i z ∂fieldProb R) ≤ C := by
    obtain ⟨_,h1,h2,h3⟩ := hg i
    exact u.weighted_ratio hd hp hr hs (subCube_subset_box hr hn i) hc h1 h2 h3
  have hi := integrable_finsetSum Finset.univ (fun i _ ↦ (he i).1)
  refine ⟨(hi.const_mul _).div_const _,?_⟩
  change (∫ z, r^p * (∑ i, F i z) / (n : ℝ)^d ∂fieldProb R) ≤ r^p * C
  rw [integral_div,integral_const_mul,integral_finsetSum _ (fun i _ ↦ (he i).1)]
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ (he i).2) (Real.rpow_nonneg hr.le _))
    (pow_nonneg (Nat.cast_nonneg n) d)).trans_eq ?_
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fun,Fintype.card_fin,nsmul_eq_mul,
    Nat.cast_pow]
  field_simp

theorem residualRate_limit (hd : 5 ≤ d) (hp : 0 < p) {n : ℕ} :
    Tendsto (residualRate d p n) atTop (𝓝 0) := by
  have hd' : (5 : ℝ) ≤ d := by exact_mod_cast hd
  let a := ((d : ℝ)-2)/2*p
  have he : 0 < a-p := by
    unfold a
    nlinarith
  have hl := (tendsto_rpow_neg_atTop he).mul_const (fieldRatioConst d p / (n : ℝ)^(-a))
  rw [zero_mul] at hl
  refine hl.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  have hx' : -(a-p) = p + -a := by ring
  rw [hx',Real.rpow_add hx,residualRate,Real.div_rpow hx.le (Nat.cast_nonneg _),neg_mul]
  unfold a
  ring

theorem CommonField.thin_mean (u : CommonField R) (r p : ℝ) :
    Integrable (fun z ↦ thinCharge p r (fieldMeasure d z)) (fieldProb R) ∧
    (∫ z, thinCharge p r (fieldMeasure d z) ∂fieldProb R) =
      (Real.sqrt d * r)^p * u.model.lowProbability r := by
  let S := {z | (fieldMeasure d z (box 0 r)).toReal < r^d/2}
  have hs : MeasurableSet S := measurableSet_lt
    (ENNReal.measurable_toReal.comp (measurable_assembled_apply (box_measurable 0 r)))
    measurable_const
  have he : (fun z ↦ thinCharge p r (fieldMeasure d z)) =
      S.indicator (fun _ ↦ (Real.sqrt d * r)^p) := by
    funext z
    by_cases hz : z ∈ S
    · rw [Set.indicator_of_mem hz]
      exact if_pos hz
    · rw [Set.indicator_of_notMem hz]
      exact if_neg hz
  rw [he,integral_indicator hs,setIntegral_const,smul_eq_mul]
  exact ⟨(integrable_const _).indicator hs,mul_comm _ _⟩

theorem CommonField.thin_limit (u : CommonField R) (hd : 3 ≤ d) (p : ℝ) :
    Tendsto (fun r ↦ ∫ z, thinCharge p r (fieldMeasure d z) ∂fieldProb R) atTop (𝓝 0) := by
  have ht := (u.low_probability_vanishes hd p).const_mul ((Real.sqrt d)^p)
  rw [mul_zero] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  rw [(u.thin_mean x p).2,Real.mul_rpow (Real.sqrt_nonneg _) hx.le,mul_assoc]

end
end SharpTorus
