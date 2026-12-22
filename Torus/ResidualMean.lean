module

public import Torus.ResidualSum
public import Torus.Compat

@[expose] public section

/-! Average residual prices over the field and the uniform phase. -/

namespace SharpTorus
open MeasureTheory ProbabilityTheory Filter OMA.S_arxiv_2307_10325
open scoped ENNReal NNReal Topology
noncomputable section

variable {d n : ℕ} {R : ProbabilityMeasure (CellSpace d)} {r s p t : ℝ} {a : Vec d}
  {w η : Vec d → ℝ}

def ComparableGrid (r : ℝ) (n : ℕ) (w : Vec d → ℝ) : Prop :=
  ∀ i : Fin d → Fin n, ∃ t : ℝ, 0 < t ∧ (∀ x ∈ subCube r n i, t ≤ w x) ∧
    ∀ x ∈ subCube r n i, w x ≤ 2*t

theorem CommonField.weighted_integrable (u : CommonField R) (hd : 3 ≤ d) (hp : 0 < p)
    (hr : 0 < r) (hs : 1 ≤ s) (hS : box a s ⊆ box 0 r) (hc : Continuous w)
    (ht : 0 < t) (hl : ∀ x ∈ box a s, t ≤ w x) (hu : ∀ x ∈ box a s, w x ≤ 2*t) :
    Integrable (fun z ↦ weightedCost p euclid (box a s) w (weightedField w z)) (fieldProb R) := by
  have hs' := zero_lt_one.trans_le hs
  obtain ⟨hl',hu'⟩ := withDensity_box_pos_ne_top hs' ht hc.measurable hl hu
  refine integrable_weightedCost_of_mass (isCompact_closedBox a s) (box_measurable a s)
    (box_subset_closedBox _ _) hp euclid_continuous_pair euclid_nonneg_pair hl' hu'
    (measurable_weightedField hc.measurable).aemeasurable (weightedField_finite u hd hu) ?_
  have hM := (weightMass_box_bounds hs' ht hc.measurable hl hu).2.2.2
  have h1 := (u.weighted_ratio hd zero_lt_one hr hs hS hc ht hl hu).1
  simp only [Real.rpow_one] at h1
  have ha := (ENNReal.measurable_toReal.comp (Measure.measurable_coe
    (box_measurable a s))).comp (measurable_weightedField hc.measurable)
  refine (((integrable_const (1 : ℝ)).add h1).const_mul (weightMass w (box a s))).mono'
    ha.aestronglyMeasurable ?_
  filter_upwards with z
  rw [Real.norm_eq_abs,abs_of_nonneg ENNReal.toReal_nonneg]
  let m := (weightedField w z (box a s)).toReal
  let M := weightMass w (box a s)
  change m ≤ M * (1 + |m/M - 1|)
  have hp' : 0 < M := hM
  exact (div_le_iff₀' hp').mp (by linarith [le_abs_self (m/M-1)])

theorem CommonField.residual_match_ae (u : CommonField R) (hd : 3 ≤ d)
    (hr : 0 < r) (hn : 0 < n) (hp : 0 < p) (hη : UnitWeight η)
    (hg : ComparableGrid r n (unusedWeight η)) :
    let w := unusedWeight η
    ∀ᵐ z ∂fieldProb R, ResidualMatch p r η (fieldMeasure d z)
      (residualCost p r n w (weightedField w z)) (ratioError p r n w (weightedField w z)) := by
  intro w
  have ht := div_pos hr (Nat.cast_pos.mpr hn : 0 < (n : ℝ))
  have hm (i : Fin d → Fin n) : 0 < weightMass w (subCube r n i) := by
    obtain ⟨t,h1,h2,h3⟩ := hg i
    exact (weightMass_box_bounds ht h1 hη.unused.meas h2 h3).2.2.2
  have hf (i : Fin d → Fin n) : ∀ᵐ z ∂fieldProb R, weightedField w z (subCube r n i) ≠ ∞ := by
    obtain ⟨t,_,_,h3⟩ := hg i
    exact weightedField_finite u hd h3
  exact (ae_all_iff.mpr hf).mono fun _ hz ↦ residual_match hη hr hn hp hm hz

theorem CommonField.residual_mean (u : CommonField R) (hd : 5 ≤ d) (hp : 1 ≤ p)
    (hr : 0 < r) (hn : 0 < n) (hs : 1 ≤ r / (n : ℝ)) (hw : UnitWeight w)
    (hc : Continuous w) (hg : ComparableGrid r n w) :
    Integrable (fun z ↦ residualCost p r n w (weightedField w z)) (fieldProb R) ∧
    (∫ z, residualCost p r n w (weightedField w z) ∂fieldProb R) ≤
      fieldBlockConst d p * (weightMass w (box 0 r) / r^d) := by
  let F := fun (i : Fin d → Fin n) z ↦ weightedCost p euclid (subCube r n i) w (weightedField w z)
  have hi (i) : Integrable (F i) (fieldProb R) := by
    obtain ⟨_,h1,h2,h3⟩ := hg i
    exact u.weighted_integrable (by omega) (zero_lt_one.trans_le hp) hr hs
      (subCube_subset_box hr hn i) hc h1 h2 h3
  have hb (i) : (∫ z, F i z ∂fieldProb R) ≤ fieldBlockConst d p * weightMass w (subCube r n i) := by
    obtain ⟨_,h1,h2,h3⟩ := hg i
    exact u.weighted_block hd hp hr hs (subCube_subset_box hr hn i) hc h1 h2 h3
  refine ⟨(integrable_finsetSum Finset.univ (fun i _ ↦ hi i)).div_const _,?_⟩
  change (∫ z, (∑ i, F i z) / r^d ∂fieldProb R) ≤ _
  rw [integral_div,integral_finsetSum _ (fun i _ ↦ hi i),← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (pow_nonneg hr.le _)
  rw [weightMass,setIntegral_box_eq_sum_subCube hr hn (hw.density.integrableOn 0 r),
    Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ ↦ hb i

end
end SharpTorus
