module

public import Torus.MarkLimit
public import Mathlib.Analysis.SpecificLimits.Basic
public import Torus.Compat

@[expose] public section

/-! A bounded observation is insensitive to the last incomplete
time interval. This also applies when the cost power exceeds one. -/

namespace SharpTorus
open MeasureTheory ProbabilityTheory Filter OMA.S_arxiv_2307_10325
open scoped ENNReal Topology BoundedContinuousFunction
noncomputable section

variable {d n : ℕ} {S T : ℝ}

theorem meshCount_tendsto (hd : 3 ≤ d) : Tendsto (meshCount d) atTop atTop :=
  tendsto_nat_floor_atTop.comp (lengthAt_tendsto hd)

theorem gridTime_meshCount_le (hd : 3 ≤ d) (ht : 1 ≤ T) :
    gridTime d (meshCount d T) ≤ T := by
  calc
    _ ≤ (lengthAt d T) ^ (d-2) :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) (meshCount_bounds hd ht).2 _
    _ = _ := lengthAt_pow_sub_two hd (zero_lt_one.trans_le ht)

theorem gridTime_ratio (hd : 3 ≤ d) :
    Tendsto (fun T ↦ gridTime d (meshCount d T) / T) atTop (𝓝 1) := by
  have hh := (tendsto_nat_floor_div_atTop.comp (lengthAt_tendsto hd)).pow (d-2)
  rw [one_pow] at hh
  refine hh.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with T ht
  change (((meshCount d T : ℝ) / lengthAt d T) ^ (d-2)) = _
  rw [div_pow,lengthAt_pow_sub_two hd ht]
  rfl

variable {Z : Type} [MeasurableSpace Z] [TopologicalSpace Z] [OpensMeasurableSpace Z]

theorem smaller_mass_integral (μ ν : Measure Z) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {a : ℝ} (ha : 0 ≤ a) (hle : ENNReal.ofReal a • μ ≤ ν) (F : Z →ᵇ ℝ) :
    a * ((∫ z, F z ∂μ) + ‖F‖) - ‖F‖ ≤ ∫ z, F z ∂ν := by
  have hi (ξ : Measure Z) [IsProbabilityMeasure ξ] : Integrable F ξ :=
    Integrable.of_bound F.continuous.aestronglyMeasurable ‖F‖ (.of_forall F.norm_coe_le_norm)
  have he (ξ : Measure Z) [IsProbabilityMeasure ξ] :
      (∫ z, F z + ‖F‖ ∂ξ) = (∫ z, F z ∂ξ) + ‖F‖ := by
    rw [integral_add (hi ξ) (integrable_const _),integral_const,probReal_univ,one_smul]
  have hb : ∀ᵐ z ∂ν, 0 ≤ F z + ‖F‖ := by
    refine .of_forall fun z ↦ ?_
    have h : |F z| ≤ ‖F‖ := F.norm_coe_le_norm z
    linarith [(abs_le.mp h).1]
  have h := integral_mono_measure hle hb ((hi ν).add (integrable_const ‖F‖))
  rw [integral_smul_measure,ENNReal.toReal_ofReal ha,smul_eq_mul,he,he] at h
  exact sub_le_iff_le_add.mpr h

theorem smaller_mass_limit {μ ν : ℝ → Measure Z} {a : ℝ → ℝ}
    (ha : Tendsto a atTop (𝓝 1))
    (hle : ∀ᶠ T in atTop, IsProbabilityMeasure (μ T) ∧ IsProbabilityMeasure (ν T) ∧
      ENNReal.ofReal (a T) • μ T ≤ ν T)
    (F : Z →ᵇ ℝ) {v : ℝ} (hi : Tendsto (fun T ↦ ∫ z, F z ∂μ T) atTop (𝓝 v)) :
    Tendsto (fun T ↦ ∫ z, F z ∂ν T) atTop (𝓝 v) := by
  have hl := (ha.mul (hi.add (tendsto_const_nhds (x := ‖F‖)))).sub
    (tendsto_const_nhds (x := ‖F‖))
  have hu := ((ha.mul (hi.neg.add (tendsto_const_nhds (x := ‖F‖)))).sub
    (tendsto_const_nhds (x := ‖F‖))).neg
  simp only [one_mul,add_sub_cancel_right,neg_neg] at hl hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu ?_ ?_
  · filter_upwards [ha.eventually (lt_mem_nhds zero_lt_one),hle] with T ht hm
    obtain ⟨hμ,hν,h⟩ := hm
    exact smaller_mass_integral (μ T) (ν T) (le_of_lt ht) h F
  · filter_upwards [ha.eventually (lt_mem_nhds zero_lt_one),hle] with T ht hm
    obtain ⟨hμ,hν,h⟩ := hm
    have hh := smaller_mass_integral (μ T) (ν T) (le_of_lt ht) h (-F)
    simp only [norm_neg,BoundedContinuousFunction.neg_apply,integral_neg] at hh
    exact le_neg.mpr hh

end
end SharpTorus
