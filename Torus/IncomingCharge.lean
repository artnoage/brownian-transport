module

public import Torus.EndpointPay
public import Torus.Compat

@[expose] public section

/-! A charge on long jumps and the two expectations needed for the cutoff. -/

namespace SharpTorus
open MeasureTheory ProbabilityTheory Filter OMA.S_arxiv_2307_10325
open scoped ENNReal NNReal Topology
noncomputable section

variable {d : ℕ} {r p γ : ℝ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {π : Ω → Measure (Vec d × Vec d)} {ρ : Measure (Vec d)}

def incomingCharge (p γ r : ℝ) (z : Vec d) : ℝ :=
  if γ * r ≤ euclideanNorm z then (Real.sqrt d * r)^p else 0

theorem incomingCharge_nonneg (hr : 0 < r) (z : Vec d) :
    0 ≤ incomingCharge p γ r z := by
  unfold incomingCharge
  split <;> positivity

theorem measurable_incomingCharge : Measurable (@incomingCharge d p γ r) :=
  Measurable.ite (measurableSet_le measurable_const continuous_euclideanNorm.measurable)
    measurable_const measurable_const

theorem incomingCharge_bound (hγ : 0 < γ) (hp : 0 < p) (hr : 0 < r) (z : Vec d) :
    |incomingCharge p γ r z| ≤ (Real.sqrt d / γ)^p * euclideanNorm z ^ p := by
  rw [abs_of_nonneg (incomingCharge_nonneg hr z)]
  have hn := euclideanNorm_nonneg z
  unfold incomingCharge
  split
  next h =>
    rw [← Real.mul_rpow (by positivity) hn,div_mul_eq_mul_div]
    refine Real.rpow_le_rpow (by positivity) ((le_div_iff₀ hγ).mpr ?_) hp.le
    rw [mul_assoc,mul_comm r γ]
    exact mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg _)
  · positivity

theorem incomingCharge_limit (hγ : 0 < γ) (hp : 0 < p)
    (hi : Integrable (fun z ↦ euclideanNorm z ^ p) ρ) :
    Tendsto (fun r ↦ ∫ z, incomingCharge p γ r z ∂ρ) atTop (𝓝 0) := by
  refine integral_zero_limit (hi.const_mul ((Real.sqrt d / γ)^p))
    (fun _ ↦ measurable_incomingCharge) (fun _ ↦ incomingCharge_bound hγ hp) ?_
  intro z
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop (euclideanNorm z / γ)] with r hr
  have he := (div_lt_iff₀ hγ).mp hr
  rw [mul_comm] at he
  exact (if_neg he.not_ge).symm

def insideEnergy (p r : ℝ) (μ : Measure (Vec d × Vec d)) :=
  endpointPay (Prod.snd ⁻¹' box 0 r) (fun z ↦ euclideanNorm z ^ p) μ

def outsideCharge (p γ r : ℝ) (μ : Measure (Vec d × Vec d)) :=
  endpointPay (Prod.fst ⁻¹' box 0 r) (incomingCharge p γ r) μ

theorem StationaryMean.inside (hm : StationaryMean P π ρ) (hπ : Measurable π)
    (hp : 0 < p) (hr : 0 < r) (hi : Integrable (fun z ↦ euclideanNorm z ^ p) ρ) :
    (∀ᵐ ω ∂P, Integrable (fun z ↦ euclideanNorm (displacement z) ^ p)
      (sourceSlice (π ω) (box 0 r))) ∧
    Integrable (fun ω ↦ insideEnergy p r (π ω)) P ∧
    (∫ ω, insideEnergy p r (π ω) ∂P) = r ^ d * ∫ z, euclideanNorm z ^ p ∂ρ := by
  refine hm.endpoint_integral hπ ((box_measurable 0 r).preimage measurable_snd) hr ?_
    ((Real.continuous_rpow_const hp.le).measurable.comp continuous_euclideanNorm.measurable)
    (fun z ↦ Real.rpow_nonneg (euclideanNorm_nonneg _) _) hi
  intro z
  change volume ((fun x ↦ x+z) ⁻¹' box 0 r) = _
  rw [measure_preimage_add_right]

theorem StationaryMean.outside (hm : StationaryMean P π ρ) (hπ : Measurable π)
    (hγ : 0 < γ) (hp : 0 < p) (hr : 0 < r)
    (hi : Integrable (fun z ↦ euclideanNorm z ^ p) ρ) :
    Integrable (fun ω ↦ outsideCharge p γ r (π ω)) P ∧
    (∫ ω, outsideCharge p γ r (π ω) ∂P) =
      r ^ d * ∫ z, incomingCharge p γ r z ∂ρ := by
  have h : Integrable (incomingCharge p γ r) ρ :=
    (hi.const_mul _).mono' measurable_incomingCharge.aestronglyMeasurable
      (.of_forall fun z ↦ by rw [Real.norm_eq_abs]; exact incomingCharge_bound hγ hp hr z)
  exact (hm.endpoint_integral hπ ((box_measurable 0 r).preimage measurable_fst) hr
    (fun _ ↦ rfl) measurable_incomingCharge (incomingCharge_nonneg hr) h).2

end
end SharpTorus
