module

public import Torus.ResidualDecay
public import Torus.Compat

@[expose] public section

/-! Expectations of the main and error prices. -/

namespace SharpTorus
open MeasureTheory ProbabilityTheory Filter OMA.S_arxiv_2307_10325
open scoped ENNReal NNReal Topology
noncomputable section

variable {d n k : ℕ} {R : ProbabilityMeasure (CellSpace d)} {r p γ L : ℝ} {w η : Vec d → ℝ}
  {π : CellSpace d × Vec d → Measure (Vec d × Vec d)} {ρ : Measure (Vec d)}

structure CutPlan (R : ProbabilityMeasure (CellSpace d)) (p : ℝ)
    (π : CellSpace d × Vec d → Measure (Vec d × Vec d)) (ρ : Measure (Vec d)) : Prop where
  meas : Measurable π
  endpoints : ∀ᵐ z ∂fieldProb R, (π z).fst = fieldMeasure d z ∧ (π z).snd = volume
  mean : StationaryMean (fieldProb R) π ρ
  energy : Integrable (fun z ↦ euclideanNorm z ^ p) ρ

def planEnergy (ρ : Measure (Vec d)) (p : ℝ) := ∫ z, euclideanNorm z ^ p ∂ρ

theorem CutPlan.inner_mean (h : CutPlan R p π ρ) (hr : 0 < r) (hp : 0 < p) :
    Integrable (fun z ↦ insideEnergy p r (π z) / r^d) (fieldProb R) ∧
    (∫ z, insideEnergy p r (π z) / r^d ∂fieldProb R) = planEnergy ρ p := by
  obtain ⟨_,hi,he⟩ := h.mean.inside h.meas hp hr h.energy
  refine ⟨hi.div_const _,?_⟩
  rw [integral_div,he,mul_comm,mul_div_cancel_right₀ _ (pow_pos hr d).ne']
  rfl

theorem CutPlan.primary_mean (h : CutPlan R p π ρ) (hr : 0 < r) (hp : 0 < p) (hγ : 0 < γ)
    {A : CellSpace d × Vec d → ℝ} (ha : Integrable A (fieldProb R)) :
    Integrable (fun z ↦ primaryPrice p γ r (π z) (A z)) (fieldProb R) ∧
    (∫ z, primaryPrice p γ r (π z) (A z) ∂fieldProb R) =
      planEnergy ρ p + (∫ z, A z ∂fieldProb R) + ∫ x, incomingCharge p γ r x ∂ρ := by
  obtain ⟨hi,he⟩ := h.inner_mean hr hp
  obtain ⟨ho,ho'⟩ := h.mean.outside h.meas hγ hp hr h.energy
  refine ⟨(hi.add ha).add (ho.div_const _),?_⟩
  unfold primaryPrice
  have hj : Integrable (fun z ↦ insideEnergy p r (π z)/r^d + A z) (fieldProb R) := hi.add ha
  rw [integral_add hj (ho.div_const (r^d)),integral_add hi ha,he,integral_div,ho']
  rw [mul_comm (r ^ d),mul_div_cancel_right₀ _ (pow_pos hr d).ne']

theorem sourcePrice_integral {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {E A W : Ω → ℝ} (d k : ℕ) (p L : ℝ) (he : Integrable E P) (ha : Integrable A P)
    (hw : Integrable W P) :
    Integrable (fun z ↦ sourcePrice d p L k (E z) (A z) (W z)) P ∧
    (∫ z, sourcePrice d p L k (E z) (A z) (W z) ∂P) =
      sourcePrice d p L k (∫ z, E z ∂P) (∫ z, A z ∂P) (∫ z, W z ∂P) := by
  have h1 : Integrable (fun z ↦ (L^p * E z + W z) / (k : ℝ)^p) P :=
    ((he.const_mul _).add hw).div_const _
  have h2 : Integrable (fun z ↦ A z + W z) P := ha.add hw
  refine ⟨(h1.add h2).const_mul _,?_⟩
  unfold sourcePrice
  rw [integral_const_mul,integral_add h1 h2,integral_add ha hw,integral_div,
    integral_add (he.const_mul _) hw,integral_const_mul]

theorem CutPlan.repair_mean (h : CutPlan R p π ρ) (u : CommonField R)
    (hr : 0 < r) (hp : 0 < p) (L : ℝ) {B : CellSpace d × Vec d → ℝ}
    (hb : Integrable B (fieldProb R))
    (ha : Integrable (fun z ↦ blockDiscrepancy p r k η (π z)) (fieldProb R)) :
    Integrable (fun z ↦ repairPrice p L r k η (π z) (B z)) (fieldProb R) ∧
    (∫ z, repairPrice p L r k η (π z) (B z) ∂fieldProb R) =
      sourcePrice d p L k (planEnergy ρ p)
        (∫ z, blockDiscrepancy p r k η (π z) ∂fieldProb R) (∫ z, B z ∂fieldProb R) +
      (∫ z, thinCharge p r (fieldMeasure d z) ∂fieldProb R) := by
  obtain ⟨hi,he⟩ := h.inner_mean hr hp
  obtain ⟨hs,hs'⟩ := sourcePrice_integral d k p L hi ha hb
  have ht : (fun z ↦ thinCharge p r (fieldMeasure d z)) =ᵐ[fieldProb R]
      fun z ↦ thinCharge p r (π z).fst :=
    h.endpoints.mono fun _ hz ↦ congrArg (thinCharge p r) hz.1.symm
  have ht' := (u.thin_mean r p).1.congr ht
  refine ⟨hs.add ht',?_⟩
  unfold repairPrice
  rw [integral_add hs ht',hs',he,integral_congr_ae ht]

theorem CommonField.cost_integrable (u : CommonField R) (hd : 3 ≤ d) (hr : 0 < r)
    (hp : 0 < p) : Integrable
      (fun z ↦ uniformCost p euclid (box 0 r) (fieldMeasure d z) / r^d) (fieldProb R) := by
  obtain ⟨hm,he⟩ := u.assembled_intensity hd
  have hs := box_measurable (0 : Vec d) r
  have hm' : AEMeasurable (fieldMeasure d) (fieldProb R) := hm
  have hi := integrable_toReal_of_lintegral_ne_top
    ((Measure.measurable_coe hs).comp_aemeasurable hm') ((he _ hs).trans_ne (box_volume_finite _ _))
  exact (integrable_uniformCost_of_mass (isCompact_closedBox 0 r) hs (box_subset_closedBox _ _)
    (box_vol_ne d hr) hp euclid_continuous_pair euclid_nonneg_pair hm'
    (u.finite_on_box hd 0 r) hi).div_const _

end
end SharpTorus
