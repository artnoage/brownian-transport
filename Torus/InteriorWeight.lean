module

public import Torus.IncomingCharge
public import Torus.Compat

@[expose] public section

/-! Geometric hypotheses and estimates for the actual cut plan. -/

namespace SharpTorus
open MeasureTheory ProbabilityTheory Filter OMA.S_arxiv_2307_10325
open scoped ENNReal NNReal Topology
noncomputable section

variable {d : ℕ} {r p γ L : ℝ} {π : Measure (Vec d × Vec d)} {η : Vec d → ℝ}

structure InteriorWeight (r γ : ℝ) (η : Vec d → ℝ) extends UnitWeight η where
  vanish : ∀ x ∉ box 0 r, η x = 0
  gap : ∀ y, η y ≠ 0 → ∀ x ∉ box 0 r, γ*r ≤ euclideanNorm (x-y)

def longArrivals (d : ℕ) (γ r : ℝ) :=
  {z : Vec d × Vec d | γ*r ≤ euclideanNorm (displacement z)} ∩ (Prod.fst ⁻¹' box 0 r)

theorem measurable_long (d : ℕ) (γ r : ℝ) :
    MeasurableSet {z : Vec d × Vec d | γ*r ≤ euclideanNorm (displacement z)} :=
  measurableSet_le measurable_const (continuous_euclideanNorm.measurable.comp measurable_displacement)

theorem outsideCharge_eq (π : Measure (Vec d × Vec d)) :
    outsideCharge p γ r π = (Real.sqrt d * r)^p * π.real (longArrivals d γ r) := by
  let S := {z : Vec d × Vec d | γ*r ≤ euclideanNorm (displacement z)}
  have he : (fun z : Vec d × Vec d ↦ incomingCharge p γ r (displacement z)) =
      S.indicator (fun _ ↦ (Real.sqrt d * r)^p) := by
    funext z
    by_cases hz : γ*r ≤ euclideanNorm (displacement z)
    · rw [Set.indicator_of_mem (show z ∈ S from hz)]
      exact if_pos hz
    · rw [Set.indicator_of_notMem (show z ∉ S from hz)]
      exact if_neg hz
  rw [outsideCharge,endpointPay,he,integral_indicator (measurable_long d γ r),
    Measure.restrict_restrict (measurable_long d γ r),integral_const,smul_eq_mul,
    measureReal_def,Measure.restrict_apply_univ,mul_comm]
  rfl

theorem InteriorWeight.mass_le (h : InteriorWeight r γ η) (π : Measure (Vec d × Vec d)) :
    (retained π (box 0 r)ᶜ η) Set.univ ≤ π (longArrivals d γ r) := by
  have hm : MeasurableSet (longArrivals d γ r) := (measurable_long d γ r).inter ((box_measurable 0 r).preimage measurable_fst)
  let μ := sourceSlice π (box 0 r)ᶜ
  rw [retained,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
  refine le_trans (b := ∫⁻ z, (longArrivals d γ r).indicator
    (fun _ ↦ (1 : ℝ≥0∞)) z ∂μ) (lintegral_mono_ae ?_) ?_
  · filter_upwards [ae_restrict_mem ((box_measurable 0 r).compl.preimage
      (measurable_snd (α := Vec d))) (μ := π)] with z hz
    by_cases he : η z.1 = 0
    · simp [he]
    have hy : z.1 ∈ box 0 r := by by_contra hn; exact he (h.vanish _ hn)
    have ha : z ∈ longArrivals d γ r := ⟨h.gap _ he _ hz,hy⟩
    rw [Set.indicator_of_mem ha,← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (h.le _)
  · rw [lintegral_indicator_const hm,one_mul]
    exact Measure.restrict_le_self _

theorem InteriorWeight.cost_le (h : InteriorWeight r γ η) (hr : 0 < r)
    (hf : π.fst (box 0 r) ≠ ∞) :
    (Real.sqrt d * r)^p * ((retained π (box 0 r)ᶜ η) Set.univ).toReal ≤
      outsideCharge p γ r π := by
  rw [outsideCharge_eq]
  have hfin : π (longArrivals d γ r) ≠ ∞ := by
    rw [Measure.fst_apply (box_measurable 0 r)] at hf
    exact ne_top_of_le_ne_top hf (measure_mono Set.inter_subset_right)
  exact mul_le_mul_of_nonneg_left (ENNReal.toReal_mono hfin (h.mass_le π)) (by positivity)

theorem euclid_displacement (u : Vec d × Vec d) :
    euclid u.1 u.2 = euclideanNorm (displacement u) := by
  rw [euclid,displacement,← euclideanNorm_neg (u.2-u.1),neg_sub]

theorem retained_energy_le (h : UnitWeight η)
    (hi : Integrable (fun z ↦ euclideanNorm (displacement z) ^ p) (sourceSlice π (box 0 r))) :
    (∫ z, euclid z.1 z.2 ^ p ∂retained π (box 0 r) η) ≤ insideEnergy p r π := by
  simp_rw [euclid_displacement]
  exact integral_mono_measure (retained_le π _ h)
    (.of_forall fun z ↦ Real.rpow_nonneg (euclideanNorm_nonneg _) p) hi

end
end SharpTorus
