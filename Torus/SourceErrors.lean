module

public import Torus.CenteredSource
public import Torus.Compat

@[expose] public section

/-! Scale-normalized errors expressed only through the original plan. -/

namespace SharpTorus
open MeasureTheory ProbabilityTheory Filter OMA.S_arxiv_2307_10325
open scoped ENNReal NNReal Topology
noncomputable section

variable {d k : ℕ} {r p L : ℝ} {π : Measure (Vec d × Vec d)}
  {η v : Vec d → ℝ} {κ : Kernel (Vec d) (Vec d)}

def scaledDifference (r : ℝ) (k : ℕ) (η : Vec d → ℝ) (π : Measure (Vec d × Vec d))
    (i : Fin d → Fin k) :=
  r * ((∫ z in Prod.snd ⁻¹' subCube r k i, η z.1 - η z.2 ∂π) / (r / (k : ℝ))^d)

def blockDiscrepancy (p r : ℝ) (k : ℕ) (η : Vec d → ℝ) (π : Measure (Vec d × Vec d)) :=
  (∑ i : Fin d → Fin k, |scaledDifference r k η π i|^p) / (k : ℝ)^d

def weightedError (p r : ℝ) (η v : Vec d → ℝ) :=
  r^p * (∫ x in box 0 r, |v x - unusedWeight η x|^p) / r^d

def cutoffDifference (κ : Kernel (Vec d) (Vec d)) (η : Vec d → ℝ) (x : Vec d) :=
  sourceMean κ η x - η x

variable [IsMarkovKernel κ]

theorem UnitWeight.diff_bounded (h : UnitWeight η) : BddTest (cutoffDifference κ η) :=
  (h.mean κ).density.sub h.density.toBddTest

theorem SourceKernel.raw_error (h : SourceKernel π (box 0 r) κ) (hr : 0 < r)
    (hp : 1 ≤ p) (hL : 0 ≤ L) (hη : UnitWeight η)
    (hl : ∀ y x, r * |η y - η x| ≤ L * euclideanNorm (x-y))
    (hi : Integrable (fun z ↦ euclideanNorm (displacement z) ^ p) (sourceSlice π (box 0 r))) :
    r^p * (∫ x in box 0 r, |cutoffDifference κ η x|^p) ≤ L^p * insideEnergy p r π := by
  have hp0 := zero_le_one.trans hp
  have hj := h.jensen (box_volume_finite 0 r) (box_measurable 0 r) hη hp
  have hi' : Integrable (fun z ↦ |η z.1 - η z.2| ^ p) (sourceSlice π (box 0 r)) := by
    have hh := (Real.continuous_rpow_const hp0).measurable.comp
      ((hη.meas.comp (measurable_fst (β := Vec d))).sub (hη.meas.comp measurable_snd)).abs
    refine (hi.const_mul ((L / r)^p)).mono' hh.aestronglyMeasurable (.of_forall fun z ↦ ?_)
    rw [Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    change _ ≤ (L / r)^p * euclideanNorm (z.2 - z.1)^p
    rw [← Real.mul_rpow (by positivity) (euclideanNorm_nonneg _),div_mul_eq_mul_div]
    exact Real.rpow_le_rpow (abs_nonneg _) ((le_div_iff₀ hr).mpr
      ((mul_comm _ _).trans_le (hl z.1 z.2))) hp0
  refine (mul_le_mul_of_nonneg_left hj (Real.rpow_nonneg hr.le p)).trans ?_
  unfold insideEnergy endpointPay
  rw [← integral_const_mul,← integral_const_mul]
  refine integral_mono (hi'.const_mul _) (hi.const_mul _) fun z ↦ ?_
  rw [← Real.mul_rpow hr.le (abs_nonneg _),← Real.mul_rpow hL (euclideanNorm_nonneg _)]
  exact Real.rpow_le_rpow (mul_nonneg hr.le (abs_nonneg _)) (hl z.1 z.2) hp0

theorem SourceKernel.block_error (h : SourceKernel π (box 0 r) κ) (hr : 0 < r)
    (hk : 0 < k) (hp : 0 ≤ p) (hη : UnitWeight η) :
    r^p * (∫ x in box 0 r, |blockAvg r k (cutoffDifference κ η) x|^p) / r^d =
      blockDiscrepancy p r k η π := by
  rw [block_moment hr hk hp,Finset.mul_sum,Finset.sum_div,blockDiscrepancy,Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hi : subCubeAvg r k (cutoffDifference κ η) i =
      (∫ z in Prod.snd ⁻¹' subCube r k i, η z.1 - η z.2 ∂π) / (r / (k : ℝ))^d :=
    congrArg (· / (r / (k : ℝ))^d) (h.discrepancy (box_volume_finite 0 r)
      (subCube_measurable r k i) (subCube_subset_box hr hk i) hη)
  rw [scaledDifference,abs_mul,abs_of_pos hr,Real.mul_rpow hr.le (abs_nonneg _),
    ← hi,div_pow]
  field_simp

theorem cutSource_split (π : Measure (Vec d × Vec d)) (κ : Kernel (Vec d) (Vec d))
    (η v : Vec d → ℝ) (x : Vec d) :
    cutSource r π κ η v x - (1 + incomingDensity r π η) =
      cutoffDifference κ η x + (v x - unusedWeight η x) := by
  unfold cutSource cutoffDifference unusedWeight
  ring

end
end SharpTorus
