module

public import Torus.SourceErrors
public import Torus.Compat

@[expose] public section

/-! The two-scale deterministic estimate for the actual intermediate source. -/

namespace SharpTorus
open MeasureTheory ProbabilityTheory Filter OMA.S_arxiv_2307_10325
open scoped ENNReal NNReal Topology
noncomputable section

variable {d k : ℕ} {r p L : ℝ} {π : Measure (Vec d × Vec d)}
  {η v : Vec d → ℝ} {κ : Kernel (Vec d) (Vec d)}

def sourcePrice (d : ℕ) (p L : ℝ) (k : ℕ) (e a w : ℝ) :=
  twoScaleConst d p * splitFactor p *
    ((L^p * e + w) / (k : ℝ)^p + (a + w))

private theorem scale_center {A F G : ℝ} (hr : 0 < r)
    (h : A ≤ splitFactor p * (F + G)) :
    r^p * A / r^d ≤ splitFactor p * (r^p * F / r^d + r^p * G / r^d) := by
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h
    (Real.rpow_nonneg hr.le p)) (pow_nonneg hr.le d)).trans_eq ?_
  ring

theorem cutSource_repair [IsMarkovKernel κ]
    (hr : 0 < r) (hk : 0 < k) (hp : 1 ≤ p) (hL : 0 ≤ L)
    (hη : UnitWeight η) (hl : ∀ y x, r * |η y - η x| ≤ L * euclideanNorm (x-y))
    (hi : Integrable (fun z ↦ euclideanNorm (displacement z) ^ p) (sourceSlice π (box 0 r)))
    (hs : SourceKernel π (box 0 r) κ) (hv : SourceDensity v)
    (hm : 1/2 ≤ (∫ x in box 0 r, cutSource r π κ η v x) / r^d) :
    uniformCost p euclid (box 0 r) (boxDensity 0 r (cutSource r π κ η v)) / r^d ≤
      sourcePrice d p L k (insideEnergy p r π / r^d) (blockDiscrepancy p r k η π)
        (weightedError p r η v) := by
  have hp0 := zero_le_one.trans hp
  let s := cutSource r π κ η v
  let b := 1 + incomingDensity r π η
  let f := cutoffDifference κ η
  let g := fun x ↦ v x - unusedWeight η x
  let m := (∫ y in box 0 r, s y)/r^d
  have h := cutSource_density π κ hr hη hv
  have hf : BddTest f := hη.diff_bounded
  have hg : BddTest g := hv.sub hη.unused.density.toBddTest
  have he : ∀ x ∈ box 0 r, s x - b = f x + g x := fun x _ ↦ cutSource_split π κ η v x
  have hi' := ((h.sub (BddTest.const d m)).pow hp0).integrableOn 0 r
  have hcost := uniformCost_twoScale_repair hr hk hp h.meas (fun x _ ↦ h.nonneg x)
    (h.integrableOn 0 r) hi' hm
  have h0 := scale_center (d := d) hr (h.centered hf hg hr hp he)
  have h1 := scale_center (d := d) hr (h.centered_block hf hg hr hk hp he)
  have hrw : r^p * (∫ x in box 0 r, |f x|^p) / r^d ≤ L^p * (insideEnergy p r π / r^d) := by
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (hs.raw_error hr hp hL hη hl hi) (pow_nonneg hr.le d)
  have h2 := h0.trans (mul_le_mul_of_nonneg_left (add_le_add hrw le_rfl) (splitFactor_pos p).le)
  rw [show r^p * (∫ x in box 0 r, |blockAvg r k f x|^p) / r^d =
    blockDiscrepancy p r k η π from hs.block_error hr hk hp0 hη] at h1
  have h3 := add_le_add (div_le_div_of_nonneg_right h2
    (Real.rpow_nonneg (Nat.cast_nonneg k : 0 ≤ (k : ℝ)) p)) h1
  refine hcost.trans ?_
  unfold sourcePrice weightedError
  rw [Real.div_rpow hr.le (Nat.cast_nonneg _),mul_assoc (twoScaleConst _ _)]
  apply mul_le_mul_of_nonneg_left _ (twoScaleConst_nonneg _ _)
  change r^p / (k : ℝ)^p * ((∫ x in box 0 r, |s x - m|^p) / r^d) +
    r^p * ((∫ x in box 0 r, |blockAvg r k s x - m|^p) / r^d) ≤ _
  rw [div_mul_eq_mul_div,← mul_div_assoc,← mul_div_assoc,mul_add (splitFactor p),
    ← mul_div_assoc]
  exact h3

end
end SharpTorus
