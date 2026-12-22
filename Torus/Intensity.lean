module

public import Torus.Volume
public import Torus.BallFirstMoment
public import Torus.Compat

@[expose] public section

/-! The two blown-up occupations have exactly the same mean intensity, including
measurable windows meeting the boundary of the rescaled domain. -/

namespace SharpTorus
open MeasureTheory OMA.S_arxiv_2307_10325
open scoped ENNReal

variable {d : ℕ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  {W : Motion d Ω} {Y : ℕ → Ω → Vec d} {A : Set (Vec d)}

theorem intensity_blowUp (hd : 3 ≤ d) {x : ℝ} (hx : 0 < x)
    {μ : Ω → Measure (Vec d)} (hA : MeasurableSet A)
    (h : (∫⁻ ω, μ ω ((lengthAt d x • ·) ⁻¹' A) ∂P) =
      ENNReal.ofReal x * volume ((lengthAt d x • ·) ⁻¹' A)) :
    (∫⁻ ω, blowUp (lengthAt d x) (μ ω) A ∂P) = volume A := by
  let L := lengthAt d x
  have hL : 0 < L := Real.rpow_pos_of_pos hx _
  have hv : volume ((L • ·) ⁻¹' A) = ENNReal.ofReal ((L^d)⁻¹) * volume A := by
    rw [Measure.addHaar_preimage_smul volume hL.ne']
    simp [Vec, abs_of_pos (pow_pos hL d)]
  have he : L ^ 2 * x = L ^ d := time_eq_volume hd hx
  change (∫⁻ ω, blowUp L (μ ω) A ∂P) = volume A
  simp_rw [blowUp, Measure.smul_apply, smul_eq_mul, Measure.map_apply (measurable_const_smul L) hA]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, h, hv, ← mul_assoc, ← mul_assoc,
    ← ENNReal.ofReal_mul (sq_nonneg _), he, ← ENNReal.ofReal_mul (pow_nonneg hL.le _),
    mul_inv_cancel₀ (pow_pos hL d).ne', ENNReal.ofReal_one, one_mul]

theorem ball_window_intensity (hd : 3 ≤ d) (hs : BrownianSample P W Y (ballInitial d))
    {n : ℕ} (hn : 0 < n) (hA : MeasurableSet A)
    (hsub : A ⊆ openBallAt d (lengthAt d (n / ballCapacity d))) :
    (∫⁻ ω, blowUp (lengthAt d (n / ballCapacity d)) (ballOccupation W Y n ω) A ∂P) =
      volume A := by
  have hx : 0 < (n : ℝ) / ballCapacity d := div_pos (by positivity) (capacity_pos hd)
  refine intensity_blowUp hd hx hA (ballOccupation_first_moment_apply hd hs n
    ((measurable_const_smul _) hA) ?_)
  intro x h
  let L := lengthAt d (n / ballCapacity d)
  have hL : 0 < L := Real.rpow_pos_of_pos hx _
  have hle : euclideanNorm (L • x) < L := hsub h
  rwa [euclideanNorm_smul_pos hL, mul_lt_iff_lt_one_right hL] at hle

theorem torus_window_intensity (hd : 3 ≤ d) (hs : BrownianSample P W Y (phase d))
    {T : ℝ} (ht : 0 < T) (hA : MeasurableSet A) (hsub : A ⊆ box 0 (lengthAt d T)) :
    (∫⁻ ω, blowUp (lengthAt d T) (torusOccupation W Y T ω) A ∂P) = volume A := by
  let L := lengthAt d T
  have hL : 0 < L := Real.rpow_pos_of_pos ht _
  have hpre : (L • ·) ⁻¹' A ⊆ fundamentalCube d := by
    intro x h
    have H := mem_box.mp (hsub h)
    change ∀ i, (0 : Vec d) i ≤ (L • x) i ∧ (L • x) i < (0 : Vec d) i + L at H
    change ∀ i, 0 ≤ x i ∧ x i < 1
    simpa only [Pi.zero_apply, Pi.smul_apply, smul_eq_mul, zero_add,
      mul_nonneg_iff_of_pos_left hL, mul_lt_iff_lt_one_right hL] using H
  refine intensity_blowUp hd ht hA ?_
  rw [torus_first_moment_apply hs T ((measurable_const_smul L) hA), Set.inter_eq_self_of_subset_left hpre]

end SharpTorus
