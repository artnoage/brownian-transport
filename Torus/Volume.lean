module

public import Torus.Dilation
public import Torus.Compat

@[expose] public section

/-! The exact two normalized functions in Goal are costs per unit volume
of the blown-up occupations. -/

namespace SharpTorus
open MeasureTheory OMA.S_arxiv_2307_10325 Filter
open scoped ENNReal
noncomputable section

variable {d : ℕ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  {W : Motion d Ω} {Y : ℕ → Ω → Vec d}

def lengthAt (d : ℕ) (x : ℝ) := x ^ (1 / ((d : ℝ) - 2))

def ballPerVolume (p : ℝ) (P : Measure Ω) (W : Motion d Ω) (Y : ℕ → Ω → Vec d) (n : ℕ) :=
  let L := lengthAt d (n / ballCapacity d)
  (∫ ω, uniformCost p euclid (openBallAt d L) (blowUp L (ballOccupation W Y n ω)) ∂P) /
    volume.real (openBallAt d L)

def torusPerVolume (p : ℝ) (P : Measure Ω) (W : Motion d Ω) (Y : ℕ → Ω → Vec d) (T : ℝ) :=
  let L := lengthAt d T
  (∫ ω, uniformCost p (flatAt L) (box 0 L) (blowUp L (torusOccupation W Y T ω)) ∂P) /
    volume.real (box (0 : Vec d) L)

theorem ball_dilated_volume {L : ℝ} (hL : 0 < L) :
    volume.real (openBallAt d L) = L ^ d * (volume (unitBall d)).toReal := by
  have he : openBallAt d L = (L • ·) '' unitBall d := by
    ext x
    constructor
    · intro hx
      refine ⟨L⁻¹ • x, ?_, smul_inv_smul₀ hL.ne' x⟩
      change euclideanNorm (L⁻¹ • x) < 1
      rw [euclideanNorm_smul_pos (inv_pos.mpr hL), inv_mul_lt_iff₀ hL, mul_one]
      exact hx
    · rintro ⟨x, hx, rfl⟩
      change euclideanNorm (L • x) < L
      rwa [euclideanNorm_smul_pos hL, mul_lt_iff_lt_one_right hL]
  have hv := Measure.addHaar_smul_of_nonneg (volume : Measure (Vec d)) hL.le (unitBall d)
  change volume ((L • ·) '' unitBall d) = _ at hv
  rw [measureReal_def, he, hv, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
  simp [Vec]

theorem ball_volume_formula (hd : 3 ≤ d) (hS : BrownianSample P W Y (ballInitial d))
    (p : ℝ) {n : ℕ} (hn : 0 < n) :
    ballPerVolume p P W Y n = ballSeq p P W Y n := by
  have hx : 0 < (n : ℝ) / ballCapacity d := div_pos (by positivity) (capacity_pos hd)
  let L := lengthAt d (n / ballCapacity d)
  have hl : 0 < L := Real.rpow_pos_of_pos hx _
  have he : (∫ ω, uniformCost p euclid (openBallAt d L)
      (blowUp L (ballOccupation W Y n ω)) ∂P) =
      L ^ (p + 2) * ∫ ω, uniformCost p euclid (unitBall d) (ballOccupation W Y n ω) ∂P := by
    rw [← integral_const_mul]
    exact integral_congr_ae ((ae_ballOccupation_unitBall_ne_top hd hS n).mono
      fun _ h ↦ ball_blowUp hl h p)
  unfold ballPerVolume
  dsimp only
  rw [he, ball_dilated_volume hl, ← div_div]
  change L ^ (p + 2) * _ / L ^ d / _ = _
  unfold L lengthAt
  rw [rescaled_cost hd hx]
  rw [div_div]
  rfl

theorem torus_volume_formula (hd : 3 ≤ d) (hS : BrownianSample P W Y (phase d))
    (p : ℝ) {T : ℝ} (ht : 0 < T) :
    torusPerVolume p P W Y T = torusSeq p P W Y T := by
  let L := lengthAt d T
  have hl : 0 < L := Real.rpow_pos_of_pos ht _
  have he : (∫ ω, uniformCost p (flatAt L) (box 0 L)
      (blowUp L (torusOccupation W Y T ω)) ∂P) =
      L ^ (p + 2) * ∫ ω, uniformCost p flatDistance (fundamentalCube d)
        (torusOccupation W Y T ω) ∂P := by
    rw [← integral_const_mul]
    exact integral_congr_ae ((ae_torusOccupation_fundamentalCube_ne_top hS T).mono
      fun _ h ↦ torus_blowUp hl h p)
  unfold torusPerVolume
  dsimp only
  rw [he, box_real_volume _ hl.le]
  exact rescaled_cost hd ht p _

end
end SharpTorus
