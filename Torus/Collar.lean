module

public import Torus.GridSize
public import Torus.Compat

@[expose] public section

namespace SharpTorus

open Filter MeasureTheory OMA.S_arxiv_2307_10325
open scoped ENNReal Topology

noncomputable section

/-- Thin boundary collar of width `Real.sqrt d * R` inside `openBallAt d L`. -/
def ballCollar (d : ℕ) (L R : ℝ) : Set (Vec d) :=
  openBallAt d L \ openBallAt d (L - Real.sqrt d * R)

lemma measurableSet_openBallAt (d : ℕ) (L : ℝ) : MeasurableSet (openBallAt d L) :=
  measurableSet_lt continuous_euclideanNorm.measurable measurable_const

lemma measurableSet_ballCollar (d : ℕ) (L R : ℝ) : MeasurableSet (ballCollar d L R) :=
  (measurableSet_openBallAt d L).diff (measurableSet_openBallAt d (L - Real.sqrt d * R))

lemma volume_openBallAt_ne_top_of_pos (d : ℕ) {L : ℝ} (hL : 0 < L) :
    (volume : Measure (Vec d)) (openBallAt d L) ≠ ∞ := by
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
  rw [he, hv]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (volume_unitBall_ne_top d)

/-- Exact relative volume identity for `ballCollar d L R` whenever `Real.sqrt d * R < L` and `R > 0`. -/
lemma ballCollar_volume_ratio_eq {d : ℕ} {L R : ℝ} (hR : 0 < R) (hLR : Real.sqrt d * R < L) :
    volume.real (ballCollar d L R) / volume.real (openBallAt d L) =
      1 - (1 - Real.sqrt d * R / L) ^ d := by
  have hsub_pos : 0 < L - Real.sqrt d * R := sub_pos.mpr hLR
  have hL_pos : 0 < L := lt_of_le_of_lt (by positivity) hLR
  have hsub : openBallAt d (L - Real.sqrt d * R) ⊆ openBallAt d L := by
    intro y hy
    change euclideanNorm y < L - Real.sqrt d * R at hy
    change euclideanNorm y < L
    have hnn : 0 ≤ Real.sqrt d * R := by positivity
    linarith
  have hdiff : volume.real (ballCollar d L R) =
      volume.real (openBallAt d L) - volume.real (openBallAt d (L - Real.sqrt d * R)) :=
    measureReal_sdiff hsub (measurableSet_openBallAt d (L - Real.sqrt d * R))
      (volume_openBallAt_ne_top_of_pos d hL_pos)
  rw [hdiff, ball_dilated_volume hL_pos, ball_dilated_volume hsub_pos]
  have hvol_pos : 0 < (volume (unitBall d)).toReal :=
    ENNReal.toReal_pos (volume_unitBall_pos d).ne' (volume_unitBall_ne_top d)
  have hLd_pos : 0 < L ^ d := pow_pos hL_pos d
  have hratio : (L - Real.sqrt d * R) / L = 1 - Real.sqrt d * R / L := by
    rw [sub_div, div_self hL_pos.ne']
  rw [← hratio, div_pow]
  field_simp [hvol_pos.ne', hLd_pos.ne']

/-- The relative volume of `ballCollar d L R` inside `openBallAt d L` vanishes as `L → ∞`. -/
theorem collar_ratio {d : ℕ} (hd : 3 ≤ d) {R : ℝ} (hR : 0 < R) :
    Tendsto (fun L : ℝ ↦ volume.real (ballCollar d L R) / volume.real (openBallAt d L))
      atTop (𝓝 0) := by
  have : 0 < d := by omega
  have hlim : Tendsto (fun L : ℝ => 1 - (1 - Real.sqrt d * R / L) ^ d) atTop (𝓝 0) := by
    have hdiv : Tendsto (fun L : ℝ => Real.sqrt d * R / L) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have hsub : Tendsto (fun L : ℝ => 1 - Real.sqrt d * R / L) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub hdiv
    have hpow : Tendsto (fun L : ℝ => (1 - Real.sqrt d * R / L) ^ d) atTop (𝓝 ((1 - 0) ^ d)) :=
      hsub.pow d
    have h1 : Tendsto (fun L : ℝ => 1 - (1 - Real.sqrt d * R / L) ^ d) atTop
        (𝓝 (1 - (1 - 0) ^ d)) :=
      tendsto_const_nhds.sub hpow
    simpa only [sub_zero, one_pow, sub_self] using h1
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (Real.sqrt d * R)] with L hL
  exact (ballCollar_volume_ratio_eq hR hL).symm

/-- Any half-open box `box x r` (`0 < r ≤ R`) not contained in `openBallAt d L` meets
`openBallAt d L` solely inside `ballCollar d L R`. -/
theorem box_in_collar {d : ℕ} {x : Vec d} {L r R : ℝ} (hr : 0 < r) (hrR : r ≤ R)
    (h : ¬ box x r ⊆ openBallAt d L) :
    openBallAt d L ∩ box x r ⊆ ballCollar d L R := by
  have hex : ∃ z : Vec d, z ∈ box x r ∧ z ∉ openBallAt d L := by
    by_contra hall
    push Not at hall
    exact h hall
  rcases hex with ⟨z, hz_box, hz_out⟩
  have hz_ge : L ≤ euclideanNorm z := not_lt.mp hz_out
  intro y hy
  refine ⟨hy.1, ?_⟩
  change ¬ euclideanNorm y < L - Real.sqrt d * R
  rw [not_lt]
  have hdiam : euclideanNorm (z - y) ≤ Real.sqrt d * r :=
    box_diameter x hr.le z hz_box y hy.2
  have hdiamR : euclideanNorm (z - y) ≤ Real.sqrt d * R :=
    hdiam.trans (mul_le_mul_of_nonneg_left hrR (Real.sqrt_nonneg _))
  have htri : euclideanNorm z ≤ euclideanNorm (z - y) + euclideanNorm y := by
    rw [norm_identification, norm_identification, norm_identification]
    have hadd : WithLp.toLp 2 z = WithLp.toLp 2 (z - y) + WithLp.toLp 2 y := by
      ext j
      simp
    rw [hadd]
    exact norm_add_le _ _
  linarith

end

end SharpTorus
