module

public import Torus.AveragedLower
public import Torus.LowerCost
public import Torus.Compat

@[expose] public section

/-! Force a positive cost by catching paths on a time grid. This argument
does not require convergence in distribution of any random fields. -/

namespace SharpTorus
open MeasureTheory Filter OMA.S_arxiv_2307_10325
open scoped ENNReal

variable {d n : ℕ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  {W : Motion d Ω} {Y : ℕ → Ω → Vec d} {r p α H T : ℝ}

theorem finite_ball_lower (hd : 3 ≤ d) (hp : 0 < p) (hs : BrownianSample P W Y (ballInitial d))
    (hn : 0 < n) (hr : 0 < r) (ha : 0 < α)
    (hh : ∀ i, ENNReal.ofReal (meanBall d / 2) ≤ ∫⁻ t in Set.Icc (0 : ℝ) H, ∫⁻ ω,
      (unitBall d).indicator (1 : Vec d → ℝ≥0∞) (path W Y i ω t) ∂P)
    (hl : (d : ℝ) * α * H ≤ meanBall d / 4)
    (hgrid : (n : ℝ) * ((⌊H / (α*r^2)⌋₊ : ℝ) + 1) * (4*r)^d ≤
      (volume (unitBall d)).toReal / 8) :
    r ^ p * (ballMass d n / 8) ≤
      ∫ ω, uniformCost p euclid (unitBall d) (ballOccupation W Y n ω) ∂P := by
  have hx : 0 < (n : ℝ) / ballCapacity d := div_pos (by positivity) (capacity_pos hd)
  have hv : 0 < ballMass d n := mul_pos hx
    (ENNReal.toReal_pos (volume_unitBall_pos d).ne' (volume_unitBall_ne_top d))
  have hm : (∫⁻ ω, ballOccupation W Y n ω (unitBall d) ∂P) = ENNReal.ofReal (ballMass d n) := by
    rw [ballOccupation_first_moment_unitBall hd hs, ballMass, ENNReal.ofReal_mul hx.le,
      ENNReal.ofReal_toReal (volume_unitBall_ne_top d)]
  refine averaged_lower (integrable_ball_cost hp hd hs n)
    (fun ω ↦ uniformCost_nonneg p (fun x y ↦ euclideanNorm_nonneg (x-y)) _ _)
    hv hr hm (ball_capture hd hs hr ha hh hl n) ?_
  filter_upwards [ae_ballOccupation_unitBall_ne_top hd hs n, ball_caught_le hs hr ha n H]
    with ω hw hc
  let U := plainTubes (unitBall d)
  have hB := U.forest_count (X := tracks W Y ω) hr hgrid
  exact (mul_le_mul_right hc _).trans (lower_cost
    (isCompact_univ_pi fun _ ↦ isCompact_Icc) (measurableSet_unitBall d) (unitBall_subset_cube d)
    (volume_unitBall_pos d).ne' hw hp hr
    (continuous_euclideanNorm.comp (continuous_fst.sub continuous_snd))
    (fun x y ↦ euclideanNorm_nonneg (x-y)) U.measurable_forest U.measurable_forest hB
    U.forest_enlarge)

theorem finite_torus_lower (hp : 0 < p) (hs : BrownianSample P W Y (phase d))
    (ht : 0 < T) (hr : 0 < r) (ha : 0 < α) (hl : (d : ℝ) * α ≤ 1 / 4)
    (hgrid : ((⌊T / (α*r^2)⌋₊ : ℝ) + 1) * (4*r)^d ≤ 1 / 8) :
    r ^ p * (T / 8) ≤ ∫ ω, uniformCost p flatDistance (fundamentalCube d)
      (torusOccupation W Y T ω) ∂P := by
  have := brownianSample_isProbabilityMeasure hs
  have hm : (∫⁻ ω, torusOccupation W Y T ω (fundamentalCube d) ∂P) = ENNReal.ofReal T := by
    rw [lintegral_congr_ae (ae_torusOccupation_fundamentalCube_eq_of_sample hs T)]
    simp
  refine averaged_lower (integrable_torus_cost hp hs T)
    (fun ω ↦ uniformCost_nonneg p flatDistance_nonneg _ _) ht hr hm
    (torus_capture hs ht hr ha hl) ?_
  filter_upwards [ae_torusOccupation_fundamentalCube_ne_top hs T, torus_caught_le hs hr ha T]
    with ω hw hc
  let U := wrappedTubes d
  have hB := U.forest_count (X := tracks W Y ω) (n := 1) (H := T) (δ := α*r^2) hr
    (by simpa only [Nat.cast_one, one_mul, volume_fundamentalCube, ENNReal.toReal_one] using hgrid)
  have hsub : fundamentalCube d ⊆ Set.univ.pi (fun _ : Fin d ↦ Set.Icc (0 : ℝ) 1) :=
    fun _ h i _ ↦ ⟨(h i).1, (h i).2.le⟩
  exact (mul_le_mul_right hc _).trans (lower_cost
    (isCompact_univ_pi fun _ ↦ isCompact_Icc) (measurableSet_fundamentalCube d) hsub
    (by rw [volume_fundamentalCube]; exact one_ne_zero) hw hp hr continuous_flatDistance
    flatDistance_nonneg U.measurable_forest U.measurable_forest hB U.forest_enlarge)

end SharpTorus
