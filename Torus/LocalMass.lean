module

public import Torus.HeatKernel
public import Torus.Compat

@[expose] public section

/-!
# Almost-Sure Finiteness of Local Ball and Torus Occupation Masses

This module provides the immediate local finiteness results needed for transport measurability
and integration, built directly on `Torus.Brownian`, `Torus.Increments`, and `Torus.HeatKernel`:

- `ae_ballOccupation_unitBall_ne_top`: for `d ≥ 3` and any `BrownianSample` on `ballInitial d`
  (proved more generally for any initial law `μ`), `∀ n, ∀ᵐ ω ∂P, ballOccupation W Y n ω (unitBall d) ≠ ⊤`.
- `ae_torusOccupation_fundamentalCube_ne_top`: for any `BrownianSample` on
  `volume.restrict (fundamentalCube d)` (and any initial law `μ`) and all `T : ℝ`,
  `∀ᵐ ω ∂P, torusOccupation W Y T ω (fundamentalCube d) ≠ ⊤`, with exact mass `ENNReal.ofReal T`.

## Proof Chains Ranked

1. **Expectation finiteness via checked `lintegral_heatOp_indicator_le` + `ae_lt_top` (adopted):**
   - For the ball: `unitBall d` is open (hence measurable) and contained in `[-1, 1]^d`, so
     `volume (unitBall d) ≤ ENNReal.ofReal (2 ^ d)`. For `d ≥ 3`, `brownianSample_lintegral_ballOccupation`
     + `lintegral_path_eval` + `lintegral_heatOp_indicator_le` (from `Torus.HeatKernel`) bounds
     `∫⁻ ω, ballOccupation W Y n ω (unitBall d) ∂P` by an explicit finite constant
     `n * ENNReal.ofReal (C_d)` for any initial measure `μ`, whence `ae_lt_top` immediately yields
     almost-sure finiteness (zero sphere-potential or stopping-time machinery needed).
   - For the torus: `torusOccupation_fundamentalCube` (from `Torus.Increments`) already gives
     `torusOccupation W Y T ω (fundamentalCube d) = ENNReal.ofReal T` deterministically on every
     continuous path; applying `brownianSample_ae_continuous_all` immediately gives a.e. equality
     with `ENNReal.ofReal T ≠ ⊤` for all `T : ℝ`.

2. **Transience / last-exit time finiteness (`lim_{t → ∞} ‖W t‖ = ∞` a.e. for `d ≥ 3`):**
   Would show the occupation time of `unitBall d` is finite pathwise, but requires proving
   strong transience of `d`-dimensional Brownian motion, whereas Chain 1 uses 15 lines of
   already-checked heat-kernel integrals and additionally proves `L^1` integrability of the mass.
-/

namespace SharpTorus

open Filter MeasureTheory ProbabilityTheory OMA.S_arxiv_2307_10325
open scoped NNReal ENNReal BigOperators Topology

noncomputable section

/-! ### Section 1: Measurability and finite volume of `unitBall d` -/

lemma heat_continuous_euclideanNorm (d : ℕ) : Continuous (euclideanNorm (d := d)) := by
  unfold euclideanNorm
  refine Real.continuous_sqrt.comp ?_
  refine continuous_finsetSum Finset.univ fun j _ => ?_
  exact (continuous_apply j).pow 2

lemma measurable_euclideanNorm (d : ℕ) : Measurable (euclideanNorm (d := d)) :=
  (heat_continuous_euclideanNorm d).measurable

lemma isOpen_unitBall (d : ℕ) : IsOpen (unitBall d) :=
  isOpen_lt (heat_continuous_euclideanNorm d) continuous_const

lemma measurableSet_unitBall (d : ℕ) : MeasurableSet (unitBall d) :=
  (isOpen_unitBall d).measurableSet

lemma abs_coord_le_euclideanNorm {d : ℕ} (x : Vec d) (j : Fin d) :
    |x j| ≤ euclideanNorm x := by
  have hsq : (x j) ^ 2 ≤ (euclideanNorm x) ^ 2 := by
    rw [euclideanNorm_sq]
    exact Finset.single_le_sum (fun i _ => sq_nonneg (x i)) (Finset.mem_univ j)
  have h1 : |x j| = Real.sqrt ((x j) ^ 2) := (Real.sqrt_sq_eq_abs (x j)).symm
  rw [h1]
  calc
    Real.sqrt ((x j) ^ 2) ≤ Real.sqrt ((euclideanNorm x) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = euclideanNorm x := Real.sqrt_sq (heat_euclideanNorm_nonneg x)

lemma unitBall_subset_cube (d : ℕ) :
    unitBall d ⊆ Set.univ.pi (fun _ : Fin d => Set.Icc (-1 : ℝ) 1) := by
  intro x hx j _
  have habs : |x j| < 1 := lt_of_le_of_lt (abs_coord_le_euclideanNorm x j) hx
  rw [Set.mem_Icc]
  exact abs_le.mp habs.le

lemma volume_unitBall_le_two_pow (d : ℕ) :
    (volume : Measure (Vec d)) (unitBall d) ≤ ENNReal.ofReal ((2 : ℝ) ^ d) := by
  calc
    (volume : Measure (Vec d)) (unitBall d)
        ≤ (volume : Measure (Vec d)) (Set.univ.pi fun _ : Fin d => Set.Icc (-1 : ℝ) 1) :=
          measure_mono (unitBall_subset_cube d)
    _ = ∏ _j : Fin d, (volume : Measure ℝ) (Set.Icc (-1 : ℝ) 1) := by
          rw [volume_pi, Measure.pi_pi]
    _ = ENNReal.ofReal ((2 : ℝ) ^ d) := by
          simp only [Real.volume_Icc, sub_neg_eq_add, Finset.prod_const, Finset.card_univ,
            Fintype.card_fin]
          rw [show (1 : ℝ) + 1 = 2 by norm_num, ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 2)]

lemma volume_unitBall_ne_top (d : ℕ) :
    (volume : Measure (Vec d)) (unitBall d) ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top (volume_unitBall_le_two_pow d)

/-! ### Section 2: Finite expected mass and a.e. finiteness for `ballOccupation` (`d ≥ 3`) -/

section BallLocalMass

variable {d : ℕ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  {W : Motion d Ω} {Y : ℕ → Ω → Vec d} {μ : Measure (Vec d)}

lemma lintegral_singleOccupation_apply_le_of_volume_le (hd : 3 ≤ d)
    (hS : BrownianSample P W Y μ) (i : ℕ)
    {A : Set (Vec d)} (hA : MeasurableSet A) {C r : ℝ} (hC : 0 ≤ C) (hr : 0 < r)
    (hvol : volume A ≤ ENNReal.ofReal (C * r ^ d)) :
    ∫⁻ ω, Measure.map (path W Y i ω) (volume.restrict (Set.Ici (0 : ℝ))) A ∂P ≤
      ENNReal.ofReal
        ((1 + 2 * (C * (2 * Real.pi) ^ (-(d : ℝ) / 2)) / ((d : ℝ) - 2)) * r ^ 2) := by
  have hd2 : 2 < d := by omega
  have : IsProbabilityMeasure P := brownianSample_isProbabilityMeasure hS
  have hμ_prob : IsProbabilityMeasure μ := by
    rw [← (hS.2.2.2.1 0).2]
    exact SharpTorus.isProbabilityMeasure_map (hS.2.2.2.1 0).1
  have hind : Measurable (A.indicator (1 : Vec d → ℝ≥0∞)) := measurable_const.indicator hA
  have h1 : ∀ ω, Measure.map (path W Y i ω) (volume.restrict (Set.Ici (0 : ℝ))) A =
      ∫⁻ x, A.indicator (1 : Vec d → ℝ≥0∞) x
        ∂Measure.map (path W Y i ω) (volume.restrict (Set.Ici (0 : ℝ))) := fun ω =>
    (lintegral_indicator_one hA).symm
  simp_rw [h1]
  rw [brownianSample_lintegral_singleOccupation hS i hind]
  have h2 : ∀ t : ℝ, ∫⁻ ω, A.indicator (1 : Vec d → ℝ≥0∞) (path W Y i ω t) ∂P =
      ∫⁻ y, heatOp t.toNNReal (A.indicator 1) y ∂μ := fun t =>
    lintegral_path_eval hS i t hind
  simp_rw [h2]
  have hmeas_hy : Measurable (fun q : ℝ × Vec d => heatOp q.1.toNNReal (A.indicator 1) q.2) :=
    measurable_heatOp_uncurry hind
  rw [← lintegral_prod (μ := volume.restrict (Set.Ici (0 : ℝ))) (ν := μ) _ hmeas_hy.aemeasurable,
    lintegral_prod_symm' (μ := volume.restrict (Set.Ici (0 : ℝ))) (ν := μ) _ hmeas_hy]
  let M : ℝ≥0∞ := ENNReal.ofReal
    ((1 + 2 * (C * (2 * Real.pi) ^ (-(d : ℝ) / 2)) / ((d : ℝ) - 2)) * r ^ 2)
  calc
    ∫⁻ y, (∫⁻ t : ℝ in Set.Ici (0 : ℝ), heatOp t.toNNReal (A.indicator 1) y) ∂μ
        ≤ ∫⁻ _y, M ∂μ := lintegral_mono fun y => lintegral_heatOp_indicator_le hd2 hA hC hr hvol y
    _ = M := by rw [lintegral_const, measure_univ, mul_one]

lemma lintegral_ballOccupation_apply_le_of_volume_le (hd : 3 ≤ d)
    (hS : BrownianSample P W Y μ) (n : ℕ)
    {A : Set (Vec d)} (hA : MeasurableSet A) {C r : ℝ} (hC : 0 ≤ C) (hr : 0 < r)
    (hvol : volume A ≤ ENNReal.ofReal (C * r ^ d)) :
    ∫⁻ ω, ballOccupation W Y n ω A ∂P ≤
      (n : ℝ≥0∞) * ENNReal.ofReal
        ((1 + 2 * (C * (2 * Real.pi) ^ (-(d : ℝ) / 2)) / ((d : ℝ) - 2)) * r ^ 2) := by
  have hsum : ∀ ω, ballOccupation W Y n ω A =
      ∑ i ∈ Finset.range n,
        Measure.map (path W Y i ω) (volume.restrict (Set.Ici (0 : ℝ))) A := by
    intro ω
    unfold ballOccupation
    rw [Measure.finsetSum_apply]
  simp_rw [hsum]
  rw [lintegral_finsetSum']
  · let M : ℝ≥0∞ := ENNReal.ofReal
      ((1 + 2 * (C * (2 * Real.pi) ^ (-(d : ℝ) / 2)) / ((d : ℝ) - 2)) * r ^ 2)
    calc
      ∑ i ∈ Finset.range n,
          ∫⁻ ω, Measure.map (path W Y i ω) (volume.restrict (Set.Ici (0 : ℝ))) A ∂P
          ≤ ∑ _i ∈ Finset.range n, M :=
            Finset.sum_le_sum fun i _ =>
              lintegral_singleOccupation_apply_le_of_volume_le hd hS i hA hC hr hvol
      _ = (n : ℝ≥0∞) * M := by simp
  · intro i _
    exact (Measure.measurable_coe hA).comp_aemeasurable
      (brownianSample_aemeasurable_singleOccupation hS i)

lemma lintegral_ballOccupation_unitBall_lt_top (hd : 3 ≤ d)
    (hS : BrownianSample P W Y μ) (n : ℕ) :
    ∫⁻ ω, ballOccupation W Y n ω (unitBall d) ∂P < ⊤ := by
  have hvol : (volume : Measure (Vec d)) (unitBall d) ≤ ENNReal.ofReal (1 * (2 : ℝ) ^ d) := by
    simpa only [one_mul] using volume_unitBall_le_two_pow d
  have hle := lintegral_ballOccupation_apply_le_of_volume_le hd hS n
    (measurableSet_unitBall d) zero_le_one (by norm_num : (0 : ℝ) < 2) hvol
  exact lt_of_le_of_lt hle (ENNReal.mul_lt_top (ENNReal.natCast_lt_top n) ENNReal.ofReal_lt_top)

/-- Almost-sure finiteness of `ballOccupation W Y n ω (unitBall d)` for any `BrownianSample`
in dimension `d ≥ 3` (any initial law `μ`). -/
theorem ae_ballOccupation_unitBall_ne_top_of_sample (hd : 3 ≤ d)
    (hS : BrownianSample P W Y μ) (n : ℕ) :
    ∀ᵐ ω ∂P, ballOccupation W Y n ω (unitBall d) ≠ ⊤ := by
  have hmeas : AEMeasurable (fun ω => ballOccupation W Y n ω (unitBall d)) P :=
    (Measure.measurable_coe (measurableSet_unitBall d)).comp_aemeasurable
      (brownianSample_aemeasurable_ballOccupation hS n)
  filter_upwards [ae_lt_top' hmeas (lintegral_ballOccupation_unitBall_lt_top hd hS n).ne] with ω hω
  exact hω.ne

/-- Almost-sure finiteness of `ballOccupation W Y n ω (unitBall d)` on the public ball law
`ballInitial d` for `d ≥ 3`. -/
theorem ae_ballOccupation_unitBall_ne_top (hd : 3 ≤ d)
    (hS : BrownianSample P W Y (ballInitial d)) :
    ∀ n : ℕ, ∀ᵐ ω ∂P, ballOccupation W Y n ω (unitBall d) ≠ ⊤ :=
  fun n => ae_ballOccupation_unitBall_ne_top_of_sample hd hS n

/-- Almost-sure finiteness of `ballOccupation W Y n ω A` on any finite-volume Borel set `A`
for `d ≥ 3`. -/
theorem ae_ballOccupation_apply_ne_top (hd : 3 ≤ d)
    (hS : BrownianSample P W Y μ) (n : ℕ)
    {A : Set (Vec d)} (hA : MeasurableSet A) (hvol : volume A ≠ ⊤) :
    ∀ᵐ ω ∂P, ballOccupation W Y n ω A ≠ ⊤ := by
  have hvol_le : volume A ≤ ENNReal.ofReal ((volume A).toReal * (1 : ℝ) ^ d) := by
    simp [ENNReal.ofReal_toReal hvol]
  have hle := lintegral_ballOccupation_apply_le_of_volume_le hd hS n hA
    ENNReal.toReal_nonneg zero_lt_one hvol_le
  have hlt : ∫⁻ ω, ballOccupation W Y n ω A ∂P < ⊤ :=
    lt_of_le_of_lt hle (ENNReal.mul_lt_top (ENNReal.natCast_lt_top n) ENNReal.ofReal_lt_top)
  have hmeas : AEMeasurable (fun ω => ballOccupation W Y n ω A) P :=
    (Measure.measurable_coe hA).comp_aemeasurable
      (brownianSample_aemeasurable_ballOccupation hS n)
  filter_upwards [ae_lt_top' hmeas hlt.ne] with ω hω
  exact hω.ne

end BallLocalMass

/-! ### Section 3: Exact mass and a.e. finiteness for `torusOccupation` -/

section TorusLocalMass

variable {d : ℕ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  {W : Motion d Ω} {Y : ℕ → Ω → Vec d} {μ : Measure (Vec d)}

/-- Almost surely, `torusOccupation W Y T ω (fundamentalCube d) = ENNReal.ofReal T` for all `T : ℝ`. -/
theorem ae_torusOccupation_fundamentalCube_eq_of_sample
    (hS : BrownianSample P W Y μ) (T : ℝ) :
    ∀ᵐ ω ∂P, torusOccupation W Y T ω (fundamentalCube d) = ENNReal.ofReal T := by
  filter_upwards [brownianSample_ae_continuous_all hS] with ω hω
  exact torusOccupation_fundamentalCube W Y T ω (hω 0)

/-- Almost-sure finiteness of `torusOccupation W Y T ω (fundamentalCube d)` for any `BrownianSample`
and any real `T`. -/
theorem ae_torusOccupation_fundamentalCube_ne_top_of_sample
    (hS : BrownianSample P W Y μ) (T : ℝ) :
    ∀ᵐ ω ∂P, torusOccupation W Y T ω (fundamentalCube d) ≠ ⊤ := by
  filter_upwards [ae_torusOccupation_fundamentalCube_eq_of_sample hS T] with ω hω
  rw [hω]
  exact ENNReal.ofReal_ne_top

/-- Almost-sure finiteness of `torusOccupation W Y T ω (fundamentalCube d)` on the public torus law
`volume.restrict (fundamentalCube d)` for all real `T`. -/
theorem ae_torusOccupation_fundamentalCube_ne_top
    (hS : BrownianSample P W Y ((volume : Measure (Vec d)).restrict (fundamentalCube d)))
    (T : ℝ) :
    ∀ᵐ ω ∂P, torusOccupation W Y T ω (fundamentalCube d) ≠ ⊤ :=
  ae_torusOccupation_fundamentalCube_ne_top_of_sample hS T

end TorusLocalMass

end

end SharpTorus
