module

public import Torus.Variance
public import Torus.Compat

@[expose] public section

namespace SharpTorus

open MeasureTheory ProbabilityTheory OMA.S_arxiv_2307_10325
open scoped ENNReal BigOperators

noncomputable section

/-! ### Section 1: Finite Cauchy--Schwarz and deterministic partition discrepancy lemma -/

/-- Finite Cauchy--Schwarz for square roots:
`∑ i, √(v i) ≤ √(card ι * ∑ i, v i)` for any nonnegative `v : ι → ℝ`. -/
lemma sum_sqrt_le_sqrt_card_mul_sum {ι : Type*} [Fintype ι] {v : ι → ℝ}
    (hv : ∀ i : ι, 0 ≤ v i) :
    (∑ i : ι, Real.sqrt (v i)) ≤ Real.sqrt ((Fintype.card ι : ℝ) * ∑ i : ι, v i) := by
  let a : ι → ℝ := fun i => Real.sqrt (v i)
  have ha_nn : ∀ i : ι, 0 ≤ a i := fun i => Real.sqrt_nonneg (v i)
  have hsum_nn : 0 ≤ ∑ i : ι, a i := Finset.sum_nonneg fun i _ => ha_nn i
  have hsq_eq : ∀ i : ι, (a i) ^ 2 = v i := fun i => Real.sq_sqrt (hv i)
  have hdouble_nn : 0 ≤ ∑ i : ι, ∑ j : ι, (a i - a j) ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hexp : (∑ i : ι, ∑ j : ι, (a i - a j) ^ 2) =
      2 * (Fintype.card ι : ℝ) * (∑ i : ι, (a i) ^ 2) - 2 * (∑ i : ι, a i) ^ 2 := by
    have hinner : ∀ i : ι, (∑ j : ι, (a i - a j) ^ 2) =
        (Fintype.card ι : ℝ) * (a i) ^ 2 - 2 * (a i * (∑ j : ι, a j)) + ∑ j : ι, (a j) ^ 2 := by
      intro i
      have hterm : ∀ j : ι, (a i - a j) ^ 2 = (a i) ^ 2 - (2 * a i) * a j + (a j) ^ 2 :=
        fun j => by ring
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
      ring
    simp_rw [hinner, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, pow_two]
    ring
  have hsq_le : (∑ i : ι, a i) ^ 2 ≤ (Fintype.card ι : ℝ) * ∑ i : ι, v i := by
    have h1 : (∑ i : ι, a i) ^ 2 ≤ (Fintype.card ι : ℝ) * ∑ i : ι, (a i) ^ 2 := by linarith
    simpa only [hsq_eq] using h1
  rw [← Real.sqrt_sq hsum_nn]
  exact Real.sqrt_le_sqrt hsq_le

/-- Deterministic pointwise bound relating the parent-normalized child mass discrepancy
(exactly as in `uniformCost_merge_le`) to twice the sum of child deviations from volume. -/
lemma partition_discrepancy_le_two_sum {d : ℕ} {ι : Type*} [Fintype ι]
    {μ : Measure (Vec d)} {S : Set (Vec d)} {A : ι → Set (Vec d)}
    (hA : ∀ i : ι, MeasurableSet (A i))
    (hdisj : Pairwise fun i j => Disjoint (A i) (A j))
    (hcover : S = ⋃ i : ι, A i)
    (hμS : μ S ≠ ∞) (hvolStop : volume S ≠ ∞) :
    (∑ i : ι, |(μ (A i)).toReal - (μ S / volume S * volume (A i)).toReal|) ≤
      2 * ∑ i : ι, |(μ (A i)).toReal - volume.real (A i)| := by
  have hAS : ∀ i : ι, A i ⊆ S := fun i => hcover ▸ Set.subset_iUnion A i
  have hμA_ne : ∀ i : ι, μ (A i) ≠ ∞ := fun i =>
    ne_top_of_le_ne_top hμS (measure_mono (hAS i))
  have hvolA_ne : ∀ i : ι, volume (A i) ≠ ∞ := fun i =>
    ne_top_of_le_ne_top hvolStop (measure_mono (hAS i))
  by_cases hvolS0 : volume S = 0
  · have hvolA0 : ∀ i : ι, volume (A i) = 0 := fun i =>
      measure_mono_null (hAS i) hvolS0
    have hterm : ∀ i : ι,
        |(μ (A i)).toReal - (μ S / volume S * volume (A i)).toReal| =
          |(μ (A i)).toReal - volume.real (A i)| := fun i => by
      simp [measureReal_def, hvolA0 i]
    simp_rw [hterm]
    have hnn : 0 ≤ ∑ i : ι, |(μ (A i)).toReal - volume.real (A i)| :=
      Finset.sum_nonneg fun _ _ => abs_nonneg _
    linarith
  · have hμ_sum : μ S = ∑ i : ι, μ (A i) := by
      rw [hcover, measure_iUnion hdisj hA, tsum_fintype]
    have hvol_sum : volume S = ∑ i : ι, volume (A i) := by
      rw [hcover, measure_iUnion hdisj hA, tsum_fintype]
    have hM_eq : (μ S).toReal = ∑ i : ι, (μ (A i)).toReal := by
      rw [hμ_sum, ENNReal.toReal_sum fun i _ => hμA_ne i]
    have hV_eq : volume.real S = ∑ i : ι, volume.real (A i) := by
      simp only [measureReal_def]
      rw [hvol_sum, ENNReal.toReal_sum fun i _ => hvolA_ne i]
    have hV_pos : 0 < volume.real S := by
      rw [measureReal_def]
      exact ENNReal.toReal_pos hvolS0 hvolStop
    have hterm_eq : ∀ i : ι,
        (μ S / volume S * volume (A i)).toReal =
          ((μ S).toReal / volume.real S) * volume.real (A i) := fun i => by
      rw [ENNReal.toReal_mul, ENNReal.toReal_div, measureReal_def, measureReal_def]
    have hpt : ∀ i : ι,
        |(μ (A i)).toReal - (μ S / volume S * volume (A i)).toReal| ≤
          |(μ (A i)).toReal - volume.real (A i)| +
            (|(μ S).toReal - volume.real S| / volume.real S) * volume.real (A i) := by
      intro i
      rw [hterm_eq i]
      have hsplit :
          (μ (A i)).toReal - (μ S).toReal / volume.real S * volume.real (A i) =
            ((μ (A i)).toReal - volume.real (A i)) -
              (((μ S).toReal - volume.real S) / volume.real S) * volume.real (A i) := by
        field_simp [hV_pos.ne']
        ring
      rw [hsplit]
      calc
        |((μ (A i)).toReal - volume.real (A i)) -
            (((μ S).toReal - volume.real S) / volume.real S) * volume.real (A i)|
            ≤ |(μ (A i)).toReal - volume.real (A i)| +
                |(((μ S).toReal - volume.real S) / volume.real S) * volume.real (A i)| :=
              abs_sub _ _
        _ = |(μ (A i)).toReal - volume.real (A i)| +
              (|(μ S).toReal - volume.real S| / volume.real S) * volume.real (A i) := by
              rw [abs_mul, abs_div, abs_of_pos hV_pos, abs_of_nonneg measureReal_nonneg]
    have hsum_abs : |(μ S).toReal - volume.real S| ≤
        ∑ i : ι, |(μ (A i)).toReal - volume.real (A i)| := by
      rw [hM_eq, hV_eq, ← Finset.sum_sub_distrib]
      exact Finset.abs_sum_le_sum_abs _ _
    calc
      ∑ i : ι, |(μ (A i)).toReal - (μ S / volume S * volume (A i)).toReal|
          ≤ ∑ i : ι, (|(μ (A i)).toReal - volume.real (A i)| +
              (|(μ S).toReal - volume.real S| / volume.real S) * volume.real (A i)) :=
            Finset.sum_le_sum fun i _ => hpt i
      _ = (∑ i : ι, |(μ (A i)).toReal - volume.real (A i)|) +
            (|(μ S).toReal - volume.real S| / volume.real S) * (∑ i : ι, volume.real (A i)) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ = (∑ i : ι, |(μ (A i)).toReal - volume.real (A i)|) + |(μ S).toReal - volume.real S| := by
            rw [← hV_eq, div_mul_cancel₀ _ hV_pos.ne']
      _ ≤ 2 * ∑ i : ι, |(μ (A i)).toReal - volume.real (A i)| := by linarith

/-! ### Section 2: Abstract expectation-level discrepancy bounds -/

section AbstractDiscrepancy

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- Expectation of the child discrepancy sum is integrable and bounded by twice the sum of child
standard deviations from volume, for any random measure `μ` with finite `S`-mass a.e. and
`L^2`-integrable child volume deviations. -/
theorem integral_partition_discrepancy_le_two_sum_std [IsProbabilityMeasure P]
    {ι : Type*} [Fintype ι]
    {μ : Ω → Measure (Vec d)} {S : Set (Vec d)} {A : ι → Set (Vec d)}
    (hA : ∀ i : ι, MeasurableSet (A i))
    (hdisj : Pairwise fun i j => Disjoint (A i) (A j))
    (hcover : S = ⋃ i : ι, A i)
    (hvolStop : volume S ≠ ∞)
    (hμS_fin : ∀ᵐ ω ∂P, μ ω S ≠ ∞)
    (hmeasS : AEMeasurable (fun ω => (μ ω S).toReal) P)
    (hmeasA : ∀ i : ι, AEMeasurable (fun ω => (μ ω (A i)).toReal) P)
    (hvarA : ∀ i : ι, Integrable (fun ω => ((μ ω (A i)).toReal - volume.real (A i)) ^ 2) P) :
    Integrable (fun ω => ∑ i : ι,
        |(μ ω (A i)).toReal - (μ ω S / volume S * volume (A i)).toReal|) P ∧
      ∫ ω, (∑ i : ι, |(μ ω (A i)).toReal - (μ ω S / volume S * volume (A i)).toReal|) ∂P ≤
        2 * ∑ i : ι, Real.sqrt (∫ ω, ((μ ω (A i)).toReal - volume.real (A i)) ^ 2 ∂P) := by
  have hAS : ∀ i : ι, A i ⊆ S := fun i => hcover ▸ Set.subset_iUnion A i
  have hcs : ∀ i : ι,
      Integrable (fun ω => |(μ ω (A i)).toReal - volume.real (A i)|) P ∧
        ∫ ω, |(μ ω (A i)).toReal - volume.real (A i)| ∂P ≤
          Real.sqrt (∫ ω, ((μ ω (A i)).toReal - volume.real (A i)) ^ 2 ∂P) := fun i =>
    integral_abs_le_sqrt_sq ((hmeasA i).sub aemeasurable_const).aestronglyMeasurable (hvarA i)
  have hrhs_int : Integrable (fun ω =>
      2 * ∑ i : ι, |(μ ω (A i)).toReal - volume.real (A i)|) P :=
    (integrable_finsetSum Finset.univ fun i _ => (hcs i).1).const_mul 2
  have hlhs_meas : AEStronglyMeasurable (fun ω =>
      ∑ i : ι, |(μ ω (A i)).toReal - (μ ω S / volume S * volume (A i)).toReal|) P := by
    by_cases hvolS0 : volume S = 0
    · have hvolA0 : ∀ i : ι, volume (A i) = 0 := fun i => measure_mono_null (hAS i) hvolS0
      have heq : (fun ω =>
          ∑ i : ι, |(μ ω (A i)).toReal - (μ ω S / volume S * volume (A i)).toReal|) =
          fun ω => ∑ i : ι, |(μ ω (A i)).toReal - 0| := by
        funext ω
        refine Finset.sum_congr rfl fun i _ => ?_
        simp [hvolA0 i]
      rw [heq]
      refine Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ => ?_
      exact continuous_abs.comp_aestronglyMeasurable
        ((hmeasA i).sub aemeasurable_const).aestronglyMeasurable
    · have hae : (fun ω =>
          ∑ i : ι, |(μ ω (A i)).toReal -
            ((μ ω S).toReal / volume.real S) * volume.real (A i)|) =ᵐ[P]
          fun ω => ∑ i : ι, |(μ ω (A i)).toReal - (μ ω S / volume S * volume (A i)).toReal| := by
        filter_upwards [hμS_fin] with ω _
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [ENNReal.toReal_mul, ENNReal.toReal_div, measureReal_def, measureReal_def]
      refine AEStronglyMeasurable.congr ?_ hae
      refine Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ => ?_
      have hsub : AEMeasurable (fun ω =>
          (μ ω (A i)).toReal - ((μ ω S).toReal / volume.real S) * volume.real (A i)) P :=
        (hmeasA i).sub ((hmeasS.div_const (volume.real S)).mul_const (volume.real (A i)))
      exact continuous_abs.comp_aestronglyMeasurable hsub.aestronglyMeasurable
  have hpt_ae : ∀ᵐ ω ∂P,
      ∑ i : ι, |(μ ω (A i)).toReal - (μ ω S / volume S * volume (A i)).toReal| ≤
        2 * ∑ i : ι, |(μ ω (A i)).toReal - volume.real (A i)| := by
    filter_upwards [hμS_fin] with ω hω
    exact partition_discrepancy_le_two_sum hA hdisj hcover hω hvolStop
  have hlhs_int : Integrable (fun ω =>
      ∑ i : ι, |(μ ω (A i)).toReal - (μ ω S / volume S * volume (A i)).toReal|) P := by
    refine hrhs_int.mono' hlhs_meas ?_
    filter_upwards [hpt_ae] with ω hω
    rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)]
    exact hω
  refine ⟨hlhs_int, ?_⟩
  calc
    ∫ ω, (∑ i : ι, |(μ ω (A i)).toReal - (μ ω S / volume S * volume (A i)).toReal|) ∂P
        ≤ ∫ ω, (2 * ∑ i : ι, |(μ ω (A i)).toReal - volume.real (A i)|) ∂P :=
          integral_mono_ae hlhs_int hrhs_int hpt_ae
    _ = 2 * ∑ i : ι, ∫ ω, |(μ ω (A i)).toReal - volume.real (A i)| ∂P := by
          rw [integral_const_mul, integral_finsetSum Finset.univ fun i _ => (hcs i).1]
    _ ≤ 2 * ∑ i : ι, Real.sqrt (∫ ω, ((μ ω (A i)).toReal - volume.real (A i)) ^ 2 ∂P) := by
          gcongr with i _
          exact (hcs i).2

/-- Closed-form Cauchy--Schwarz reduction from per-child variance bounds
`∫ (μ(A_i) - volume.real(A_i))^2 ≤ K * volume.real(A_i) * r^2` to
`2 * √(K * card ι * volume.real S) * r`. -/
theorem integral_partition_discrepancy_le_sqrt [IsProbabilityMeasure P]
    {ι : Type*} [Fintype ι]
    {μ : Ω → Measure (Vec d)} {S : Set (Vec d)} {A : ι → Set (Vec d)}
    (hA : ∀ i : ι, MeasurableSet (A i))
    (hdisj : Pairwise fun i j => Disjoint (A i) (A j))
    (hcover : S = ⋃ i : ι, A i)
    (hvolStop : volume S ≠ ∞)
    (hμS_fin : ∀ᵐ ω ∂P, μ ω S ≠ ∞)
    (hmeasS : AEMeasurable (fun ω => (μ ω S).toReal) P)
    (hmeasA : ∀ i : ι, AEMeasurable (fun ω => (μ ω (A i)).toReal) P)
    {K r : ℝ} (hK : 0 ≤ K) (hr : 0 ≤ r)
    (hvarA : ∀ i : ι,
      Integrable (fun ω => ((μ ω (A i)).toReal - volume.real (A i)) ^ 2) P ∧
        ∫ ω, ((μ ω (A i)).toReal - volume.real (A i)) ^ 2 ∂P ≤ K * volume.real (A i) * r ^ 2) :
    Integrable (fun ω => ∑ i : ι,
        |(μ ω (A i)).toReal - (μ ω S / volume S * volume (A i)).toReal|) P ∧
      ∫ ω, (∑ i : ι, |(μ ω (A i)).toReal - (μ ω S / volume S * volume (A i)).toReal|) ∂P ≤
        2 * Real.sqrt (K * (Fintype.card ι : ℝ) * volume.real S) * r := by
  have hbase := integral_partition_discrepancy_le_two_sum_std hA hdisj hcover hvolStop
    hμS_fin hmeasS hmeasA (fun i => (hvarA i).1)
  have hAS : ∀ i : ι, A i ⊆ S := fun i => hcover ▸ Set.subset_iUnion A i
  have hvolA_ne : ∀ i : ι, volume (A i) ≠ ∞ := fun i =>
    ne_top_of_le_ne_top hvolStop (measure_mono (hAS i))
  have hV_eq : volume.real S = ∑ i : ι, volume.real (A i) := by
    simp only [measureReal_def]
    rw [hcover, measure_iUnion hdisj hA, tsum_fintype, ENNReal.toReal_sum fun i _ => hvolA_ne i]
  refine ⟨hbase.1, hbase.2.trans ?_⟩
  have hterm : ∀ i : ι,
      Real.sqrt (∫ ω, ((μ ω (A i)).toReal - volume.real (A i)) ^ 2 ∂P) ≤
        Real.sqrt K * r * Real.sqrt (volume.real (A i)) := fun i => by
    calc
      Real.sqrt (∫ ω, ((μ ω (A i)).toReal - volume.real (A i)) ^ 2 ∂P)
          ≤ Real.sqrt (K * volume.real (A i) * r ^ 2) := Real.sqrt_le_sqrt (hvarA i).2
      _ = Real.sqrt (K * r ^ 2 * volume.real (A i)) := by ring_nf
      _ = Real.sqrt (K * r ^ 2) * Real.sqrt (volume.real (A i)) :=
            Real.sqrt_mul (mul_nonneg hK (sq_nonneg r)) _
      _ = Real.sqrt K * r * Real.sqrt (volume.real (A i)) := by
            rw [Real.sqrt_mul hK, Real.sqrt_sq hr]
  calc
    2 * ∑ i : ι, Real.sqrt (∫ ω, ((μ ω (A i)).toReal - volume.real (A i)) ^ 2 ∂P)
        ≤ 2 * ∑ i : ι, (Real.sqrt K * r * Real.sqrt (volume.real (A i))) := by
          gcongr with i _
          exact hterm i
    _ = 2 * (Real.sqrt K * r) * ∑ i : ι, Real.sqrt (volume.real (A i)) := by
          rw [← Finset.mul_sum]
          ring
    _ ≤ 2 * (Real.sqrt K * r) *
          Real.sqrt ((Fintype.card ι : ℝ) * ∑ i : ι, volume.real (A i)) := by
          have hpref : 0 ≤ 2 * (Real.sqrt K * r) := by positivity
          exact mul_le_mul_of_nonneg_left
            (sum_sqrt_le_sqrt_card_mul_sum fun _ => ENNReal.toReal_nonneg) hpref
    _ = 2 * Real.sqrt (K * (Fintype.card ι : ℝ) * volume.real S) * r := by
          rw [← hV_eq]
          have hsqrt : Real.sqrt K * Real.sqrt ((Fintype.card ι : ℝ) * volume.real S) =
              Real.sqrt (K * (Fintype.card ι : ℝ) * volume.real S) := by
            rw [← Real.sqrt_mul hK, mul_assoc]
          calc
            2 * (Real.sqrt K * r) * Real.sqrt ((Fintype.card ι : ℝ) * volume.real S)
                = 2 * (Real.sqrt K * Real.sqrt ((Fintype.card ι : ℝ) * volume.real S)) * r := by
                  ring
            _ = 2 * Real.sqrt (K * (Fintype.card ι : ℝ) * volume.real S) * r := by rw [hsqrt]

end AbstractDiscrepancy

/-! ### Section 3: Blown-up ball occupation child discrepancy bounds -/

section BallDiscrepancy

variable {d : ℕ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  {W : Motion d Ω} {Y : ℕ → Ω → Vec d}

lemma volume_openBallAt_ne_top (d : ℕ) {L : ℝ} (hL : 0 < L) :
    (volume : Measure (Vec d)) (openBallAt d L) ≠ ∞ := by
  have hpre : (L • ·) ⁻¹' openBallAt d L = unitBall d := by
    ext x
    change euclideanNorm (L • x) < L ↔ euclideanNorm x < 1
    rw [euclideanNorm_smul_pos hL, mul_lt_iff_lt_one_right hL]
  have hvol := preimage_smul_volume_eq hL (openBallAt d L)
  rw [hpre] at hvol
  intro htop
  rw [htop] at hvol
  have hc_ne : ENNReal.ofReal ((L ^ d)⁻¹) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (inv_pos.mpr (pow_pos hL d))).ne'
  rw [ENNReal.mul_top hc_ne] at hvol
  exact volume_unitBall_ne_top d hvol

/-- Twice-sum-of-standard-deviations child discrepancy bound for the blown-up ball occupation
on an arbitrary measurable parent `S ⊆ openBallAt d L` partitioned into finitely many pieces
`A i` with `volume (A i) ≤ ENNReal.ofReal (C * r ^ d)`. -/
theorem ball_blowUp_discrepancy_le_two_sum_std (hd : 3 ≤ d)
    (hS_samp : BrownianSample P W Y (ballInitial d)) {n : ℕ} (hn : 0 < n)
    {ι : Type*} [Fintype ι] {S : Set (Vec d)} {A : ι → Set (Vec d)}
    (hA : ∀ i : ι, MeasurableSet (A i))
    (hdisj : Pairwise fun i j => Disjoint (A i) (A j))
    (hcover : S = ⋃ i : ι, A i)
    (hSsub : S ⊆ openBallAt d (lengthAt d ((n : ℝ) / ballCapacity d)))
    {C r : ℝ} (hC : 0 ≤ C) (hr : 0 < r)
    (hvolA : ∀ i : ι, volume (A i) ≤ ENNReal.ofReal (C * r ^ d)) :
    let L := lengthAt d ((n : ℝ) / ballCapacity d)
    let μ := fun ω => blowUp L (ballOccupation W Y n ω)
    Integrable (fun ω => ∑ i : ι,
        |(μ ω (A i)).toReal - (μ ω S / volume S * volume (A i)).toReal|) P ∧
      ∫ ω, (∑ i : ι, |(μ ω (A i)).toReal - (μ ω S / volume S * volume (A i)).toReal|) ∂P ≤
        2 * ∑ i : ι, Real.sqrt (∫ ω, ((μ ω (A i)).toReal - volume.real (A i)) ^ 2 ∂P) := by
  dsimp only
  have : IsProbabilityMeasure P := brownianSample_isProbabilityMeasure hS_samp
  have hx : 0 < (n : ℝ) / ballCapacity d := div_pos (by positivity) (capacity_pos hd)
  let L : ℝ := lengthAt d ((n : ℝ) / ballCapacity d)
  have hL : 0 < L := Real.rpow_pos_of_pos hx _
  have hS_meas : MeasurableSet S := hcover ▸ MeasurableSet.iUnion hA
  have hvolStop : volume S ≠ ∞ :=
    ne_top_of_le_ne_top (volume_openBallAt_ne_top d hL) (measure_mono hSsub)
  have hμS_fin : ∀ᵐ ω ∂P, blowUp L (ballOccupation W Y n ω) S ≠ ∞ := by
    filter_upwards [ae_ballOccupation_unitBall_ne_top hd hS_samp n] with ω hω
    rw [blowUp_apply_eq L _ hS_meas]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ne_top_of_le_ne_top hω (measure_mono (preimage_smul_subset_unitBall hL hSsub)))
  have hmeas_set : ∀ {E : Set (Vec d)}, MeasurableSet E →
      AEMeasurable (fun ω => (blowUp L (ballOccupation W Y n ω) E).toReal) P := fun hE => by
    simp_rw [blowUp_apply_toReal L _ hE]
    exact aemeasurable_const.mul (ENNReal.measurable_toReal.comp_aemeasurable
      ((Measure.measurable_coe (hE.preimage (measurable_const_smul L))).comp_aemeasurable
        (brownianSample_aemeasurable_ballOccupation hS_samp n)))
  refine integral_partition_discrepancy_le_two_sum_std hA hdisj hcover hvolStop hμS_fin
    (hmeas_set hS_meas) (fun i => hmeas_set (hA i)) (fun i => ?_)
  have hAsub : A i ⊆ openBallAt d L := (hcover ▸ Set.subset_iUnion A i).trans hSsub
  exact (ball_blowUp_variance_le hd hS_samp hn (hA i) hAsub hC hr (hvolA i)).1

/-- General constant `C` closed-form child discrepancy bound for the blown-up ball occupation
on an arbitrary measurable `S ⊆ openBallAt d L` partitioned into `A i` with
`volume (A i) ≤ ENNReal.ofReal (C * r ^ d)`. -/
theorem ball_blowUp_discrepancy_le_of_const (hd : 3 ≤ d)
    (hS_samp : BrownianSample P W Y (ballInitial d)) {n : ℕ} (hn : 0 < n)
    {ι : Type*} [Fintype ι] {S : Set (Vec d)} {A : ι → Set (Vec d)}
    (hA : ∀ i : ι, MeasurableSet (A i))
    (hdisj : Pairwise fun i j => Disjoint (A i) (A j))
    (hcover : S = ⋃ i : ι, A i)
    (hSsub : S ⊆ openBallAt d (lengthAt d ((n : ℝ) / ballCapacity d)))
    {C r : ℝ} (hC : 0 ≤ C) (hr : 0 < r)
    (hvolA : ∀ i : ι, volume (A i) ≤ ENNReal.ofReal (C * r ^ d)) :
    let L := lengthAt d ((n : ℝ) / ballCapacity d)
    let μ := fun ω => blowUp L (ballOccupation W Y n ω)
    Integrable (fun ω => ∑ i : ι,
        |(μ ω (A i)).toReal - (μ ω S / volume S * volume (A i)).toReal|) P ∧
      ∫ ω, (∑ i : ι, |(μ ω (A i)).toReal - (μ ω S / volume S * volume (A i)).toReal|) ∂P ≤
        2 * Real.sqrt (ballVarConst d C * (Fintype.card ι : ℝ) * volume.real S) * r := by
  dsimp only
  have : IsProbabilityMeasure P := brownianSample_isProbabilityMeasure hS_samp
  have hx : 0 < (n : ℝ) / ballCapacity d := div_pos (by positivity) (capacity_pos hd)
  let L : ℝ := lengthAt d ((n : ℝ) / ballCapacity d)
  have hL : 0 < L := Real.rpow_pos_of_pos hx _
  have hS_meas : MeasurableSet S := hcover ▸ MeasurableSet.iUnion hA
  have hvolStop : volume S ≠ ∞ :=
    ne_top_of_le_ne_top (volume_openBallAt_ne_top d hL) (measure_mono hSsub)
  have hμS_fin : ∀ᵐ ω ∂P, blowUp L (ballOccupation W Y n ω) S ≠ ∞ := by
    filter_upwards [ae_ballOccupation_unitBall_ne_top hd hS_samp n] with ω hω
    rw [blowUp_apply_eq L _ hS_meas]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ne_top_of_le_ne_top hω (measure_mono (preimage_smul_subset_unitBall hL hSsub)))
  have hmeas_set : ∀ {E : Set (Vec d)}, MeasurableSet E →
      AEMeasurable (fun ω => (blowUp L (ballOccupation W Y n ω) E).toReal) P := fun hE => by
    simp_rw [blowUp_apply_toReal L _ hE]
    exact aemeasurable_const.mul (ENNReal.measurable_toReal.comp_aemeasurable
      ((Measure.measurable_coe (hE.preimage (measurable_const_smul L))).comp_aemeasurable
        (brownianSample_aemeasurable_ballOccupation hS_samp n)))
  refine integral_partition_discrepancy_le_sqrt hA hdisj hcover hvolStop hμS_fin
    (hmeas_set hS_meas) (fun i => hmeas_set (hA i)) (ballVarConst_pos hd hC).le hr.le (fun i => ?_)
  have hAsub : A i ⊆ openBallAt d L := (hcover ▸ Set.subset_iUnion A i).trans hSsub
  exact ball_blowUp_variance_le hd hS_samp hn (hA i) hAsub hC hr (hvolA i)

/-- One-step summable child discrepancy bound for the blown-up ball occupation on an arbitrary
measurable parent `S ⊆ openBallAt d L` partitioned into finitely many pieces `A i` of volume
`≤ ENNReal.ofReal (r ^ d)`:
`E[∑ i, |(μ(A i)).toReal - (μ S / volume S * volume (A i)).toReal|] ≤ 2 * √(ballVarConst d 1 * card ι * volume.real S) * r`. -/
theorem ball_blowUp_discrepancy_le (hd : 3 ≤ d)
    (hS_samp : BrownianSample P W Y (ballInitial d)) {n : ℕ} (hn : 0 < n)
    {ι : Type*} [Fintype ι] {S : Set (Vec d)} {A : ι → Set (Vec d)}
    (hA : ∀ i : ι, MeasurableSet (A i))
    (hdisj : Pairwise fun i j => Disjoint (A i) (A j))
    (hcover : S = ⋃ i : ι, A i)
    (hSsub : S ⊆ openBallAt d (lengthAt d ((n : ℝ) / ballCapacity d)))
    {r : ℝ} (hr : 0 < r)
    (hvolA : ∀ i : ι, volume (A i) ≤ ENNReal.ofReal (r ^ d)) :
    let L := lengthAt d ((n : ℝ) / ballCapacity d)
    let μ := fun ω => blowUp L (ballOccupation W Y n ω)
    Integrable (fun ω => ∑ i : ι,
        |(μ ω (A i)).toReal - (μ ω S / volume S * volume (A i)).toReal|) P ∧
      ∫ ω, (∑ i : ι, |(μ ω (A i)).toReal - (μ ω S / volume S * volume (A i)).toReal|) ∂P ≤
        2 * Real.sqrt (ballVarConst d 1 * (Fintype.card ι : ℝ) * volume.real S) * r :=
  ball_blowUp_discrepancy_le_of_const hd hS_samp hn hA hdisj hcover hSsub zero_le_one hr
    (fun i => by simpa only [one_mul] using hvolA i)

end BallDiscrepancy

/-! ### Section 4: Blown-up torus occupation child discrepancy bounds -/

section TorusDiscrepancy

variable {d : ℕ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  {W : Motion d Ω} {Y : ℕ → Ω → Vec d}

/-- Twice-sum-of-standard-deviations child discrepancy bound for the blown-up torus occupation
on an arbitrary measurable parent `S ⊆ box 0 L` partitioned into finitely many pieces `A i`
with `volume (A i) ≤ ENNReal.ofReal (C * r ^ d)`. -/
theorem torus_blowUp_discrepancy_le_two_sum_std (hd : 3 ≤ d)
    (hS_samp : BrownianSample P W Y (phase d)) {T : ℝ} (hT : 0 < T)
    {ι : Type*} [Fintype ι] {S : Set (Vec d)} {A : ι → Set (Vec d)}
    (hA : ∀ i : ι, MeasurableSet (A i))
    (hdisj : Pairwise fun i j => Disjoint (A i) (A j))
    (hcover : S = ⋃ i : ι, A i)
    (hSsub : S ⊆ box (0 : Vec d) (lengthAt d T))
    {C r : ℝ} (hC : 0 ≤ C) (hr : 0 < r)
    (hvolA : ∀ i : ι, volume (A i) ≤ ENNReal.ofReal (C * r ^ d)) :
    let L := lengthAt d T
    let μ := fun ω => blowUp L (torusOccupation W Y T ω)
    Integrable (fun ω => ∑ i : ι,
        |(μ ω (A i)).toReal - (μ ω S / volume S * volume (A i)).toReal|) P ∧
      ∫ ω, (∑ i : ι, |(μ ω (A i)).toReal - (μ ω S / volume S * volume (A i)).toReal|) ∂P ≤
        2 * ∑ i : ι, Real.sqrt (∫ ω, ((μ ω (A i)).toReal - volume.real (A i)) ^ 2 ∂P) := by
  dsimp only
  have : IsProbabilityMeasure P := brownianSample_isProbabilityMeasure hS_samp
  let L : ℝ := lengthAt d T
  have hL : 0 < L := Real.rpow_pos_of_pos hT _
  have hS_meas : MeasurableSet S := hcover ▸ MeasurableSet.iUnion hA
  have hvolStop : volume S ≠ ∞ :=
    ne_top_of_le_ne_top (box_volume_finite (0 : Vec d) L) (measure_mono hSsub)
  have hμS_fin : ∀ᵐ ω ∂P, blowUp L (torusOccupation W Y T ω) S ≠ ∞ := by
    filter_upwards [ae_torusOccupation_fundamentalCube_ne_top hS_samp T] with ω hω
    rw [blowUp_apply_eq L _ hS_meas]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ne_top_of_le_ne_top hω (measure_mono (preimage_smul_subset_fundamentalCube hL hSsub)))
  have hmeas_set : ∀ {E : Set (Vec d)}, MeasurableSet E →
      AEMeasurable (fun ω => (blowUp L (torusOccupation W Y T ω) E).toReal) P := fun hE => by
    simp_rw [blowUp_apply_toReal L _ hE]
    exact aemeasurable_const.mul (ENNReal.measurable_toReal.comp_aemeasurable
      ((Measure.measurable_coe (hE.preimage (measurable_const_smul L))).comp_aemeasurable
        (brownianSample_aemeasurable_torusOccupation hS_samp T)))
  refine integral_partition_discrepancy_le_two_sum_std hA hdisj hcover hvolStop hμS_fin
    (hmeas_set hS_meas) (fun i => hmeas_set (hA i)) (fun i => ?_)
  have hAsub : A i ⊆ box (0 : Vec d) L := (hcover ▸ Set.subset_iUnion A i).trans hSsub
  exact (torus_blowUp_variance_le hd hS_samp hT (hA i) hAsub hC hr (hvolA i)).1

/-- General constant `C` closed-form child discrepancy bound for the blown-up torus occupation
on an arbitrary measurable `S ⊆ box 0 L` partitioned into `A i` with
`volume (A i) ≤ ENNReal.ofReal (C * r ^ d)`. -/
theorem torus_blowUp_discrepancy_le_of_const (hd : 3 ≤ d)
    (hS_samp : BrownianSample P W Y (phase d)) {T : ℝ} (hT : 0 < T)
    {ι : Type*} [Fintype ι] {S : Set (Vec d)} {A : ι → Set (Vec d)}
    (hA : ∀ i : ι, MeasurableSet (A i))
    (hdisj : Pairwise fun i j => Disjoint (A i) (A j))
    (hcover : S = ⋃ i : ι, A i)
    (hSsub : S ⊆ box (0 : Vec d) (lengthAt d T))
    {C r : ℝ} (hC : 0 ≤ C) (hr : 0 < r)
    (hvolA : ∀ i : ι, volume (A i) ≤ ENNReal.ofReal (C * r ^ d)) :
    let L := lengthAt d T
    let μ := fun ω => blowUp L (torusOccupation W Y T ω)
    Integrable (fun ω => ∑ i : ι,
        |(μ ω (A i)).toReal - (μ ω S / volume S * volume (A i)).toReal|) P ∧
      ∫ ω, (∑ i : ι, |(μ ω (A i)).toReal - (μ ω S / volume S * volume (A i)).toReal|) ∂P ≤
        2 * Real.sqrt (torusVarConst d C * (Fintype.card ι : ℝ) * volume.real S) * r := by
  dsimp only
  have : IsProbabilityMeasure P := brownianSample_isProbabilityMeasure hS_samp
  let L : ℝ := lengthAt d T
  have hL : 0 < L := Real.rpow_pos_of_pos hT _
  have hS_meas : MeasurableSet S := hcover ▸ MeasurableSet.iUnion hA
  have hvolStop : volume S ≠ ∞ :=
    ne_top_of_le_ne_top (box_volume_finite (0 : Vec d) L) (measure_mono hSsub)
  have hμS_fin : ∀ᵐ ω ∂P, blowUp L (torusOccupation W Y T ω) S ≠ ∞ := by
    filter_upwards [ae_torusOccupation_fundamentalCube_ne_top hS_samp T] with ω hω
    rw [blowUp_apply_eq L _ hS_meas]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ne_top_of_le_ne_top hω (measure_mono (preimage_smul_subset_fundamentalCube hL hSsub)))
  have hmeas_set : ∀ {E : Set (Vec d)}, MeasurableSet E →
      AEMeasurable (fun ω => (blowUp L (torusOccupation W Y T ω) E).toReal) P := fun hE => by
    simp_rw [blowUp_apply_toReal L _ hE]
    exact aemeasurable_const.mul (ENNReal.measurable_toReal.comp_aemeasurable
      ((Measure.measurable_coe (hE.preimage (measurable_const_smul L))).comp_aemeasurable
        (brownianSample_aemeasurable_torusOccupation hS_samp T)))
  refine integral_partition_discrepancy_le_sqrt hA hdisj hcover hvolStop hμS_fin
    (hmeas_set hS_meas) (fun i => hmeas_set (hA i)) (torusVarConst_pos hd hC).le hr.le (fun i => ?_)
  have hAsub : A i ⊆ box (0 : Vec d) L := (hcover ▸ Set.subset_iUnion A i).trans hSsub
  exact torus_blowUp_variance_le hd hS_samp hT (hA i) hAsub hC hr (hvolA i)

/-- One-step summable child discrepancy bound for the blown-up torus occupation on an arbitrary
measurable parent `S ⊆ box 0 L` partitioned into finitely many pieces `A i` of volume
`≤ ENNReal.ofReal (r ^ d)`:
`E[∑ i, |(μ(A i)).toReal - (μ S / volume S * volume (A i)).toReal|] ≤ 2 * √(torusVarConst d 1 * card ι * volume.real S) * r`. -/
theorem torus_blowUp_discrepancy_le (hd : 3 ≤ d)
    (hS_samp : BrownianSample P W Y (phase d)) {T : ℝ} (hT : 0 < T)
    {ι : Type*} [Fintype ι] {S : Set (Vec d)} {A : ι → Set (Vec d)}
    (hA : ∀ i : ι, MeasurableSet (A i))
    (hdisj : Pairwise fun i j => Disjoint (A i) (A j))
    (hcover : S = ⋃ i : ι, A i)
    (hSsub : S ⊆ box (0 : Vec d) (lengthAt d T))
    {r : ℝ} (hr : 0 < r)
    (hvolA : ∀ i : ι, volume (A i) ≤ ENNReal.ofReal (r ^ d)) :
    let L := lengthAt d T
    let μ := fun ω => blowUp L (torusOccupation W Y T ω)
    Integrable (fun ω => ∑ i : ι,
        |(μ ω (A i)).toReal - (μ ω S / volume S * volume (A i)).toReal|) P ∧
      ∫ ω, (∑ i : ι, |(μ ω (A i)).toReal - (μ ω S / volume S * volume (A i)).toReal|) ∂P ≤
        2 * Real.sqrt (torusVarConst d 1 * (Fintype.card ι : ℝ) * volume.real S) * r :=
  torus_blowUp_discrepancy_le_of_const hd hS_samp hT hA hdisj hcover hSsub zero_le_one hr
    (fun i => by simpa only [one_mul] using hvolA i)

end TorusDiscrepancy

end

end SharpTorus
