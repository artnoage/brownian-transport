module

public import Torus.BallCubePullback
public import Torus.BallHigherMoments
public import Torus.PartitionLaw
public import Torus.Shell
public import Torus.LocalCosts
public import Torus.Compat

@[expose] public section

namespace SharpTorus

open Filter MeasureTheory ProbabilityTheory OMA.S_arxiv_2307_10325
open scoped ENNReal NNReal BigOperators Topology

noncomputable section

/-! ### Section 1: Interior cube grid and two-valued collar weight -/

section InteriorGrid

variable {d : ℕ}

/-- The `i`-th subcube of the `k × ⋯ × k` grid on `[-1, 1)^d`. -/
def unitGridBox (k : ℕ) (i : Fin d → Fin k) : Set (Vec d) :=
  boxSub (fun _ : Fin d => (-1 : ℝ)) 2 k i

/-- The `i`-th dilated subcube of the `k × ⋯ × k` grid on `[-L, L)^d = cubeBox d L`. -/
def dilatedGridBox (k : ℕ) (L : ℝ) (i : Fin d → Fin k) : Set (Vec d) :=
  boxSub (fun _ : Fin d => -L) (2 * L) k i

/-- Finite index set of `k`-grid subcubes strictly contained in `unitBall d`. -/
def interiorGridIdx (d k : ℕ) : Finset (Fin d → Fin k) := by
  classical
  exact Finset.univ.filter (fun i : Fin d → Fin k => unitGridBox k i ⊆ unitBall d)

/-- Union of the dilated interior grid cubes inside `openBallAt d L`. -/
def interiorUnion (d k : ℕ) (L : ℝ) : Set (Vec d) :=
  ⋃ i ∈ interiorGridIdx d k, dilatedGridBox k L i

/-- Two-valued boundary-collar weight: `η` on `interiorUnion d k L`, `1` outside. -/
def collarWeight (d k : ℕ) (η L : ℝ) (y : Vec d) : ℝ := by
  classical
  exact if y ∈ interiorUnion d k L then η else 1

lemma dilatedGridBox_one (k : ℕ) (i : Fin d → Fin k) :
    dilatedGridBox k 1 i = unitGridBox k i := by
  unfold dilatedGridBox unitGridBox
  simp only [mul_one]

lemma dilatedGridBox_eq_smul (k : ℕ) {L : ℝ} (hL : 0 < L) (i : Fin d → Fin k) :
    dilatedGridBox k L i = (L • ·) '' unitGridBox k i := by
  ext y
  simp only [dilatedGridBox, unitGridBox, boxSub, boxSubCorner, mem_box, Set.mem_image]
  constructor
  · intro hy
    refine ⟨L⁻¹ • y, fun j => ?_, smul_inv_smul₀ hL.ne' y⟩
    have hj := hy j
    simp only [Pi.smul_apply, smul_eq_mul]
    have h1 : (-1 + ((i j : ℕ) : ℝ) * (2 / (k : ℝ))) * L =
        -L + ((i j : ℕ) : ℝ) * (2 * L / (k : ℝ)) := by ring
    have h2 : (-1 + ((i j : ℕ) : ℝ) * (2 / (k : ℝ)) + 2 / (k : ℝ)) * L =
        -L + ((i j : ℕ) : ℝ) * (2 * L / (k : ℝ)) + 2 * L / (k : ℝ) := by ring
    constructor
    · rw [← div_eq_inv_mul, le_div_iff₀ hL, h1]
      exact hj.1
    · rw [← div_eq_inv_mul, div_lt_iff₀ hL, h2]
      exact hj.2
  · rintro ⟨x, hx, rfl⟩ j
    have hj := hx j
    simp only [Pi.smul_apply, smul_eq_mul]
    have h1 : -L + ((i j : ℕ) : ℝ) * (2 * L / (k : ℝ)) =
        L * (-1 + ((i j : ℕ) : ℝ) * (2 / (k : ℝ))) := by ring
    have h2 : -L + ((i j : ℕ) : ℝ) * (2 * L / (k : ℝ)) + 2 * L / (k : ℝ) =
        L * (-1 + ((i j : ℕ) : ℝ) * (2 / (k : ℝ)) + 2 / (k : ℝ)) := by ring
    rw [h2, h1]
    exact ⟨mul_le_mul_of_nonneg_left hj.1 hL.le, mul_lt_mul_of_pos_left hj.2 hL⟩

lemma openBallAt_eq_smul_unitBall {L : ℝ} (hL : 0 < L) :
    openBallAt d L = (L • ·) '' unitBall d := by
  ext y
  constructor
  · intro hy
    refine ⟨L⁻¹ • y, ?_, smul_inv_smul₀ hL.ne' y⟩
    change euclideanNorm (L⁻¹ • y) < 1
    rw [euclideanNorm_smul_pos (inv_pos.mpr hL), inv_mul_lt_iff₀ hL, mul_one]
    exact hy
  · rintro ⟨x, hx, rfl⟩
    change euclideanNorm (L • x) < L
    rwa [euclideanNorm_smul_pos hL, mul_lt_iff_lt_one_right hL]

lemma interiorUnion_eq_smul (k : ℕ) {L : ℝ} (hL : 0 < L) :
    interiorUnion d k L = (L • ·) '' interiorUnion d k 1 := by
  unfold interiorUnion
  rw [Set.image_iUnion₂]
  refine Set.iUnion₂_congr fun i _ => ?_
  rw [dilatedGridBox_one, dilatedGridBox_eq_smul k hL i]

lemma dilatedGridBox_measurable (k : ℕ) (L : ℝ) (i : Fin d → Fin k) :
    MeasurableSet (dilatedGridBox k L i) :=
  boxSub_measurable _ _ _ _

lemma dilatedGridBox_disjoint {k : ℕ} (hk : 0 < k) {L : ℝ} (hL : 0 < L) :
    Pairwise (fun i₁ i₂ : Fin d → Fin k =>
      Disjoint (dilatedGridBox k L i₁) (dilatedGridBox k L i₂)) :=
  boxSub_disjoint (c := fun _ => -L) (by positivity) hk

lemma dilatedGridBox_subset_openBallAt {k : ℕ} {L : ℝ} (hL : 0 < L)
    {i : Fin d → Fin k} (hi : i ∈ interiorGridIdx d k) :
    dilatedGridBox k L i ⊆ openBallAt d L := by
  have hunit : unitGridBox k i ⊆ unitBall d := by
    classical
    exact (Finset.mem_filter.mp hi).2
  rw [dilatedGridBox_eq_smul k hL i, openBallAt_eq_smul_unitBall hL]
  exact Set.image_mono hunit

lemma interiorUnion_measurable (d k : ℕ) (L : ℝ) :
    MeasurableSet (interiorUnion d k L) :=
  MeasurableSet.biUnion (interiorGridIdx d k).countable_toSet fun i _ =>
    dilatedGridBox_measurable k L i

lemma interiorUnion_subset_openBallAt {k : ℕ} {L : ℝ} (hL : 0 < L) :
    interiorUnion d k L ⊆ openBallAt d L :=
  Set.iUnion₂_subset fun _ hi => dilatedGridBox_subset_openBallAt hL hi

lemma openBallAt_subset_cubeBox {L : ℝ} (hL : 0 < L) :
    openBallAt d L ⊆ cubeBox d L := by
  intro y hy
  have hnorm : ‖y‖ < L := (norm_le_euclideanNorm y).trans_lt hy
  exact openCube_subset_cubeBox hL hnorm

lemma measurable_collarWeight (d k : ℕ) (η L : ℝ) :
    Measurable (collarWeight d k η L) := by
  classical
  unfold collarWeight
  exact Measurable.ite (interiorUnion_measurable d k L) measurable_const measurable_const

lemma collarWeight_ge_eta {k : ℕ} {η L : ℝ} (hη1 : η ≤ 1) (y : Vec d) :
    η ≤ collarWeight d k η L y := by
  classical
  unfold collarWeight
  split_ifs
  · exact le_rfl
  · exact hη1

lemma collarWeight_le_one {k : ℕ} {η L : ℝ} (hη1 : η ≤ 1) (y : Vec d) :
    collarWeight d k η L y ≤ 1 := by
  classical
  unfold collarWeight
  split_ifs
  · exact hη1
  · exact le_rfl

lemma collarWeight_pos {k : ℕ} {η L : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1) (y : Vec d) :
    0 < collarWeight d k η L y :=
  lt_of_lt_of_le hη0 (collarWeight_ge_eta hη1 y)

lemma collarWeight_nonneg {k : ℕ} {η L : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1) (y : Vec d) :
    0 ≤ collarWeight d k η L y :=
  (collarWeight_pos hη0 hη1 y).le

/-- Every point of `unitBall d \ interiorUnion d k 1` lies in `ballCollar d 1 (2 / k)`. -/
lemma unitBall_diff_interiorUnion_subset_ballCollar {k : ℕ} (hk : 0 < k) :
    unitBall d \ interiorUnion d k 1 ⊆ ballCollar d 1 (2 / (k : ℝ)) := by
  intro y ⟨hyB, hyNot⟩
  have hyCube : y ∈ box (fun _ : Fin d => (-1 : ℝ)) 2 := by
    have h1 := openBallAt_subset_cubeBox (d := d) zero_lt_one hyB
    simpa [cubeBox] using h1
  have hcover : (⋃ i : Fin d → Fin k, unitGridBox k i) = box (fun _ : Fin d => (-1 : ℝ)) 2 :=
    boxSub_iUnion_eq (c := fun _ => (-1 : ℝ)) two_pos hk
  rw [← hcover] at hyCube
  rcases Set.mem_iUnion.mp hyCube with ⟨i, hyi⟩
  have hnot_in : ¬ unitGridBox k i ⊆ openBallAt d 1 := by
    intro hsub
    have hmem : i ∈ interiorGridIdx d k := by
      classical
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, hsub⟩
    apply hyNot
    refine Set.mem_iUnion₂.mpr ⟨i, hmem, ?_⟩
    rwa [dilatedGridBox_one]
  have h2k : (0 : ℝ) < 2 / (k : ℝ) := by positivity
  exact box_in_collar h2k le_rfl hnot_in ⟨hyB, hyi⟩

/-- For any `η > 0`, there exists a fine grid resolution `k > 0` such that the boundary collar
`openBallAt d L \ interiorUnion d k L` has relative volume `≤ η` for ALL `L > 0` simultaneously. -/
theorem exists_interiorGrid_collar_le (_hd : 3 ≤ d) {η : ℝ} (hη : 0 < η) :
    ∃ k : ℕ, 0 < k ∧ ∀ {L : ℝ}, 0 < L →
      volume.real (openBallAt d L \ interiorUnion d k L) ≤ η * volume.real (openBallAt d L) := by
  have htend1 : Tendsto (fun k : ℕ => Real.sqrt d * (2 / (k : ℝ))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun k : ℕ => (2 : ℝ) / (k : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    simpa only [mul_zero] using h1.const_mul (Real.sqrt d)
  have htend2 : Tendsto (fun k : ℕ => 1 - (1 - Real.sqrt d * (2 / (k : ℝ))) ^ d) atTop (𝓝 0) := by
    have hsub := tendsto_const_nhds (x := (1 : ℝ)).sub htend1
    have hpow := hsub.pow d
    have hfin := tendsto_const_nhds (x := (1 : ℝ)).sub hpow
    simpa only [sub_zero, one_pow, sub_self] using hfin
  have hev : ∀ᶠ k : ℕ in atTop,
      0 < k ∧ Real.sqrt d * (2 / (k : ℝ)) < 1 ∧
        1 - (1 - Real.sqrt d * (2 / (k : ℝ))) ^ d < η :=
    (eventually_gt_atTop 0).and
      ((htend1.eventually (gt_mem_nhds zero_lt_one)).and (htend2.eventually (gt_mem_nhds hη)))
  obtain ⟨k, hk_pos, hlt1, hltη⟩ := hev.exists
  refine ⟨k, hk_pos, fun {L} hL => ?_⟩
  have h2k : (0 : ℝ) < 2 / (k : ℝ) := by positivity
  have hratio := ballCollar_volume_ratio_eq (d := d) (L := 1) h2k hlt1
  rw [div_one] at hratio
  have hvol1_pos : 0 < volume.real (openBallAt d 1) := by
    rw [ball_dilated_volume zero_lt_one, one_pow, one_mul]
    exact ENNReal.toReal_pos (volume_unitBall_pos d).ne' (volume_unitBall_ne_top d)
  have hunit_le : volume.real (unitBall d \ interiorUnion d k 1) ≤
      η * volume.real (unitBall d) := by
    have hcol_fin : (volume : Measure (Vec d)) (ballCollar d 1 (2 / (k : ℝ))) ≠ ∞ :=
      ne_top_of_le_ne_top (volume_openBallAt_ne_top_of_pos d zero_lt_one)
        (measure_mono Set.sdiff_subset)
    have h1 : volume.real (unitBall d \ interiorUnion d k 1) ≤
        volume.real (ballCollar d 1 (2 / (k : ℝ))) :=
      measureReal_mono (unitBall_diff_interiorUnion_subset_ballCollar hk_pos) hcol_fin
    have h2 : volume.real (ballCollar d 1 (2 / (k : ℝ))) ≤ η * volume.real (openBallAt d 1) := by
      rw [← div_le_iff₀ hvol1_pos, hratio]
      exact hltη.le
    exact h1.trans h2
  have hsmul_diff :
      openBallAt d L \ interiorUnion d k L =
        (L • ·) '' (unitBall d \ interiorUnion d k 1) := by
    rw [openBallAt_eq_smul_unitBall hL, interiorUnion_eq_smul k hL,
      Set.image_sdiff (smul_right_injective (Vec d) hL.ne')]
  have hv_diff : volume.real (openBallAt d L \ interiorUnion d k L) =
      L ^ d * volume.real (unitBall d \ interiorUnion d k 1) := by
    have hv := Measure.addHaar_smul_of_nonneg (volume : Measure (Vec d)) hL.le
      (unitBall d \ interiorUnion d k 1)
    change volume ((L • ·) '' (unitBall d \ interiorUnion d k 1)) = _ at hv
    rw [measureReal_def, hsmul_diff, hv, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity)]
    simp [measureReal_def, Vec]
  rw [hv_diff, ball_dilated_volume hL]
  have hvol_unit : volume.real (unitBall d) = (volume (unitBall d)).toReal := rfl
  rw [hvol_unit] at hunit_le
  nlinarith [pow_pos hL d]

/-- Integral upper bound for `collarWeight d k η L` on `openBallAt d L`. -/
lemma collarWeight_integral_le {k : ℕ} {η L : ℝ}
    (hη0 : 0 < η) (hη1 : η ≤ 1) (hL : 0 < L)
    (hcol : volume.real (openBallAt d L \ interiorUnion d k L) ≤
      η * volume.real (openBallAt d L)) :
    ∫ y in openBallAt d L, collarWeight d k η L y ≤
      2 * η * volume.real (openBallAt d L) := by
  classical
  have hfin_ball : (volume : Measure (Vec d)) (openBallAt d L) ≠ ∞ :=
    volume_openBallAt_ne_top_of_pos d hL
  have hfin_U : (volume : Measure (Vec d)) (interiorUnion d k L) ≠ ∞ :=
    ne_top_of_le_ne_top hfin_ball (measure_mono (interiorUnion_subset_openBallAt hL))
  have hint_w : IntegrableOn (collarWeight d k η L) (openBallAt d L) := by
    have hbdd : ∀ y, ‖collarWeight d k η L y‖ ≤ (1 : ℝ) := fun y => by
      rw [Real.norm_eq_abs, abs_of_nonneg (collarWeight_nonneg hη0 hη1 y)]
      exact collarWeight_le_one hη1 y
    have : IsFiniteMeasure ((volume : Measure (Vec d)).restrict (openBallAt d L)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.mpr hfin_ball⟩
    exact Integrable.of_bound (measurable_collarWeight d k η L).aestronglyMeasurable 1
      (ae_of_all _ hbdd)
  have hsplit : openBallAt d L = interiorUnion d k L ∪ (openBallAt d L \ interiorUnion d k L) :=
    (Set.union_sdiff_cancel (interiorUnion_subset_openBallAt hL)).symm
  have hdisj : Disjoint (interiorUnion d k L) (openBallAt d L \ interiorUnion d k L) :=
    Set.disjoint_left.mpr fun _ h1 h2 => h2.2 h1
  have hmeas_diff : MeasurableSet (openBallAt d L \ interiorUnion d k L) :=
    (measurableSet_openBallAt d L).diff (interiorUnion_measurable d k L)
  have hU_int : ∫ y in interiorUnion d k L, collarWeight d k η L y =
      η * volume.real (interiorUnion d k L) := by
    have hcongr : ∫ y in interiorUnion d k L, collarWeight d k η L y =
        ∫ _ in interiorUnion d k L, η := by
      refine setIntegral_congr_fun (interiorUnion_measurable d k L) fun y hy => ?_
      unfold collarWeight
      rw [if_pos hy]
    rw [hcongr, setIntegral_const, smul_eq_mul, mul_comm]
  have hD_int : ∫ y in openBallAt d L \ interiorUnion d k L, collarWeight d k η L y =
      volume.real (openBallAt d L \ interiorUnion d k L) := by
    have hcongr : ∫ y in openBallAt d L \ interiorUnion d k L, collarWeight d k η L y =
        ∫ _ in openBallAt d L \ interiorUnion d k L, (1 : ℝ) := by
      refine setIntegral_congr_fun hmeas_diff fun y hy => ?_
      unfold collarWeight
      rw [if_neg hy.2]
    rw [hcongr, setIntegral_const, smul_eq_mul, mul_one]
  have hU_le : volume.real (interiorUnion d k L) ≤ volume.real (openBallAt d L) :=
    measureReal_mono (interiorUnion_subset_openBallAt hL) hfin_ball
  calc
    ∫ y in openBallAt d L, collarWeight d k η L y
        = (∫ y in interiorUnion d k L, collarWeight d k η L y) +
            (∫ y in openBallAt d L \ interiorUnion d k L, collarWeight d k η L y) := by
          conv_lhs => rw [hsplit]
          exact setIntegral_union hdisj hmeas_diff
            (hint_w.mono_set (interiorUnion_subset_openBallAt hL))
            (hint_w.mono_set Set.sdiff_subset)
    _ = η * volume.real (interiorUnion d k L) +
          volume.real (openBallAt d L \ interiorUnion d k L) := by rw [hU_int, hD_int]
    _ ≤ η * volume.real (openBallAt d L) + η * volume.real (openBallAt d L) :=
          add_le_add (mul_le_mul_of_nonneg_left hU_le hη0.le) hcol
    _ = 2 * η * volume.real (openBallAt d L) := by ring

/-- Integral lower bound for `collarWeight d k η L` on `openBallAt d L`. -/
lemma collarWeight_integral_ge {k : ℕ} {η L : ℝ}
    (hη0 : 0 < η) (hη1 : η ≤ 1) (hL : 0 < L) :
    η * volume.real (openBallAt d L) ≤
      ∫ y in openBallAt d L, collarWeight d k η L y := by
  have hfin_ball : (volume : Measure (Vec d)) (openBallAt d L) ≠ ∞ :=
    volume_openBallAt_ne_top_of_pos d hL
  have : IsFiniteMeasure ((volume : Measure (Vec d)).restrict (openBallAt d L)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.mpr hfin_ball⟩
  have hint_w : IntegrableOn (collarWeight d k η L) (openBallAt d L) := by
    refine Integrable.of_bound (measurable_collarWeight d k η L).aestronglyMeasurable 1
      (ae_of_all _ fun y => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (collarWeight_nonneg hη0 hη1 y)]
    exact collarWeight_le_one hη1 y
  have h1 : ∫ _ in openBallAt d L, η ≤ ∫ y in openBallAt d L, collarWeight d k η L y :=
    setIntegral_mono_on (integrableOn_const hfin_ball) hint_w (measurableSet_openBallAt d L)
      fun y _ => collarWeight_ge_eta hη1 y
  rwa [setIntegral_const, smul_eq_mul, mul_comm] at h1

end InteriorGrid

/-! ### Section 2: Pullback measure, weight a.e.-congruence, and pure/general ratio moments -/

section CollarPullbackMoments

variable {d : ℕ}

/-- Pulled-back collar weight on `cubeBox d L`. -/
def collarPullWeight (d k : ℕ) (η L : ℝ) (x : Vec d) : ℝ :=
  collarWeight d k η L (cubeToBall x) * ballJac d L x

/-- Pulled-back weighted occupation measure on `cubeBox d L`. -/
def collarPullback (d k : ℕ) (η L : ℝ) (μ : Measure (Vec d)) : Measure (Vec d) :=
  Measure.map ballToCube
    ((μ.restrict (openBallAt d L)).withDensity (fun y => ENNReal.ofReal (collarWeight d k η L y)))

/-- Two-set exact formula for `collarPullback` on any measurable set `S`. -/
lemma collarPullback_apply {k : ℕ} {η L : ℝ} (_hη0 : 0 < η) (_hη1 : η ≤ 1)
    (μ : Measure (Vec d)) {S : Set (Vec d)} (hS : MeasurableSet S) :
    let A := ballToCube ⁻¹' S ∩ openBallAt d L
    let U := interiorUnion d k L
    collarPullback d k η L μ S =
      ENNReal.ofReal η * μ (A ∩ U) + μ (A \ U) := by
  classical
  dsimp only
  set A := ballToCube ⁻¹' S ∩ openBallAt d L
  set U := interiorUnion d k L
  have hA : MeasurableSet A :=
    (continuous_ballToCube.measurable hS).inter (measurableSet_openBallAt d L)
  have hU : MeasurableSet U := interiorUnion_measurable d k L
  unfold collarPullback
  rw [Measure.map_apply continuous_ballToCube.measurable hS,
    withDensity_apply _ (continuous_ballToCube.measurable hS),
    Measure.restrict_restrict (continuous_ballToCube.measurable hS)]
  have hsplit : A = (A ∩ U) ∪ (A \ U) := (Set.inter_union_sdiff A U).symm
  have hdisj : Disjoint (A ∩ U) (A \ U) := Set.disjoint_left.mpr fun _ h1 h2 => h2.2 h1.2
  calc
    ∫⁻ y in A, ENNReal.ofReal (collarWeight d k η L y) ∂μ
        = (∫⁻ y in A ∩ U, ENNReal.ofReal (collarWeight d k η L y) ∂μ) +
            (∫⁻ y in A \ U, ENNReal.ofReal (collarWeight d k η L y) ∂μ) := by
          conv_lhs => rw [hsplit]
          exact lintegral_union (hA.diff hU) hdisj
    _ = (∫⁻ _ in A ∩ U, ENNReal.ofReal η ∂μ) + (∫⁻ _ in A \ U, (1 : ℝ≥0∞) ∂μ) := by
          congr 1
          · refine setLIntegral_congr_fun (hA.inter hU) fun y hy => ?_
            unfold collarWeight
            rw [if_pos hy.2]
          · refine setLIntegral_congr_fun (hA.diff hU) fun y hy => ?_
            unfold collarWeight
            rw [if_neg hy.2, ENNReal.ofReal_one]
    _ = ENNReal.ofReal η * μ (A ∩ U) + μ (A \ U) := by
          rw [setLIntegral_const, setLIntegral_const, one_mul]

/-- Linear two-set representation `η * μ(A) + (1 - η) * μ(A \ U)` when `μ(A) ≠ ∞`. -/
lemma collarPullback_apply_toReal {k : ℕ} {η L : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1)
    {μ : Measure (Vec d)} {S : Set (Vec d)} (hS : MeasurableSet S)
    (hfin : μ (ballToCube ⁻¹' S ∩ openBallAt d L) ≠ ∞) :
    let A := ballToCube ⁻¹' S ∩ openBallAt d L
    let U := interiorUnion d k L
    (collarPullback d k η L μ S).toReal =
      η * (μ A).toReal + (1 - η) * (μ (A \ U)).toReal := by
  dsimp only
  set A := ballToCube ⁻¹' S ∩ openBallAt d L
  set U := interiorUnion d k L
  have hU : MeasurableSet U := interiorUnion_measurable d k L
  have hfin1 : μ (A ∩ U) ≠ ∞ := ne_top_of_le_ne_top hfin (measure_mono Set.inter_subset_left)
  have hfin2 : μ (A \ U) ≠ ∞ := ne_top_of_le_ne_top hfin (measure_mono Set.sdiff_subset)
  have haddA : μ A = μ (A ∩ U) + μ (A \ U) := (measure_inter_add_sdiff A hU).symm
  have haddR : (μ A).toReal = (μ (A ∩ U)).toReal + (μ (A \ U)).toReal := by
    rw [haddA, ENNReal.toReal_add hfin1 hfin2]
  rw [collarPullback_apply hη0 hη1 μ hS,
    ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin1) hfin2,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal hη0.le, haddR]
  ring

lemma measurable_collarPullback {k : ℕ} {η L : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1) :
    Measurable (collarPullback (d := d) k η L) := by
  refine Measure.measurable_of_measurable_coe _ fun S hS => ?_
  have hA : MeasurableSet (ballToCube ⁻¹' S ∩ openBallAt d L) :=
    (continuous_ballToCube.measurable hS).inter (measurableSet_openBallAt d L)
  have hU : MeasurableSet (interiorUnion d k L) := interiorUnion_measurable d k L
  have heq : (fun μ => collarPullback d k η L μ S) =
      fun μ => ENNReal.ofReal η * μ ((ballToCube ⁻¹' S ∩ openBallAt d L) ∩ interiorUnion d k L) +
        μ ((ballToCube ⁻¹' S ∩ openBallAt d L) \ interiorUnion d k L) :=
    funext fun μ => collarPullback_apply hη0 hη1 μ hS
  rw [heq]
  exact (measurable_const.mul (Measure.measurable_coe (hA.inter hU))).add
    (Measure.measurable_coe (hA.diff hU))

lemma measurable_collarPullWeight (d k : ℕ) (η L : ℝ) :
    Measurable (collarPullWeight d k η L) :=
  ((measurable_collarWeight d k η L).comp continuous_cubeToBall.measurable).mul
    (measurable_ballJac d L)

lemma collarPullWeight_bounds (hd : 0 < d) {k : ℕ} {η L : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1)
    (x : Vec d) :
    η * ballJacLow d ≤ collarPullWeight d k η L x ∧
      collarPullWeight d k η L x ≤ ballJacHigh d := by
  unfold collarPullWeight
  refine ⟨mul_le_mul (collarWeight_ge_eta hη1 _) (ballJacLow_le_ballJac d L x)
    (ballJacLow_pos hd).le (collarWeight_nonneg hη0 hη1 _), ?_⟩
  calc
    collarWeight d k η L (cubeToBall x) * ballJac d L x
        ≤ 1 * ballJacHigh d :=
          mul_le_mul (collarWeight_le_one hη1 _) (ballJac_le_ballJacHigh hd L x)
            (ballJac_nonneg hd L x) zero_le_one
    _ = ballJacHigh d := one_mul _

/-- Congruence of `weightedTarget`, `weightedCost`, `weightMass`, and `weightedRatio` under
a.e.-equal weights on `S`. -/
lemma weightedTarget_congr_ae {S : Set (Vec d)} {w₁ w₂ : Vec d → ℝ}
    (h : w₁ =ᵐ[(volume : Measure (Vec d)).restrict S] w₂) (μ : Measure (Vec d)) :
    weightedTarget S w₁ μ = weightedTarget S w₂ μ := by
  unfold weightedTarget
  have hwd : ((volume : Measure (Vec d)).restrict S).withDensity (fun x => ENNReal.ofReal (w₁ x)) =
      ((volume : Measure (Vec d)).restrict S).withDensity (fun x => ENNReal.ofReal (w₂ x)) :=
    withDensity_congr_ae (h.mono fun _ hx => by dsimp only; rw [hx])
  rw [hwd]

lemma weightedCost_congr_ae {p : ℝ} {dist : Vec d → Vec d → ℝ} {S : Set (Vec d)}
    {w₁ w₂ : Vec d → ℝ} (h : w₁ =ᵐ[(volume : Measure (Vec d)).restrict S] w₂)
    (μ : Measure (Vec d)) :
    weightedCost p dist S w₁ μ = weightedCost p dist S w₂ μ := by
  unfold weightedCost
  rw [weightedTarget_congr_ae h μ]

lemma weightMass_congr_ae {S : Set (Vec d)} {w₁ w₂ : Vec d → ℝ}
    (h : w₁ =ᵐ[(volume : Measure (Vec d)).restrict S] w₂) :
    weightMass w₁ S = weightMass w₂ S :=
  integral_congr_ae h

lemma weightedRatio_congr_ae {S : Set (Vec d)} {w₁ w₂ : Vec d → ℝ}
    (h : w₁ =ᵐ[(volume : Measure (Vec d)).restrict S] w₂) (μ : Measure (Vec d)) :
    weightedRatio w₁ S μ = weightedRatio w₂ S μ := by
  unfold weightedRatio
  rw [weightMass_congr_ae h]

/-- Predicate that a parent cube `P ⊆ cubeBox d L` lies purely inside or purely outside the
interior grid union (so `collarWeight` is constant on `ballToCube ⁻¹' P ∩ openBallAt d L`). -/
def IsPureParent (d k : ℕ) (L : ℝ) (P : Set (Vec d)) : Prop :=
  (ballToCube ⁻¹' P ∩ openBallAt d L ⊆ interiorUnion d k L) ∨
    Disjoint (ballToCube ⁻¹' P ∩ openBallAt d L) (interiorUnion d k L)

/-- Pure-parent ratio moment constant (independent of `k`, `η`, `L`, `n`). -/
def pureBp (d : ℕ) (p : ℝ) : ℝ :=
  (ballJacLow d) ^ (-p) * ballRpowMomentConst d (ballJacHigh d) p

/-- Pure-parent low-mass tail constant (independent of `k`, `η`, `L`, `n`). -/
def pureBtail (d : ℕ) (p : ℝ) : ℝ :=
  (2 : ℝ) ^ p * pureBp d p

/-- General (interface-crossing) ratio moment constant (depends on `η`, independent of `k`, `L`, `n`). -/
def genBp (d : ℕ) (p η : ℝ) : ℝ :=
  (2 : ℝ) ^ p * (η * ballJacLow d) ^ (-p) * ballRpowMomentConst d (ballJacHigh d) p

/-- General low-mass tail constant (depends on `η`, independent of `k`, `L`, `n`). -/
def genBtail (d : ℕ) (p η : ℝ) : ℝ :=
  (2 : ℝ) ^ p * genBp d p η

lemma pureBp_nonneg (hd : 3 ≤ d) (p : ℝ) : 0 ≤ pureBp d p := by
  unfold pureBp
  have hd0 : 0 < d := by omega
  have h1 : 0 ≤ (ballJacLow d) ^ (-p) := Real.rpow_nonneg (ballJacLow_pos hd0).le _
  have h2 := (ballRpowMomentConst_pos hd (ballJacHigh_pos hd0).le p).le
  exact mul_nonneg h1 h2

lemma pureBtail_nonneg (hd : 3 ≤ d) (p : ℝ) : 0 ≤ pureBtail d p :=
  mul_nonneg (Real.rpow_nonneg zero_le_two p) (pureBp_nonneg hd p)

lemma genBp_nonneg (hd : 3 ≤ d) (p : ℝ) {η : ℝ} (hη : 0 < η) : 0 ≤ genBp d p η := by
  unfold genBp
  have hd0 : 0 < d := by omega
  have h1 : 0 ≤ (2 : ℝ) ^ p := Real.rpow_nonneg zero_le_two p
  have h2 : 0 ≤ (η * ballJacLow d) ^ (-p) :=
    Real.rpow_nonneg (mul_nonneg hη.le (ballJacLow_pos hd0).le) _
  have h3 := (ballRpowMomentConst_pos hd (ballJacHigh_pos hd0).le p).le
  exact mul_nonneg (mul_nonneg h1 h2) h3

lemma genBtail_nonneg (hd : 3 ≤ d) (p : ℝ) {η : ℝ} (hη : 0 < η) : 0 ≤ genBtail d p η :=
  mul_nonneg (Real.rpow_nonneg zero_le_two p) (genBp_nonneg hd p hη)

/-- Markov low-mass tail helper from an `L^p` ratio-moment bound. -/
private lemma prob_ratio_lt_half_le_of_rpow {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f : Ω → ℝ} {p B : ℝ} (hp : 1 ≤ p)
    (hint : Integrable (fun ω => |f ω - 1| ^ p) P)
    (hB : ∫ ω, |f ω - 1| ^ p ∂P ≤ B) :
    (P {ω | f ω < 1 / 2}).toReal ≤ (2 : ℝ) ^ p * B := by
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hε : 0 < (1 / 2 : ℝ) ^ p := Real.rpow_pos_of_pos (by norm_num) p
  have hsub : {ω | f ω < 1 / 2} ⊆ {ω | (1 / 2 : ℝ) ^ p ≤ |f ω - 1| ^ p} := by
    intro ω hω
    change f ω < 1 / 2 at hω
    change (1 / 2 : ℝ) ^ p ≤ |f ω - 1| ^ p
    have h1 : (1 / 2 : ℝ) ≤ |f ω - 1| := by
      have : (1 / 2 : ℝ) ≤ -(f ω - 1) := by linarith
      exact this.trans (neg_le_abs _)
    exact Real.rpow_le_rpow (by norm_num) h1 hp_pos.le
  have hmarkov := mul_meas_ge_le_integral_of_nonneg
    (ae_of_all P fun ω => Real.rpow_nonneg (abs_nonneg (f ω - 1)) p) hint ((1 / 2 : ℝ) ^ p)
  have hmono : (P {ω | f ω < 1 / 2}).toReal ≤
      (P {ω | (1 / 2 : ℝ) ^ p ≤ |f ω - 1| ^ p}).toReal := by
    have hfin : P {ω | (1 / 2 : ℝ) ^ p ≤ |f ω - 1| ^ p} ≠ ∞ := by
      have hlt : (1 / 2 : ℝ) ^ p * (P {ω | (1 / 2 : ℝ) ^ p ≤ |f ω - 1| ^ p}).toReal ≤
          ∫ ω, |f ω - 1| ^ p ∂P := hmarkov
      -- Use `meas_ge_lt_top` from integrability
      have hne := (hint.norm).lintegral_lt_top
      have hle_lint : ENNReal.ofReal ((1 / 2 : ℝ) ^ p) *
          P {ω | (1 / 2 : ℝ) ^ p ≤ |f ω - 1| ^ p} ≤
          ∫⁻ ω, ENNReal.ofReal (|f ω - 1| ^ p) ∂P := by
        have hm := mul_meas_ge_le_lintegral₀
          (hint.aestronglyMeasurable.aemeasurable.ennreal_ofReal) (ENNReal.ofReal ((1 / 2 : ℝ) ^ p))
        refine le_trans ?_ hm
        refine mul_le_mul_right (measure_mono fun ω hω => ?_) _
        exact ENNReal.ofReal_le_ofReal hω
      have hlint_fin : ∫⁻ ω, ENNReal.ofReal (|f ω - 1| ^ p) ∂P ≠ ∞ := by
        have h1 : ∫⁻ ω, ENNReal.ofReal (|f ω - 1| ^ p) ∂P =
            ∫⁻ ω, ‖|f ω - 1| ^ p‖ₑ ∂P := by
          refine lintegral_congr fun ω => ?_
          rw [Real.enorm_eq_ofReal (Real.rpow_nonneg (abs_nonneg _) p)]
        rw [h1]
        exact hint.2.ne
      intro htop
      rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hε).ne'] at hle_lint
      exact hlint_fin (top_unique hle_lint)
    exact ENNReal.toReal_mono hfin (measure_mono hsub)
  have hstep : (P {ω | f ω < 1 / 2}).toReal ≤ B / (1 / 2 : ℝ) ^ p := by
    rw [le_div_iff₀ hε]
    calc
      (P {ω | f ω < 1 / 2}).toReal * (1 / 2 : ℝ) ^ p
          = (1 / 2 : ℝ) ^ p * (P {ω | f ω < 1 / 2}).toReal := mul_comm _ _
      _ ≤ (1 / 2 : ℝ) ^ p * (P {ω | (1 / 2 : ℝ) ^ p ≤ |f ω - 1| ^ p}).toReal :=
            mul_le_mul_of_nonneg_left hmono hε.le
      _ ≤ ∫ ω, |f ω - 1| ^ p ∂P := hmarkov
      _ ≤ B := hB
  refine hstep.trans_eq ?_
  rw [one_div, Real.inv_rpow zero_le_two, div_inv_eq_mul, mul_comm]

/-- Helper: `blowUp (ballLength d n) (ballOccupation W Y n ω) (openBallAt d (ballLength d n)) ≠ ∞`
almost surely. -/
private lemma ae_ball_blowUp_openBall_ne_top {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {W : Motion d Ω} {Y : ℕ → Ω → Vec d}
    (hd : 3 ≤ d) (hS : BrownianSample P W Y (ballInitial d)) {n : ℕ} (hn : 0 < n) :
    ∀ᵐ ω ∂P, blowUp (ballLength d n) (ballOccupation W Y n ω)
      (openBallAt d (ballLength d n)) ≠ ∞ := by
  have hL_pos : 0 < ballLength d n :=
    Real.rpow_pos_of_pos (div_pos (by positivity) (capacity_pos hd)) _
  have hpart := ball_partition_law hd hS hn
  have hmean : ∫⁻ ω, blowUp (ballLength d n) (ballOccupation W Y n ω)
      (openBallAt d (ballLength d n)) ∂P = volume (openBallAt d (ballLength d n)) :=
    hpart.mean (measurableSet_openBallAt d (ballLength d n)) subset_rfl
  have hlt : ∫⁻ ω, blowUp (ballLength d n) (ballOccupation W Y n ω)
      (openBallAt d (ballLength d n)) ∂P < ∞ := by
    rw [hmean]
    exact lt_top_iff_ne_top.mpr (volume_openBallAt_ne_top_of_pos d hL_pos)
  exact (ae_lt_top' ((Measure.measurable_coe (measurableSet_openBallAt d (ballLength d n))).comp_aemeasurable
    hpart.meas) hlt.ne).mono fun _ h => h.ne

/-- Elementary convexity bound `(a + b)^p ≤ 2^(p - 1) * (a^p + b^p)` for `1 ≤ p` and `a, b ≥ 0`. -/
private lemma two_pow_rpow_add_le {p a b : ℝ} (hp : 1 ≤ p) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a + b) ^ p ≤ (2 : ℝ) ^ (p - 1) * (a ^ p + b ^ p) := by
  have hconv := (convexOn_rpow hp).2 (Set.mem_Ici.mpr ha) (Set.mem_Ici.mpr hb)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hconv
  have hmul : (2 : ℝ) ^ p * ((a + b) / 2) ^ p ≤ (2 : ℝ) ^ p * ((a ^ p + b ^ p) / 2) := by
    refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg zero_le_two p)
    simpa only [show (1 / 2 : ℝ) * a + (1 / 2 : ℝ) * b = (a + b) / 2 by ring,
      show (1 / 2 : ℝ) * a ^ p + (1 / 2 : ℝ) * b ^ p = (a ^ p + b ^ p) / 2 by ring] using hconv
  have hlhs : (2 : ℝ) ^ p * ((a + b) / 2) ^ p = (a + b) ^ p := by
    rw [← Real.mul_rpow zero_le_two (by positivity : 0 ≤ (a + b) / 2)]
    congr 1; ring
  have hrhs : (2 : ℝ) ^ p * ((a ^ p + b ^ p) / 2) = (2 : ℝ) ^ (p - 1) * (a ^ p + b ^ p) := by
    have h2 : (2 : ℝ) ^ p / 2 = (2 : ℝ) ^ (p - 1) := by
      rw [Real.rpow_sub two_pos, Real.rpow_one]
    calc
      (2 : ℝ) ^ p * ((a ^ p + b ^ p) / 2) = ((2 : ℝ) ^ p / 2) * (a ^ p + b ^ p) := by ring
      _ = (2 : ℝ) ^ (p - 1) * (a ^ p + b ^ p) := by rw [h2]
  rwa [hlhs, hrhs] at hmul

/-- Pure-parent `L^p` ratio-moment and low-mass tail bounds (constants independent of `k, η, L, n`). -/
theorem ball_collar_pure_moments {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {W : Motion d Ω} {Y : ℕ → Ω → Vec d}
    (hd : 3 ≤ d) {p η : ℝ} (hp : 1 ≤ p) (hη0 : 0 < η) (hη1 : η ≤ 1)
    (hS : BrownianSample P W Y (ballInitial d)) {n k : ℕ} (hn : 0 < n)
    {c : Vec d} {r : ℝ} (hr : 1 ≤ r)
    (hsub : box c r ⊆ cubeBox d (ballLength d n))
    (hpure : IsPureParent d k (ballLength d n) (box c r)) :
    let L := ballLength d n
    let wC := collarPullWeight d k η L
    let ηC := fun ω => collarPullback d k η L (blowUp L (ballOccupation W Y n ω))
    Integrable (fun ω => |weightedRatio wC (box c r) (ηC ω) - 1| ^ p) P ∧
      (∫ ω, |weightedRatio wC (box c r) (ηC ω) - 1| ^ p ∂P ≤
        pureBp d p * r ^ (-(((d : ℝ) - 2) / 2) * p)) ∧
      ((P {ω | weightedRatio wC (box c r) (ηC ω) < 1 / 2}).toReal ≤
        pureBtail d p * r ^ (-(((d : ℝ) - 2) / 2) * p)) := by
  dsimp only
  have hd0 : 0 < d := by omega
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one hr
  let L := ballLength d n
  have hL_pos : 0 < L := Real.rpow_pos_of_pos (div_pos (by positivity) (capacity_pos hd)) _
  let Q := box c r
  let A := ballToCube ⁻¹' Q ∩ openBallAt d L
  let U := interiorUnion d k L
  let wL := collarWeight d k η L
  let wC := collarPullWeight d k η L
  let ζ := fun ω => blowUp L (ballOccupation W Y n ω)
  let ηC := fun ω => collarPullback d k η L (ζ ω)
  have hQ : MeasurableSet Q := box_measurable c r
  have hA : MeasurableSet A :=
    (continuous_ballToCube.measurable hQ).inter (measurableSet_openBallAt d L)
  have hA_sub : A ⊆ openBallAt d L := Set.inter_subset_right
  have hvolA_eq : volume A = ballVolumePullback d L Q := by
    unfold ballVolumePullback
    rw [Measure.map_apply continuous_ballToCube.measurable hQ,
      Measure.restrict_apply (continuous_ballToCube.measurable hQ)]
  have hvolA_hi : volume A ≤ ENNReal.ofReal (ballJacHigh d * r ^ d) := by
    rw [hvolA_eq]
    calc
      ballVolumePullback d L Q
          ≤ ENNReal.ofReal (ballJacHigh d) * (volume.restrict (cubeBox d L)) Q :=
            ballVolumePullback_le hd0 hL_pos hQ
      _ = ENNReal.ofReal (ballJacHigh d) * volume Q := by
            rw [Measure.restrict_apply hQ, Set.inter_eq_left.mpr hsub]
      _ = ENNReal.ofReal (ballJacHigh d * r ^ d) := by
            rw [box_volume, ← ENNReal.ofReal_pow hr_pos.le,
              ENNReal.ofReal_mul (ballJacHigh_pos hd0).le]
  have hvolA_fin : volume A ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hvolA_hi
  have hvolA_lo : ballJacLow d * r ^ d ≤ volume.real A := by
    have hge := ballVolumePullback_ge hd0 hL_pos hQ
    rw [Measure.restrict_apply hQ, Set.inter_eq_left.mpr hsub, ← hvolA_eq,
      box_volume, ← ENNReal.ofReal_pow hr_pos.le,
      ← ENNReal.ofReal_mul (ballJacLow_pos hd0).le] at hge
    have hR := ENNReal.toReal_mono hvolA_fin hge
    rwa [ENNReal.toReal_ofReal (mul_nonneg (ballJacLow_pos hd0).le (pow_nonneg hr_pos.le d))] at hR
  have hvolA_pos : 0 < volume.real A :=
    lt_of_lt_of_le (mul_pos (ballJacLow_pos hd0) (pow_pos hr_pos d)) hvolA_lo
  have hfin_ball : ∀ᵐ ω ∂P, ζ ω (openBallAt d L) ≠ ∞ :=
    ae_ball_blowUp_openBall_ne_top hd hS hn
  have hM_eq : weightMass wC Q = ∫ y in A, wL y :=
    setIntegral_subset_cubeBox_ballJac_eq hd0 hL_pos hQ hsub
      (measurable_collarWeight d k η L) (collarWeight_nonneg hη0 hη1)
  have hratio_ae : (fun ω => weightedRatio wC Q (ηC ω)) =ᵐ[P]
      fun ω => (ζ ω A).toReal / volume.real A := by
    filter_upwards [hfin_ball] with ω hω
    have hfinA : ζ ω A ≠ ∞ := ne_top_of_le_ne_top hω (measure_mono hA_sub)
    rcases hpure with hAU | hAdisj
    · have hMw : weightMass wC Q = η * volume.real A := by
        rw [hM_eq]
        have hcongr : ∫ y in A, wL y = ∫ _ in A, η := by
          refine setIntegral_congr_fun hA fun y hy => ?_
          classical
          unfold wL collarWeight
          rw [if_pos (hAU hy)]
        rw [hcongr, setIntegral_const, smul_eq_mul, mul_comm]
      have hdiff_empty : A \ U = ∅ := Set.sdiff_eq_empty.mpr hAU
      have hη_val : (ηC ω Q).toReal = η * (ζ ω A).toReal := by
        have hval := collarPullback_apply_toReal (k := k) hη0 hη1 hQ hfinA
        change (ηC ω Q).toReal = η * (ζ ω A).toReal + (1 - η) * (ζ ω (A \ U)).toReal at hval
        rw [hdiff_empty, measure_empty, ENNReal.toReal_zero, mul_zero, add_zero] at hval
        exact hval
      unfold weightedRatio
      rw [hη_val, hMw, mul_div_mul_left _ _ hη0.ne']
    · have hMw : weightMass wC Q = volume.real A := by
        rw [hM_eq]
        have hcongr : ∫ y in A, wL y = ∫ _ in A, (1 : ℝ) := by
          refine setIntegral_congr_fun hA fun y hy => ?_
          classical
          unfold wL collarWeight
          rw [if_neg (Set.disjoint_left.mp hAdisj hy)]
        rw [hcongr, setIntegral_const, smul_eq_mul, mul_one]
      have hdiff_eq : A \ U = A := hAdisj.sdiff_eq_left
      have hη_val : (ηC ω Q).toReal = (ζ ω A).toReal := by
        have hval := collarPullback_apply_toReal (k := k) hη0 hη1 hQ hfinA
        change (ηC ω Q).toReal = η * (ζ ω A).toReal + (1 - η) * (ζ ω (A \ U)).toReal at hval
        rw [hdiff_eq] at hval
        linarith
      unfold weightedRatio
      rw [hη_val, hMw]
  have hmom := ball_blowUp_rpow_moment_le hd hS hn hA hA_sub (ballJacHigh_pos hd0).le hr hp hvolA_hi
  have hscale_ae : (fun ω => |weightedRatio wC Q (ηC ω) - 1| ^ p) =ᵐ[P]
      fun ω => (volume.real A) ^ (-p) * |(ζ ω A).toReal - volume.real A| ^ p := by
    filter_upwards [hratio_ae] with ω hω
    rw [hω, show (ζ ω A).toReal / volume.real A - 1 =
      ((ζ ω A).toReal - volume.real A) / volume.real A by field_simp [hvolA_pos.ne'],
      abs_div, abs_of_pos hvolA_pos, Real.div_rpow (abs_nonneg _) hvolA_pos.le,
      div_eq_mul_inv, ← Real.rpow_neg hvolA_pos.le, mul_comm]
  have hint : Integrable (fun ω => |weightedRatio wC Q (ηC ω) - 1| ^ p) P :=
    (hmom.1.const_mul ((volume.real A) ^ (-p))).congr hscale_ae.symm
  have hle : ∫ ω, |weightedRatio wC Q (ηC ω) - 1| ^ p ∂P ≤
      pureBp d p * r ^ (-(((d : ℝ) - 2) / 2) * p) := by
    rw [integral_congr_ae hscale_ae, integral_const_mul]
    have hpow_le : (volume.real A) ^ (-p) ≤ (ballJacLow d * r ^ d) ^ (-p) :=
      Real.rpow_le_rpow_of_nonpos (mul_pos (ballJacLow_pos hd0) (pow_pos hr_pos d)) hvolA_lo
        (neg_nonpos.mpr hp_pos.le)
    have hI_nn : 0 ≤ ∫ ω, |(ζ ω A).toReal - volume.real A| ^ p ∂P :=
      integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) p
    calc
      (volume.real A) ^ (-p) * ∫ ω, |(ζ ω A).toReal - volume.real A| ^ p ∂P
          ≤ (ballJacLow d * r ^ d) ^ (-p) *
              (ballRpowMomentConst d (ballJacHigh d) p * r ^ ((((d : ℝ) + 2) / 2) * p)) :=
            mul_le_mul hpow_le hmom.2 hI_nn
              (Real.rpow_nonneg (mul_nonneg (ballJacLow_pos hd0).le (pow_nonneg hr_pos.le d)) _)
      _ = pureBp d p * ((r ^ (d : ℝ)) ^ (-p) * r ^ ((((d : ℝ) + 2) / 2) * p)) := by
            unfold pureBp
            rw [Real.mul_rpow (ballJacLow_pos hd0).le (pow_nonneg hr_pos.le d),
              ← Real.rpow_natCast r d]
            ring
      _ = pureBp d p * r ^ (-(((d : ℝ) - 2) / 2) * p) := by
            rw [← Real.rpow_mul hr_pos.le, ← Real.rpow_add hr_pos]
            congr 2
            ring
  exact ⟨hint, hle, (prob_ratio_lt_half_le_of_rpow hp hint hle).trans_eq (by unfold pureBtail; ring)⟩

/-- General (interface-crossing) `L^p` ratio-moment and low-mass tail bounds on ANY subcube
`box c r ⊆ cubeBox d (ballLength d n)` (`1 ≤ r`). -/
theorem ball_collar_general_moments {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {W : Motion d Ω} {Y : ℕ → Ω → Vec d}
    (hd : 3 ≤ d) {p η : ℝ} (hp : 1 ≤ p) (hη0 : 0 < η) (hη1 : η ≤ 1)
    (hS : BrownianSample P W Y (ballInitial d)) {n k : ℕ} (hn : 0 < n)
    {c : Vec d} {r : ℝ} (hr : 1 ≤ r)
    (hsub : box c r ⊆ cubeBox d (ballLength d n)) :
    let L := ballLength d n
    let wC := collarPullWeight d k η L
    let ηC := fun ω => collarPullback d k η L (blowUp L (ballOccupation W Y n ω))
    Integrable (fun ω => |weightedRatio wC (box c r) (ηC ω) - 1| ^ p) P ∧
      (∫ ω, |weightedRatio wC (box c r) (ηC ω) - 1| ^ p ∂P ≤
        genBp d p η * r ^ (-(((d : ℝ) - 2) / 2) * p)) ∧
      ((P {ω | weightedRatio wC (box c r) (ηC ω) < 1 / 2}).toReal ≤
        genBtail d p η * r ^ (-(((d : ℝ) - 2) / 2) * p)) := by
  dsimp only
  have hd0 : 0 < d := by omega
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one hr
  let L := ballLength d n
  have hL_pos : 0 < L := Real.rpow_pos_of_pos (div_pos (by positivity) (capacity_pos hd)) _
  let Q := box c r
  let A := ballToCube ⁻¹' Q ∩ openBallAt d L
  let U := interiorUnion d k L
  let wL := collarWeight d k η L
  let wC := collarPullWeight d k η L
  let ζ := fun ω => blowUp L (ballOccupation W Y n ω)
  let ηC := fun ω => collarPullback d k η L (ζ ω)
  have hQ : MeasurableSet Q := box_measurable c r
  have hU : MeasurableSet U := interiorUnion_measurable d k L
  have hA : MeasurableSet A :=
    (continuous_ballToCube.measurable hQ).inter (measurableSet_openBallAt d L)
  have hA_sub : A ⊆ openBallAt d L := Set.inter_subset_right
  have hAU_sub : A \ U ⊆ openBallAt d L := Set.sdiff_subset.trans hA_sub
  have hvolA_eq : volume A = ballVolumePullback d L Q := by
    unfold ballVolumePullback
    rw [Measure.map_apply continuous_ballToCube.measurable hQ,
      Measure.restrict_apply (continuous_ballToCube.measurable hQ)]
  have hvolA_hi : volume A ≤ ENNReal.ofReal (ballJacHigh d * r ^ d) := by
    rw [hvolA_eq]
    calc
      ballVolumePullback d L Q
          ≤ ENNReal.ofReal (ballJacHigh d) * (volume.restrict (cubeBox d L)) Q :=
            ballVolumePullback_le hd0 hL_pos hQ
      _ = ENNReal.ofReal (ballJacHigh d) * volume Q := by
            rw [Measure.restrict_apply hQ, Set.inter_eq_left.mpr hsub]
      _ = ENNReal.ofReal (ballJacHigh d * r ^ d) := by
            rw [box_volume, ← ENNReal.ofReal_pow hr_pos.le,
              ENNReal.ofReal_mul (ballJacHigh_pos hd0).le]
  have hvolAU_hi : volume (A \ U) ≤ ENNReal.ofReal (ballJacHigh d * r ^ d) :=
    (measure_mono Set.sdiff_subset).trans hvolA_hi
  have hvolA_fin : volume A ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hvolA_hi
  have hM_lo : η * ballJacLow d * r ^ d ≤ weightMass wC Q := by
    have hbd := weightMass_box_bounds (c := c) (r := r) (t := η * ballJacLow d)
      (K := ballJacHigh d / (η * ballJacLow d)) hr_pos (mul_pos hη0 (ballJacLow_pos hd0))
      (measurable_collarPullWeight d k η L)
      (fun x _ => (collarPullWeight_bounds hd0 hη0 hη1 x).1)
      (fun x _ => by
        have hpos : 0 < η * ballJacLow d := mul_pos hη0 (ballJacLow_pos hd0)
        rw [div_mul_cancel₀ _ hpos.ne']
        exact (collarPullWeight_bounds hd0 hη0 hη1 x).2)
    exact hbd.2.1
  have hM_pos : 0 < weightMass wC Q :=
    lt_of_lt_of_le (mul_pos (mul_pos hη0 (ballJacLow_pos hd0)) (pow_pos hr_pos d)) hM_lo
  have hM_eq : weightMass wC Q = η * volume.real A + (1 - η) * volume.real (A \ U) := by
    unfold weightMass wC collarPullWeight
    rw [setIntegral_subset_cubeBox_ballJac_eq hd0 hL_pos hQ hsub
      (measurable_collarWeight d k η L) (collarWeight_nonneg hη0 hη1)]
    have hfin_A : (volume : Measure (Vec d)) A ≠ ∞ := hvolA_fin
    have : IsFiniteMeasure ((volume : Measure (Vec d)).restrict A) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.mpr hfin_A⟩
    have hint_w : IntegrableOn wL A := by
      refine Integrable.of_bound (measurable_collarWeight d k η L).aestronglyMeasurable 1
        (ae_of_all _ fun y => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (collarWeight_nonneg hη0 hη1 y)]
      exact collarWeight_le_one hη1 y
    have hsplit : A = (A ∩ U) ∪ (A \ U) := (Set.inter_union_sdiff A U).symm
    have hdisj : Disjoint (A ∩ U) (A \ U) := Set.disjoint_left.mpr fun _ h1 h2 => h2.2 h1.2
    have h1 : ∫ y in A ∩ U, wL y = η * volume.real (A ∩ U) := by
      have hcongr : ∫ y in A ∩ U, wL y = ∫ _ in A ∩ U, η := by
        refine setIntegral_congr_fun (hA.inter hU) fun y hy => ?_
        classical
        unfold wL collarWeight
        rw [if_pos hy.2]
      rw [hcongr, setIntegral_const, smul_eq_mul, mul_comm]
    have h2 : ∫ y in A \ U, wL y = volume.real (A \ U) := by
      have hcongr : ∫ y in A \ U, wL y = ∫ _ in A \ U, (1 : ℝ) := by
        refine setIntegral_congr_fun (hA.diff hU) fun y hy => ?_
        classical
        unfold wL collarWeight
        rw [if_neg hy.2]
      rw [hcongr, setIntegral_const, smul_eq_mul, mul_one]
    have hvol_split : volume.real A = volume.real (A ∩ U) + volume.real (A \ U) := by
      rw [measureReal_def, measureReal_def, measureReal_def,
        ← ENNReal.toReal_add (ne_top_of_le_ne_top hfin_A (measure_mono Set.inter_subset_left))
          (ne_top_of_le_ne_top hfin_A (measure_mono Set.sdiff_subset)),
        measure_inter_add_sdiff A hU]
    have hunion : ∫ y in A, wL y = (∫ y in A ∩ U, wL y) + (∫ y in A \ U, wL y) := by
      conv_lhs => rw [hsplit]
      exact setIntegral_union hdisj (hA.diff hU) (hint_w.mono_set Set.inter_subset_left)
        (hint_w.mono_set Set.sdiff_subset)
    change ∫ y in A, wL y = _
    rw [hunion, h1, h2, hvol_split]
    ring
  have hpart := ball_partition_law hd hS hn
  have hfin_ball : ∀ᵐ ω ∂P, ζ ω (openBallAt d L) ≠ ∞ :=
    ae_ball_blowUp_openBall_ne_top hd hS hn
  have hmomA := ball_blowUp_rpow_moment_le hd hS hn hA hA_sub (ballJacHigh_pos hd0).le hr hp hvolA_hi
  have hmomAU := ball_blowUp_rpow_moment_le hd hS hn (hA.diff hU) hAU_sub
    (ballJacHigh_pos hd0).le hr hp hvolAU_hi
  have hae_le : ∀ᵐ ω ∂P,
      |weightedRatio wC Q (ηC ω) - 1| ^ p ≤
        (2 : ℝ) ^ (p - 1) * (weightMass wC Q) ^ (-p) *
          (|(ζ ω A).toReal - volume.real A| ^ p +
            |(ζ ω (A \ U)).toReal - volume.real (A \ U)| ^ p) := by
    filter_upwards [hfin_ball] with ω hω
    have hfinA : ζ ω A ≠ ∞ := ne_top_of_le_ne_top hω (measure_mono hA_sub)
    have hval : (ηC ω Q).toReal = η * (ζ ω A).toReal + (1 - η) * (ζ ω (A \ U)).toReal :=
      collarPullback_apply_toReal hη0 hη1 hQ hfinA
    have hdiff_id : (ηC ω Q).toReal - weightMass wC Q =
        η * ((ζ ω A).toReal - volume.real A) +
          (1 - η) * ((ζ ω (A \ U)).toReal - volume.real (A \ U)) := by
      rw [hval, hM_eq]; ring
    have htri : |(ηC ω Q).toReal - weightMass wC Q| ≤
        |(ζ ω A).toReal - volume.real A| + |(ζ ω (A \ U)).toReal - volume.real (A \ U)| := by
      rw [hdiff_id]
      calc
        |η * ((ζ ω A).toReal - volume.real A) +
            (1 - η) * ((ζ ω (A \ U)).toReal - volume.real (A \ U))|
            ≤ |η * ((ζ ω A).toReal - volume.real A)| +
                |(1 - η) * ((ζ ω (A \ U)).toReal - volume.real (A \ U))| := abs_add_le _ _
        _ = η * |(ζ ω A).toReal - volume.real A| +
              (1 - η) * |(ζ ω (A \ U)).toReal - volume.real (A \ U)| := by
              have h1η : |1 - η| = 1 - η := abs_of_nonneg (sub_nonneg.mpr hη1)
              rw [abs_mul, abs_mul, abs_of_pos hη0, h1η]
        _ ≤ 1 * |(ζ ω A).toReal - volume.real A| +
              1 * |(ζ ω (A \ U)).toReal - volume.real (A \ U)| :=
              add_le_add (mul_le_mul_of_nonneg_right hη1 (abs_nonneg _))
                (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _))
        _ = |(ζ ω A).toReal - volume.real A| + |(ζ ω (A \ U)).toReal - volume.real (A \ U)| := by
              ring
    have hpow_tri : |(ηC ω Q).toReal - weightMass wC Q| ^ p ≤
        (2 : ℝ) ^ (p - 1) * (|(ζ ω A).toReal - volume.real A| ^ p +
          |(ζ ω (A \ U)).toReal - volume.real (A \ U)| ^ p) := by
      calc
        |(ηC ω Q).toReal - weightMass wC Q| ^ p
            ≤ (|(ζ ω A).toReal - volume.real A| +
                |(ζ ω (A \ U)).toReal - volume.real (A \ U)|) ^ p :=
              Real.rpow_le_rpow (abs_nonneg _) htri hp_pos.le
        _ ≤ (2 : ℝ) ^ (p - 1) * (|(ζ ω A).toReal - volume.real A| ^ p +
              |(ζ ω (A \ U)).toReal - volume.real (A \ U)| ^ p) :=
              two_pow_rpow_add_le hp (abs_nonneg _) (abs_nonneg _)
    have hrat : |weightedRatio wC Q (ηC ω) - 1| ^ p =
        (weightMass wC Q) ^ (-p) * |(ηC ω Q).toReal - weightMass wC Q| ^ p := by
      unfold weightedRatio
      rw [show (ηC ω Q).toReal / weightMass wC Q - 1 =
          ((ηC ω Q).toReal - weightMass wC Q) / weightMass wC Q by field_simp [hM_pos.ne'],
        abs_div, abs_of_pos hM_pos, Real.div_rpow (abs_nonneg _) hM_pos.le,
        div_eq_mul_inv, ← Real.rpow_neg hM_pos.le, mul_comm]
    rw [hrat]
    calc
      (weightMass wC Q) ^ (-p) * |(ηC ω Q).toReal - weightMass wC Q| ^ p
          ≤ (weightMass wC Q) ^ (-p) * ((2 : ℝ) ^ (p - 1) *
              (|(ζ ω A).toReal - volume.real A| ^ p +
                |(ζ ω (A \ U)).toReal - volume.real (A \ U)| ^ p)) :=
            mul_le_mul_of_nonneg_left hpow_tri (Real.rpow_nonneg hM_pos.le _)
      _ = (2 : ℝ) ^ (p - 1) * (weightMass wC Q) ^ (-p) *
            (|(ζ ω A).toReal - volume.real A| ^ p +
              |(ζ ω (A \ U)).toReal - volume.real (A \ U)| ^ p) := by ring
  have hmeas_ηC : AEMeasurable ηC P :=
    (measurable_collarPullback hη0 hη1).comp_aemeasurable hpart.meas
  have hmeas_ratio : AEMeasurable (fun ω => weightedRatio wC Q (ηC ω)) P :=
    ((ENNReal.measurable_toReal.comp (Measure.measurable_coe hQ)).comp_aemeasurable hmeas_ηC).div_const _
  have hmeas_lhs : AEStronglyMeasurable (fun ω => |weightedRatio wC Q (ηC ω) - 1| ^ p) P :=
    ((continuous_abs.rpow_const fun _ => Or.inr hp_pos.le).measurable.comp_aemeasurable
      (hmeas_ratio.sub aemeasurable_const)).aestronglyMeasurable
  have hrhs_int : Integrable (fun ω => (2 : ℝ) ^ (p - 1) * (weightMass wC Q) ^ (-p) *
      (|(ζ ω A).toReal - volume.real A| ^ p +
        |(ζ ω (A \ U)).toReal - volume.real (A \ U)| ^ p)) P :=
    (hmomA.1.add hmomAU.1).const_mul _
  have hint : Integrable (fun ω => |weightedRatio wC Q (ηC ω) - 1| ^ p) P := by
    refine hrhs_int.mono' hmeas_lhs ?_
    filter_upwards [hae_le] with ω hω
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) p)]
    exact hω
  have hle : ∫ ω, |weightedRatio wC Q (ηC ω) - 1| ^ p ∂P ≤
      genBp d p η * r ^ (-(((d : ℝ) - 2) / 2) * p) := by
    have h1 := integral_mono_ae hint hrhs_int hae_le
    rw [integral_const_mul, integral_add hmomA.1 hmomAU.1] at h1
    have hM_pow : (weightMass wC Q) ^ (-p) ≤ (η * ballJacLow d * r ^ d) ^ (-p) :=
      Real.rpow_le_rpow_of_nonpos (mul_pos (mul_pos hη0 (ballJacLow_pos hd0)) (pow_pos hr_pos d))
        hM_lo (neg_nonpos.mpr hp_pos.le)
    have hsum_nn : 0 ≤ (∫ ω, |(ζ ω A).toReal - volume.real A| ^ p ∂P) +
        (∫ ω, |(ζ ω (A \ U)).toReal - volume.real (A \ U)| ^ p ∂P) :=
      add_nonneg (integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) p)
        (integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) p)
    have hsum_le :
        (∫ ω, |(ζ ω A).toReal - volume.real A| ^ p ∂P) +
          (∫ ω, |(ζ ω (A \ U)).toReal - volume.real (A \ U)| ^ p ∂P) ≤
          2 * (ballRpowMomentConst d (ballJacHigh d) p * r ^ ((((d : ℝ) + 2) / 2) * p)) := by
      linarith [hmomA.2, hmomAU.2]
    have h2pow : (2 : ℝ) ^ (p - 1) * 2 = (2 : ℝ) ^ p := by
      conv_rhs => rw [show p = (p - 1) + 1 by ring]
      rw [Real.rpow_add two_pos, Real.rpow_one]
    calc
      ∫ ω, |weightedRatio wC Q (ηC ω) - 1| ^ p ∂P
          ≤ (2 : ℝ) ^ (p - 1) * (weightMass wC Q) ^ (-p) *
              ((∫ ω, |(ζ ω A).toReal - volume.real A| ^ p ∂P) +
                (∫ ω, |(ζ ω (A \ U)).toReal - volume.real (A \ U)| ^ p ∂P)) := h1
      _ ≤ (2 : ℝ) ^ (p - 1) * (η * ballJacLow d * r ^ d) ^ (-p) *
            (2 * (ballRpowMomentConst d (ballJacHigh d) p * r ^ ((((d : ℝ) + 2) / 2) * p))) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hM_pow (Real.rpow_nonneg zero_le_two _))
              hsum_le hsum_nn (mul_nonneg (Real.rpow_nonneg zero_le_two _)
                (Real.rpow_nonneg
                  (mul_nonneg (mul_nonneg hη0.le (ballJacLow_pos hd0).le) (pow_nonneg hr_pos.le d)) _))
      _ = ((2 : ℝ) ^ (p - 1) * 2) * (η * ballJacLow d) ^ (-p) *
            ballRpowMomentConst d (ballJacHigh d) p *
            ((r ^ (d : ℝ)) ^ (-p) * r ^ ((((d : ℝ) + 2) / 2) * p)) := by
            rw [Real.mul_rpow (mul_nonneg hη0.le (ballJacLow_pos hd0).le) (pow_nonneg hr_pos.le d),
              ← Real.rpow_natCast r d]
            ring
      _ = genBp d p η * r ^ (-(((d : ℝ) - 2) / 2) * p) := by
            unfold genBp
            rw [h2pow, ← Real.rpow_mul hr_pos.le, ← Real.rpow_add hr_pos]
            congr 2
            ring
  exact ⟨hint, hle, (prob_ratio_lt_half_le_of_rpow hp hint hle).trans_eq (by unfold genBtail; ring)⟩

/-- `DyadicRatioBound` for the pulled-back collar measure with global `η`-dependent constants. -/
lemma ball_collar_dyadicRatioBound {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {W : Motion d Ω} {Y : ℕ → Ω → Vec d}
    (hd : 3 ≤ d) {p η : ℝ} (hp : 1 ≤ p) (hη0 : 0 < η) (hη1 : η ≤ 1)
    (hS : BrownianSample P W Y (ballInitial d)) {n k N : ℕ} (hn : 0 < n)
    (hscale : 1 ≤ (2 * ballLength d n) / (2 : ℝ) ^ N) :
    let L := ballLength d n
    DyadicRatioBound P
      (fun ω => collarPullback d k η L (blowUp L (ballOccupation W Y n ω)))
      (collarPullWeight d k η L) p (fun _ => -L) (2 * L) N
      (genBp d p η) (genBtail d p η) := by
  dsimp only
  let L := ballLength d n
  have hL_pos : 0 < L := Real.rpow_pos_of_pos (div_pos (by positivity) (capacity_pos hd)) _
  have hpart := ball_partition_law hd hS hn
  have hfin_ball : ∀ᵐ ω ∂P, blowUp L (ballOccupation W Y n ω) (openBallAt d L) ≠ ∞ :=
    ae_ball_blowUp_openBall_ne_top hd hS hn
  have hscale_j : ∀ j ≤ N, 1 ≤ (2 * L) / (2 ^ (N - j) : ℕ) := fun j hj => by
    have hpow_le : (2 : ℝ) ^ (N - j) ≤ (2 : ℝ) ^ N :=
      pow_le_pow_right₀ (by norm_num) (Nat.sub_le N j)
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ (N - j) := by positivity
    push_cast
    exact hscale.trans (div_le_div_of_nonneg_left (by positivity) h2pos hpow_le)
  refine ⟨(measurable_collarPullback hη0 hη1).comp_aemeasurable hpart.meas, ?_, ?_, ?_, ?_⟩
  · filter_upwards [hfin_ball] with ω hω
    rw [collarPullback_apply hη0 hη1 _ (box_measurable _ _)]
    have hfinA : blowUp L (ballOccupation W Y n ω)
        (ballToCube ⁻¹' cubeBox d L ∩ openBallAt d L) ≠ ∞ :=
      ne_top_of_le_ne_top hω (measure_mono Set.inter_subset_right)
    exact ENNReal.add_ne_top.mpr
      ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top
          (ne_top_of_le_ne_top hfinA (measure_mono Set.inter_subset_left)),
        ne_top_of_le_ne_top hfinA (measure_mono Set.sdiff_subset)⟩
  · intro j hj i
    exact (ball_collar_general_moments hd hp hη0 hη1 hS hn (hscale_j j hj)
      (boxSub_subset (c := fun _ => -L) (by positivity) (pow_pos (by decide) _) i)).1
  · intro j hj i
    exact (ball_collar_general_moments hd hp hη0 hη1 hS hn (hscale_j j hj)
      (boxSub_subset (c := fun _ => -L) (by positivity) (pow_pos (by decide) _) i)).2.1
  · intro j hj i
    exact (ball_collar_general_moments hd hp hη0 hη1 hS hn (hscale_j j hj)
      (boxSub_subset (c := fun _ => -L) (by positivity) (pow_pos (by decide) _) i)).2.2

end CollarPullbackMoments

/-! ### Section 3: Interface-parent volume bound and interface-truncated weighted dyadic estimate -/

section InterfaceTruncation

variable {d : ℕ}

/-- Coordinate value of the `l`-th grid hyperplane along any axis in `[-L, L]^d`. -/
private def gridCoord (k : ℕ) (L : ℝ) (l : Fin (k + 1)) : ℝ :=
  -L + ((l : ℕ) : ℝ) * (2 * L / (k : ℝ))

/-- Axis-aligned slab of half-width `δ` around hyperplane `y a = gridCoord k L l` inside `[-L, L]^d`. -/
private def gridSlab (d k : ℕ) (L δ : ℝ) (a : Fin d) (l : Fin (k + 1)) : Set (Vec d) :=
  Set.pi Set.univ fun j =>
    if j = a then Set.Icc (gridCoord k L l - δ) (gridCoord k L l + δ)
    else Set.Icc (-L) L

private lemma volume_gridSlab (_hd : 1 ≤ d) {k : ℕ} {L δ : ℝ} (hL : 0 < L) (hδ : 0 ≤ δ)
    (a : Fin d) (l : Fin (k + 1)) :
    volume (gridSlab d k L δ a l) = ENNReal.ofReal (2 * δ * (2 * L) ^ (d - 1)) := by
  change (Measure.pi fun _ : Fin d => (volume : Measure ℝ))
      (Set.pi Set.univ fun j =>
        if j = a then Set.Icc (gridCoord k L l - δ) (gridCoord k L l + δ)
        else Set.Icc (-L) L) = _
  rw [Measure.pi_pi, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a)]
  have h1 : volume (if a = a then Set.Icc (gridCoord k L l - δ) (gridCoord k L l + δ)
      else Set.Icc (-L) L) = ENNReal.ofReal (2 * δ) := by
    rw [if_pos rfl, Real.volume_Icc]
    congr 1; ring
  have h2 : ∀ j ∈ Finset.univ.erase a,
      volume (if j = a then Set.Icc (gridCoord k L l - δ) (gridCoord k L l + δ)
        else Set.Icc (-L) L) = ENNReal.ofReal (2 * L) := fun j hj => by
    rw [if_neg (Finset.ne_of_mem_erase hj), Real.volume_Icc]
    congr 1; ring
  rw [h1, Finset.prod_congr rfl h2, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ a),
    Finset.card_univ, Fintype.card_fin, ← ENNReal.ofReal_pow (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]

/-- Every point of `ballToCube ⁻¹' P ∩ openBallAt d L` for an interface-crossing box `P = box c r`
lies in one of the `d * (k + 1)` grid slabs of half-width `6 * √d * r`. -/
private lemma interface_box_subset_gridSlabs {k : ℕ} {L r : ℝ}
    (hL : 0 < L) (hr : 0 < r) {c : Vec d}
    (hbad : ¬ IsPureParent d k L (box c r)) :
    ballToCube ⁻¹' box c r ∩ openBallAt d L ⊆
      ⋃ a : Fin d, ⋃ l : Fin (k + 1), gridSlab d k L (6 * Real.sqrt d * r) a l := by
  unfold IsPureParent at hbad
  push Not at hbad
  rcases hbad with ⟨hnot_sub, hnot_disj⟩
  have hex2 : ∃ y₂, y₂ ∈ ballToCube ⁻¹' box c r ∩ openBallAt d L ∧ y₂ ∉ interiorUnion d k L := by
    by_contra hall
    push Not at hall
    exact hnot_sub hall
  have hex1 : ∃ y₁, y₁ ∈ ballToCube ⁻¹' box c r ∩ openBallAt d L ∧ y₁ ∈ interiorUnion d k L := by
    by_contra hall
    push Not at hall
    exact hnot_disj (Set.disjoint_left.mpr fun y hy => hall y hy)
  rcases hex1 with ⟨y₁, ⟨hy₁P, hy₁B⟩, hy₁U⟩
  rcases hex2 with ⟨y₂, ⟨hy₂P, _⟩, hy₂NotU⟩
  rcases Set.mem_iUnion₂.mp hy₁U with ⟨idx, hidx, hy₁_box⟩
  have hy₂_notbox : y₂ ∉ dilatedGridBox k L idx := fun h =>
    hy₂NotU (Set.mem_iUnion₂.mpr ⟨idx, hidx, h⟩)
  have hex_coord : ∃ a : Fin d,
      ¬ (-L + ((idx a : ℕ) : ℝ) * (2 * L / (k : ℝ)) ≤ y₂ a ∧
        y₂ a < -L + ((idx a : ℕ) : ℝ) * (2 * L / (k : ℝ)) + 2 * L / (k : ℝ)) := by
    by_contra hall
    push Not at hall
    exact hy₂_notbox (mem_box.mpr hall)
  rcases hex_coord with ⟨a, ha_not⟩
  have ha₁ := mem_box.mp hy₁_box a
  dsimp only [boxSubCorner] at ha₁
  have hdist12 : euclideanNorm (y₁ - y₂) ≤ 3 * Real.sqrt d * r := by
    have h1 := euclideanNorm_cubeToBall_sub_le (ballToCube y₁) (ballToCube y₂)
    rw [cubeToBall_ballToCube, cubeToBall_ballToCube] at h1
    have h2 := box_diameter c hr.le (ballToCube y₁) hy₁P (ballToCube y₂) hy₂P
    unfold cubeToBallLip at h1
    nlinarith
  have habs12 : |y₁ a - y₂ a| ≤ 3 * Real.sqrt d * r :=
    (coordinate_bound (y₁ - y₂) a).trans hdist12
  have hex_l : ∃ l : Fin (k + 1), |y₁ a - gridCoord k L l| ≤ 3 * Real.sqrt d * r := by
    by_cases hlt : y₂ a < -L + ((idx a : ℕ) : ℝ) * (2 * L / (k : ℝ))
    · refine ⟨(idx a).castSucc, ?_⟩
      have hgc : gridCoord k L (idx a).castSucc =
          -L + ((idx a : ℕ) : ℝ) * (2 * L / (k : ℝ)) := rfl
      rw [hgc, abs_of_nonneg (by linarith [ha₁.1])]
      have hpos : y₁ a - y₂ a = |y₁ a - y₂ a| := (abs_of_nonneg (by linarith [ha₁.1])).symm
      linarith
    · have hge : -L + ((idx a : ℕ) : ℝ) * (2 * L / (k : ℝ)) + 2 * L / (k : ℝ) ≤ y₂ a := by
        push Not at ha_not
        exact ha_not (not_lt.mp hlt)
      refine ⟨(idx a).succ, ?_⟩
      have hgc : gridCoord k L (idx a).succ =
          -L + ((idx a : ℕ) : ℝ) * (2 * L / (k : ℝ)) + 2 * L / (k : ℝ) := by
        unfold gridCoord
        simp only [Fin.val_succ, Nat.cast_add, Nat.cast_one]
        ring
      rw [hgc, abs_of_neg (by linarith [ha₁.2])]
      have hneg : y₂ a - y₁ a = |y₁ a - y₂ a| := by
        rw [abs_sub_comm, abs_of_nonneg (by linarith [ha₁.2])]
      linarith
  rcases hex_l with ⟨l, hl⟩
  intro y ⟨hyP, hyB⟩
  refine Set.mem_iUnion.mpr ⟨a, Set.mem_iUnion.mpr ⟨l, fun j _ => ?_⟩⟩
  dsimp only
  split_ifs with hja
  · subst hja
    have hdisty1 : euclideanNorm (y - y₁) ≤ 3 * Real.sqrt d * r := by
      have h1 := euclideanNorm_cubeToBall_sub_le (ballToCube y) (ballToCube y₁)
      rw [cubeToBall_ballToCube, cubeToBall_ballToCube] at h1
      have h2 := box_diameter c hr.le (ballToCube y) hyP (ballToCube y₁) hy₁P
      unfold cubeToBallLip at h1
      nlinarith
    have habsy1 : |y j - y₁ j| ≤ 3 * Real.sqrt d * r :=
      (coordinate_bound (y - y₁) j).trans hdisty1
    have htri : |y j - gridCoord k L l| ≤ 6 * Real.sqrt d * r := by
      calc
        |y j - gridCoord k L l| = |(y j - y₁ j) + (y₁ j - gridCoord k L l)| := by ring_nf
        _ ≤ |y j - y₁ j| + |y₁ j - gridCoord k L l| := abs_add_le _ _
        _ ≤ 3 * Real.sqrt d * r + 3 * Real.sqrt d * r := add_le_add habsy1 hl
        _ = 6 * Real.sqrt d * r := by ring
    rw [abs_le] at htri
    exact ⟨by linarith, by linarith⟩
  · have hyj := mem_box.mp (openBallAt_subset_cubeBox hL hyB) j
    exact ⟨hyj.1, by linarith [hyj.2]⟩

/-- Total weighted mass of all interface-crossing parents at level `j` (`m = 2^(N - (j + 1))`,
parent side `2 * rj`) is `O_{d, k}(rj * L^(d - 1))`. -/
lemma interface_parents_weightMass_le (hd : 1 ≤ d) {k m : ℕ} (hm : 0 < m)
    {η L : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1) (hL : 0 < L) :
    let rPar : ℝ := (2 * L) / (m : ℝ)
    let Par : (Fin d → Fin m) → Set (Vec d) := boxSub (fun _ : Fin d => -L) (2 * L) m
    let Ibad : Finset (Fin d → Fin m) :=
      by classical exact Finset.univ.filter (fun α => ¬ IsPureParent d k L (Par α))
    ∑ α ∈ Ibad, weightMass (collarPullWeight d k η L) (Par α) ≤
      (ballJacHigh d / ballJacLow d) * (d : ℝ) * ((k : ℝ) + 1) *
        (12 * Real.sqrt d * rPar) * (2 * L) ^ (d - 1) := by
  classical
  dsimp only
  have hd0 : 0 < d := hd
  set rPar : ℝ := (2 * L) / (m : ℝ)
  have hrPar : 0 < rPar := div_pos (by positivity) (by positivity)
  set Par : (Fin d → Fin m) → Set (Vec d) := boxSub (fun _ : Fin d => -L) (2 * L) m
  set Ibad : Finset (Fin d → Fin m) :=
    Finset.univ.filter (fun α => ¬ IsPureParent d k L (Par α))
  set A : (Fin d → Fin m) → Set (Vec d) := fun α => ballToCube ⁻¹' Par α ∩ openBallAt d L
  have hPar_sub : ∀ α, Par α ⊆ cubeBox d L := fun α =>
    boxSub_subset (c := fun _ => -L) (by positivity) hm α
  have hA_meas : ∀ α, MeasurableSet (A α) := fun α =>
    (continuous_ballToCube.measurable (boxSub_measurable _ _ _ _)).inter
      (measurableSet_openBallAt d L)
  have hA_disj : Pairwise (fun α₁ α₂ => Disjoint (A α₁) (A α₂)) := by
    intro α₁ α₂ hne
    have hdisj := boxSub_disjoint (c := fun _ : Fin d => -L) (R := 2 * L) (by positivity) hm hne
    exact (hdisj.preimage ballToCube).mono Set.inter_subset_left Set.inter_subset_left
  have hA_ge : ∀ α, ENNReal.ofReal (ballJacLow d) * volume (Par α) ≤ volume (A α) := fun α => by
    have hPar_meas : MeasurableSet (Par α) := boxSub_measurable _ _ _ α
    have hge := ballVolumePullback_ge hd0 hL hPar_meas
    rw [Measure.restrict_apply hPar_meas,
      Set.inter_eq_left.mpr (hPar_sub α)] at hge
    refine hge.trans_eq ?_
    unfold ballVolumePullback
    rw [Measure.map_apply continuous_ballToCube.measurable hPar_meas,
      Measure.restrict_apply (continuous_ballToCube.measurable hPar_meas)]
  have hsub_slabs :
      (⋃ α ∈ Ibad, A α) ⊆
        ⋃ a : Fin d, ⋃ l : Fin (k + 1), gridSlab d k L (6 * Real.sqrt d * rPar) a l := by
    refine Set.iUnion₂_subset fun α hα => ?_
    have hbad : ¬ IsPureParent d k L (Par α) := (Finset.mem_filter.mp hα).2
    exact interface_box_subset_gridSlabs hL hrPar hbad
  have hvol_chain :
      ENNReal.ofReal (ballJacLow d) * ∑ α ∈ Ibad, volume (Par α) ≤
        ENNReal.ofReal ((d : ℝ) * ((k : ℝ) + 1) * (12 * Real.sqrt d * rPar) * (2 * L) ^ (d - 1)) := by
    have hvol_slab : ∀ (a : Fin d) (l : Fin (k + 1)),
        volume (gridSlab d k L (6 * Real.sqrt d * rPar) a l) =
          ENNReal.ofReal (12 * Real.sqrt d * rPar * (2 * L) ^ (d - 1)) := fun a l => by
      rw [volume_gridSlab hd hL (by positivity) a l]
      congr 1; ring
    calc
      ENNReal.ofReal (ballJacLow d) * ∑ α ∈ Ibad, volume (Par α)
          = ∑ α ∈ Ibad, ENNReal.ofReal (ballJacLow d) * volume (Par α) := by
            rw [Finset.mul_sum]
      _ ≤ ∑ α ∈ Ibad, volume (A α) := Finset.sum_le_sum fun α _ => hA_ge α
      _ = volume (⋃ α ∈ Ibad, A α) :=
            (measure_biUnion_finset (fun α₁ _ α₂ _ hne => hA_disj hne) (fun α _ => hA_meas α)).symm
      _ ≤ volume (⋃ a : Fin d, ⋃ l : Fin (k + 1),
            gridSlab d k L (6 * Real.sqrt d * rPar) a l) := measure_mono hsub_slabs
      _ ≤ ∑ a : Fin d, volume (⋃ l : Fin (k + 1),
            gridSlab d k L (6 * Real.sqrt d * rPar) a l) := measure_iUnion_fintype_le _ _
      _ ≤ ∑ a : Fin d, ∑ l : Fin (k + 1),
            volume (gridSlab d k L (6 * Real.sqrt d * rPar) a l) :=
            Finset.sum_le_sum fun a _ => measure_iUnion_fintype_le _ _
      _ = ((d : ℕ) : ℝ≥0∞) * (((k + 1 : ℕ) : ℝ≥0∞) *
            ENNReal.ofReal (12 * Real.sqrt d * rPar * (2 * L) ^ (d - 1))) := by
            simp_rw [hvol_slab, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ = ENNReal.ofReal ((d : ℝ) * ((k : ℝ) + 1) * (12 * Real.sqrt d * rPar) * (2 * L) ^ (d - 1)) := by
            have hd_eq : ((d : ℕ) : ℝ≥0∞) = ENNReal.ofReal (d : ℝ) := by simp
            have hk_eq : ((k + 1 : ℕ) : ℝ≥0∞) = ENNReal.ofReal ((k : ℝ) + 1) := by
              rw [ENNReal.ofReal_add (Nat.cast_nonneg k) zero_le_one]
              simp
            rw [hd_eq, hk_eq, ← ENNReal.ofReal_mul (by positivity),
              ← ENNReal.ofReal_mul (by positivity)]
            congr 1; ring
  have hsum_vol_le :
      ∑ α ∈ Ibad, volume.real (Par α) ≤
        (ballJacLow d)⁻¹ * ((d : ℝ) * ((k : ℝ) + 1) * (12 * Real.sqrt d * rPar) * (2 * L) ^ (d - 1)) := by
    have hR := ENNReal.toReal_mono ENNReal.ofReal_ne_top hvol_chain
    have hPar_fin : ∀ α ∈ Ibad, (volume : Measure (Vec d)) (Par α) ≠ ∞ := fun α _ =>
      box_volume_finite _ _
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (ballJacLow_pos hd0).le,
      ENNReal.toReal_sum hPar_fin, ENNReal.toReal_ofReal (by positivity)] at hR
    have hlow_pos : 0 < ballJacLow d := ballJacLow_pos hd0
    have hle := (le_inv_mul_iff₀ hlow_pos).mpr hR
    simpa [measureReal_def] using hle
  have hM_le_vol : ∀ α, weightMass (collarPullWeight d k η L) (Par α) ≤
      ballJacHigh d * volume.real (Par α) := fun α => by
    have hbd := weightMass_box_bounds (c := boxSubCorner (fun _ => -L) (2 * L) m α)
      (r := rPar) (t := η * ballJacLow d) (K := ballJacHigh d / (η * ballJacLow d))
      hrPar (mul_pos hη0 (ballJacLow_pos hd0)) (measurable_collarPullWeight d k η L)
      (fun x _ => (collarPullWeight_bounds hd0 hη0 hη1 x).1)
      (fun x _ => by
        have hpos : 0 < η * ballJacLow d := mul_pos hη0 (ballJacLow_pos hd0)
        rw [div_mul_cancel₀ _ hpos.ne']
        exact (collarPullWeight_bounds hd0 hη0 hη1 x).2)
    have hpos : 0 < η * ballJacLow d := mul_pos hη0 (ballJacLow_pos hd0)
    have hhi := hbd.2.2.1
    rw [div_mul_cancel₀ _ hpos.ne', ← box_real_volume (boxSubCorner (fun _ => -L) (2 * L) m α) hrPar.le]
      at hhi
    exact hhi
  calc
    ∑ α ∈ Ibad, weightMass (collarPullWeight d k η L) (Par α)
        ≤ ∑ α ∈ Ibad, ballJacHigh d * volume.real (Par α) :=
          Finset.sum_le_sum fun α _ => hM_le_vol α
    _ = ballJacHigh d * ∑ α ∈ Ibad, volume.real (Par α) := by rw [← Finset.mul_sum]
    _ ≤ ballJacHigh d * ((ballJacLow d)⁻¹ * ((d : ℝ) * ((k : ℝ) + 1) *
          (12 * Real.sqrt d * rPar) * (2 * L) ^ (d - 1))) :=
          mul_le_mul_of_nonneg_left hsum_vol_le (ballJacHigh_pos hd0).le
    _ = (ballJacHigh d / ballJacLow d) * (d : ℝ) * ((k : ℝ) + 1) *
          (12 * Real.sqrt d * rPar) * (2 * L) ^ (d - 1) := by ring

/-- Pure/interface split one-level dyadic merge step on `cubeBox d L` (`j < N`):
pure parents carry the `η`-independent constant `K₀ = ballJacHigh d / ballJacLow d`,
while interface parents carry `K_η = K₀ / η` multiplied only by the interface-slab mass
`O_{d, k}(rj * L^(d - 1))`. -/
theorem collar_weighted_dyadic_step_split {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {W : Motion d Ω} {Y : ℕ → Ω → Vec d}
    (hd : 3 ≤ d) {p η : ℝ} (hp : 1 ≤ p) (hη0 : 0 < η) (hη1 : η ≤ 1)
    (hS : BrownianSample P W Y (ballInitial d)) {n k N j : ℕ} (hn : 0 < n) (hj : j < N)
    (hscale : 1 ≤ (2 * ballLength d n) / (2 : ℝ) ^ N) :
    let L := ballLength d n
    let wC := collarPullWeight d k η L
    let ηC := fun ω => collarPullback d k η L (blowUp L (ballOccupation W Y n ω))
    let rj : ℝ := (2 * L) / (2 ^ (N - j) : ℕ)
    let K₀ : ℝ := ballJacHigh d / ballJacLow d
    let Kη : ℝ := K₀ / η
    (levelWeightedCost P ηC wC p (fun _ => -L) (2 * L) N (j + 1)) ^ p⁻¹ ≤
      (levelWeightedCost P ηC wC p (fun _ => -L) (2 * L) N j) ^ p⁻¹ +
        weightedMergeConst d p K₀ (pureBp d p) (pureBtail d p) *
          (weightMass wC (cubeBox d L)) ^ p⁻¹ * rj ^ (1 - ((d : ℝ) - 2) / 2) +
        weightedMergeConst d p Kη (genBp d p η) (genBtail d p η) *
          ((ballJacHigh d / ballJacLow d) * (d : ℝ) * ((k : ℝ) + 1) *
            (24 * Real.sqrt d * rj) * (2 * L) ^ (d - 1)) ^ p⁻¹ *
          rj ^ (1 - ((d : ℝ) - 2) / 2) := by
  classical
  dsimp only
  have : IsProbabilityMeasure P := brownianSample_isProbabilityMeasure hS
  have hd0 : 0 < d := by omega
  have hd1 : 1 ≤ d := by omega
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
  let L := ballLength d n
  have hL_pos : 0 < L := Real.rpow_pos_of_pos (div_pos (by positivity) (capacity_pos hd)) _
  let wC := collarPullWeight d k η L
  let ηC := fun ω => collarPullback d k η L (blowUp L (ballOccupation W Y n ω))
  let K₀ : ℝ := ballJacHigh d / ballJacLow d
  let Kη : ℝ := K₀ / η
  have hK₀_ge1 : 1 ≤ K₀ :=
    (one_le_div (ballJacLow_pos hd0)).mpr (ballJacLow_le_ballJacHigh hd0)
  have hKη_ge1 : 1 ≤ Kη := by
    unfold Kη
    exact (one_le_div hη0).mpr (hη1.trans hK₀_ge1)
  have hD := ball_collar_dyadicRatioBound (k := k) hd hp hη0 hη1 hS hn hscale
  let m : ℕ := 2 ^ (N - (j + 1))
  have hm_pos : 0 < m := pow_pos (by decide) _
  have h2m_eq : 2 * m = 2 ^ (N - j) := by
    dsimp only [m]
    have hsub : N - j = (N - (j + 1)) + 1 := by omega
    rw [hsub, pow_succ']
  let rj : ℝ := (2 * L) / (2 ^ (N - j) : ℕ)
  have hrj_pos : 0 < rj := div_pos (by positivity) (by positivity)
  have hrj_ge1 : 1 ≤ rj := by
    dsimp only [rj]
    have hpow_le : (2 : ℝ) ^ (N - j) ≤ (2 : ℝ) ^ N :=
      pow_le_pow_right₀ (by norm_num) (Nat.sub_le N j)
    push_cast
    exact hscale.trans (div_le_div_of_nonneg_left (by positivity) (by positivity) hpow_le)
  have h2rj_eq : 2 * rj = (2 * L) / (m : ℝ) := by
    dsimp only [rj]
    rw [← h2m_eq]
    have hm_ne : (m : ℝ) ≠ 0 := by exact_mod_cast hm_pos.ne'
    push_cast
    field_simp [hm_ne]
  have hM_pos_all : ∀ l ≤ N, ∀ i : Fin d → Fin (2 ^ (N - l)),
      0 < weightMass wC (boxSub (fun _ => -L) (2 * L) (2 ^ (N - l)) i) := fun l _ i => by
    have hpos : 0 < η * ballJacLow d := mul_pos hη0 (ballJacLow_pos hd0)
    exact (weightMass_box_bounds (div_pos (by positivity) (by positivity)) hpos
      (measurable_collarPullWeight d k η L)
      (fun x _ => (collarPullWeight_bounds hd0 hη0 hη1 x).1)
      (fun x _ => by
        rw [show Kη * (η * ballJacLow d) = ballJacHigh d by
          dsimp only [Kη, K₀]; field_simp [hη0.ne', (ballJacLow_pos hd0).ne']]
        exact (collarPullWeight_bounds hd0 hη0 hη1 x).2)).2.2.2
  have hcost_int : ∀ l ≤ N, ∀ i : Fin d → Fin (2 ^ (N - l)),
      Integrable (fun ω => weightedCost p euclid
        (boxSub (fun _ => -L) (2 * L) (2 ^ (N - l)) i) wC (ηC ω)) P := by
    intro l hl i
    have hk_pos : 0 < 2 ^ (N - l) := pow_pos (by decide) _
    let rl : ℝ := (2 * L) / (2 ^ (N - l) : ℕ)
    have hrl_pos : 0 < rl := div_pos (by positivity) (by positivity)
    let S := boxSub (fun _ => -L) (2 * L) (2 ^ (N - l)) i
    have hS_sub : S ⊆ cubeBox d L := boxSub_subset (c := fun _ => -L) (by positivity) hk_pos i
    have hK_cpt : IsCompact (closedCubeAt (boxSubCorner (fun _ => -L) (2 * L) (2 ^ (N - l)) i) rl) :=
      isCompact_univ_pi fun _ => isCompact_Icc
    have hS_sub_K : S ⊆ closedCubeAt (boxSubCorner (fun _ => -L) (2 * L) (2 ^ (N - l)) i) rl :=
      fun x hx idx _ => by
        have hxi := mem_box.mp hx idx
        exact ⟨hxi.1, hxi.2.le⟩
    have hpos : 0 < η * ballJacLow d := mul_pos hη0 (ballJacLow_pos hd0)
    obtain ⟨hν_pos, hν_top⟩ := withDensity_box_pos_ne_top hrl_pos hpos
      (measurable_collarPullWeight d k η L)
      (fun x _ => (collarPullWeight_bounds hd0 hη0 hη1 x).1)
      (fun x _ => by
        rw [show Kη * (η * ballJacLow d) = ballJacHigh d by
          dsimp only [Kη, K₀]; field_simp [hη0.ne', (ballJacLow_pos hd0).ne']]
        exact (collarPullWeight_bounds hd0 hη0 hη1 x).2)
    have hfin_S : ∀ᵐ ω ∂P, ηC ω S ≠ ∞ :=
      hD.fin.mono fun ω hω => ne_top_of_le_ne_top hω (measure_mono hS_sub)
    exact integrable_weightedCost_of_mass hK_cpt (boxSub_measurable _ _ _ i) hS_sub_K hp_pos
      euclid_continuous_pair euclid_nonneg_pair hν_pos hν_top hD.aemeas hfin_S
      (integrable_mass_of_dyadicRatio hp hM_pos_all hD l hl i)
  let Par : (Fin d → Fin m) → Set (Vec d) := fun α => boxSub (fun _ => -L) (2 * L) m α
  let Ch : (Fin d → Fin m) → (Fin d → Fin 2) → Set (Vec d) :=
    fun α β => boxSub (boxSubCorner (fun _ => -L) (2 * L) m α) (2 * rj) 2 β
  have hCh_eq : ∀ α β, Ch α β =
      boxSub (fun _ => -L) (2 * L) (2 ^ (N - j)) (dyadicLevelEquiv d N j hj (α, β)) :=
    fun α β => by
      dsimp only [Ch]
      rw [h2rj_eq, boxSub_dyadicLevel (fun _ => -L) (2 * L) hj α β]
  let K_of : (Fin d → Fin m) → ℝ := fun α => if IsPureParent d k L (Par α) then K₀ else Kη
  let Err : (Fin d → Fin m) → Ω → ℝ := fun α ω =>
    cubeRepairConst d p * (4 * K_of α) ^ (p - 1) * (2 * rj) ^ p *
        ((∑ β : Fin d → Fin 2, weightMass wC (Ch α β) * |weightedRatio wC (Ch α β) (ηC ω) - 1| ^ p) +
          weightMass wC (Par α) * |weightedRatio wC (Par α) (ηC ω) - 1| ^ p) +
      if weightedRatio wC (Par α) (ηC ω) < 1 / 2 then
        (Real.sqrt (d : ℝ) * (2 * rj)) ^ p * (weightMass wC (Par α) / 2)
      else 0
  have hK_of_ge1 : ∀ α, 1 ≤ K_of α := fun α => by
    dsimp only [K_of]; split_ifs <;> assumption
  have hErr_nn : ∀ α ω, 0 ≤ Err α ω := fun α ω => by
    dsimp only [Err]
    have h1 := cubeRepairConst_nonneg d p
    have h2 : 0 ≤ (4 * K_of α) ^ (p - 1) := Real.rpow_nonneg (by linarith [hK_of_ge1 α]) (p - 1)
    have h3 : 0 ≤ (2 * rj) ^ p := Real.rpow_nonneg (by positivity) p
    have h4 : 0 ≤ ∑ β : Fin d → Fin 2, weightMass wC (Ch α β) *
        |weightedRatio wC (Ch α β) (ηC ω) - 1| ^ p := by
      refine Finset.sum_nonneg fun β _ => mul_nonneg ?_ (Real.rpow_nonneg (abs_nonneg _) p)
      rw [hCh_eq α β]
      exact (hM_pos_all j (Nat.le_of_lt hj) _).le
    have h5 : 0 ≤ weightMass wC (Par α) * |weightedRatio wC (Par α) (ηC ω) - 1| ^ p :=
      mul_nonneg (hM_pos_all (j + 1) hj α).le (Real.rpow_nonneg (abs_nonneg _) p)
    have h6 : 0 ≤ if weightedRatio wC (Par α) (ηC ω) < 1 / 2 then
        (Real.sqrt (d : ℝ) * (2 * rj)) ^ p * (weightMass wC (Par α) / 2) else 0 := by
      split_ifs
      · exact mul_nonneg (Real.rpow_nonneg (by positivity) p)
          (div_nonneg (hM_pos_all (j + 1) hj α).le two_pos.le)
      · exact le_rfl
    exact add_nonneg (mul_nonneg (mul_nonneg (mul_nonneg h1 h2) h3) (add_nonneg h4 h5)) h6
  -- Pointwise one-parent merge inequality using `K₀` on pure parents and `Kη` on interface parents
  have hparent_ae : ∀ α : Fin d → Fin m, ∀ᵐ ω ∂P,
      (weightedCost p euclid (Par α) wC (ηC ω)) ^ p⁻¹ ≤
        (∑ β : Fin d → Fin 2, weightedCost p euclid (Ch α β) wC (ηC ω)) ^ p⁻¹ +
          (Err α ω) ^ p⁻¹ := by
    intro α
    have hPar_sub : Par α ⊆ cubeBox d L := boxSub_subset (c := fun _ => -L) (by positivity) hm_pos α
    filter_upwards [hD.fin] with ω hω
    have hfin_Par : ηC ω (Par α) ≠ ∞ := ne_top_of_le_ne_top hω (measure_mono hPar_sub)
    by_cases hpure : IsPureParent d k L (Par α)
    · -- On a pure parent, replace `wC` by `c_P * ballJac d L` which equals `wC` a.e. on `Par α`
      have hK_eq : K_of α = K₀ := if_pos hpure
      rcases hpure with hAU | hAdisj
      · let wP : Vec d → ℝ := fun x => η * ballJac d L x
        have hwP_ae : wC =ᵐ[(volume : Measure (Vec d)).restrict (Par α)] wP := by
          have hae_open : ∀ᵐ x ∂((volume : Measure (Vec d)).restrict (Par α)), x ∈ openCube d L := by
            rw [ae_restrict_iff' (boxSub_measurable _ _ _ α)]
            have hnull : volume (cubeBox d L \ openCube d L) = 0 := volume_cubeBox_diff_openCube hL_pos
            have hsub0 : {x | ¬ (x ∈ Par α → x ∈ openCube d L)} ⊆ cubeBox d L \ openCube d L := by
              intro x hx
              push Not at hx
              exact ⟨hPar_sub hx.1, hx.2⟩
            exact measure_mono_null hsub0 hnull
          filter_upwards [hae_open, ae_restrict_mem (boxSub_measurable _ _ _ α)] with x hxO hxP
          have hyA : cubeToBall x ∈ ballToCube ⁻¹' Par α ∩ openBallAt d L :=
            ⟨by simpa using hxP, (cubeToBall_mem_openBallAt_iff x L).mpr hxO⟩
          dsimp only [wC, wP, collarPullWeight]
          unfold collarWeight
          rw [if_pos (hAU hyA)]
        have hwP_ae_ch : ∀ β, wC =ᵐ[(volume : Measure (Vec d)).restrict (Ch α β)] wP := fun β => by
          have hch_sub : Ch α β ⊆ Par α := by
            dsimp only [Ch, Par, boxSub]
            rw [← h2rj_eq]
            exact boxSub_subset (by positivity) (by decide) β
          exact ae_restrict_of_ae_restrict_of_subset hch_sub hwP_ae
        have hstep := weightedCost_parent_root_le (c := boxSubCorner (fun _ => -L) (2 * L) m α)
          (r := rj) (p := p) (t := η * ballJacLow d) (K := K₀) (w := wP) (μ := ηC ω)
          hrj_pos hp (mul_pos hη0 (ballJacLow_pos hd0)) hK₀_ge1
          (measurable_const.mul (measurable_ballJac d L))
          (fun x _ => mul_le_mul_of_nonneg_left (ballJacLow_le_ballJac d L x) hη0.le)
          (fun x _ => by
            dsimp only [wP, K₀]
            have hcancel : ballJacHigh d / ballJacLow d * (η * ballJacLow d) = η * ballJacHigh d := by
              field_simp [(ballJacLow_pos hd0).ne']
            rw [hcancel]
            exact mul_le_mul_of_nonneg_left (ballJac_le_ballJacHigh hd0 L x) hη0.le)
          (by simpa only [Par, boxSub, h2rj_eq] using hfin_Par)
        have hc_ch : ∀ β, weightedCost p euclid (Ch α β) wC (ηC ω) =
            weightedCost p euclid (Ch α β) wP (ηC ω) := fun β => weightedCost_congr_ae (hwP_ae_ch β) _
        have hm_ch : ∀ β, weightMass wC (Ch α β) = weightMass wP (Ch α β) :=
          fun β => weightMass_congr_ae (hwP_ae_ch β)
        have hr_ch : ∀ β, weightedRatio wC (Ch α β) (ηC ω) = weightedRatio wP (Ch α β) (ηC ω) :=
          fun β => weightedRatio_congr_ae (hwP_ae_ch β) _
        dsimp only [Err]
        rw [hK_eq, weightedCost_congr_ae hwP_ae, weightMass_congr_ae hwP_ae,
          weightedRatio_congr_ae hwP_ae]
        simp_rw [hc_ch, hm_ch, hr_ch]
        simpa only [Par, Ch, boxSub, h2rj_eq] using hstep
      · let wP : Vec d → ℝ := ballJac d L
        have hwP_ae : wC =ᵐ[(volume : Measure (Vec d)).restrict (Par α)] wP := by
          have hae_open : ∀ᵐ x ∂((volume : Measure (Vec d)).restrict (Par α)), x ∈ openCube d L := by
            rw [ae_restrict_iff' (boxSub_measurable _ _ _ α)]
            have hnull : volume (cubeBox d L \ openCube d L) = 0 := volume_cubeBox_diff_openCube hL_pos
            have hsub0 : {x | ¬ (x ∈ Par α → x ∈ openCube d L)} ⊆ cubeBox d L \ openCube d L := by
              intro x hx
              push Not at hx
              exact ⟨hPar_sub hx.1, hx.2⟩
            exact measure_mono_null hsub0 hnull
          filter_upwards [hae_open, ae_restrict_mem (boxSub_measurable _ _ _ α)] with x hxO hxP
          have hyA : cubeToBall x ∈ ballToCube ⁻¹' Par α ∩ openBallAt d L :=
            ⟨by simpa using hxP, (cubeToBall_mem_openBallAt_iff x L).mpr hxO⟩
          dsimp only [wC, wP, collarPullWeight]
          unfold collarWeight
          rw [if_neg (Set.disjoint_left.mp hAdisj hyA), one_mul]
        have hwP_ae_ch : ∀ β, wC =ᵐ[(volume : Measure (Vec d)).restrict (Ch α β)] wP := fun β => by
          have hch_sub : Ch α β ⊆ Par α := by
            dsimp only [Ch, Par, boxSub]
            rw [← h2rj_eq]
            exact boxSub_subset (by positivity) (by decide) β
          exact ae_restrict_of_ae_restrict_of_subset hch_sub hwP_ae
        have hstep := weightedCost_parent_root_le (c := boxSubCorner (fun _ => -L) (2 * L) m α)
          (r := rj) (p := p) (t := ballJacLow d) (K := K₀) (w := wP) (μ := ηC ω)
          hrj_pos hp (ballJacLow_pos hd0) hK₀_ge1
          (measurable_ballJac d L)
          (fun x _ => ballJacLow_le_ballJac d L x)
          (fun x _ => by
            dsimp only [wP, K₀]
            rw [div_mul_cancel₀ _ (ballJacLow_pos hd0).ne']
            exact ballJac_le_ballJacHigh hd0 L x)
          (by simpa only [Par, boxSub, h2rj_eq] using hfin_Par)
        have hc_ch : ∀ β, weightedCost p euclid (Ch α β) wC (ηC ω) =
            weightedCost p euclid (Ch α β) wP (ηC ω) := fun β => weightedCost_congr_ae (hwP_ae_ch β) _
        have hm_ch : ∀ β, weightMass wC (Ch α β) = weightMass wP (Ch α β) :=
          fun β => weightMass_congr_ae (hwP_ae_ch β)
        have hr_ch : ∀ β, weightedRatio wC (Ch α β) (ηC ω) = weightedRatio wP (Ch α β) (ηC ω) :=
          fun β => weightedRatio_congr_ae (hwP_ae_ch β) _
        dsimp only [Err]
        rw [hK_eq, weightedCost_congr_ae hwP_ae, weightMass_congr_ae hwP_ae,
          weightedRatio_congr_ae hwP_ae]
        simp_rw [hc_ch, hm_ch, hr_ch]
        simpa only [Par, Ch, boxSub, h2rj_eq] using hstep
    · have hK_eq : K_of α = Kη := if_neg hpure
      have hstep := weightedCost_parent_root_le (c := boxSubCorner (fun _ => -L) (2 * L) m α)
        (r := rj) (p := p) (t := η * ballJacLow d) (K := Kη) (w := wC) (μ := ηC ω)
        hrj_pos hp (mul_pos hη0 (ballJacLow_pos hd0)) hKη_ge1
        (measurable_collarPullWeight d k η L)
        (fun x _ => (collarPullWeight_bounds hd0 hη0 hη1 x).1)
        (fun x _ => by
          rw [show Kη * (η * ballJacLow d) = ballJacHigh d by
            dsimp only [Kη, K₀]; field_simp [hη0.ne', (ballJacLow_pos hd0).ne']]
          exact (collarPullWeight_bounds hd0 hη0 hη1 x).2)
        (by simpa only [Par, boxSub, h2rj_eq] using hfin_Par)
      dsimp only [Err]
      rw [hK_eq]
      simpa only [Par, Ch, boxSub, h2rj_eq] using hstep
  -- Expected error bound for each parent `α`, with pure constants on pure parents
  have hErr_int_le : ∀ α : Fin d → Fin m,
      Integrable (Err α) P ∧
        ∫ ω, Err α ω ∂P ≤
          (if IsPureParent d k L (Par α) then
              (weightedMergeConst d p K₀ (pureBp d p) (pureBtail d p)) ^ p
            else
              (weightedMergeConst d p Kη (genBp d p η) (genBtail d p η)) ^ p) *
          weightMass wC (Par α) * rj ^ (p * (1 - ((d : ℝ) - 2) / 2)) := by
    intro α
    have hPar_sub : Par α ⊆ cubeBox d L := boxSub_subset (c := fun _ => -L) (by positivity) hm_pos α
    have hPar_int_w : IntegrableOn wC (Par α) :=
      (weightMass_box_bounds (div_pos (by positivity) (by positivity))
        (mul_pos hη0 (ballJacLow_pos hd0)) (measurable_collarPullWeight d k η L)
        (fun x _ => (collarPullWeight_bounds hd0 hη0 hη1 x).1)
        (fun x _ => by
          rw [show Kη * (η * ballJacLow d) = ballJacHigh d by
            dsimp only [Kη, K₀]; field_simp [hη0.ne', (ballJacLow_pos hd0).ne']]
          exact (collarPullWeight_bounds hd0 hη0 hη1 x).2)).1
    have hMP_sum : weightMass wC (Par α) = ∑ β : Fin d → Fin 2, weightMass wC (Ch α β) := by
      dsimp only [Par, Ch, boxSub, weightMass]
      rw [← h2rj_eq]
      exact setIntegral_box_eq_sum_boxSub (by positivity) (by decide)
        (by rwa [h2rj_eq])
    have hexp_neg : -(((d : ℝ) - 2) / 2) * p ≤ 0 := by
      have hd3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      nlinarith
    have h2mon : (2 * rj) ^ (-(((d : ℝ) - 2) / 2) * p) ≤ rj ^ (-(((d : ℝ) - 2) / 2) * p) :=
      Real.rpow_le_rpow_of_nonpos hrj_pos (by linarith) hexp_neg
    have hmerge_pow : ∀ K' Bp' Btail', 1 ≤ K' → 0 ≤ Bp' → 0 ≤ Btail' →
        (weightedMergeConst d p K' Bp' Btail') ^ p =
          cubeRepairConst d p * (4 * K') ^ (p - 1) * (2 : ℝ) ^ p * (2 * Bp') +
            (Real.sqrt (d : ℝ) * 2) ^ p * (Btail' / 2) := fun K' Bp' Btail' hK' hBp' hBt' => by
      unfold weightedMergeConst
      have hnn : 0 ≤ cubeRepairConst d p * (4 * K') ^ (p - 1) * (2 : ℝ) ^ p * (2 * Bp') +
          (Real.sqrt (d : ℝ) * 2) ^ p * (Btail' / 2) :=
        add_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (cubeRepairConst_nonneg d p)
          (Real.rpow_nonneg (by linarith) (p - 1))) (Real.rpow_nonneg zero_le_two p)) (by linarith))
          (mul_nonneg (Real.rpow_nonneg (by positivity) p) (by linarith))
      exact Real.rpow_inv_rpow hnn hp_pos.ne'
    have hBad_int_eq : ∀ Btail',
        (P {ω | weightedRatio wC (Par α) (ηC ω) < 1 / 2}).toReal ≤
          Btail' * rj ^ (-(((d : ℝ) - 2) / 2) * p) →
        Integrable (fun ω => if weightedRatio wC (Par α) (ηC ω) < 1 / 2 then
          (Real.sqrt (d : ℝ) * (2 * rj)) ^ p * (weightMass wC (Par α) / 2) else 0) P ∧
        ∫ ω, (if weightedRatio wC (Par α) (ηC ω) < 1 / 2 then
            (Real.sqrt (d : ℝ) * (2 * rj)) ^ p * (weightMass wC (Par α) / 2) else 0) ∂P ≤
          (Real.sqrt (d : ℝ) * 2) ^ p * (Btail' / 2) * weightMass wC (Par α) *
            rj ^ (p * (1 - ((d : ℝ) - 2) / 2)) := by
      intro Btail' htail'
      let η' : Ω → Measure (Vec d) := hD.aemeas.mk ηC
      have hη'_meas : Measurable η' := hD.aemeas.measurable_mk
      have hη'_ae : ηC =ᵐ[P] η' := hD.aemeas.ae_eq_mk
      let Sbad : Set Ω := {ω | weightedRatio wC (Par α) (ηC ω) < 1 / 2}
      let Sbad' : Set Ω := {ω | weightedRatio wC (Par α) (η' ω) < 1 / 2}
      have hSbad'_meas : MeasurableSet Sbad' :=
        measurableSet_lt
          (((ENNReal.measurable_toReal.comp (Measure.measurable_coe (boxSub_measurable _ _ _ α))).comp
            hη'_meas).div_const _)
          measurable_const
      set Cbad : ℝ := (Real.sqrt (d : ℝ) * (2 * rj)) ^ p * (weightMass wC (Par α) / 2)
      have hCbad_nn : 0 ≤ Cbad :=
        mul_nonneg (Real.rpow_nonneg (by positivity) p)
          (div_nonneg (hM_pos_all (j + 1) hj α).le two_pos.le)
      have hbad_ae : (fun ω => if weightedRatio wC (Par α) (ηC ω) < 1 / 2 then Cbad else 0) =ᵐ[P]
          Sbad'.indicator (fun _ => Cbad) := by
        filter_upwards [hη'_ae] with ω hω
        by_cases hlt : weightedRatio wC (Par α) (ηC ω) < 1 / 2
        · have hlt' : weightedRatio wC (Par α) (η' ω) < 1 / 2 := by rwa [← hω]
          simp only [Sbad', Set.mem_ofPred_eq, hlt, hlt', if_true, Set.indicator_of_mem]
        · have hlt' : ¬ weightedRatio wC (Par α) (η' ω) < 1 / 2 := by rwa [← hω]
          simp only [Sbad', Set.mem_ofPred_eq, hlt, hlt', if_false, Set.indicator_of_notMem,
            not_false_eq_true]
      have hSbad_eq : P Sbad = P Sbad' := by
        refine measure_congr ?_
        change ∀ᵐ ω ∂P, (ω ∈ Sbad ↔ ω ∈ Sbad')
        filter_upwards [hη'_ae] with ω hω
        simp only [Sbad, Sbad', Set.mem_ofPred_eq, hω]
      refine ⟨((integrable_const Cbad).indicator hSbad'_meas).congr hbad_ae.symm, ?_⟩
      rw [integral_congr_ae hbad_ae, integral_indicator_const _ hSbad'_meas, smul_eq_mul,
        Measure.real, ← hSbad_eq]
      calc
        (P Sbad).toReal * Cbad
            ≤ (Btail' * rj ^ (-(((d : ℝ) - 2) / 2) * p)) * Cbad :=
              mul_le_mul_of_nonneg_right htail' hCbad_nn
        _ = (Real.sqrt (d : ℝ) * 2) ^ p * (Btail' / 2) * weightMass wC (Par α) *
              (rj ^ p * rj ^ (-(((d : ℝ) - 2) / 2) * p)) := by
              dsimp only [Cbad]
              have hsplit : (Real.sqrt (d : ℝ) * (2 * rj)) ^ p =
                  (Real.sqrt (d : ℝ) * 2) ^ p * rj ^ p := by
                rw [← mul_assoc, Real.mul_rpow (by positivity) hrj_pos.le]
              rw [hsplit]; ring
        _ = (Real.sqrt (d : ℝ) * 2) ^ p * (Btail' / 2) * weightMass wC (Par α) *
              rj ^ (p * (1 - ((d : ℝ) - 2) / 2)) := by
              rw [← Real.rpow_add hrj_pos]
              congr 2; ring
    have hassemble : ∀ K' Bp' Btail', 1 ≤ K' → 0 ≤ Bp' → 0 ≤ Btail' →
        K_of α = K' →
        (∀ β, Integrable (fun ω => |weightedRatio wC (Ch α β) (ηC ω) - 1| ^ p) P ∧
          ∫ ω, |weightedRatio wC (Ch α β) (ηC ω) - 1| ^ p ∂P ≤
            Bp' * rj ^ (-(((d : ℝ) - 2) / 2) * p)) →
        (Integrable (fun ω => |weightedRatio wC (Par α) (ηC ω) - 1| ^ p) P ∧
          ∫ ω, |weightedRatio wC (Par α) (ηC ω) - 1| ^ p ∂P ≤
            Bp' * rj ^ (-(((d : ℝ) - 2) / 2) * p)) →
        ((P {ω | weightedRatio wC (Par α) (ηC ω) < 1 / 2}).toReal ≤
          Btail' * rj ^ (-(((d : ℝ) - 2) / 2) * p)) →
        Integrable (Err α) P ∧
          ∫ ω, Err α ω ∂P ≤
            (weightedMergeConst d p K' Bp' Btail') ^ p *
              weightMass wC (Par α) * rj ^ (p * (1 - ((d : ℝ) - 2) / 2)) := by
      intro K' Bp' Btail' hK' hBp' hBt' hKeq hCh_m hPar_m htail'
      have hbad := hBad_int_eq Btail' htail'
      have hterm1_int : Integrable (fun ω =>
          cubeRepairConst d p * (4 * K') ^ (p - 1) * (2 * rj) ^ p *
            ((∑ β : Fin d → Fin 2, weightMass wC (Ch α β) *
                |weightedRatio wC (Ch α β) (ηC ω) - 1| ^ p) +
              weightMass wC (Par α) * |weightedRatio wC (Par α) (ηC ω) - 1| ^ p)) P := by
        refine ((integrable_finsetSum _ fun β _ => (hCh_m β).1.const_mul _).add
          (hPar_m.1.const_mul _)).const_mul _
      have hErr_eq : Err α = fun ω =>
          cubeRepairConst d p * (4 * K') ^ (p - 1) * (2 * rj) ^ p *
            ((∑ β : Fin d → Fin 2, weightMass wC (Ch α β) *
                |weightedRatio wC (Ch α β) (ηC ω) - 1| ^ p) +
              weightMass wC (Par α) * |weightedRatio wC (Par α) (ηC ω) - 1| ^ p) +
          (if weightedRatio wC (Par α) (ηC ω) < 1 / 2 then
            (Real.sqrt (d : ℝ) * (2 * rj)) ^ p * (weightMass wC (Par α) / 2) else 0) := by
        funext ω; dsimp only [Err]; rw [hKeq]
      rw [hErr_eq]
      refine ⟨hterm1_int.add hbad.1, ?_⟩
      rw [integral_add hterm1_int hbad.1, integral_const_mul,
        integral_add (integrable_finsetSum _ fun β _ => (hCh_m β).1.const_mul _)
          (hPar_m.1.const_mul _),
        integral_finsetSum _ fun β _ => (hCh_m β).1.const_mul _]
      simp_rw [integral_const_mul]
      have hsum_le :
          (∑ β : Fin d → Fin 2, weightMass wC (Ch α β) *
              ∫ ω, |weightedRatio wC (Ch α β) (ηC ω) - 1| ^ p ∂P) +
            weightMass wC (Par α) * ∫ ω, |weightedRatio wC (Par α) (ηC ω) - 1| ^ p ∂P ≤
            (2 * Bp') * weightMass wC (Par α) * rj ^ (-(((d : ℝ) - 2) / 2) * p) := by
        have hch_sum :
            ∑ β : Fin d → Fin 2, weightMass wC (Ch α β) *
                ∫ ω, |weightedRatio wC (Ch α β) (ηC ω) - 1| ^ p ∂P ≤
              weightMass wC (Par α) * (Bp' * rj ^ (-(((d : ℝ) - 2) / 2) * p)) := by
          calc
            ∑ β : Fin d → Fin 2, weightMass wC (Ch α β) *
                ∫ ω, |weightedRatio wC (Ch α β) (ηC ω) - 1| ^ p ∂P
                ≤ ∑ β : Fin d → Fin 2, weightMass wC (Ch α β) *
                    (Bp' * rj ^ (-(((d : ℝ) - 2) / 2) * p)) := by
                  refine Finset.sum_le_sum fun β _ => mul_le_mul_of_nonneg_left (hCh_m β).2 ?_
                  rw [hCh_eq α β]; exact (hM_pos_all j (Nat.le_of_lt hj) _).le
            _ = (∑ β : Fin d → Fin 2, weightMass wC (Ch α β)) *
                  (Bp' * rj ^ (-(((d : ℝ) - 2) / 2) * p)) := by rw [← Finset.sum_mul]
            _ = weightMass wC (Par α) * (Bp' * rj ^ (-(((d : ℝ) - 2) / 2) * p)) := by
                  rw [← hMP_sum]
        have hpar_part := mul_le_mul_of_nonneg_left hPar_m.2 (hM_pos_all (j + 1) hj α).le
        linarith
      have hcoef_nn : 0 ≤ cubeRepairConst d p * (4 * K') ^ (p - 1) * (2 * rj) ^ p :=
        mul_nonneg (mul_nonneg (cubeRepairConst_nonneg d p)
          (Real.rpow_nonneg (by linarith) (p - 1))) (Real.rpow_nonneg (by positivity) p)
      have hterm1_le :
          cubeRepairConst d p * (4 * K') ^ (p - 1) * (2 * rj) ^ p *
            ((∑ β : Fin d → Fin 2, weightMass wC (Ch α β) *
                ∫ ω, |weightedRatio wC (Ch α β) (ηC ω) - 1| ^ p ∂P) +
              weightMass wC (Par α) * ∫ ω, |weightedRatio wC (Par α) (ηC ω) - 1| ^ p ∂P) ≤
            cubeRepairConst d p * (4 * K') ^ (p - 1) * (2 : ℝ) ^ p * (2 * Bp') *
              weightMass wC (Par α) * rj ^ (p * (1 - ((d : ℝ) - 2) / 2)) := by
        calc
          _ ≤ cubeRepairConst d p * (4 * K') ^ (p - 1) * (2 * rj) ^ p *
                ((2 * Bp') * weightMass wC (Par α) * rj ^ (-(((d : ℝ) - 2) / 2) * p)) :=
              mul_le_mul_of_nonneg_left hsum_le hcoef_nn
          _ = cubeRepairConst d p * (4 * K') ^ (p - 1) * (2 : ℝ) ^ p * (2 * Bp') *
                weightMass wC (Par α) * (rj ^ p * rj ^ (-(((d : ℝ) - 2) / 2) * p)) := by
                rw [Real.mul_rpow zero_le_two hrj_pos.le]; ring
          _ = cubeRepairConst d p * (4 * K') ^ (p - 1) * (2 : ℝ) ^ p * (2 * Bp') *
                weightMass wC (Par α) * rj ^ (p * (1 - ((d : ℝ) - 2) / 2)) := by
                rw [← Real.rpow_add hrj_pos]; congr 2; ring
      rw [hmerge_pow K' Bp' Btail' hK' hBp' hBt']
      linarith [hterm1_le, hbad.2]
    by_cases hpure : IsPureParent d k L (Par α)
    · rw [if_pos hpure]
      have hPar_mom := ball_collar_pure_moments hd hp hη0 hη1 hS hn
        (show 1 ≤ (2 * L) / (m : ℝ) by rw [← h2rj_eq]; linarith) hPar_sub hpure
      have hCh_mom : ∀ β, Integrable (fun ω => |weightedRatio wC (Ch α β) (ηC ω) - 1| ^ p) P ∧
          ∫ ω, |weightedRatio wC (Ch α β) (ηC ω) - 1| ^ p ∂P ≤
            pureBp d p * rj ^ (-(((d : ℝ) - 2) / 2) * p) := fun β => by
        have hch_sub_par : Ch α β ⊆ Par α := by
          dsimp only [Ch, Par, boxSub]
          rw [← h2rj_eq]
          exact boxSub_subset (by positivity) (by decide) β
        have hpure_ch : IsPureParent d k L (Ch α β) := by
          have hsubA : ballToCube ⁻¹' Ch α β ∩ openBallAt d L ⊆
              ballToCube ⁻¹' Par α ∩ openBallAt d L :=
            Set.inter_subset_inter_left _ (Set.preimage_mono hch_sub_par)
          rcases hpure with h1 | h2
          · exact Or.inl (hsubA.trans h1)
          · exact Or.inr (h2.mono_left hsubA)
        have hch_sub : Ch α β ⊆ cubeBox d L := hch_sub_par.trans hPar_sub
        have hside : (2 * rj) / (2 : ℕ) = rj := by push_cast; ring
        have hbox_eq : Ch α β = box (boxSubCorner (boxSubCorner (fun _ => -L) (2 * L) m α) (2 * rj) 2 β) rj := by
          dsimp only [Ch, boxSub]; rw [hside]
        rw [hbox_eq] at hpure_ch hch_sub ⊢
        have hm := ball_collar_pure_moments hd hp hη0 hη1 hS hn hrj_ge1 hch_sub hpure_ch
        exact ⟨hm.1, hm.2.1⟩
      refine hassemble K₀ (pureBp d p) (pureBtail d p) hK₀_ge1 (pureBp_nonneg hd p)
        (pureBtail_nonneg hd p) (if_pos hpure) hCh_mom
        ⟨hPar_mom.1, hPar_mom.2.1.trans (by
          rw [← h2rj_eq]
          exact mul_le_mul_of_nonneg_left h2mon (pureBp_nonneg hd p))⟩
        (hPar_mom.2.2.trans (by
          rw [← h2rj_eq]
          exact mul_le_mul_of_nonneg_left h2mon (pureBtail_nonneg hd p)))
    · rw [if_neg hpure]
      have hPar_mom := ball_collar_general_moments (k := k) hd hp hη0 hη1 hS hn
        (show 1 ≤ (2 * L) / (m : ℝ) by rw [← h2rj_eq]; linarith) hPar_sub
      have hCh_mom : ∀ β, Integrable (fun ω => |weightedRatio wC (Ch α β) (ηC ω) - 1| ^ p) P ∧
          ∫ ω, |weightedRatio wC (Ch α β) (ηC ω) - 1| ^ p ∂P ≤
            genBp d p η * rj ^ (-(((d : ℝ) - 2) / 2) * p) := fun β => by
        rw [hCh_eq α β]
        exact ⟨hD.rpow_int j (Nat.le_of_lt hj) _, hD.rpow_le j (Nat.le_of_lt hj) _⟩
      refine hassemble Kη (genBp d p η) (genBtail d p η) hKη_ge1 (genBp_nonneg hd p hη0)
        (genBtail_nonneg hd p hη0) (if_neg hpure) hCh_mom
        ⟨hPar_mom.1, hPar_mom.2.1.trans (by
          rw [← h2rj_eq]
          exact mul_le_mul_of_nonneg_left h2mon (genBp_nonneg hd p hη0))⟩
        (hPar_mom.2.2.trans (by
          rw [← h2rj_eq]
          exact mul_le_mul_of_nonneg_left h2mon (genBtail_nonneg hd p hη0)))
  -- Minkowski in `P` for each parent, then Minkowski across parents
  have hPar_mink : ∀ α : Fin d → Fin m,
      (∫ ω, weightedCost p euclid (Par α) wC (ηC ω) ∂P) ^ p⁻¹ ≤
        (∑ β : Fin d → Fin 2, ∫ ω, weightedCost p euclid (Ch α β) wC (ηC ω) ∂P) ^ p⁻¹ +
          (∫ ω, Err α ω ∂P) ^ p⁻¹ := fun α => by
    have hsum_int : Integrable (fun ω =>
        ∑ β : Fin d → Fin 2, weightedCost p euclid (Ch α β) wC (ηC ω)) P :=
      integrable_finsetSum _ fun β _ => by rw [hCh_eq α β]; exact hcost_int j (Nat.le_of_lt hj) _
    have hstep := integral_rpow_inv_le_add hp
      (fun _ => weightedCost_nonneg p euclid_nonneg_pair _ _ _)
      (fun _ => Finset.sum_nonneg fun _ _ => weightedCost_nonneg p euclid_nonneg_pair _ _ _)
      (fun ω => hErr_nn α ω)
      (hcost_int (j + 1) hj α) hsum_int (hErr_int_le α).1
      (hparent_ae α)
    rwa [integral_finsetSum _ fun β _ => by rw [hCh_eq α β]; exact hcost_int j (Nat.le_of_lt hj) _]
      at hstep
  have hlevel_mink := finset_sum_rpow_inv_le_add hp
    (u := fun α : Fin d → Fin m => ∫ ω, weightedCost p euclid (Par α) wC (ηC ω) ∂P)
    (w := fun α : Fin d → Fin m =>
      ∑ β : Fin d → Fin 2, ∫ ω, weightedCost p euclid (Ch α β) wC (ηC ω) ∂P)
    (v := fun α : Fin d → Fin m => ∫ ω, Err α ω ∂P)
    (fun _ => integral_nonneg fun _ => weightedCost_nonneg p euclid_nonneg_pair _ _ _)
    (fun _ => Finset.sum_nonneg fun _ _ => integral_nonneg fun _ =>
      weightedCost_nonneg p euclid_nonneg_pair _ _ _)
    (fun α => integral_nonneg fun ω => hErr_nn α ω)
    hPar_mink
  have hsum_Ch_eq :
      ∑ α : Fin d → Fin m, ∑ β : Fin d → Fin 2,
          ∫ ω, weightedCost p euclid (Ch α β) wC (ηC ω) ∂P =
        levelWeightedCost P ηC wC p (fun _ => -L) (2 * L) N j := by
    unfold levelWeightedCost
    simp_rw [hCh_eq]
    rw [← Fintype.sum_prod_type']
    exact Equiv.sum_comp (dyadicLevelEquiv d N j hj)
      (fun idx => ∫ ω, weightedCost p euclid
        (boxSub (fun _ => -L) (2 * L) (2 ^ (N - j)) idx) wC (ηC ω) ∂P)
  rw [hsum_Ch_eq] at hlevel_mink
  -- Split `∑ α, ∫ Err α` into pure parents and interface parents
  set Ipure : Finset (Fin d → Fin m) := Finset.univ.filter (fun α => IsPureParent d k L (Par α))
  set Ibad : Finset (Fin d → Fin m) := Finset.univ.filter (fun α => ¬ IsPureParent d k L (Par α))
  set C0 : ℝ := weightedMergeConst d p K₀ (pureBp d p) (pureBtail d p)
  set Cη : ℝ := weightedMergeConst d p Kη (genBp d p η) (genBtail d p η)
  have hC0_nn : 0 ≤ C0 := weightedMergeConst_nonneg d hp hK₀_ge1 (pureBp_nonneg hd p) (pureBtail_nonneg hd p)
  have hCη_nn : 0 ≤ Cη := weightedMergeConst_nonneg d hp hKη_ge1 (genBp_nonneg hd p hη0) (genBtail_nonneg hd p hη0)
  have hM_total : weightMass wC (cubeBox d L) = ∑ α : Fin d → Fin m, weightMass wC (Par α) := by
    unfold weightMass Par cubeBox
    have hint_w : IntegrableOn wC (box (fun _ : Fin d => -L) (2 * L)) :=
      (weightMass_box_bounds (by positivity) (mul_pos hη0 (ballJacLow_pos hd0))
        (measurable_collarPullWeight d k η L)
        (fun x _ => (collarPullWeight_bounds hd0 hη0 hη1 x).1)
        (fun x _ => by
          rw [show Kη * (η * ballJacLow d) = ballJacHigh d by
            dsimp only [Kη, K₀]; field_simp [hη0.ne', (ballJacLow_pos hd0).ne']]
          exact (collarPullWeight_bounds hd0 hη0 hη1 x).2)).1
    exact setIntegral_box_eq_sum_boxSub (by positivity) hm_pos hint_w
  have hM_pure_le : ∑ α ∈ Ipure, weightMass wC (Par α) ≤ weightMass wC (cubeBox d L) := by
    rw [hM_total]
    exact Finset.sum_le_univ_sum_of_nonneg fun α => (hM_pos_all (j + 1) hj α).le
  have hM_bad_le : ∑ α ∈ Ibad, weightMass wC (Par α) ≤
      (ballJacHigh d / ballJacLow d) * (d : ℝ) * ((k : ℝ) + 1) *
        (24 * Real.sqrt d * rj) * (2 * L) ^ (d - 1) := by
    have hif := interface_parents_weightMass_le hd1 hm_pos hη0 hη1 hL_pos (k := k)
    dsimp only at hif
    refine hif.trans_eq ?_
    rw [← h2rj_eq]
    ring
  set ErrPure : ℝ := C0 ^ p * weightMass wC (cubeBox d L) * rj ^ (p * (1 - ((d : ℝ) - 2) / 2))
  set ErrBad : ℝ := Cη ^ p * ((ballJacHigh d / ballJacLow d) * (d : ℝ) * ((k : ℝ) + 1) *
      (24 * Real.sqrt d * rj) * (2 * L) ^ (d - 1)) * rj ^ (p * (1 - ((d : ℝ) - 2) / 2))
  have hM_tot_nn : 0 ≤ weightMass wC (cubeBox d L) := by
    rw [hM_total]; exact Finset.sum_nonneg fun α _ => (hM_pos_all (j + 1) hj α).le
  have hBad_vol_nn : 0 ≤ (ballJacHigh d / ballJacLow d) * (d : ℝ) * ((k : ℝ) + 1) *
      (24 * Real.sqrt d * rj) * (2 * L) ^ (d - 1) := by
    have := ballJacHigh_pos hd0
    have := ballJacLow_pos hd0
    positivity
  have hErrPure_nn : 0 ≤ ErrPure :=
    mul_nonneg (mul_nonneg (Real.rpow_nonneg hC0_nn p) hM_tot_nn)
      (Real.rpow_nonneg hrj_pos.le _)
  have hErrBad_nn : 0 ≤ ErrBad :=
    mul_nonneg (mul_nonneg (Real.rpow_nonneg hCη_nn p) hBad_vol_nn)
      (Real.rpow_nonneg hrj_pos.le _)
  have hsum_Err_le : ∑ α : Fin d → Fin m, ∫ ω, Err α ω ∂P ≤ ErrPure + ErrBad := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun α => IsPureParent d k L (Par α))]
    refine add_le_add ?_ ?_
    · calc
        ∑ α ∈ Ipure, ∫ ω, Err α ω ∂P
            ≤ ∑ α ∈ Ipure, C0 ^ p * weightMass wC (Par α) * rj ^ (p * (1 - ((d : ℝ) - 2) / 2)) := by
              refine Finset.sum_le_sum fun α hα => ?_
              have h1 := (hErr_int_le α).2
              rwa [if_pos (Finset.mem_filter.mp hα).2] at h1
        _ = C0 ^ p * (∑ α ∈ Ipure, weightMass wC (Par α)) * rj ^ (p * (1 - ((d : ℝ) - 2) / 2)) := by
              rw [← Finset.sum_mul, ← Finset.mul_sum]
        _ ≤ ErrPure := by
              dsimp only [ErrPure]
              gcongr
    · calc
        ∑ α ∈ Ibad, ∫ ω, Err α ω ∂P
            ≤ ∑ α ∈ Ibad, Cη ^ p * weightMass wC (Par α) * rj ^ (p * (1 - ((d : ℝ) - 2) / 2)) := by
              refine Finset.sum_le_sum fun α hα => ?_
              have h1 := (hErr_int_le α).2
              rwa [if_neg (Finset.mem_filter.mp hα).2] at h1
        _ = Cη ^ p * (∑ α ∈ Ibad, weightMass wC (Par α)) * rj ^ (p * (1 - ((d : ℝ) - 2) / 2)) := by
              rw [← Finset.sum_mul, ← Finset.mul_sum]
        _ ≤ ErrBad := by
              dsimp only [ErrBad]
              gcongr
  have hsum_nn : 0 ≤ ∑ α : Fin d → Fin m, ∫ ω, Err α ω ∂P :=
    Finset.sum_nonneg fun α _ => integral_nonneg fun ω => hErr_nn α ω
  have hrpow_Err : (∑ α : Fin d → Fin m, ∫ ω, Err α ω ∂P) ^ p⁻¹ ≤
      C0 * (weightMass wC (cubeBox d L)) ^ p⁻¹ * rj ^ (1 - ((d : ℝ) - 2) / 2) +
        Cη * ((ballJacHigh d / ballJacLow d) * (d : ℝ) * ((k : ℝ) + 1) *
          (24 * Real.sqrt d * rj) * (2 * L) ^ (d - 1)) ^ p⁻¹ *
          rj ^ (1 - ((d : ℝ) - 2) / 2) := by
    have h1 := (Real.rpow_le_rpow hsum_nn hsum_Err_le (inv_nonneg.mpr hp_pos.le)).trans
      (rpow_inv_add_le hp hErrPure_nn hErrBad_nn)
    refine h1.trans_eq ?_
    have hP_eq : ErrPure ^ p⁻¹ =
        C0 * (weightMass wC (cubeBox d L)) ^ p⁻¹ * rj ^ (1 - ((d : ℝ) - 2) / 2) := by
      dsimp only [ErrPure]
      rw [Real.mul_rpow (mul_nonneg (Real.rpow_nonneg hC0_nn p) hM_tot_nn)
          (Real.rpow_nonneg hrj_pos.le _),
        Real.mul_rpow (Real.rpow_nonneg hC0_nn p) hM_tot_nn,
        Real.rpow_rpow_inv hC0_nn hp_pos.ne', ← Real.rpow_mul hrj_pos.le]
      congr 2; field_simp [hp_pos.ne']
    have hB_eq : ErrBad ^ p⁻¹ =
        Cη * ((ballJacHigh d / ballJacLow d) * (d : ℝ) * ((k : ℝ) + 1) *
          (24 * Real.sqrt d * rj) * (2 * L) ^ (d - 1)) ^ p⁻¹ *
          rj ^ (1 - ((d : ℝ) - 2) / 2) := by
      dsimp only [ErrBad]
      rw [Real.mul_rpow (mul_nonneg (Real.rpow_nonneg hCη_nn p) hBad_vol_nn)
          (Real.rpow_nonneg hrj_pos.le _),
        Real.mul_rpow (Real.rpow_nonneg hCη_nn p) hBad_vol_nn,
        Real.rpow_rpow_inv hCη_nn hp_pos.ne', ← Real.rpow_mul hrj_pos.le]
      congr 2; field_simp [hp_pos.ne']
    rw [hP_eq, hB_eq]
  have hfinal_step := hlevel_mink.trans (add_le_add le_rfl hrpow_Err)
  rw [← add_assoc] at hfinal_step
  exact hfinal_step

/-- Integrability of the weighted boundary-collar cost on `openBallAt d (ballLength d n)`. -/
theorem integrable_ball_collar_weightedCost {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {W : Motion d Ω} {Y : ℕ → Ω → Vec d}
    (hd : 3 ≤ d) {p η : ℝ} (hp : 1 ≤ p) (hη0 : 0 < η) (hη1 : η ≤ 1)
    (hS : BrownianSample P W Y (ballInitial d)) {n k : ℕ} (hn : 0 < n) :
    let L := ballLength d n
    let wL := collarWeight d k η L
    Integrable (fun ω => weightedCost p euclid (openBallAt d L) wL
      ((blowUp L (ballOccupation W Y n ω)).withDensity (fun y => ENNReal.ofReal (wL y)))) P := by
  dsimp only
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
  let L := ballLength d n
  have hL_pos : 0 < L := Real.rpow_pos_of_pos (div_pos (by positivity) (capacity_pos hd)) _
  let wL := collarWeight d k η L
  let ζ := fun ω => blowUp L (ballOccupation W Y n ω)
  let μw := fun ω => (ζ ω).withDensity (fun y => ENNReal.ofReal (wL y))
  have hpart := ball_partition_law hd hS hn
  have hfin_ball : ∀ᵐ ω ∂P, ζ ω (openBallAt d L) ≠ ∞ :=
    ae_ball_blowUp_openBall_ne_top hd hS hn
  have hμw_meas : AEMeasurable μw P := by
    have hmap : Measurable (fun m : Measure (Vec d) =>
        m.withDensity (fun y => ENNReal.ofReal (wL y))) := by
      refine Measure.measurable_of_measurable_coe _ fun S hS => ?_
      have hU := interiorUnion_measurable d k L
      have heq : (fun m : Measure (Vec d) =>
          (m.withDensity (fun y => ENNReal.ofReal (wL y))) S) =
          fun m => ENNReal.ofReal η * m (S ∩ interiorUnion d k L) +
            m (S \ interiorUnion d k L) := by
        funext m
        rw [withDensity_apply _ hS]
        have hsplit : S = (S ∩ interiorUnion d k L) ∪ (S \ interiorUnion d k L) :=
          (Set.inter_union_sdiff S _).symm
        have hdisj : Disjoint (S ∩ interiorUnion d k L) (S \ interiorUnion d k L) :=
          Set.disjoint_left.mpr fun _ h1 h2 => h2.2 h1.2
        conv_lhs => rw [hsplit]
        rw [lintegral_union (hS.diff hU) hdisj]
        have h1 : ∫⁻ y in S ∩ interiorUnion d k L, ENNReal.ofReal (wL y) ∂m =
            ENNReal.ofReal η * m (S ∩ interiorUnion d k L) := by
          rw [← setLIntegral_const]
          refine setLIntegral_congr_fun (hS.inter hU) fun y hy => ?_
          classical
          unfold wL collarWeight
          rw [if_pos hy.2]
        have h2 : ∫⁻ y in S \ interiorUnion d k L, ENNReal.ofReal (wL y) ∂m =
            m (S \ interiorUnion d k L) := by
          have := setLIntegral_const (μ := m) (s := S \ interiorUnion d k L) (1 : ℝ≥0∞)
          rw [one_mul] at this
          rw [← this]
          refine setLIntegral_congr_fun (hS.diff hU) fun y hy => ?_
          classical
          unfold wL collarWeight
          rw [if_neg hy.2, ENNReal.ofReal_one]
        rw [h1, h2]
      rw [heq]
      exact (measurable_const.mul (Measure.measurable_coe (hS.inter hU))).add
        (Measure.measurable_coe (hS.diff hU))
    exact hmap.comp_aemeasurable hpart.meas
  have hle_ball : ∀ ω, μw ω (openBallAt d L) ≤ ζ ω (openBallAt d L) := fun ω => by
    dsimp only [μw]
    rw [withDensity_apply _ (measurableSet_openBallAt d L)]
    calc
      ∫⁻ y in openBallAt d L, ENNReal.ofReal (wL y) ∂ζ ω
          ≤ ∫⁻ _ in openBallAt d L, (1 : ℝ≥0∞) ∂ζ ω :=
            setLIntegral_mono' (measurableSet_openBallAt d L) fun y _ => by
              rw [← ENNReal.ofReal_one]
              exact ENNReal.ofReal_le_ofReal (collarWeight_le_one hη1 y)
      _ = ζ ω (openBallAt d L) := by rw [setLIntegral_const, one_mul]
  have hfin_μw : ∀ᵐ ω ∂P, μw ω (openBallAt d L) ≠ ∞ :=
    hfin_ball.mono fun ω hω => ne_top_of_le_ne_top hω (hle_ball ω)
  have hint_mass : Integrable (fun ω => (μw ω (openBallAt d L)).toReal) P := by
    have hint_ζ : Integrable (fun ω => (ζ ω (openBallAt d L)).toReal) P := by
      have hmean : ∫⁻ ω, ζ ω (openBallAt d L) ∂P = volume (openBallAt d L) :=
        hpart.mean (measurableSet_openBallAt d L) subset_rfl
      have hlt : ∫⁻ ω, ζ ω (openBallAt d L) ∂P < ∞ := by
        rw [hmean]
        exact lt_top_iff_ne_top.mpr (volume_openBallAt_ne_top_of_pos d hL_pos)
      have hmeas_ζ : AEMeasurable (fun ω => ζ ω (openBallAt d L)) P :=
        (Measure.measurable_coe (measurableSet_openBallAt d L)).comp_aemeasurable hpart.meas
      exact integrable_toReal_of_lintegral_ne_top hmeas_ζ hlt.ne
    refine hint_ζ.mono' ((ENNReal.measurable_toReal.comp
      (Measure.measurable_coe (measurableSet_openBallAt d L))).comp_aemeasurable hμw_meas).aestronglyMeasurable ?_
    filter_upwards [hfin_ball] with ω hω
    rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
    exact ENNReal.toReal_mono hω (hle_ball ω)
  have hK_cpt : IsCompact (closedCubeAt (fun _ : Fin d => -L) (2 * L)) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  have hS_sub_K : openBallAt d L ⊆ closedCubeAt (fun _ : Fin d => -L) (2 * L) :=
    fun y hy j _ => by
      have hj := mem_box.mp (openBallAt_subset_cubeBox hL_pos hy) j
      exact ⟨hj.1, hj.2.le⟩
  have hν_pos : ((volume : Measure (Vec d)).restrict (openBallAt d L)).withDensity
      (fun y => ENNReal.ofReal (wL y)) Set.univ ≠ 0 := by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    have hge : ENNReal.ofReal η * volume (openBallAt d L) ≤
        ∫⁻ y in openBallAt d L, ENNReal.ofReal (wL y) := by
      rw [← setLIntegral_const]
      exact setLIntegral_mono' (measurableSet_openBallAt d L) fun y _ =>
        ENNReal.ofReal_le_ofReal (collarWeight_ge_eta hη1 y)
    have hpos_ball : volume (openBallAt d L) ≠ 0 := by
      intro h0
      have hvol_pos := openBall_volume_pos d hL_pos
      rw [measureReal_def, h0, ENNReal.toReal_zero] at hvol_pos
      exact lt_irrefl 0 hvol_pos
    exact ne_of_gt (lt_of_lt_of_le (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hη0).ne' hpos_ball) hge)
  have hν_top : ((volume : Measure (Vec d)).restrict (openBallAt d L)).withDensity
      (fun y => ENNReal.ofReal (wL y)) Set.univ ≠ ∞ := by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    have hle : ∫⁻ y in openBallAt d L, ENNReal.ofReal (wL y) ≤ volume (openBallAt d L) := by
      calc
        ∫⁻ y in openBallAt d L, ENNReal.ofReal (wL y)
            ≤ ∫⁻ _ in openBallAt d L, (1 : ℝ≥0∞) :=
              setLIntegral_mono' (measurableSet_openBallAt d L) fun y _ => by
                rw [← ENNReal.ofReal_one]
                exact ENNReal.ofReal_le_ofReal (collarWeight_le_one hη1 y)
        _ = volume (openBallAt d L) := by rw [setLIntegral_const, one_mul]
    exact ne_top_of_le_ne_top (volume_openBallAt_ne_top_of_pos d hL_pos) hle
  exact integrable_weightedCost_of_mass hK_cpt (measurableSet_openBallAt d L) hS_sub_K hp_pos
    euclid_continuous_pair euclid_nonneg_pair hν_pos hν_top hμw_meas hfin_μw hint_mass

/-- Main theorem of Appendix C: for `d ≥ 5`, `1 ≤ p`, and any `ε > 0`, there exist `η ∈ (0, 1]`
and a fine interior cube grid resolution `k > 0` (covering `(1 - η)` of `openBallAt d L`) such
that the expected weighted boundary-collar cost per unit volume raised to `p⁻¹` is `≤ ε` for all
sufficiently large `n`. -/
theorem ball_collar_weighted_limsup {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {W : Motion d Ω} {Y : ℕ → Ω → Vec d}
    (hd : 5 ≤ d) {p ε : ℝ} (hp : 1 ≤ p) (hε : 0 < ε)
    (hS : BrownianSample P W Y (ballInitial d)) :
    ∃ (η : ℝ) (k : ℕ), 0 < η ∧ η ≤ 1 ∧ 0 < k ∧
      (∀ {L : ℝ}, 0 < L →
        volume.real (openBallAt d L \ interiorUnion d k L) ≤ η * volume.real (openBallAt d L)) ∧
      ∀ᶠ n : ℕ in atTop,
        let L := ballLength d n
        let wL := collarWeight d k η L
        ((∫ ω, weightedCost p euclid (openBallAt d L) wL
            ((blowUp L (ballOccupation W Y n ω)).withDensity
              (fun y => ENNReal.ofReal (wL y))) ∂P) /
          volume.real (openBallAt d L)) ^ p⁻¹ ≤ ε := by
  have : IsProbabilityMeasure P := brownianSample_isProbabilityMeasure hS
  have hd3 : 3 ≤ d := by omega
  have hd0 : 0 < d := by omega
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hhd_allow : Allowed d p := Or.inr hd
  -- `gap d p = 1 - (d - 2) / 2 ≤ -1 / 2 < 0`
  have hgap_eq : gap d p = 1 - ((d : ℝ) - 2) / 2 := by
    unfold gap; rw [min_eq_right hp]
  have hgap_neg : gap d p < 0 := by
    rw [hgap_eq]
    have hd5 : (5 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hsum_dyad : Summable (fun j : ℕ => ((2 : ℝ) ^ j) ^ gap d p) :=
    dyadic_summable hp_pos hhd_allow
  have hS_nn : 0 ≤ scaleSum d p :=
    tsum_nonneg fun j => Real.rpow_nonneg (by positivity) _
  -- Step 1: Choose `η ∈ (0, 1]` independent of `k, J₀, L` so base level + pure merges are `≤ ε / 2`
  let K₀ : ℝ := ballJacHigh d / ballJacLow d
  have hK₀_ge1 : 1 ≤ K₀ :=
    (one_le_div (ballJacLow_pos hd0)).mpr (ballJacLow_le_ballJacHigh hd0)
  let C0 : ℝ := weightedMergeConst d p K₀ (pureBp d p) (pureBtail d p)
  have hC0_nn : 0 ≤ C0 :=
    weightedMergeConst_nonneg d hp hK₀_ge1 (pureBp_nonneg hd3 p) (pureBtail_nonneg hd3 p)
  let Cbase : ℝ := 3 * (2 * Real.sqrt d + C0 * scaleSum d p)
  have hCbase_pos : 0 < Cbase := by
    have hsqrt : 0 < Real.sqrt d := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd0)
    have h1 : 0 ≤ C0 * scaleSum d p := mul_nonneg hC0_nn hS_nn
    dsimp only [Cbase]; linarith
  let η : ℝ := min 1 ((ε / (2 * Cbase)) ^ p / 2)
  have hη0 : 0 < η := lt_min zero_lt_one (div_pos (Real.rpow_pos_of_pos (by positivity) p) two_pos)
  have hη1 : η ≤ 1 := min_le_left _ _
  have hη_bound : Cbase * (2 * η) ^ p⁻¹ ≤ ε / 2 := by
    have h2η : 2 * η ≤ (ε / (2 * Cbase)) ^ p := by
      have : η ≤ (ε / (2 * Cbase)) ^ p / 2 := min_le_right _ _
      linarith
    have hrp := Real.rpow_le_rpow (by positivity) h2η (inv_nonneg.mpr hp_pos.le)
    rw [Real.rpow_rpow_inv (by positivity) hp_pos.ne'] at hrp
    calc
      Cbase * (2 * η) ^ p⁻¹ ≤ Cbase * (ε / (2 * Cbase)) :=
        mul_le_mul_of_nonneg_left hrp hCbase_pos.le
      _ = ε / 2 := by field_simp [hCbase_pos.ne']
  -- Step 2: Choose grid resolution `k > 0` depending only on `d, η`
  obtain ⟨k, hk_pos, hcol⟩ := exists_interiorGrid_collar_le hd3 hη0
  -- Step 3: Choose truncation depth `J₀` depending only on `d, p, η, ε`
  let Kη : ℝ := K₀ / η
  have hKη_ge1 : 1 ≤ Kη := (one_le_div hη0).mpr (hη1.trans hK₀_ge1)
  let Cη : ℝ := weightedMergeConst d p Kη (genBp d p η) (genBtail d p η)
  have hCη_nn : 0 ≤ Cη :=
    weightedMergeConst_nonneg d hp hKη_ge1 (genBp_nonneg hd3 p hη0) (genBtail_nonneg hd3 p hη0)
  have htail_tend : Tendsto (fun J : ℕ =>
      3 * Cη * (2 * η) ^ p⁻¹ * ∑' j : ℕ, ((2 : ℝ) ^ (j + J)) ^ gap d p) atTop (𝓝 0) := by
    have htail_eq : ∀ J : ℕ,
        ∑' j : ℕ, ((2 : ℝ) ^ (j + J)) ^ gap d p =
          ((2 : ℝ) ^ gap d p) ^ J * scaleSum d p := fun J => by
      have hterm : ∀ j : ℕ, ((2 : ℝ) ^ (j + J)) ^ gap d p =
          ((2 : ℝ) ^ gap d p) ^ J * ((2 : ℝ) ^ j) ^ gap d p := fun j => by
        rw [pow_add, Real.mul_rpow (by positivity) (by positivity),
          ← Real.rpow_natCast ((2 : ℝ) ^ gap d p) J,
          ← Real.rpow_mul zero_le_two, ← Real.rpow_natCast (2 : ℝ) J,
          ← Real.rpow_mul zero_le_two, mul_comm (gap d p) (J : ℝ), mul_comm]
      simp_rw [hterm]
      rw [tsum_mul_left]
      rfl
    simp_rw [htail_eq]
    have hlt1 : (2 : ℝ) ^ gap d p < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg one_lt_two hgap_neg
    have hge0 : 0 ≤ (2 : ℝ) ^ gap d p := Real.rpow_nonneg zero_le_two _
    have hgeom : Tendsto (fun J : ℕ => ((2 : ℝ) ^ gap d p) ^ J) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one hge0 hlt1
    simpa only [mul_zero, zero_mul] using
      (hgeom.mul_const (scaleSum d p)).const_mul (3 * Cη * (2 * η) ^ p⁻¹)
  obtain ⟨J₀, hJ₀⟩ := (htail_tend.eventually (gt_mem_nhds (show 0 < ε / 4 by positivity))).exists
  -- Step 4: Send `n → ∞` (`L → ∞`) so the `J₀` interface levels sum to `≤ ε / 4`
  let cVol : ℝ := (volume (unitBall d)).toReal
  have hcVol_pos : 0 < cVol :=
    ENNReal.toReal_pos (volume_unitBall_pos d).ne' (volume_unitBall_ne_top d)
  let Cif : ℝ := 3 * Cη * (J₀ : ℝ) *
    (((ballJacHigh d / ballJacLow d) * (d : ℝ) * ((k : ℝ) + 1) *
      (24 * Real.sqrt d * (2 : ℝ) ^ (J₀ + 1)) * (2 : ℝ) ^ (d - 1)) / cVol) ^ p⁻¹
  have hCif_nn : 0 ≤ Cif := by
    have := ballJacHigh_pos hd0
    have := ballJacLow_pos hd0
    dsimp only [Cif]
    exact mul_nonneg (mul_nonneg (mul_nonneg (by positivity) hCη_nn) (Nat.cast_nonneg J₀))
      (Real.rpow_nonneg (by positivity) _)
  have hL_decay : Tendsto (fun n : ℕ => Cif * (ballLength d n) ^ (-p⁻¹)) atTop (𝓝 0) := by
    have hneg : -p⁻¹ < 0 := neg_lt_zero.mpr (inv_pos.mpr hp_pos)
    have hrp := (tendsto_rpow_neg_atTop (inv_pos.mpr hp_pos)).comp (ballLength_tendsto hd3)
    simpa only [Function.comp_def, mul_zero] using hrp.const_mul Cif
  refine ⟨η, k, hη0, hη1, hk_pos, hcol, ?_⟩
  filter_upwards [eventually_gt_atTop 0,
    (ballLength_tendsto hd3).eventually (eventually_ge_atTop (1 : ℝ)),
    hL_decay.eventually (gt_mem_nhds (show 0 < ε / 4 by positivity))] with n hn hL1 hLsmall
  dsimp only
  let L := ballLength d n
  have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one hL1
  let wL := collarWeight d k η L
  let wC := collarPullWeight d k η L
  let ζ := fun ω => blowUp L (ballOccupation W Y n ω)
  let ηC := fun ω => collarPullback d k η L (ζ ω)
  have hvol_pos : 0 < volume.real (openBallAt d L) := openBall_volume_pos d hL_pos
  -- Choose `N` so `1 ≤ (2 * L) / 2^N ≤ 2`
  obtain ⟨N, hN_ge1, hN_le2⟩ := exists_dyadic_scale zero_lt_one (show (1 : ℝ) ≤ 2 * L by linarith)
  rw [mul_one] at hN_le2
  have hD := ball_collar_dyadicRatioBound (k := k) hd3 hp hη0 hη1 hS hn hN_ge1
  -- Weight mass on `cubeBox d L` equals `∫_{openBallAt d L} wL ≤ 2 * η * |openBallAt d L|`
  have hM_eq : weightMass wC (cubeBox d L) = ∫ y in openBallAt d L, wL y :=
    setIntegral_cubeBox_ballJac_eq hd0 hL_pos (measurable_collarWeight d k η L)
      (collarWeight_nonneg hη0 hη1)
  have hM_le : weightMass wC (cubeBox d L) ≤ 2 * η * volume.real (openBallAt d L) := by
    rw [hM_eq]
    exact collarWeight_integral_le hη0 hη1 hL_pos (hcol hL_pos)
  have hM_nn : 0 ≤ weightMass wC (cubeBox d L) := by
    rw [hM_eq]
    exact setIntegral_nonneg (measurableSet_openBallAt d L) fun y _ => collarWeight_nonneg hη0 hη1 y
  -- Step A: Base level `j = 0` bound using diameter `≤ 2 * √d` and exact first moment
  have hlevel0_le :
      (levelWeightedCost P ηC wC p (fun _ => -L) (2 * L) N 0) ^ p⁻¹ ≤
        (2 * Real.sqrt d) * (weightMass wC (cubeBox d L)) ^ p⁻¹ := by
    let r0 : ℝ := (2 * L) / (2 ^ N : ℕ)
    have hr0_pos : 0 < r0 := div_pos (by positivity) (by positivity)
    have hr0_le2 : r0 ≤ 2 := by simpa only [r0, Nat.cast_pow, Nat.cast_ofNat] using hN_le2
    have hpiece : ∀ i : Fin d → Fin (2 ^ N),
        ∫ ω, weightedCost p euclid (boxSub (fun _ => -L) (2 * L) (2 ^ N) i) wC (ηC ω) ∂P ≤
          (2 * Real.sqrt d) ^ p * weightMass wC (boxSub (fun _ => -L) (2 * L) (2 ^ N) i) := by
      intro i
      let Q := boxSub (fun _ => -L) (2 * L) (2 ^ N) i
      have hQ_sub : Q ⊆ cubeBox d L := boxSub_subset (c := fun _ => -L) (by positivity) (pow_pos (by decide) _) i
      have hQ_meas : MeasurableSet Q := boxSub_measurable _ _ _ i
      have hA_meas : MeasurableSet (ballToCube ⁻¹' Q ∩ openBallAt d L) :=
        (continuous_ballToCube.measurable hQ_meas).inter (measurableSet_openBallAt d L)
      have hU_meas : MeasurableSet (interiorUnion d k L) := interiorUnion_measurable d k L
      have hfin_Q : ∀ᵐ ω ∂P, ηC ω Q ≠ ∞ := hD.fin.mono fun ω hω => ne_top_of_le_ne_top hω (measure_mono hQ_sub)
      have hpart := ball_partition_law hd3 hS hn
      have hfin_ball : ∀ᵐ ω ∂P, ζ ω (openBallAt d L) ≠ ∞ :=
        ae_ball_blowUp_openBall_ne_top hd3 hS hn
      have hdiam_Q : ∀ x ∈ Q, ∀ y ∈ Q, euclid x y ≤ 2 * Real.sqrt d := fun x hx y hy => by
        have h1 := box_diameter (boxSubCorner (fun _ => -L) (2 * L) (2 ^ N) i) hr0_pos.le x hx y hy
        calc
          euclid x y ≤ Real.sqrt d * r0 := h1
          _ ≤ Real.sqrt d * 2 := mul_le_mul_of_nonneg_left hr0_le2 (Real.sqrt_nonneg _)
          _ = 2 * Real.sqrt d := by ring
      have hpos : 0 < η * ballJacLow d := mul_pos hη0 (ballJacLow_pos hd0)
      obtain ⟨hν_pos, hν_top⟩ := withDensity_box_pos_ne_top hr0_pos hpos
        (measurable_collarPullWeight d k η L)
        (fun x _ => (collarPullWeight_bounds hd0 hη0 hη1 x).1)
        (fun x _ => by
          rw [show Kη * (η * ballJacLow d) = ballJacHigh d by
            dsimp only [Kη, K₀]; field_simp [hη0.ne', (ballJacLow_pos hd0).ne']]
          exact (collarPullWeight_bounds hd0 hη0 hη1 x).2)
      have hpt : ∀ᵐ ω ∂P, weightedCost p euclid Q wC (ηC ω) ≤
          (2 * Real.sqrt d) ^ p * (ηC ω Q).toReal := by
        filter_upwards [hfin_Q] with ω hω
        exact weightedCost_le_diameter hω hQ_meas hν_pos hν_top euclid_nonneg_pair hp_pos
          (euclid_continuous_pair.measurable.pow_const p) (by positivity) hdiam_Q
      have hmass_int : Integrable (fun ω => (ηC ω Q).toReal) P := by
        have hM_pos_all : ∀ l ≤ N, ∀ idx : Fin d → Fin (2 ^ (N - l)),
            0 < weightMass wC (boxSub (fun _ => -L) (2 * L) (2 ^ (N - l)) idx) := fun l _ idx =>
          (weightMass_box_bounds (div_pos (by positivity) (by positivity)) hpos
            (measurable_collarPullWeight d k η L)
            (fun x _ => (collarPullWeight_bounds hd0 hη0 hη1 x).1)
            (fun x _ => by
              rw [show Kη * (η * ballJacLow d) = ballJacHigh d by
                dsimp only [Kη, K₀]; field_simp [hη0.ne', (ballJacLow_pos hd0).ne']]
              exact (collarPullWeight_bounds hd0 hη0 hη1 x).2)).2.2.2
        simpa only [Nat.sub_zero] using integrable_mass_of_dyadicRatio hp hM_pos_all hD 0 (Nat.zero_le N) i
      have hK_cpt : IsCompact (closedCubeAt (boxSubCorner (fun _ => -L) (2 * L) (2 ^ N) i) r0) :=
        isCompact_univ_pi fun _ => isCompact_Icc
      have hQ_sub_K : Q ⊆ closedCubeAt (boxSubCorner (fun _ => -L) (2 * L) (2 ^ N) i) r0 :=
        fun x hx idx _ => by
          have hxi := mem_box.mp hx idx
          exact ⟨hxi.1, hxi.2.le⟩
      have hcost_int_i : Integrable (fun ω => weightedCost p euclid Q wC (ηC ω)) P :=
        integrable_weightedCost_of_mass hK_cpt hQ_meas hQ_sub_K hp_pos
          euclid_continuous_pair euclid_nonneg_pair hν_pos hν_top hD.aemeas hfin_Q hmass_int
      have hmean_Q : ∫ ω, (ηC ω Q).toReal ∂P = weightMass wC Q := by
        let A := ballToCube ⁻¹' Q ∩ openBallAt d L
        let U := interiorUnion d k L
        have hfinA_ae : ∀ᵐ ω ∂P, ζ ω A ≠ ∞ :=
          hfin_ball.mono fun ω hω => ne_top_of_le_ne_top hω (measure_mono Set.inter_subset_right)
        have htoReal_ae : (fun ω => (ηC ω Q).toReal) =ᵐ[P]
            fun ω => η * (ζ ω A).toReal + (1 - η) * (ζ ω (A \ U)).toReal :=
          hfinA_ae.mono fun ω hω => collarPullback_apply_toReal hη0 hη1 hQ_meas hω
        have hint_A : Integrable (fun ω => (ζ ω A).toReal) P := by
          have hmean : ∫⁻ ω, ζ ω A ∂P = volume A := hpart.mean hA_meas Set.inter_subset_right
          have hlt : ∫⁻ ω, ζ ω A ∂P < ∞ := by
            rw [hmean]
            exact lt_top_iff_ne_top.mpr (ne_top_of_le_ne_top (volume_openBallAt_ne_top_of_pos d hL_pos)
              (measure_mono Set.inter_subset_right))
          exact integrable_toReal_of_lintegral_ne_top
            ((Measure.measurable_coe hA_meas).comp_aemeasurable hpart.meas) hlt.ne
        have hint_AU : Integrable (fun ω => (ζ ω (A \ U)).toReal) P := by
          have hmean : ∫⁻ ω, ζ ω (A \ U) ∂P = volume (A \ U) :=
            hpart.mean (hA_meas.diff hU_meas) (Set.sdiff_subset.trans Set.inter_subset_right)
          have hlt : ∫⁻ ω, ζ ω (A \ U) ∂P < ∞ := by
            rw [hmean]
            exact lt_top_iff_ne_top.mpr (ne_top_of_le_ne_top (volume_openBallAt_ne_top_of_pos d hL_pos)
              (measure_mono (Set.sdiff_subset.trans Set.inter_subset_right)))
          exact integrable_toReal_of_lintegral_ne_top
            ((Measure.measurable_coe (hA_meas.diff hU_meas)).comp_aemeasurable hpart.meas) hlt.ne
        have hfmA : ∫ ω, (ζ ω A).toReal ∂P = volume.real A :=
          ball_blowUp_first_moment hd3 hS hn hA_meas Set.inter_subset_right
        have hfmAU : ∫ ω, (ζ ω (A \ U)).toReal ∂P = volume.real (A \ U) :=
          ball_blowUp_first_moment hd3 hS hn (hA_meas.diff hU_meas)
            (Set.sdiff_subset.trans Set.inter_subset_right)
        rw [integral_congr_ae htoReal_ae,
          integral_add (hint_A.const_mul η) (hint_AU.const_mul (1 - η)),
          integral_const_mul, integral_const_mul, hfmA, hfmAU]
        unfold weightMass wC collarPullWeight
        rw [setIntegral_subset_cubeBox_ballJac_eq hd0 hL_pos hQ_meas hQ_sub
          (measurable_collarWeight d k η L) (collarWeight_nonneg hη0 hη1)]
        have hfin_A : (volume : Measure (Vec d)) A ≠ ∞ :=
          ne_top_of_le_ne_top (volume_openBallAt_ne_top_of_pos d hL_pos)
            (measure_mono Set.inter_subset_right)
        have : IsFiniteMeasure ((volume : Measure (Vec d)).restrict A) :=
          ⟨by rw [Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.mpr hfin_A⟩
        have hint_wA : IntegrableOn wL A := by
          refine Integrable.of_bound (measurable_collarWeight d k η L).aestronglyMeasurable 1
            (ae_of_all _ fun y => ?_)
          rw [Real.norm_eq_abs, abs_of_nonneg (collarWeight_nonneg hη0 hη1 y)]
          exact collarWeight_le_one hη1 y
        have hsplit : A = (A ∩ U) ∪ (A \ U) := (Set.inter_union_sdiff A U).symm
        have hdisj : Disjoint (A ∩ U) (A \ U) := Set.disjoint_left.mpr fun _ h1 h2 => h2.2 h1.2
        have h1 : ∫ y in A ∩ U, wL y = η * volume.real (A ∩ U) := by
          have hcongr : ∫ y in A ∩ U, wL y = ∫ _ in A ∩ U, η := by
            refine setIntegral_congr_fun (hA_meas.inter hU_meas) fun y hy => ?_
            classical
            unfold wL collarWeight
            rw [if_pos hy.2]
          rw [hcongr, setIntegral_const, smul_eq_mul, mul_comm]
        have h2 : ∫ y in A \ U, wL y = volume.real (A \ U) := by
          have hcongr : ∫ y in A \ U, wL y = ∫ _ in A \ U, (1 : ℝ) := by
            refine setIntegral_congr_fun (hA_meas.diff hU_meas) fun y hy => ?_
            classical
            unfold wL collarWeight
            rw [if_neg hy.2]
          rw [hcongr, setIntegral_const, smul_eq_mul, mul_one]
        have hvol_split : volume.real A = volume.real (A ∩ U) + volume.real (A \ U) := by
          rw [measureReal_def, measureReal_def, measureReal_def,
            ← ENNReal.toReal_add (ne_top_of_le_ne_top hfin_A (measure_mono Set.inter_subset_left))
              (ne_top_of_le_ne_top hfin_A (measure_mono Set.sdiff_subset)),
            measure_inter_add_sdiff A hU_meas]
        have hunion : ∫ y in A, wL y = (∫ y in A ∩ U, wL y) + (∫ y in A \ U, wL y) := by
          conv_lhs => rw [hsplit]
          exact setIntegral_union hdisj (hA_meas.diff hU_meas)
            (hint_wA.mono_set Set.inter_subset_left) (hint_wA.mono_set Set.sdiff_subset)
        change _ = ∫ y in A, wL y
        rw [hunion, h1, h2, hvol_split]; ring
      calc
        ∫ ω, weightedCost p euclid Q wC (ηC ω) ∂P
            ≤ ∫ ω, (2 * Real.sqrt d) ^ p * (ηC ω Q).toReal ∂P :=
              integral_mono_ae hcost_int_i (hmass_int.const_mul _) hpt
        _ = (2 * Real.sqrt d) ^ p * ∫ ω, (ηC ω Q).toReal ∂P := integral_const_mul _ _
        _ = (2 * Real.sqrt d) ^ p * weightMass wC Q := by rw [hmean_Q]
    have hM_sum0 : weightMass wC (cubeBox d L) =
        ∑ i : Fin d → Fin (2 ^ N), weightMass wC (boxSub (fun _ => -L) (2 * L) (2 ^ N) i) := by
      unfold weightMass cubeBox
      have hpos : 0 < η * ballJacLow d := mul_pos hη0 (ballJacLow_pos hd0)
      have hint_w : IntegrableOn wC (box (fun _ : Fin d => -L) (2 * L)) :=
        (weightMass_box_bounds (by positivity) hpos (measurable_collarPullWeight d k η L)
          (fun x _ => (collarPullWeight_bounds hd0 hη0 hη1 x).1)
          (fun x _ => by
            rw [show Kη * (η * ballJacLow d) = ballJacHigh d by
              dsimp only [Kη, K₀]; field_simp [hη0.ne', (ballJacLow_pos hd0).ne']]
            exact (collarPullWeight_bounds hd0 hη0 hη1 x).2)).1
      exact setIntegral_box_eq_sum_boxSub (by positivity) (pow_pos (by decide) _) hint_w
    have hsum0 : levelWeightedCost P ηC wC p (fun _ => -L) (2 * L) N 0 ≤
        (2 * Real.sqrt d) ^ p * weightMass wC (cubeBox d L) := by
      unfold levelWeightedCost
      simp only [Nat.sub_zero]
      calc
        ∑ i : Fin d → Fin (2 ^ N),
            ∫ ω, weightedCost p euclid (boxSub (fun _ => -L) (2 * L) (2 ^ N) i) wC (ηC ω) ∂P
            ≤ ∑ i : Fin d → Fin (2 ^ N),
                (2 * Real.sqrt d) ^ p * weightMass wC (boxSub (fun _ => -L) (2 * L) (2 ^ N) i) :=
              Finset.sum_le_sum fun i _ => hpiece i
        _ = (2 * Real.sqrt d) ^ p * weightMass wC (cubeBox d L) := by
              rw [← Finset.mul_sum, ← hM_sum0]
    have h0_nn : 0 ≤ levelWeightedCost P ηC wC p (fun _ => -L) (2 * L) N 0 :=
      Finset.sum_nonneg fun _ _ => integral_nonneg fun _ =>
        weightedCost_nonneg p euclid_nonneg_pair _ _ _
    have hrp := Real.rpow_le_rpow h0_nn hsum0 (inv_nonneg.mpr hp_pos.le)
    refine hrp.trans_eq ?_
    rw [Real.mul_rpow (Real.rpow_nonneg (by positivity) p) hM_nn,
      Real.rpow_rpow_inv (by positivity) hp_pos.ne']
  -- Step B: Telescope `j = 0 .. N - 1`, splitting at `J₀`
  let Lvl : ℕ → ℝ := fun l =>
    (levelWeightedCost P ηC wC p (fun _ => -L) (2 * L) N l / volume.real (openBallAt d L)) ^ p⁻¹
  have hLvl_eq : ∀ l, Lvl l =
      (levelWeightedCost P ηC wC p (fun _ => -L) (2 * L) N l) ^ p⁻¹ /
        (volume.real (openBallAt d L)) ^ p⁻¹ := fun l => by
    dsimp only [Lvl]
    have hnn : 0 ≤ levelWeightedCost P ηC wC p (fun _ => -L) (2 * L) N l :=
      Finset.sum_nonneg fun _ _ => integral_nonneg fun _ =>
        weightedCost_nonneg p euclid_nonneg_pair _ _ _
    exact Real.div_rpow hnn hvol_pos.le p⁻¹
  have hdiv_pos : 0 < (volume.real (openBallAt d L)) ^ p⁻¹ := Real.rpow_pos_of_pos hvol_pos p⁻¹
  have hM_ratio : (weightMass wC (cubeBox d L)) ^ p⁻¹ / (volume.real (openBallAt d L)) ^ p⁻¹ ≤
      (2 * η) ^ p⁻¹ := by
    rw [div_le_iff₀ hdiv_pos, ← Real.mul_rpow (by positivity) hvol_pos.le]
    exact Real.rpow_le_rpow hM_nn hM_le (inv_nonneg.mpr hp_pos.le)
  have hstep_all : ∀ j < N,
      Lvl (j + 1) ≤ Lvl j +
        if j < J₀ then
          C0 * (2 * η) ^ p⁻¹ * ((2 : ℝ) ^ j) ^ gap d p +
            Cη * (((ballJacHigh d / ballJacLow d) * (d : ℝ) * ((k : ℝ) + 1) *
              (24 * Real.sqrt d * (2 : ℝ) ^ (J₀ + 1)) * (2 : ℝ) ^ (d - 1)) / cVol) ^ p⁻¹ *
            L ^ (-p⁻¹)
        else
          Cη * (2 * η) ^ p⁻¹ * ((2 : ℝ) ^ j) ^ gap d p := by
    intro j hj
    let rj : ℝ := (2 * L) / (2 ^ (N - j) : ℕ)
    have hrj_pos : 0 < rj := div_pos (by positivity) (by positivity)
    have hrj_ge : (2 : ℝ) ^ j ≤ rj := by
      have hpow : (2 : ℝ) ^ j * (2 : ℝ) ^ (N - j) = (2 : ℝ) ^ N := by
        rw [← pow_add, Nat.add_sub_of_le hj.le]
      dsimp only [rj]
      push_cast
      have h1 : (2 : ℝ) ^ j = (2 : ℝ) ^ N / (2 : ℝ) ^ (N - j) := by
        field_simp [pow_ne_zero (N - j) (two_ne_zero : (2 : ℝ) ≠ 0)]
        linarith [hpow]
      have h2 : (2 : ℝ) ^ N ≤ 2 * L := (one_le_div (by positivity)).mp hN_ge1
      rw [h1]
      exact div_le_div_of_nonneg_right h2 (by positivity)
    have hrj_le : rj ≤ (2 : ℝ) ^ (j + 1) := by
      have hpow : (2 : ℝ) ^ j * (2 : ℝ) ^ (N - j) = (2 : ℝ) ^ N := by
        rw [← pow_add, Nat.add_sub_of_le hj.le]
      dsimp only [rj]
      push_cast
      have h2 : 2 * L ≤ 2 * (2 : ℝ) ^ N := (div_le_iff₀ (by positivity)).mp hN_le2
      rw [div_le_iff₀ (by positivity)]
      calc
        2 * L ≤ 2 * (2 : ℝ) ^ N := h2
        _ = 2 * ((2 : ℝ) ^ j * (2 : ℝ) ^ (N - j)) := by rw [hpow]
        _ = (2 : ℝ) ^ (j + 1) * (2 : ℝ) ^ (N - j) := by rw [pow_succ']; ring
    have hrj_gap : rj ^ (1 - ((d : ℝ) - 2) / 2) ≤ ((2 : ℝ) ^ j) ^ gap d p := by
      rw [← hgap_eq]
      exact Real.rpow_le_rpow_of_nonpos (by positivity) hrj_ge hgap_neg.le
    rw [hLvl_eq (j + 1), hLvl_eq j]
    split_ifs with hjJ
    · have hsp := collar_weighted_dyadic_step_split hd3 hp hη0 hη1 hS hn hj hN_ge1 (k := k)
      have hdiv := div_le_div_of_nonneg_right hsp hdiv_pos.le
      rw [add_div, add_div] at hdiv
      have hterm1 : C0 * (weightMass wC (cubeBox d L)) ^ p⁻¹ * rj ^ (1 - ((d : ℝ) - 2) / 2) /
            (volume.real (openBallAt d L)) ^ p⁻¹ ≤
          C0 * (2 * η) ^ p⁻¹ * ((2 : ℝ) ^ j) ^ gap d p := by
        rw [show C0 * (weightMass wC (cubeBox d L)) ^ p⁻¹ * rj ^ (1 - ((d : ℝ) - 2) / 2) /
            (volume.real (openBallAt d L)) ^ p⁻¹ =
            C0 * ((weightMass wC (cubeBox d L)) ^ p⁻¹ / (volume.real (openBallAt d L)) ^ p⁻¹) *
              rj ^ (1 - ((d : ℝ) - 2) / 2) by ring]
        exact mul_le_mul (mul_le_mul_of_nonneg_left hM_ratio hC0_nn) hrj_gap
          (Real.rpow_nonneg hrj_pos.le _) (mul_nonneg hC0_nn (Real.rpow_nonneg (by positivity) _))
      have hrj_leJ : rj ≤ (2 : ℝ) ^ (J₀ + 1) :=
        hrj_le.trans (pow_le_pow_right₀ (by norm_num) (by omega))
      have hrj_gap_le1 : rj ^ (1 - ((d : ℝ) - 2) / 2) ≤ 1 := by
        rw [← hgap_eq]
        have hge1 : (1 : ℝ) ≤ rj := (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)).trans hrj_ge
        exact Real.rpow_le_one_of_one_le_of_nonpos hge1 hgap_neg.le
      have hterm2 :
          Cη * ((ballJacHigh d / ballJacLow d) * (d : ℝ) * ((k : ℝ) + 1) *
              (24 * Real.sqrt d * rj) * (2 * L) ^ (d - 1)) ^ p⁻¹ *
            rj ^ (1 - ((d : ℝ) - 2) / 2) / (volume.real (openBallAt d L)) ^ p⁻¹ ≤
          Cη * (((ballJacHigh d / ballJacLow d) * (d : ℝ) * ((k : ℝ) + 1) *
              (24 * Real.sqrt d * (2 : ℝ) ^ (J₀ + 1)) * (2 : ℝ) ^ (d - 1)) / cVol) ^ p⁻¹ *
            L ^ (-p⁻¹) := by
        have hvol_eq : volume.real (openBallAt d L) = L ^ d * cVol := ball_dilated_volume hL_pos
        have hnum_le :
            (ballJacHigh d / ballJacLow d) * (d : ℝ) * ((k : ℝ) + 1) *
                (24 * Real.sqrt d * rj) * (2 * L) ^ (d - 1) / volume.real (openBallAt d L) ≤
              ((ballJacHigh d / ballJacLow d) * (d : ℝ) * ((k : ℝ) + 1) *
                (24 * Real.sqrt d * (2 : ℝ) ^ (J₀ + 1)) * (2 : ℝ) ^ (d - 1) / cVol) * L⁻¹ := by
          rw [hvol_eq, mul_pow]
          have hLd : L ^ d = L ^ (d - 1) * L := by
            conv_lhs => rw [show d = (d - 1) + 1 by omega]
            rw [pow_succ]
          rw [hLd]
          have hLdm1 : L ^ (d - 1) ≠ 0 := pow_ne_zero _ hL_pos.ne'
          have hcancel :
              (ballJacHigh d / ballJacLow d) * (d : ℝ) * ((k : ℝ) + 1) *
                  (24 * Real.sqrt d * rj) * ((2 : ℝ) ^ (d - 1) * L ^ (d - 1)) /
                (L ^ (d - 1) * L * cVol) =
              ((ballJacHigh d / ballJacLow d) * (d : ℝ) * ((k : ℝ) + 1) *
                  (24 * Real.sqrt d * rj) * (2 : ℝ) ^ (d - 1) / cVol) * L⁻¹ := by
            field_simp [hLdm1, hL_pos.ne', hcVol_pos.ne']
          rw [hcancel]
          have := ballJacHigh_pos hd0
          have := ballJacLow_pos hd0
          gcongr
        have hrp_div :
            ((ballJacHigh d / ballJacLow d) * (d : ℝ) * ((k : ℝ) + 1) *
                (24 * Real.sqrt d * rj) * (2 * L) ^ (d - 1)) ^ p⁻¹ /
              (volume.real (openBallAt d L)) ^ p⁻¹ ≤
            (((ballJacHigh d / ballJacLow d) * (d : ℝ) * ((k : ℝ) + 1) *
                (24 * Real.sqrt d * (2 : ℝ) ^ (J₀ + 1)) * (2 : ℝ) ^ (d - 1)) / cVol) ^ p⁻¹ *
              L ^ (-p⁻¹) := by
          have := ballJacHigh_pos hd0
          have := ballJacLow_pos hd0
          rw [← Real.div_rpow (by positivity) hvol_pos.le]
          refine (Real.rpow_le_rpow (by positivity) hnum_le (inv_nonneg.mpr hp_pos.le)).trans_eq ?_
          rw [Real.mul_rpow (by positivity) (inv_nonneg.mpr hL_pos.le),
            Real.inv_rpow hL_pos.le, ← Real.rpow_neg hL_pos.le]
        calc
          Cη * ((ballJacHigh d / ballJacLow d) * (d : ℝ) * ((k : ℝ) + 1) *
                (24 * Real.sqrt d * rj) * (2 * L) ^ (d - 1)) ^ p⁻¹ *
              rj ^ (1 - ((d : ℝ) - 2) / 2) / (volume.real (openBallAt d L)) ^ p⁻¹
              = Cη * (((ballJacHigh d / ballJacLow d) * (d : ℝ) * ((k : ℝ) + 1) *
                  (24 * Real.sqrt d * rj) * (2 * L) ^ (d - 1)) ^ p⁻¹ /
                (volume.real (openBallAt d L)) ^ p⁻¹) * rj ^ (1 - ((d : ℝ) - 2) / 2) := by ring
          _ ≤ Cη * ((((ballJacHigh d / ballJacLow d) * (d : ℝ) * ((k : ℝ) + 1) *
                  (24 * Real.sqrt d * (2 : ℝ) ^ (J₀ + 1)) * (2 : ℝ) ^ (d - 1)) / cVol) ^ p⁻¹ *
                L ^ (-p⁻¹)) * 1 := by
                have := ballJacHigh_pos hd0
                have := ballJacLow_pos hd0
                exact mul_le_mul (mul_le_mul_of_nonneg_left hrp_div hCη_nn) hrj_gap_le1
                  (Real.rpow_nonneg hrj_pos.le _)
                  (mul_nonneg hCη_nn (mul_nonneg (Real.rpow_nonneg (by positivity) _)
                    (Real.rpow_nonneg hL_pos.le _)))
          _ = Cη * (((ballJacHigh d / ballJacLow d) * (d : ℝ) * ((k : ℝ) + 1) *
                (24 * Real.sqrt d * (2 : ℝ) ^ (J₀ + 1)) * (2 : ℝ) ^ (d - 1)) / cVol) ^ p⁻¹ *
              L ^ (-p⁻¹) := by ring
      linarith
    · have hgl := weighted_dyadic_step hd3 hp (mul_pos hη0 (ballJacLow_pos hd0)) hKη_ge1
        (show 0 < 2 * L by positivity) (genBp_nonneg hd3 p hη0) (genBtail_nonneg hd3 p hη0) hj
        (measurable_collarPullWeight d k η L)
        (fun x _ => (collarPullWeight_bounds hd0 hη0 hη1 x).1)
        (fun x _ => by
          rw [show Kη * (η * ballJacLow d) = ballJacHigh d by
            dsimp only [Kη, K₀]; field_simp [hη0.ne', (ballJacLow_pos hd0).ne']]
          exact (collarPullWeight_bounds hd0 hη0 hη1 x).2)
        hD
      have hdiv := div_le_div_of_nonneg_right hgl hdiv_pos.le
      rw [add_div] at hdiv
      have hterm : Cη * (weightMass wC (cubeBox d L)) ^ p⁻¹ * rj ^ (1 - ((d : ℝ) - 2) / 2) /
            (volume.real (openBallAt d L)) ^ p⁻¹ ≤
          Cη * (2 * η) ^ p⁻¹ * ((2 : ℝ) ^ j) ^ gap d p := by
        rw [show Cη * (weightMass wC (cubeBox d L)) ^ p⁻¹ * rj ^ (1 - ((d : ℝ) - 2) / 2) /
            (volume.real (openBallAt d L)) ^ p⁻¹ =
            Cη * ((weightMass wC (cubeBox d L)) ^ p⁻¹ / (volume.real (openBallAt d L)) ^ p⁻¹) *
              rj ^ (1 - ((d : ℝ) - 2) / 2) by ring]
        exact mul_le_mul (mul_le_mul_of_nonneg_left hM_ratio hCη_nn) hrj_gap
          (Real.rpow_nonneg hrj_pos.le _) (mul_nonneg hCη_nn (Real.rpow_nonneg (by positivity) _))
      exact hdiv.trans (add_le_add le_rfl hterm)
  -- Telescope from `0` to `N`
  have htele : ∀ l ≤ N,
      Lvl l ≤ Lvl 0 +
        ∑ j ∈ Finset.range l,
          if j < J₀ then
            C0 * (2 * η) ^ p⁻¹ * ((2 : ℝ) ^ j) ^ gap d p +
              Cη * (((ballJacHigh d / ballJacLow d) * (d : ℝ) * ((k : ℝ) + 1) *
                (24 * Real.sqrt d * (2 : ℝ) ^ (J₀ + 1)) * (2 : ℝ) ^ (d - 1)) / cVol) ^ p⁻¹ *
              L ^ (-p⁻¹)
          else
            Cη * (2 * η) ^ p⁻¹ * ((2 : ℝ) ^ j) ^ gap d p := by
    intro l hl
    induction l with
    | zero => simp
    | succ l ih =>
      rw [Finset.sum_range_succ]
      have h1 := ih (Nat.le_of_succ_le hl)
      have h2 := hstep_all l hl
      linarith
  have hN_tele := htele N le_rfl
  -- Bound the 3 sums in `hN_tele`
  set B_if : ℝ := Cη * (((ballJacHigh d / ballJacLow d) * (d : ℝ) * ((k : ℝ) + 1) *
      (24 * Real.sqrt d * (2 : ℝ) ^ (J₀ + 1)) * (2 : ℝ) ^ (d - 1)) / cVol) ^ p⁻¹ * L ^ (-p⁻¹)
  have hB_if_nn : 0 ≤ B_if := by
    have := ballJacHigh_pos hd0
    have := ballJacLow_pos hd0
    exact mul_nonneg (mul_nonneg hCη_nn (Real.rpow_nonneg (by positivity) _))
      (Real.rpow_nonneg hL_pos.le _)
  have hsum_split :
      (∑ j ∈ Finset.range N,
          if j < J₀ then
            C0 * (2 * η) ^ p⁻¹ * ((2 : ℝ) ^ j) ^ gap d p + B_if
          else
            Cη * (2 * η) ^ p⁻¹ * ((2 : ℝ) ^ j) ^ gap d p) ≤
        C0 * (2 * η) ^ p⁻¹ * scaleSum d p + (J₀ : ℝ) * B_if +
          Cη * (2 * η) ^ p⁻¹ * ∑' j : ℕ, ((2 : ℝ) ^ (j + J₀)) ^ gap d p := by
    have hsplit := (Finset.sum_filter_add_sum_filter_not (Finset.range N) (fun j => j < J₀)
      (fun j => if j < J₀ then C0 * (2 * η) ^ p⁻¹ * ((2 : ℝ) ^ j) ^ gap d p + B_if
        else Cη * (2 * η) ^ p⁻¹ * ((2 : ℝ) ^ j) ^ gap d p)).symm
    rw [hsplit]
    have hpart1 :
        ∑ j ∈ (Finset.range N).filter (fun j => j < J₀),
            (if j < J₀ then C0 * (2 * η) ^ p⁻¹ * ((2 : ℝ) ^ j) ^ gap d p + B_if
              else Cη * (2 * η) ^ p⁻¹ * ((2 : ℝ) ^ j) ^ gap d p) ≤
          C0 * (2 * η) ^ p⁻¹ * scaleSum d p + (J₀ : ℝ) * B_if := by
      have hcongr :
          ∑ j ∈ (Finset.range N).filter (fun j => j < J₀),
              (if j < J₀ then C0 * (2 * η) ^ p⁻¹ * ((2 : ℝ) ^ j) ^ gap d p + B_if
                else Cη * (2 * η) ^ p⁻¹ * ((2 : ℝ) ^ j) ^ gap d p) =
            (∑ j ∈ (Finset.range N).filter (fun j => j < J₀),
                C0 * (2 * η) ^ p⁻¹ * ((2 : ℝ) ^ j) ^ gap d p) +
              ∑ _j ∈ (Finset.range N).filter (fun j => j < J₀), B_if := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j hj => by rw [if_pos (Finset.mem_filter.mp hj).2]
      rw [hcongr]
      refine add_le_add ?_ ?_
      · rw [← Finset.mul_sum]
        refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hC0_nn (Real.rpow_nonneg (by positivity) _))
        exact hsum_dyad.sum_le_tsum _ fun j _ => Real.rpow_nonneg (by positivity) _
      · rw [Finset.sum_const, nsmul_eq_mul]
        have hcard : ((Finset.range N).filter (fun j => j < J₀)).card ≤ J₀ := by
          have hsub : (Finset.range N).filter (fun j => j < J₀) ⊆ Finset.range J₀ := by
            intro j hj
            exact Finset.mem_range.mpr (Finset.mem_filter.mp hj).2
          exact (Finset.card_le_card hsub).trans (by simp)
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hB_if_nn
    have hpart2 :
        ∑ j ∈ (Finset.range N).filter (fun j => ¬ j < J₀),
            (if j < J₀ then C0 * (2 * η) ^ p⁻¹ * ((2 : ℝ) ^ j) ^ gap d p + B_if
              else Cη * (2 * η) ^ p⁻¹ * ((2 : ℝ) ^ j) ^ gap d p) ≤
          Cη * (2 * η) ^ p⁻¹ * ∑' j : ℕ, ((2 : ℝ) ^ (j + J₀)) ^ gap d p := by
      have hcongr :
          ∑ j ∈ (Finset.range N).filter (fun j => ¬ j < J₀),
              (if j < J₀ then C0 * (2 * η) ^ p⁻¹ * ((2 : ℝ) ^ j) ^ gap d p + B_if
                else Cη * (2 * η) ^ p⁻¹ * ((2 : ℝ) ^ j) ^ gap d p) =
            Cη * (2 * η) ^ p⁻¹ *
              ∑ j ∈ (Finset.range N).filter (fun j => ¬ j < J₀), ((2 : ℝ) ^ j) ^ gap d p := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j hj => by rw [if_neg (Finset.mem_filter.mp hj).2]
      rw [hcongr]
      refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hCη_nn (Real.rpow_nonneg (by positivity) _))
      let Sshift : Finset ℕ := ((Finset.range N).filter (fun j => ¬ j < J₀)).image (fun j => j - J₀)
      have hsum_eq :
          ∑ j ∈ (Finset.range N).filter (fun j => ¬ j < J₀), ((2 : ℝ) ^ j) ^ gap d p =
            ∑ m ∈ Sshift, ((2 : ℝ) ^ (m + J₀)) ^ gap d p := by
        symm
        refine Finset.sum_image (f := fun m => ((2 : ℝ) ^ (m + J₀)) ^ gap d p)
          (g := fun j => j - J₀) ?_ |>.trans (Finset.sum_congr rfl fun j hj => ?_)
        · intro a ha b hb hab
          dsimp only at hab
          have ha' : J₀ ≤ a := not_lt.mp (Finset.mem_filter.mp ha).2
          have hb' : J₀ ≤ b := not_lt.mp (Finset.mem_filter.mp hb).2
          omega
        · have hj' : J₀ ≤ j := not_lt.mp (Finset.mem_filter.mp hj).2
          rw [Nat.sub_add_cancel hj']
      rw [hsum_eq]
      have hsumm_shift : Summable (fun m : ℕ => ((2 : ℝ) ^ (m + J₀)) ^ gap d p) := by
        simpa only [add_comm] using (summable_nat_add_iff J₀).mpr hsum_dyad
      exact hsumm_shift.sum_le_tsum Sshift fun m _ => Real.rpow_nonneg (by positivity) _
    linarith
  -- Step C: Connect `Lvl N` back to `openBallAt d L` via `BallCubePullback.weightedCost_openBall_le_cubeBox`
  have hLvl0_le : Lvl 0 ≤ 2 * Real.sqrt d * (2 * η) ^ p⁻¹ := by
    rw [hLvl_eq 0]
    have h1 := div_le_div_of_nonneg_right hlevel0_le hdiv_pos.le
    rw [mul_div_assoc] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left hM_ratio (by positivity))
  have hLvlN_eq :
      Lvl N = ((∫ ω, weightedCost p euclid (cubeBox d L) wC (ηC ω) ∂P) /
        volume.real (openBallAt d L)) ^ p⁻¹ := by
    dsimp only [Lvl, levelWeightedCost]
    rw [Nat.sub_self, pow_zero]
    have huniq : (Finset.univ : Finset (Fin d → Fin 1)) = {fun _ => 0} := by
      ext i; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      funext idx; exact Fin.eq_zero (i idx)
    rw [huniq, Finset.sum_singleton, boxSub_one_eq (fun _ => -L) (2 * L) (fun _ => 0)]
    rfl
  have hball_le_cube :
      ((∫ ω, weightedCost p euclid (openBallAt d L) wL
          ((ζ ω).withDensity (fun y => ENNReal.ofReal (wL y))) ∂P) /
        volume.real (openBallAt d L)) ^ p⁻¹ ≤ 3 * Lvl N := by
    have hint_ball := integrable_ball_collar_weightedCost hd3 hp hη0 hη1 hS hn (k := k)
    have hint_cube : Integrable (fun ω => weightedCost p euclid (cubeBox d L) wC (ηC ω)) P := by
      have hpos : 0 < η * ballJacLow d := mul_pos hη0 (ballJacLow_pos hd0)
      have hM_pos_all : ∀ l ≤ N, ∀ idx : Fin d → Fin (2 ^ (N - l)),
          0 < weightMass wC (boxSub (fun _ => -L) (2 * L) (2 ^ (N - l)) idx) := fun l _ idx =>
        (weightMass_box_bounds (div_pos (by positivity) (by positivity)) hpos
          (measurable_collarPullWeight d k η L)
          (fun x _ => (collarPullWeight_bounds hd0 hη0 hη1 x).1)
          (fun x _ => by
            rw [show Kη * (η * ballJacLow d) = ballJacHigh d by
              dsimp only [Kη, K₀]; field_simp [hη0.ne', (ballJacLow_pos hd0).ne']]
            exact (collarPullWeight_bounds hd0 hη0 hη1 x).2)).2.2.2
      have hK_cpt : IsCompact (closedCubeAt (fun _ : Fin d => -L) (2 * L)) :=
        isCompact_univ_pi fun _ => isCompact_Icc
      have hS_sub_K : cubeBox d L ⊆ closedCubeAt (fun _ : Fin d => -L) (2 * L) :=
        fun x hx idx _ => by
          have hxi := mem_box.mp hx idx
          exact ⟨hxi.1, hxi.2.le⟩
      obtain ⟨hν_pos, hν_top⟩ := withDensity_box_pos_ne_top (c := fun _ => -L) (r := 2 * L)
        (by positivity) hpos (measurable_collarPullWeight d k η L)
        (fun x _ => (collarPullWeight_bounds hd0 hη0 hη1 x).1)
        (fun x _ => by
          rw [show Kη * (η * ballJacLow d) = ballJacHigh d by
            dsimp only [Kη, K₀]; field_simp [hη0.ne', (ballJacLow_pos hd0).ne']]
          exact (collarPullWeight_bounds hd0 hη0 hη1 x).2)
      have hmass_cube : Integrable (fun ω => (ηC ω (cubeBox d L)).toReal) P := by
        have h1 := integrable_mass_of_dyadicRatio hp hM_pos_all hD N le_rfl (fun _ => 0)
        have hbox1 : boxSub (fun _ : Fin d => -L) (2 * L) (2 ^ (N - N)) (fun _ => 0) =
            cubeBox d L := by
          ext x
          simp [boxSub, boxSubCorner, cubeBox, mem_box]
        rw [hbox1] at h1
        exact h1
      exact integrable_weightedCost_of_mass hK_cpt (measurableSet_cubeBox d L) hS_sub_K hp_pos
        euclid_continuous_pair euclid_nonneg_pair hν_pos hν_top hD.aemeas hD.fin hmass_cube
    have hpt_pull : ∀ ω, weightedCost p euclid (openBallAt d L) wL
        ((ζ ω).withDensity (fun y => ENNReal.ofReal (wL y))) ≤
        3 ^ p * weightedCost p euclid (cubeBox d L) wC (ηC ω) := fun ω => by
      have hpull := weightedCost_openBall_le_cubeBox hd0 hp_pos.le hL_pos
        (measurable_collarWeight d k η L) (collarWeight_nonneg hη0 hη1)
        ((ζ ω).withDensity (fun y => ENNReal.ofReal (wL y)))
      have hrest_eq : ((ζ ω).withDensity (fun y => ENNReal.ofReal (wL y))).restrict (openBallAt d L) =
          ((ζ ω).restrict (openBallAt d L)).withDensity (fun y => ENNReal.ofReal (wL y)) :=
        restrict_withDensity (measurableSet_openBallAt d L) _
      rwa [hrest_eq] at hpull
    have hint_le :
        ∫ ω, weightedCost p euclid (openBallAt d L) wL
            ((ζ ω).withDensity (fun y => ENNReal.ofReal (wL y))) ∂P ≤
          3 ^ p * ∫ ω, weightedCost p euclid (cubeBox d L) wC (ηC ω) ∂P := by
      rw [← integral_const_mul]
      exact integral_mono hint_ball (hint_cube.const_mul _) hpt_pull
    have hdiv_le := div_le_div_of_nonneg_right hint_le hvol_pos.le
    rw [mul_div_assoc] at hdiv_le
    have hlhs_nn : 0 ≤ (∫ ω, weightedCost p euclid (openBallAt d L) wL
        ((ζ ω).withDensity (fun y => ENNReal.ofReal (wL y))) ∂P) / volume.real (openBallAt d L) :=
      div_nonneg (integral_nonneg fun _ => weightedCost_nonneg p euclid_nonneg_pair _ _ _) hvol_pos.le
    have hcube_nn : 0 ≤ (∫ ω, weightedCost p euclid (cubeBox d L) wC (ηC ω) ∂P) /
        volume.real (openBallAt d L) :=
      div_nonneg (integral_nonneg fun _ => weightedCost_nonneg p euclid_nonneg_pair _ _ _) hvol_pos.le
    rw [hLvlN_eq]
    refine (Real.rpow_le_rpow hlhs_nn hdiv_le (inv_nonneg.mpr hp_pos.le)).trans_eq ?_
    rw [Real.mul_rpow (Real.rpow_nonneg (by norm_num) p) hcube_nn,
      Real.rpow_rpow_inv (by norm_num) hp_pos.ne']
  -- Combine all three pieces (`≤ ε / 2 + ε / 4 + ε / 4 = ε`)
  have hif_eq : 3 * ((J₀ : ℝ) * B_if) = Cif * L ^ (-p⁻¹) := by
    dsimp only [B_if, Cif]; ring
  have hfinal : 3 * Lvl N ≤
      Cbase * (2 * η) ^ p⁻¹ + Cif * L ^ (-p⁻¹) +
        3 * Cη * (2 * η) ^ p⁻¹ * ∑' j : ℕ, ((2 : ℝ) ^ (j + J₀)) ^ gap d p := by
    have hcomb : Lvl N ≤
        2 * Real.sqrt d * (2 * η) ^ p⁻¹ + C0 * (2 * η) ^ p⁻¹ * scaleSum d p +
          (J₀ : ℝ) * B_if +
          Cη * (2 * η) ^ p⁻¹ * ∑' j : ℕ, ((2 : ℝ) ^ (j + J₀)) ^ gap d p := by
      linarith [hN_tele, hsum_split, hLvl0_le]
    have hmul3 : 3 * Lvl N ≤
        3 * (2 * Real.sqrt d + C0 * scaleSum d p) * (2 * η) ^ p⁻¹ + 3 * ((J₀ : ℝ) * B_if) +
          3 * Cη * (2 * η) ^ p⁻¹ * ∑' j : ℕ, ((2 : ℝ) ^ (j + J₀)) ^ gap d p := by
      linarith
    rw [hif_eq] at hmul3
    exact hmul3
  have h1 : Cbase * (2 * η) ^ p⁻¹ ≤ ε / 2 := hη_bound
  have h2 : Cif * L ^ (-p⁻¹) ≤ ε / 4 := le_of_lt hLsmall
  have h3 : 3 * Cη * (2 * η) ^ p⁻¹ * ∑' j : ℕ, ((2 : ℝ) ^ (j + J₀)) ^ gap d p ≤ ε / 4 :=
    le_of_lt hJ₀
  linarith [hball_le_cube, hfinal, h1, h2, h3]

end InterfaceTruncation

end

end SharpTorus
