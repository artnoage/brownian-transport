module

public import Torus.OrbitLaw
public import Torus.Variance
public import Torus.SampleEdges
public import Torus.Compat

@[expose] public section

/-!
# Finite ball window and cell second moments

Routes ranked before formalizing the ball analogue of `OrbitLaw`:

1. **Finite restriction of the blown-up ball occupation (adopted).**  Define
   the window exactly as in `OrbitLaw`, using the measurable representative of
   `ballOccupation`; `ballWindow_apply` removes the restriction almost surely on
   measurable subsets of the open ball.  For a cell box, intersect the box with
   the open ball and apply `ball_blowUp_variance_le` to that intersection,
   bounding its uncentered second moment by `2` times the centered variance
   plus `2` times the squared mean.  The constants are independent of `n` and
   the cell.
2. **Apply the variance estimate to the whole cell box after scaling.**  This
   would require the box to lie inside the open ball, which fails for cells
   crossing the ball boundary; intersection is needed.
3. **Use `singleOccupation_second_moment_le` before blowing up.**  Equivalent,
   but introduces an extra scaling conversion.
-/

namespace SharpTorus
open MeasureTheory ProbabilityTheory Filter OMA.S_arxiv_2307_10325
open scoped ENNReal Topology
noncomputable section

variable {d n : ℕ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  {W : Motion d Ω} {Y : ℕ → Ω → Vec d}

def ballWindow (h : BrownianSample P W Y (ballInitial d)) (n : ℕ) (ω : Ω) :
    Measure (Vec d) :=
  finiteRestriction (openBallAt d (ballLength d n)) (blowUp (ballLength d n)
    ((brownianSample_aemeasurable_ballOccupation h n).mk
      (ballOccupation W Y n) ω))

theorem measurable_ballWindow (h : BrownianSample P W Y (ballInitial d)) (n : ℕ) :
    Measurable (ballWindow h n) :=
  (finiteRestriction_measurable (measurableSet_openBallAt d (ballLength d n))).comp
    ((measurable_blowUp (ballLength d n)).comp
      (brownianSample_aemeasurable_ballOccupation h n).measurable_mk)

instance ballWindow_finite (h : BrownianSample P W Y (ballInitial d)) (n : ℕ) (ω : Ω) :
    IsFiniteMeasure (ballWindow h n ω) := finiteRestriction_finite _ _

lemma ballLength_pos (hd : 3 ≤ d) (hn : 0 < n) : 0 < ballLength d n := by
  unfold ballLength
  exact Real.rpow_pos_of_pos (div_pos (by positivity) (capacity_pos hd)) _

theorem ballWindow_apply (hd : 3 ≤ d) (h : BrownianSample P W Y (ballInitial d)) (hn : 0 < n)
    {A : Set (Vec d)} (ha : MeasurableSet A) (hs : A ⊆ openBallAt d (ballLength d n)) :
    ∀ᵐ ω ∂P, ballWindow h n ω A =
      blowUp (ballLength d n) (ballOccupation W Y n ω) A := by
  let L : ℝ := ballLength d n
  have hL : 0 < L := ballLength_pos hd hn
  have hpre : (fun x : Vec d => L • x) ⁻¹' openBallAt d L = unitBall d := by
    ext x
    change euclideanNorm (L • x) < L ↔ euclideanNorm x < 1
    rw [euclideanNorm_smul_pos hL, mul_lt_iff_lt_one_right hL]
  have hfin : ∀ᵐ ω ∂P,
      blowUp L (ballOccupation W Y n ω) (openBallAt d L) ≠ ⊤ := by
    filter_upwards [ae_ballOccupation_unitBall_ne_top hd h n] with ω hω
    rw [blowUp_apply_eq L _ (measurableSet_openBallAt d L), hpre]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hω
  have hae := (brownianSample_aemeasurable_ballOccupation h n).ae_eq_mk
  filter_upwards [hfin, hae] with ω hfinω he
  rw [ballWindow, ← he, finiteRestriction, if_neg hfinω, Measure.restrict_apply ha,
    Set.inter_eq_self_of_subset_left hs]

def ballField (h : BrownianSample P W Y (ballInitial d)) (n : ℕ) :=
  encodeField ∘ ballWindow h n

theorem measurable_ballField (h : BrownianSample P W Y (ballInitial d)) (n : ℕ) :
    Measurable (ballField h n) := measurable_encodeField.comp (measurable_ballWindow h n)

lemma ballWindow_ae_eq_restrict_on_ball (hd : 3 ≤ d)
    (h : BrownianSample P W Y (ballInitial d)) (hn : 0 < n) :
    ∀ᵐ ω ∂P, ballWindow h n ω =
      (blowUp (ballLength d n) (ballOccupation W Y n ω)).restrict
        (openBallAt d (ballLength d n)) := by
  let L : ℝ := ballLength d n
  have hL : 0 < L := ballLength_pos hd hn
  have hpre : (fun x : Vec d => L • x) ⁻¹' openBallAt d L = unitBall d := by
    ext x
    change euclideanNorm (L • x) < L ↔ euclideanNorm x < 1
    rw [euclideanNorm_smul_pos hL, mul_lt_iff_lt_one_right hL]
  have hfin : ∀ᵐ ω ∂P,
      blowUp L (ballOccupation W Y n ω) (openBallAt d L) ≠ ⊤ := by
    filter_upwards [ae_ballOccupation_unitBall_ne_top hd h n] with ω hω
    rw [blowUp_apply_eq L _ (measurableSet_openBallAt d L), hpre]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hω
  have hae := (brownianSample_aemeasurable_ballOccupation h n).ae_eq_mk
  filter_upwards [hfin, hae] with ω hfinω he
  rw [ballWindow, ← he, finiteRestriction, if_neg hfinω]

lemma ballWindow_apply_cell (hd : 3 ≤ d) (h : BrownianSample P W Y (ballInitial d))
    (hn : 0 < n) (i : Grid d) :
    ∀ᵐ ω ∂P,
      ballWindow h n ω (box (embedCell i) 1) =
        blowUp (ballLength d n) (ballOccupation W Y n ω)
          (box (embedCell i) 1 ∩ openBallAt d (ballLength d n)) := by
  filter_upwards [ballWindow_ae_eq_restrict_on_ball hd h hn] with ω hω
  rw [hω, Measure.restrict_apply (box_measurable (embedCell i) 1)]


lemma ballWindow_lintegral_cell_sq_le (hd : 3 ≤ d)
    (h : BrownianSample P W Y (ballInitial d)) (hn : 0 < n) (i : Grid d) :
    ∫⁻ ω, ballWindow h n ω (box (embedCell i) 1) ^ 2 ∂P ≤
      ENNReal.ofReal (2 * ballVarConst d 1 + 2) := by
  have : IsProbabilityMeasure P := brownianSample_isProbabilityMeasure h
  let L : ℝ := ballLength d n
  let A : Set (Vec d) := box (embedCell i) 1 ∩ openBallAt d L
  have hL : 0 < L := ballLength_pos hd hn
  have hAmeas : MeasurableSet A :=
    (box_measurable (embedCell i) 1).inter (measurableSet_openBallAt d L)
  have hAsub : A ⊆ openBallAt d L := Set.inter_subset_right
  have hvolA_one : volume A ≤ ENNReal.ofReal (1 * (1 : ℝ) ^ d) := by
    have hbox : volume (box (embedCell i) 1) ≤ ENNReal.ofReal (1 * (1 : ℝ) ^ d) := by
      rw [box_volume, one_mul, one_pow]
      simp
    exact (measure_mono Set.inter_subset_left).trans hbox
  have hvar := ball_blowUp_variance_le hd h hn hAmeas hAsub zero_le_one zero_lt_one hvolA_one
  have hcent_int : Integrable (fun ω =>
      ((blowUp L (ballOccupation W Y n ω) A).toReal - volume.real A) ^ 2) P := by
    simpa [L, ballLength] using hvar.1
  have hcent_le : ∫ ω, ((blowUp L (ballOccupation W Y n ω) A).toReal -
      volume.real A) ^ 2 ∂P ≤ ballVarConst d 1 := by
    have h : ∫ ω, ((blowUp L (ballOccupation W Y n ω) A).toReal -
        volume.real A) ^ 2 ∂P ≤ ballVarConst d 1 * volume.real A := by
      simpa [L, ballLength, one_pow, mul_one] using hvar.2
    refine h.trans ?_
    have hb : 0 ≤ ballVarConst d 1 := (ballVarConst_pos hd zero_le_one).le
    have hvolreal_le1 : volume.real A ≤ 1 := by
      have h0 := hvolA_one
      rw [one_mul, one_pow, ENNReal.ofReal_one] at h0
      rw [measureReal_def]
      exact ENNReal.toReal_mono ENNReal.one_ne_top h0
    exact mul_le_of_le_one_right hb hvolreal_le1
  have hvolreal_nn : 0 ≤ volume.real A := measureReal_nonneg
  have hvolreal_le1 : volume.real A ≤ 1 := by
    have h0 := hvolA_one
    rw [one_mul, one_pow, ENNReal.ofReal_one] at h0
    rw [measureReal_def]
    exact ENNReal.toReal_mono ENNReal.one_ne_top h0
  have hfin_blow : ∀ᵐ ω ∂P,
      blowUp L (ballOccupation W Y n ω) A ≠ ⊤ := by
    have hpreA : (fun x : Vec d => L • x) ⁻¹' A ⊆ unitBall d :=
      preimage_smul_subset_unitBall hL hAsub
    have hBmeas : MeasurableSet ((fun x : Vec d => L • x) ⁻¹' A) :=
      hAmeas.preimage (measurable_const_smul L)
    have hBvol : volume ((fun x : Vec d => L • x) ⁻¹' A) ≠ ⊤ :=
      ne_top_of_le_ne_top (volume_unitBall_ne_top d) (measure_mono hpreA)
    filter_upwards [ae_ballOccupation_apply_ne_top hd h n hBmeas hBvol] with ω hω
    rw [blowUp_apply_eq L _ hAmeas]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hω
  have hg_int : Integrable (fun ω =>
      2 * ((blowUp L (ballOccupation W Y n ω) A).toReal - volume.real A) ^ 2 +
        2 * (volume.real A) ^ 2) P :=
    (hcent_int.const_mul 2).add (integrable_const _)
  have hpt : ∀ᵐ ω ∂P,
      (blowUp L (ballOccupation W Y n ω) A) ^ 2 ≤
        ENNReal.ofReal (2 * ((blowUp L (ballOccupation W Y n ω) A).toReal -
          volume.real A) ^ 2 + 2 * (volume.real A) ^ 2) := by
    filter_upwards [hfin_blow] with ω hω
    refine (show (blowUp L (ballOccupation W Y n ω) A) ^ 2 =
      ENNReal.ofReal (((blowUp L (ballOccupation W Y n ω) A).toReal) ^ 2) from ?_).trans_le
      (ENNReal.ofReal_le_ofReal ?_)
    · rw [ENNReal.ofReal_pow ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hω]
    · nlinarith [sq_nonneg ((blowUp L (ballOccupation W Y n ω) A).toReal -
        2 * volume.real A)]
  have hlin_le : ∫⁻ ω, (blowUp L (ballOccupation W Y n ω) A) ^ 2 ∂P ≤
      ENNReal.ofReal (2 * ballVarConst d 1 + 2) := by
    have hstep1 : ∫⁻ ω, (blowUp L (ballOccupation W Y n ω) A) ^ 2 ∂P ≤
        ENNReal.ofReal (∫ ω,
          2 * ((blowUp L (ballOccupation W Y n ω) A).toReal - volume.real A) ^ 2 +
            2 * (volume.real A) ^ 2 ∂P) := by
      calc
        ∫⁻ ω, (blowUp L (ballOccupation W Y n ω) A) ^ 2 ∂P
            ≤ ∫⁻ ω, ENNReal.ofReal
                (2 * ((blowUp L (ballOccupation W Y n ω) A).toReal -
                  volume.real A) ^ 2 + 2 * (volume.real A) ^ 2) ∂P :=
              lintegral_mono_ae hpt
        _ = ENNReal.ofReal (∫ ω,
              2 * ((blowUp L (ballOccupation W Y n ω) A).toReal -
                volume.real A) ^ 2 + 2 * (volume.real A) ^ 2 ∂P) :=
              (ofReal_integral_eq_lintegral_ofReal hg_int
                (.of_forall fun _ => by positivity)).symm
    refine hstep1.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [integral_add (hcent_int.const_mul 2) (integrable_const _), integral_const_mul]
    have hconst : ∫ _ω : Ω, (2 * (volume.real A) ^ 2) ∂P =
        2 * (volume.real A) ^ 2 := by simp
    rw [hconst]
    have h2 := mul_le_mul_of_nonneg_left hcent_le (by norm_num : (0:ℝ) ≤ 2)
    have hv2 : (volume.real A) ^ 2 ≤ 1 := by
      have hprod : 0 ≤ volume.real A * (1 - volume.real A) :=
        mul_nonneg hvolreal_nn (sub_nonneg.mpr hvolreal_le1)
      nlinarith
    nlinarith
  have hcell_ae := ballWindow_apply_cell hd h hn i
  calc
    ∫⁻ ω, ballWindow h n ω (box (embedCell i) 1) ^ 2 ∂P
        = ∫⁻ ω, (blowUp L (ballOccupation W Y n ω) A) ^ 2 ∂P := by
          apply lintegral_congr_ae
          filter_upwards [hcell_ae] with ω hω
          rw [show A = box (embedCell i) 1 ∩ openBallAt d (ballLength d n) from rfl, hω]
    _ ≤ ENNReal.ofReal (2 * ballVarConst d 1 + 2) := hlin_le


theorem exists_ballWindow_lintegral_sq_le (hd : 3 ≤ d)
    (h : BrownianSample P W Y (ballInitial d)) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ n : ℕ, 0 < n → ∀ i : Grid d,
      ∫⁻ ω, ballWindow h n ω (box (embedCell i) 1) ^ 2 ∂P ≤ C := by
  refine ⟨ENNReal.ofReal (2 * ballVarConst d 1 + 2), ENNReal.ofReal_ne_top, ?_⟩
  intro n hn i
  exact ballWindow_lintegral_cell_sq_le hd h hn i

lemma ballOccupation_normalized_abs_integral_le (hd : 3 ≤ d)
    (h : BrownianSample P W Y (ballInitial d)) {n : ℕ} (hn : 0 < n) :
    ∫ ω, |(ballOccupation W Y n ω (unitBall d)).toReal / ballMass d n - 1| ∂P ≤
      Real.sqrt (ballVarConst d (volume (unitBall d)).toReal / ballMass d n) := by
  have : IsProbabilityMeasure P := brownianSample_isProbabilityMeasure h
  let V : ℝ := (volume (unitBall d)).toReal
  have hVpos : 0 < V := by
    dsimp [V]
    exact ENNReal.toReal_pos (volume_unitBall_pos d).ne' (volume_unitBall_ne_top d)
  have hC : 0 ≤ V := hVpos.le
  have hvol : volume (unitBall d) ≤ ENNReal.ofReal (V * (1 : ℝ) ^ d) := by
    dsimp [V]
    rw [one_pow, mul_one, ENNReal.ofReal_toReal (volume_unitBall_ne_top d)]
  let M : ℝ := ballMass d n
  have hMpos : 0 < M := by
    dsimp [M, ballMass]
    exact mul_pos (div_pos (by positivity) (capacity_pos hd)) hVpos
  have hvar := ballOccupation_variance_le hd h n (measurableSet_unitBall d) subset_rfl
    hC zero_lt_one hvol
  have hcent_int : Integrable (fun ω =>
      ((ballOccupation W Y n ω (unitBall d)).toReal - M) ^ 2) P := by
    simpa [M, ballMass, V, one_pow, mul_one] using hvar.1
  have hcent_bound : ∫ ω,
      ((ballOccupation W Y n ω (unitBall d)).toReal - M) ^ 2 ∂P ≤
        ballVarConst d V * M := by
    simpa [M, ballMass, V, one_pow, mul_one] using hvar.2
  let X : Ω → ℝ := fun ω =>
    (ballOccupation W Y n ω (unitBall d)).toReal / M - 1
  have hZmeas : AEMeasurable (fun ω =>
      (ballOccupation W Y n ω (unitBall d)).toReal) P :=
    ENNReal.measurable_toReal.comp_aemeasurable
      ((Measure.measurable_coe (measurableSet_unitBall d)).comp_aemeasurable
        (brownianSample_aemeasurable_ballOccupation h n))
  have hXmeas : AEStronglyMeasurable X P := by
    dsimp [X, M]
    exact ((hZmeas.div_const _).sub aemeasurable_const).aestronglyMeasurable
  have hfun : (fun ω => (X ω) ^ 2) = fun ω =>
      (M ^ 2)⁻¹ * ((ballOccupation W Y n ω (unitBall d)).toReal - M) ^ 2 := by
    funext ω
    dsimp [X]
    field_simp [hMpos.ne']
  have hX2 : Integrable (fun ω => (X ω) ^ 2) P := by
    rw [hfun]
    exact hcent_int.const_mul _
  have hcs := integral_abs_le_sqrt_sq hXmeas hX2
  have hX2_bound : ∫ ω, (X ω) ^ 2 ∂P ≤ ballVarConst d V / M := by
    rw [hfun, integral_const_mul]
    calc
      (M ^ 2)⁻¹ * ∫ ω,
          ((ballOccupation W Y n ω (unitBall d)).toReal - M) ^ 2 ∂P
          ≤ (M ^ 2)⁻¹ * (ballVarConst d V * M) := by
            gcongr
      _ = ballVarConst d V / M := by
            field_simp [hMpos.ne']
  refine hcs.2.trans ?_
  exact (Real.sqrt_le_sqrt hX2_bound)

theorem ballOccupation_normalized_tendsto_L1 (hd : 3 ≤ d)
    (h : BrownianSample P W Y (ballInitial d)) :
    Tendsto (fun n : ℕ => ∫ ω,
      |(ballOccupation W Y n ω (unitBall d)).toReal / ballMass d n - 1| ∂P)
      atTop (𝓝 0) := by
  let V : ℝ := (volume (unitBall d)).toReal
  have hVpos : 0 < V := by
    dsimp [V]
    exact ENNReal.toReal_pos (volume_unitBall_pos d).ne' (volume_unitBall_ne_top d)
  have hcpos : 0 < V / ballCapacity d := div_pos hVpos (capacity_pos hd)
  have hM_tend : Tendsto (fun n : ℕ => ballMass d n) atTop atTop := by
    have hnat : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    have hmul := hnat.atTop_mul_const' hcpos
    refine hmul.congr' ?_
    filter_upwards with n
    dsimp [ballMass, V]
    ring
  have hlimit : Tendsto (fun n : ℕ => Real.sqrt (ballVarConst d V / ballMass d n))
      atTop (𝓝 0) := by
    have hinv : Tendsto (fun n : ℕ => ballVarConst d V / ballMass d n) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hM_tend
    have hs := (Real.continuous_sqrt.tendsto (0 : ℝ)).comp hinv
    simpa [Function.comp_def] using hs
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (g := fun _ : ℕ => (0 : ℝ))
    (h := fun n : ℕ => Real.sqrt (ballVarConst d V / ballMass d n))
    tendsto_const_nhds hlimit ?_ ?_
  · filter_upwards with n
    exact integral_nonneg fun ω => abs_nonneg _
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    dsimp [V]
    exact ballOccupation_normalized_abs_integral_le hd h hn

end
end SharpTorus
