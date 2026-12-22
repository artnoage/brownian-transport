module

public import Torus.BallTag
public import Torus.RootFits
public import Torus.CellAverage
public import Torus.Compat

@[expose] public section

namespace SharpTorus

open Filter MeasureTheory ProbabilityTheory OMA.S_arxiv_2307_10325
open scoped NNReal ENNReal BigOperators Topology BoundedContinuousFunction

noncomputable section

variable {d : ℕ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  {W : Motion d Ω} {Y : ℕ → Ω → Vec d}

lemma ballMass_pos (hd : 3 ≤ d) {n : ℕ} (hn : 0 < n) : 0 < ballMass d n := by
  have hx : 0 < (n : ℝ) / ballCapacity d := div_pos (by positivity) (capacity_pos hd)
  exact mul_pos hx (ENNReal.toReal_pos (volume_unitBall_pos d).ne' (volume_unitBall_ne_top d))

lemma volume_openBallAt_eq_mul_ballMass (hd : 3 ≤ d) {n : ℕ} (hn : 0 < n) :
    volume (openBallAt d (ballLength d n)) =
      ENNReal.ofReal (ballLength d n ^ 2) * ENNReal.ofReal (ballMass d n) := by
  have hx : 0 < (n : ℝ) / ballCapacity d := div_pos (by positivity) (capacity_pos hd)
  have hL : 0 < ballLength d n := ballLength_pos hd hn
  have hvol_real : volume.real (openBallAt d (ballLength d n)) =
      ballLength d n ^ 2 * ballMass d n := by
    rw [ball_dilated_volume hL, ballMass, ← mul_assoc]
    congr 1
    exact (time_eq_volume hd hx).symm
  rw [← ENNReal.ofReal_mul (sq_nonneg _), ← hvol_real, measureReal_def,
    ENNReal.ofReal_toReal (volume_openBallAt_ne_top d hL)]

lemma volume_openBallAt_eq_pow_mul_unitBall {L : ℝ} (hL : 0 < L) :
    volume (openBallAt d L) = ENNReal.ofReal (L ^ d) * volume (unitBall d) := by
  rw [← ENNReal.ofReal_toReal (volume_openBallAt_ne_top d hL),
    ← ENNReal.ofReal_toReal (volume_unitBall_ne_top d),
    ← ENNReal.ofReal_mul (pow_nonneg hL.le d)]
  congr 1
  simpa [measureReal_def] using ball_dilated_volume hL

lemma isProbabilityMeasure_seenTarget_ball (hd : 3 ≤ d) (h : BrownianSample P W Y (ballInitial d))
    {n : ℕ} (hn : 0 < n) :
    IsProbabilityMeasure
      (seenTarget P (ballOccupation W Y n) (unitBall d) (ballTag h n) (ballMass d n)) := by
  let μ : Ω → Measure (Vec d) := fun ω => (ballOccupation W Y n ω).restrict (unitBall d)
  have hm : AEMeasurable μ P :=
    (measurable_restrictTo (measurableSet_unitBall d)).comp_aemeasurable
      (brownianSample_aemeasurable_ballOccupation h n)
  have hfin : ∀ᵐ ω ∂P, IsFiniteMeasure (μ ω) := by
    filter_upwards [ae_ballOccupation_unitBall_ne_top hd h n] with ω hω
    exact ⟨by simpa only [μ, Measure.restrict_apply_univ, lt_top_iff_ne_top] using hω⟩
  have hV : (∫⁻ ω, ballOccupation W Y n ω (unitBall d) ∂P) = ENNReal.ofReal (ballMass d n) := by
    have hx : 0 < (n : ℝ) / ballCapacity d := div_pos (by positivity) (capacity_pos hd)
    rw [ballOccupation_first_moment_unitBall hd h, ballMass, ENNReal.ofReal_mul hx.le,
      ENNReal.ofReal_toReal (volume_unitBall_ne_top d)]
  refine ⟨?_⟩
  have h1 := edgeAverage_ae (V := ballMass d n) hm hfin (measurable_ballTag h n)
    (F := fun _ => (1 : ℝ≥0∞)) measurable_const
  simp only [lintegral_const, one_mul, μ, Measure.restrict_apply_univ] at h1
  change edgeAverage P μ (ballTag h n) (ballMass d n) Set.univ = 1
  rw [h1, hV, ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr (ballMass_pos hd hn)).ne'
    ENNReal.ofReal_ne_top]

lemma isFiniteMeasure_ballRootLaw_compProd [IsProbabilityMeasure P] (hd : 3 ≤ d)
    (h : BrownianSample P W Y (ballInitial d)) {n : ℕ} (hn : 0 < n) (x : Vec d) :
    IsFiniteMeasure
      ((ballRootLaw h n x : Measure (CellSpace d)) ⊗ₘ cellKernel d) := by
  refine ⟨?_⟩
  rw [Measure.compProd_apply MeasurableSet.univ]
  change (∫⁻ e, cellKernel d e Set.univ ∂P.map (ballRoot h n x)) < ∞
  have hmeas : Measurable (fun e : CellSpace d => cellKernel d e Set.univ) :=
    (Measure.measurable_coe MeasurableSet.univ).comp
      (measurable_decodeCell.comp (measurable_pi_apply (0 : Grid d)))
  rw [lintegral_map hmeas (measurable_ballRoot h n x)]
  let i : Grid d := label (ballLength d n • x)
  have hpt : ∀ ω : Ω, cellKernel d (ballRoot h n x ω) Set.univ =
      ballWindow h n ω (box (embedCell i) 1) := fun ω => by
    change decodeCell (cellShift i (encodeField (ballWindow h n ω)) 0) Set.univ = _
    simp only [cellShift, zero_add, encodeField, decodeCell_code, cellPart_mass]
  simp_rw [hpt]
  have hle : (∫⁻ ω, ballWindow h n ω (box (embedCell i) 1) ∂P) ≤
      volume (box (embedCell i) 1 ∩ openBallAt d (ballLength d n)) := by
    have hae : ∀ᵐ ω ∂P,
        ballWindow h n ω (box (embedCell i) 1) =
          blowUp (ballLength d n) (ballOccupation W Y n ω)
            (box (embedCell i) 1 ∩ openBallAt d (ballLength d n)) := by
      filter_upwards [ballWindow_ae_eq_restrict_on_ball hd h hn] with ω hω
      rw [hω, Measure.restrict_apply (box_measurable _ _)]
    rw [lintegral_congr_ae hae]
    change (∫⁻ ω, blowUp (lengthAt d ((n : ℝ) / ballCapacity d)) (ballOccupation W Y n ω)
        (box (embedCell i) 1 ∩ openBallAt d (lengthAt d ((n : ℝ) / ballCapacity d))) ∂P) ≤ _
    rw [ball_window_intensity hd h hn
        ((box_measurable _ _).inter (measurableSet_openBallAt d _)) Set.inter_subset_right]
    exact le_rfl
  refine lt_of_le_of_lt hle ?_
  calc
    volume (box (embedCell i) 1 ∩ openBallAt d (ballLength d n))
        ≤ volume (box (embedCell i) 1) := measure_mono Set.inter_subset_left
    _ < ∞ := (box_volume_finite _ _).lt_top

/-- Key lower inequality: for every `n > 0` and nonnegative measurable
`G : CellSpace d × UnitCell d → ℝ≥0∞`, the average of `∫⁻ G ∂((ballRootLaw h n x) ⊗ₘ cellKernel d)`
over `x ∈ unitBall d` is bounded above by `∫⁻ G ∂(seenTarget ...)`. -/
lemma unitBall_avg_compProd_le_seenTarget [IsProbabilityMeasure P] (hd : 3 ≤ d)
    (h : BrownianSample P W Y (ballInitial d)) {n : ℕ} (hn : 0 < n)
    {G : CellSpace d × UnitCell d → ℝ≥0∞} (hG : Measurable G) :
    (volume (unitBall d))⁻¹ *
        ∫⁻ x : Vec d in unitBall d,
          (∫⁻ z, G z ∂((ballRootLaw h n x : Measure (CellSpace d)) ⊗ₘ cellKernel d)) ≤
      ∫⁻ z, G z ∂seenTarget P (ballOccupation W Y n) (unitBall d) (ballTag h n) (ballMass d n) := by
  let L : ℝ := ballLength d n
  have hL : 0 < L := ballLength_pos hd hn
  let B : Set (Vec d) := openBallAt d L
  have hB_meas : MeasurableSet B := measurableSet_openBallAt d L
  have hpre : (fun x : Vec d => L • x) ⁻¹' B = unitBall d := by
    ext x
    change euclideanNorm (L • x) < L ↔ euclideanNorm x < 1
    rw [euclideanNorm_smul_pos hL, mul_lt_iff_lt_one_right hL]
  -- Step 1: Express `∫⁻ G ∂seenTarget` as `(volume B)⁻¹ * ∫⁻ ω, ∑' i, c ω i ∂P`.
  let c : Ω → Grid d → ℝ≥0∞ := fun ω i =>
    ∫⁻ k : UnitCell d, G (cellShift i (ballField h n ω), k)
      ∂(cellKernel d (cellShift i (ballField h n ω)))
  have hseen_eq :
      (∫⁻ z, G z ∂seenTarget P (ballOccupation W Y n) (unitBall d) (ballTag h n) (ballMass d n)) =
        (volume B)⁻¹ * ∫⁻ ω : Ω, (∑' i : Grid d, c ω i) ∂P := by
    let μ : Ω → Measure (Vec d) := fun ω => (ballOccupation W Y n ω).restrict (unitBall d)
    have hm : AEMeasurable μ P :=
      (measurable_restrictTo (measurableSet_unitBall d)).comp_aemeasurable
        (brownianSample_aemeasurable_ballOccupation h n)
    have hfin : ∀ᵐ ω ∂P, IsFiniteMeasure (μ ω) := by
      filter_upwards [ae_ballOccupation_unitBall_ne_top hd h n] with ω hω
      exact ⟨by simpa only [μ, Measure.restrict_apply_univ, lt_top_iff_ne_top] using hω⟩
    have hvol_fac : (ENNReal.ofReal (ballMass d n))⁻¹ =
        (volume B)⁻¹ * ENNReal.ofReal (L ^ 2) := by
      have hL2_pos : (0 : ℝ≥0∞) < ENNReal.ofReal (L ^ 2) := ENNReal.ofReal_pos.mpr (sq_pos_of_pos hL)
      rw [show volume B = ENNReal.ofReal (L ^ 2) * ENNReal.ofReal (ballMass d n) from
        volume_openBallAt_eq_mul_ballMass hd hn,
        ENNReal.mul_inv (Or.inl hL2_pos.ne') (Or.inl ENNReal.ofReal_ne_top),
        mul_comm ((ENNReal.ofReal (L ^ 2))⁻¹), mul_assoc,
        ENNReal.inv_mul_cancel hL2_pos.ne' ENNReal.ofReal_ne_top, mul_one]
    change (∫⁻ z, G z ∂edgeAverage P μ (ballTag h n) (ballMass d n)) = _
    rw [edgeAverage_ae hm hfin (measurable_ballTag h n) hG, hvol_fac, mul_assoc,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    congr 1
    refine lintegral_congr_ae ?_
    filter_upwards [ballWindow_ae_eq_restrict_on_ball hd h hn] with ω hω
    have hshift_cont : Continuous (Function.uncurry (cellShift (d := d))) :=
      continuous_prod_of_discrete_left.mpr continuous_cellShift
    have htag_m : Measurable (fun y : Vec d =>
        G (cellShift (label y) (ballField h n ω), place (frac y))) :=
      hG.comp ((hshift_cont.measurable.comp
        (measurable_label.prodMk (measurable_const (a := ballField h n ω)))).prodMk
        (measurable_place.comp measurable_frac))
    have hblow : ENNReal.ofReal (L ^ 2) * ∫⁻ x : Vec d, G (ballTag h n (ω, x)) ∂μ ω =
        ∫⁻ y : Vec d, G (cellShift (label y) (ballField h n ω), place (frac y))
          ∂(ballWindow h n ω) := by
      rw [hω]
      change ENNReal.ofReal (L ^ 2) *
          ∫⁻ x : Vec d in unitBall d, G (ballTag h n (ω, x)) ∂(ballOccupation W Y n ω) =
        ∫⁻ y : Vec d in B, G (cellShift (label y) (ballField h n ω), place (frac y))
          ∂(blowUp L (ballOccupation W Y n ω))
      rw [← lintegral_indicator (measurableSet_unitBall d),
        ← lintegral_indicator hB_meas, blowUp, lintegral_smul_measure, smul_eq_mul,
        lintegral_map (htag_m.indicator hB_meas) (measurable_const_smul L)]
      congr 1
      refine lintegral_congr fun x => ?_
      have hmem : L • x ∈ B ↔ x ∈ unitBall d := by
        rw [← hpre]; rfl
      by_cases hx : x ∈ unitBall d
      · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (hmem.mpr hx)]
        rfl
      · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem (mt hmem.mp hx)]
    rw [hblow, integral_on_cells (ballWindow h n ω)]
    refine tsum_congr fun i => ?_
    have hconst_i :
        (∫⁻ y : Vec d in box (embedCell i) 1,
            G (cellShift (label y) (ballField h n ω), place (frac y)) ∂(ballWindow h n ω)) =
          ∫⁻ y : Vec d in box (embedCell i) 1,
            G (cellShift i (ballField h n ω), place (frac y)) ∂(ballWindow h n ω) := by
      refine lintegral_congr_ae (ae_restrict_of_forall_mem (box_measurable _ _) fun y hy => ?_)
      dsimp only
      rw [show label y = i from (grid_partition y i).mp hy]
    rw [hconst_i]
    have hker : cellKernel d (cellShift i (ballField h n ω)) =
        cellPart (ballWindow h n ω) i := by
      change decodeCell (cellShift i (encodeField (ballWindow h n ω)) 0) = _
      simp only [cellShift, zero_add, encodeField, decodeCell_code]
    have hGk : Measurable (fun k : UnitCell d => G (cellShift i (ballField h n ω), k)) :=
      hG.comp (measurable_const.prodMk measurable_id)
    dsimp only [c]
    rw [hker, cellPart, lintegral_map hGk (measurable_place.comp measurable_frac)]
    rfl
  -- Step 2: Pointwise in `ω`, `∫⁻ y in B, c ω (label y) ≤ ∑' i, c ω i`.
  have hdom_ω : ∀ ω : Ω, (∫⁻ y : Vec d in B, c ω (label y)) ≤ ∑' i : Grid d, c ω i := by
    intro ω
    rw [integral_on_cells (volume.restrict B)]
    refine ENNReal.tsum_le_tsum fun i => ?_
    have hconst :
        (∫⁻ y : Vec d in box (embedCell i) 1, c ω (label y) ∂(volume.restrict B)) =
          c ω i * volume (box (embedCell i) 1 ∩ B) := by
      have hae : (fun y : Vec d => c ω (label y)) =ᵐ[(volume.restrict B).restrict (box (embedCell i) 1)]
          fun _ => c ω i := by
        filter_upwards [ae_restrict_mem (box_measurable (embedCell i) 1)] with y hy
        rw [show label y = i from (grid_partition y i).mp hy]
      rw [lintegral_congr_ae hae, lintegral_const,
        Measure.restrict_restrict (box_measurable (embedCell i) 1),
        Measure.restrict_apply_univ]
    rw [hconst]
    calc
      c ω i * volume (box (embedCell i) 1 ∩ B)
          ≤ c ω i * volume (box (embedCell i) 1) := mul_le_mul' le_rfl (measure_mono Set.inter_subset_left)
      _ = c ω i := by simp [box_volume]
  -- Step 3: Tonelli + spatial rescaling `y = L • x` turns the LHS into the `unitBall` average.
  have hc_meas : Measurable (fun p : Ω × Vec d => c p.1 (label p.2)) := by
    have hshift_cont : Continuous (Function.uncurry (cellShift (d := d))) :=
      continuous_prod_of_discrete_left.mpr continuous_cellShift
    have hker_m : Measurable (fun e : CellSpace d => ∫⁻ k, G (e, k) ∂cellKernel d e) :=
      hG.lintegral_kernel_prod_right'
    have hsh_m : Measurable (fun p : Ω × Vec d => cellShift (label p.2) (ballField h n p.1)) :=
      hshift_cont.measurable.comp
        ((measurable_label.comp measurable_snd).prodMk ((measurable_ballField h n).comp measurable_fst))
    exact hker_m.comp hsh_m
  have hLHS_eq :
      (volume (unitBall d))⁻¹ *
          ∫⁻ x : Vec d in unitBall d,
            (∫⁻ z, G z ∂((ballRootLaw h n x : Measure (CellSpace d)) ⊗ₘ cellKernel d)) =
        (volume B)⁻¹ * ∫⁻ ω : Ω, (∫⁻ y : Vec d in B, c ω (label y)) ∂P := by
    rw [lintegral_lintegral_swap hc_meas.aemeasurable]
    let g : Vec d → ℝ≥0∞ := fun y => ∫⁻ ω : Ω, c ω (label y) ∂P
    have hg_meas : Measurable g := hc_meas.lintegral_prod_left'
    have hscale : (∫⁻ y : Vec d in B, g y) = ENNReal.ofReal (L ^ d) * ∫⁻ x : Vec d in unitBall d, g (L • x) := by
      have h1 := lintegral_scale_space (hg_meas.indicator hB_meas) hL
      rw [lintegral_indicator hB_meas] at h1
      have h2 : ENNReal.ofReal (L ^ d) * ∫⁻ x : Vec d, B.indicator g (L • x) =
          ∫⁻ y : Vec d in B, g y := by
        rw [h1, ← mul_assoc, ← ENNReal.ofReal_mul (pow_nonneg hL.le d),
          mul_inv_cancel₀ (pow_pos hL d).ne', ENNReal.ofReal_one, one_mul]
      rw [← h2, ← lintegral_indicator (measurableSet_unitBall d)]
      congr 1
      refine lintegral_congr fun x => ?_
      have hmem : L • x ∈ B ↔ x ∈ unitBall d := by
        rw [← hpre]; rfl
      by_cases hx : x ∈ unitBall d
      · rw [Set.indicator_of_mem (hmem.mpr hx), Set.indicator_of_mem hx]
      · rw [Set.indicator_of_notMem (mt hmem.mp hx), Set.indicator_of_notMem hx]
    have hLd_pos : (0 : ℝ≥0∞) < ENNReal.ofReal (L ^ d) := ENNReal.ofReal_pos.mpr (pow_pos hL d)
    rw [show (∫⁻ y : Vec d in B, ∫⁻ ω : Ω, c ω (label y) ∂P) = ∫⁻ y : Vec d in B, g y from rfl,
      hscale, show volume B = ENNReal.ofReal (L ^ d) * volume (unitBall d) from
        volume_openBallAt_eq_pow_mul_unitBall hL,
      ENNReal.mul_inv (Or.inl hLd_pos.ne') (Or.inl ENNReal.ofReal_ne_top),
      mul_comm ((ENNReal.ofReal (L ^ d))⁻¹), mul_assoc, ← mul_assoc ((ENNReal.ofReal (L ^ d))⁻¹),
      ENNReal.inv_mul_cancel hLd_pos.ne' ENNReal.ofReal_ne_top, one_mul]
    congr 1
    refine setLIntegral_congr_fun (measurableSet_unitBall d) fun x _ => ?_
    dsimp only [g, c]
    rw [Measure.lintegral_compProd hG]
    change (∫⁻ e, (∫⁻ k, G (e, k) ∂cellKernel d e) ∂P.map (ballRoot h n x)) = _
    rw [lintegral_map hG.lintegral_kernel_prod_right' (measurable_ballRoot h n x)]
    rfl
  rw [hLHS_eq, hseen_eq]
  exact mul_le_mul' le_rfl (lintegral_mono hdom_ω)

/-- Lower-limit inequality for nonnegative bounded continuous tests via Fatou's lemma in `ℝ≥0∞`. -/
lemma ballTarget_eventually_gt_of_nonneg [IsProbabilityMeasure P] (hd : 3 ≤ d)
    (h : BrownianSample P W Y (ballInitial d)) {R : ProbabilityMeasure (CellSpace d)}
    [IsProbabilityMeasure ((R : Measure (CellSpace d)) ⊗ₘ cellKernel d)]
    (ht : BallTargetLimit h R)
    {F : (CellSpace d × UnitCell d) →ᵇ ℝ} (hF_nn : ∀ z, 0 ≤ F z)
    {a : ℝ} (ha : a < ∫ z, F z ∂((R : Measure (CellSpace d)) ⊗ₘ cellKernel d)) :
    ∀ᶠ n : ℕ in atTop,
      a < ∫ z, F z ∂seenTarget P (ballOccupation W Y n) (unitBall d) (ballTag h n) (ballMass d n) := by
  by_cases ha0 : a < 0
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with n _
    exact ha0.trans_le (integral_nonneg hF_nn)
  · push Not at ha0
    let G : CellSpace d × UnitCell d → ℝ≥0∞ := fun z => ENNReal.ofReal (F z)
    have hG_meas : Measurable G := ENNReal.measurable_ofReal.comp F.continuous.measurable
    let μ_ball : Measure (Vec d) := (volume (unitBall d))⁻¹ • volume.restrict (unitBall d)
    let f : ℕ → Vec d → ℝ≥0∞ := fun n x =>
      ∫⁻ z, G z ∂((ballRootLaw h n x : Measure (CellSpace d)) ⊗ₘ cellKernel d)
    have hf_meas : ∀ n, Measurable (f n) := by
      intro n
      have hshift_cont : Continuous (Function.uncurry (cellShift (d := d))) :=
        continuous_prod_of_discrete_left.mpr continuous_cellShift
      have hker_m : Measurable (fun e : CellSpace d => ∫⁻ k, G (e, k) ∂cellKernel d e) :=
        hG_meas.lintegral_kernel_prod_right'
      have hsh_m : Measurable (fun p : Ω × Vec d =>
          cellShift (label (ballLength d n • p.2)) (ballField h n p.1)) :=
        hshift_cont.measurable.comp
          ((measurable_label.comp (measurable_snd.const_smul (ballLength d n))).prodMk
            ((measurable_ballField h n).comp measurable_fst))
      have heq : f n = fun x => ∫⁻ ω : Ω, (∫⁻ k, G (ballRoot h n x ω, k)
          ∂cellKernel d (ballRoot h n x ω)) ∂P := by
        funext x
        dsimp only [f]
        rw [Measure.lintegral_compProd hG_meas]
        change (∫⁻ e, (∫⁻ k, G (e, k) ∂cellKernel d e) ∂P.map (ballRoot h n x)) = _
        rw [lintegral_map hker_m (measurable_ballRoot h n x)]
      rw [heq]
      exact (hker_m.comp hsh_m).lintegral_prod_left'
    have hpt_lim : ∀ x ∈ unitBall d,
        Tendsto (fun n => f n x) atTop
          (𝓝 (ENNReal.ofReal (∫ z, F z ∂((R : Measure (CellSpace d)) ⊗ₘ cellKernel d)))) := by
      intro x hx
      have h1 := ENNReal.continuous_ofReal.continuousAt.tendsto.comp (ht x hx F)
      refine h1.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
      have : IsFiniteMeasure ((ballRootLaw h n x : Measure (CellSpace d)) ⊗ₘ cellKernel d) :=
        isFiniteMeasure_ballRootLaw_compProd hd h hn x
      exact ofReal_integral_eq_lintegral_ofReal (F.integrable (μ := _)) (Eventually.of_forall hF_nn)
    have hμ_univ : μ_ball Set.univ = 1 := by
      dsimp only [μ_ball]
      rw [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ,
        ENNReal.inv_mul_cancel (volume_unitBall_pos d).ne' (volume_unitBall_ne_top d)]
    have hliminf_le :
        ENNReal.ofReal (∫ z, F z ∂((R : Measure (CellSpace d)) ⊗ₘ cellKernel d)) ≤
          liminf (fun n => ∫⁻ z, G z ∂seenTarget P (ballOccupation W Y n) (unitBall d)
            (ballTag h n) (ballMass d n)) atTop := by
      have hconst :
          ENNReal.ofReal (∫ z, F z ∂((R : Measure (CellSpace d)) ⊗ₘ cellKernel d)) =
            ∫⁻ x : Vec d, liminf (fun n => f n x) atTop ∂μ_ball := by
        have hae : ∀ᵐ x : Vec d ∂μ_ball,
            liminf (fun n => f n x) atTop =
              ENNReal.ofReal (∫ z, F z ∂((R : Measure (CellSpace d)) ⊗ₘ cellKernel d)) := by
          have hae_mem : ∀ᵐ x : Vec d ∂μ_ball, x ∈ unitBall d :=
            Measure.ae_smul_measure (ae_restrict_mem (measurableSet_unitBall d)) _
          filter_upwards [hae_mem] with x hx
          exact (hpt_lim x hx).liminf_eq
        rw [lintegral_congr_ae hae, lintegral_const, hμ_univ, mul_one]
      rw [hconst]
      refine (lintegral_liminf_le hf_meas).trans ?_
      refine liminf_le_liminf ?_
      filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
      have hsmul : (∫⁻ x : Vec d, f n x ∂μ_ball) =
          (volume (unitBall d))⁻¹ * ∫⁻ x : Vec d in unitBall d, f n x := by
        dsimp only [μ_ball]
        rw [lintegral_smul_measure, smul_eq_mul]
      rw [hsmul]
      exact unitBall_avg_compProd_le_seenTarget hd h hn hG_meas
    have hlt : ENNReal.ofReal a <
        liminf (fun n => ∫⁻ z, G z ∂seenTarget P (ballOccupation W Y n) (unitBall d)
          (ballTag h n) (ballMass d n)) atTop :=
      lt_of_lt_of_le (ENNReal.ofReal_lt_ofReal_iff (ha0.trans_lt ha) |>.mpr ha) hliminf_le
    filter_upwards [eventually_lt_of_lt_liminf hlt, eventually_gt_atTop (0 : ℕ)] with n hn hn_pos
    have : IsProbabilityMeasure
        (seenTarget P (ballOccupation W Y n) (unitBall d) (ballTag h n) (ballMass d n)) :=
      isProbabilityMeasure_seenTarget_ball hd h hn_pos
    rw [← ofReal_integral_eq_lintegral_ofReal (F.integrable (μ := _))
      (Eventually.of_forall hF_nn)] at hn
    by_contra hle
    push Not at hle
    exact hn.not_ge (ENNReal.ofReal_le_ofReal hle)

/-- Main theorem: `BallTargetLimit h R` implies weak convergence of `seenTarget` on the unit ball
to `(R : Measure (CellSpace d)) ⊗ₘ cellKernel d` for every bounded continuous test `F`. -/
theorem ballTarget_tendsto [IsProbabilityMeasure P] (hd : 3 ≤ d)
    (h : BrownianSample P W Y (ballInitial d)) {R : ProbabilityMeasure (CellSpace d)}
    [IsProbabilityMeasure ((R : Measure (CellSpace d)) ⊗ₘ cellKernel d)]
    (ht : BallTargetLimit h R)
    (F : (CellSpace d × UnitCell d) →ᵇ ℝ) :
    Tendsto (fun n => ∫ z, F z ∂seenTarget P (ballOccupation W Y n) (unitBall d)
        (ballTag h n) (ballMass d n)) atTop
      (𝓝 (∫ z, F z ∂((R : Measure (CellSpace d)) ⊗ₘ cellKernel d))) := by
  let ν : Measure (CellSpace d × UnitCell d) := (R : Measure (CellSpace d)) ⊗ₘ cellKernel d
  let C : ℝ := ‖F‖
  let F_plus : (CellSpace d × UnitCell d) →ᵇ ℝ := F + BoundedContinuousFunction.const _ C
  let F_minus : (CellSpace d × UnitCell d) →ᵇ ℝ := BoundedContinuousFunction.const _ C - F
  have hFp_nn : ∀ z, 0 ≤ F_plus z := fun z => by
    change 0 ≤ F z + ‖F‖
    have h1 := (abs_le.mp (F.norm_coe_le_norm z)).1
    linarith
  have hFm_nn : ∀ z, 0 ≤ F_minus z := fun z => by
    change 0 ≤ ‖F‖ - F z
    have h1 := (abs_le.mp (F.norm_coe_le_norm z)).2
    linarith
  have hFp_int : ∀ (ξ : Measure (CellSpace d × UnitCell d)) [IsProbabilityMeasure ξ],
      (∫ z, F_plus z ∂ξ) = (∫ z, F z ∂ξ) + C := fun ξ _ => by
    change (∫ z, (F z + C) ∂ξ) = _
    rw [integral_add (F.integrable (μ := ξ)) (integrable_const C),
      integral_const, probReal_univ, one_smul]
  have hFm_int : ∀ (ξ : Measure (CellSpace d × UnitCell d)) [IsProbabilityMeasure ξ],
      (∫ z, F_minus z ∂ξ) = C - (∫ z, F z ∂ξ) := fun ξ _ => by
    change (∫ z, (C - F z) ∂ξ) = _
    rw [integral_sub (integrable_const C) (F.integrable (μ := ξ)),
      integral_const, probReal_univ, one_smul]
  refine tendsto_order.mpr ⟨fun a ha => ?_, fun b hb => ?_⟩
  · have ha' : a + C < ∫ z, F_plus z ∂ν := by
      rw [hFp_int ν]; linarith
    filter_upwards [ballTarget_eventually_gt_of_nonneg hd h ht hFp_nn ha',
      eventually_gt_atTop (0 : ℕ)] with n hn hn_pos
    have : IsProbabilityMeasure
        (seenTarget P (ballOccupation W Y n) (unitBall d) (ballTag h n) (ballMass d n)) :=
      isProbabilityMeasure_seenTarget_ball hd h hn_pos
    rw [hFp_int] at hn
    linarith
  · have hb' : C - b < ∫ z, F_minus z ∂ν := by
      rw [hFm_int ν]; linarith
    filter_upwards [ballTarget_eventually_gt_of_nonneg hd h ht hFm_nn hb',
      eventually_gt_atTop (0 : ℕ)] with n hn hn_pos
    have : IsProbabilityMeasure
        (seenTarget P (ballOccupation W Y n) (unitBall d) (ballTag h n) (ballMass d n)) :=
      isProbabilityMeasure_seenTarget_ball hd h hn_pos
    rw [hFm_int] at hn
    linarith

end

end SharpTorus
