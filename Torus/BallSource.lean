module

public import Torus.BallTag
public import Torus.RootFits
public import Torus.CellAverage
public import Torus.Collar
public import Torus.Compat

@[expose] public section

/-!
# Source endpoint convergence for ball observations

Routes ranked before formalizing:

1. **Uniform-x comparison plus exact cell decomposition (adopted).**  Compare
   the occupation-weighted source measure `seenUniform` to the unweighted
   uniform average over `x ∈ unitBall d` using the `L¹` mass estimate from
   `BallWindow`.  On full cells `box (embedCell i) 1 ⊆ openBallAt d L`, the
   uniform average of `ballTag` equals the `cellUniform` average of the
   shifted field; boundary cells are controlled by `box_in_collar` and
   `collar_ratio`.  Dominated convergence over `x` using `BallSourceLimit`
   finishes.
2. **Fatou lower bound on nonnegative tests.**  Same cell comparison but with
   `lintegral_liminf_le`; then apply to `F + ‖F‖` and `‖F‖ - F`.  This is
   viable and is the route used in `BallTarget`, but requires extra ENNReal
   bookkeeping.
3. **Direct tightness of the source measures.**  Requires subsequence
   identification and the same cell estimates; not needed.
-/

namespace SharpTorus
open Filter MeasureTheory ProbabilityTheory OMA.S_arxiv_2307_10325
open scoped NNReal ENNReal BigOperators Topology BoundedContinuousFunction Pointwise
noncomputable section

variable {d n : ℕ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  {W : Motion d Ω} {Y : ℕ → Ω → Vec d}

lemma ballMass_pos_source (hd : 3 ≤ d) {n : ℕ} (hn : 0 < n) : 0 < ballMass d n := by
  have hx : 0 < (n : ℝ) / ballCapacity d := div_pos (by positivity) (capacity_pos hd)
  exact mul_pos hx (ENNReal.toReal_pos (volume_unitBall_pos d).ne' (volume_unitBall_ne_top d))

lemma volume_unitBall_eq_ofReal : volume (unitBall d) = ENNReal.ofReal (volume.real (unitBall d)) := by
  rw [measureReal_def, ENNReal.ofReal_toReal (volume_unitBall_ne_top d)]

variable [IsProbabilityMeasure P]

omit [IsProbabilityMeasure P] in
lemma isProbabilityMeasure_seenUniform_ball (hd : 3 ≤ d)
    (h : BrownianSample P W Y (ballInitial d)) {n : ℕ} (hn : 0 < n) :
    IsProbabilityMeasure
      (seenUniform P (ballOccupation W Y n) (unitBall d) (ballTag h n) (ballMass d n)) := by
  let V : ℝ := volume.real (unitBall d)
  let μn : Ω → Measure (Vec d) := fun ω =>
    (ballOccupation W Y n ω (unitBall d) / volume (unitBall d)) • volume.restrict (unitBall d)
  have hS : MeasurableSet (unitBall d) := measurableSet_unitBall d
  have hmeas_occ : AEMeasurable (fun ω => ballOccupation W Y n ω (unitBall d)) P :=
    (Measure.measurable_coe hS).comp_aemeasurable (brownianSample_aemeasurable_ballOccupation h n)
  let occFun : Ω → ℝ≥0∞ := fun ω => ballOccupation W Y n ω (unitBall d)
  let μn_mk : Ω → Measure (Vec d) := fun ω =>
    (hmeas_occ.mk occFun ω / volume (unitBall d)) • volume.restrict (unitBall d)
  have hμn_mk : Measurable μn_mk :=
    (hmeas_occ.measurable_mk.div_const _).smul_measure _
  have hμn_ae : μn =ᵐ[P] μn_mk := by
    filter_upwards [hmeas_occ.ae_eq_mk] with ω hω
    dsimp only [μn, μn_mk, occFun]
    rw [hω]
  have hm : AEMeasurable μn P := ⟨μn_mk, hμn_mk, hμn_ae⟩
  have hfin : ∀ᵐ ω ∂P, IsFiniteMeasure (μn ω) := by
    filter_upwards [ae_ballOccupation_unitBall_ne_top hd h n] with ω hω
    have hocc : ballOccupation W Y n ω (unitBall d) ≠ ⊤ := hω
    have hvol : volume (unitBall d) ≠ 0 := (volume_unitBall_pos d).ne'
    have hvoltop : volume (unitBall d) ≠ ⊤ := volume_unitBall_ne_top d
    refine ⟨?_⟩
    dsimp only [μn]
    rw [Measure.smul_apply, Measure.restrict_apply_univ]
    exact ENNReal.mul_lt_top (ENNReal.div_lt_top hocc hvol)
      (lt_top_iff_ne_top.mpr hvoltop)
  have hV_mass : (∫⁻ ω, ballOccupation W Y n ω (unitBall d) ∂P) =
      ENNReal.ofReal (ballMass d n) := by
    have hx : 0 < (n : ℝ) / ballCapacity d := div_pos (by positivity) (capacity_pos hd)
    rw [ballOccupation_first_moment_unitBall hd h, ballMass, ENNReal.ofReal_mul hx.le,
      ENNReal.ofReal_toReal (volume_unitBall_ne_top d)]
  have h1 := edgeAverage_ae (V := ballMass d n) (π := μn) hm hfin
    (tag := ballTag h n) (measurable_ballTag h n) (F := fun _ => (1 : ℝ≥0∞)) measurable_const
  have hcomp : ∀ ω, ∫⁻ x, (1 : ℝ≥0∞) ∂μn ω =
      ballOccupation W Y n ω (unitBall d) := by
    intro ω
    dsimp only [μn]
    simp only [lintegral_const, one_mul, Measure.smul_apply, Measure.restrict_apply_univ,
      smul_eq_mul]
    exact ENNReal.div_mul_cancel (volume_unitBall_pos d).ne' (volume_unitBall_ne_top d)
  have h2 : (∫⁻ ω, ∫⁻ x, (1 : ℝ≥0∞) ∂μn ω ∂P) =
      ENNReal.ofReal (ballMass d n) := by
    rw [lintegral_congr fun ω => hcomp ω, hV_mass]
  have hone : ∫⁻ y, (1 : ℝ≥0∞) ∂seenUniform P (ballOccupation W Y n)
      (unitBall d) (ballTag h n) (ballMass d n) = 1 := by
    unfold seenUniform
    rw [h1, h2]
    exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr (ballMass_pos_source hd hn)).ne'
      ENNReal.ofReal_ne_top
  refine ⟨?_⟩
  simpa only [lintegral_one] using hone

lemma seenUniform_integral_eq_nonneg (hd : 3 ≤ d)
    (h : BrownianSample P W Y (ballInitial d)) {n : ℕ} (hn : 0 < n)
    {G : (CellSpace d × UnitCell d) →ᵇ ℝ} (hG : ∀ z, 0 ≤ G z) :
    (∫ z, G z ∂seenUniform P (ballOccupation W Y n) (unitBall d)
        (ballTag h n) (ballMass d n)) =
      (∫ ω, (ballOccupation W Y n ω (unitBall d)).toReal /
          volume.real (unitBall d) *
          (∫ x in unitBall d, G (ballTag h n (ω, x)) ∂volume) ∂P) /
        ballMass d n := by
  let S : Set (Vec d) := unitBall d
  let V : ℝ := volume.real S
  let M : ℝ := ballMass d n
  let occFun : Ω → ℝ≥0∞ := fun ω => ballOccupation W Y n ω S
  let μn : Ω → Measure (Vec d) := fun ω =>
    (occFun ω / volume S) • volume.restrict S
  let B : Ω → ℝ := fun ω => ∫ x in S, G (ballTag h n (ω, x)) ∂volume
  have hS : MeasurableSet S := measurableSet_unitBall d
  have hVpos : 0 < V := by
    dsimp [V, S]
    exact ENNReal.toReal_pos (volume_unitBall_pos d).ne' (volume_unitBall_ne_top d)
  have hMpos : 0 < M := by dsimp [M]; exact ballMass_pos_source hd hn
  have hvoltop : volume S ≠ ∞ := volume_unitBall_ne_top d
  have hmeas_occ : AEMeasurable occFun P :=
    (Measure.measurable_coe hS).comp_aemeasurable (brownianSample_aemeasurable_ballOccupation h n)
  let μn_mk : Ω → Measure (Vec d) := fun ω =>
    (hmeas_occ.mk occFun ω / volume S) • volume.restrict S
  have hμn_mk : Measurable μn_mk :=
    (hmeas_occ.measurable_mk.div_const _).smul_measure _
  have hμn_ae : μn =ᵐ[P] μn_mk := by
    filter_upwards [hmeas_occ.ae_eq_mk] with ω hω
    dsimp only [μn, μn_mk]
    rw [hω]
  have hm : AEMeasurable μn P := ⟨μn_mk, hμn_mk, hμn_ae⟩
  have hfin : ∀ᵐ ω ∂P, IsFiniteMeasure (μn ω) := by
    filter_upwards [ae_ballOccupation_unitBall_ne_top hd h n] with ω hω
    have hocc : occFun ω ≠ ∞ := hω
    have hvol0 : volume S ≠ 0 := (volume_unitBall_pos d).ne'
    refine ⟨?_⟩
    dsimp only [μn]
    rw [Measure.smul_apply, Measure.restrict_apply_univ]
    exact ENNReal.mul_lt_top (ENNReal.div_lt_top hocc hvol0)
      (lt_top_iff_ne_top.mpr hvoltop)
  have htag_meas : Measurable (ballTag h n) := measurable_ballTag h n
  have hG_meas : Measurable (fun z : CellSpace d × UnitCell d => G z) :=
    G.continuous.measurable
  -- B is measurable, nonnegative, bounded and integrable
  have : IsFiniteMeasure (volume.restrict S) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.mpr hvoltop⟩
  have hGsec (ω : Ω) : Integrable (fun x : Vec d => G (ballTag h n (ω, x)))
      (volume.restrict S) := by
    have h1 : Measurable (fun x : Vec d => ballTag h n (ω, x)) :=
      htag_meas.comp (measurable_const.prodMk measurable_id)
    refine Integrable.of_bound (hG_meas.comp h1).aestronglyMeasurable ‖G‖
      (Eventually.of_forall fun x => G.norm_coe_le_norm _)
  have hB_nn : ∀ ω, 0 ≤ B ω := by
    intro ω
    dsimp only [B]
    exact integral_nonneg fun x => hG _
  have hB_le : ∀ ω, B ω ≤ ‖G‖ * V := by
    intro ω
    dsimp only [B, V]
    have h1 := norm_integral_le_of_norm_le_const (μ := volume.restrict S)
      (f := fun x => G (ballTag h n (ω, x))) (C := ‖G‖)
      (Eventually.of_forall fun x => G.norm_coe_le_norm _)
    have h2 : (volume.restrict S).real Set.univ = volume.real S := by
      rw [Measure.real_def, Measure.restrict_apply_univ]
      rfl
    rw [h2] at h1
    have := le_abs_self (∫ x, G (ballTag h n (ω, x)) ∂(volume.restrict S))
    rw [← Real.norm_eq_abs] at this
    linarith
  have hB_ae : AEStronglyMeasurable B P := by
    have hHmeas : Measurable (fun p : Ω × Vec d => G (ballTag h n p)) :=
      hG_meas.comp htag_meas
    have : IsFiniteMeasure (P.prod (volume.restrict S)) := by infer_instance
    have hHint : Integrable (fun p : Ω × Vec d => G (ballTag h n p))
        (P.prod (volume.restrict S)) :=
      Integrable.of_bound hHmeas.aestronglyMeasurable ‖G‖
        (Eventually.of_forall fun p => G.norm_coe_le_norm _)
    exact hHint.integral_prod_left.aestronglyMeasurable
  have hocc_int : Integrable (fun ω => (occFun ω).toReal) P := by
    have hlin : (∫⁻ ω, occFun ω ∂P) ≠ ∞ := by
      dsimp only [occFun, S]
      rw [ballOccupation_first_moment_unitBall hd h]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hvoltop
    exact integrable_toReal_of_lintegral_ne_top hmeas_occ hlin
  have hg_nn : ∀ ω, 0 ≤ (occFun ω).toReal / V * B ω := by
    intro ω
    exact mul_nonneg (div_nonneg ENNReal.toReal_nonneg hVpos.le) (hB_nn ω)
  have hg_int : Integrable (fun ω => (occFun ω).toReal / V * B ω) P := by
    refine (hocc_int.const_mul ‖G‖).mono' ?_ ?_
    · exact (hmeas_occ.ennreal_toReal.div_const V).aestronglyMeasurable.mul hB_ae
    · filter_upwards with ω
      rw [Real.norm_eq_abs, abs_of_nonneg (hg_nn ω)]
      have hB := hB_le ω
      have hBnn := hB_nn ω
      have hV : 0 ≤ V := hVpos.le
      have hratio : (occFun ω).toReal / V * B ω ≤ (occFun ω).toReal * ‖G‖ := by
        calc
          (occFun ω).toReal / V * B ω ≤ (occFun ω).toReal / V * (‖G‖ * V) := by
            gcongr
          _ = (occFun ω).toReal * ‖G‖ := by
            field_simp [hVpos.ne']
      simpa [mul_comm] using hratio
  have hπ_ae : ∀ᵐ ω ∂P,
      (∫⁻ x, ENNReal.ofReal (G (ballTag h n (ω, x))) ∂μn ω) =
        ENNReal.ofReal ((occFun ω).toReal / V * B ω) := by
    filter_upwards [ae_ballOccupation_unitBall_ne_top hd h n] with ω hocc
    dsimp only [μn] at *
    rw [lintegral_smul_measure, smul_eq_mul]
    rw [← ofReal_integral_eq_lintegral_ofReal (hGsec ω) (Eventually.of_forall fun x => hG _)]
    have hscal : (occFun ω / volume S) ≠ ∞ :=
      ENNReal.div_ne_top hocc (volume_unitBall_pos d).ne'
    have hto : (occFun ω / volume S) = ENNReal.ofReal ((occFun ω).toReal / V) := by
      rw [← ENNReal.ofReal_toReal hscal]
      congr 1
      rw [ENNReal.toReal_div]
      rfl
    rw [hto, ← ENNReal.ofReal_mul (div_nonneg ENNReal.toReal_nonneg hVpos.le)]
  have hfin_mk : ∀ᵐ ω ∂P, IsFiniteMeasure (μn_mk ω) := by
    filter_upwards [hfin, hμn_ae] with ω hw he
    rwa [← he]
  have hπ_ae_mk : ∀ᵐ ω ∂P,
      (∫⁻ x, ENNReal.ofReal (G (ballTag h n (ω, x))) ∂μn_mk ω) =
        ENNReal.ofReal ((occFun ω).toReal / V * B ω) := by
    filter_upwards [hπ_ae, hμn_ae] with ω hπ he
    rw [← he]
    exact hπ
  have hseen_eq : seenUniform P (ballOccupation W Y n) (unitBall d) (ballTag h n)
      (ballMass d n) = edgeAverage P μn_mk (ballTag h n) M := by
    have hsampled : sampled P μn = sampled P μn_mk := by
      unfold sampled
      exact Measure.bind_congr_right (hμn_ae.mono fun ω hω => by
        dsimp only
        rw [hω])
    unfold seenUniform edgeAverage
    change (ENNReal.ofReal (ballMass d n))⁻¹ • (sampled P μn).map (ballTag h n) =
      (ENNReal.ofReal M)⁻¹ • (sampled P μn_mk).map (ballTag h n)
    rw [hsampled]
  have H := edgeAverage_integral (V := M) hμn_mk hfin_mk (tag := ballTag h n)
    (measurable_ballTag h n) hMpos G.continuous.measurable hG hg_int hg_nn hπ_ae_mk
  rw [hseen_eq, H.2]

lemma integral_cell_ballTag_eq_gridProduct
    (h : BrownianSample P W Y (ballInitial d)) (n : ℕ)
    (F : (CellSpace d × UnitCell d) →ᵇ ℝ) (i : Grid d) :
    (∫ y in box (embedCell i) 1,
        ∫ ω, F (cellShift (label y) (ballField h n ω), place (frac y)) ∂P ∂volume) =
      ∫ z, F z ∂((P.map (fun ω => cellShift i (ballField h n ω))).prod
        (cellUniform d)) := by
  let H : Vec d × Ω → ℝ := fun p =>
    F (cellShift (label p.1) (ballField h n p.2), place (frac p.1))
  have hFmeas : Measurable (fun z : CellSpace d × UnitCell d => F z) :=
    F.continuous.measurable
  have hshift_cont : Continuous (Function.uncurry (cellShift (d := d))) :=
    continuous_prod_of_discrete_left.mpr continuous_cellShift
  have hshift_meas : Measurable (fun p : Vec d × Ω =>
      cellShift (label p.1) (ballField h n p.2)) :=
    hshift_cont.measurable.comp
      ((measurable_label.comp measurable_fst).prodMk
        ((measurable_ballField h n).comp measurable_snd))
  have hplace_meas : Measurable (fun p : Vec d × Ω => place (frac p.1)) :=
    measurable_place.comp (measurable_frac.comp measurable_fst)
  have hHmeas : Measurable H :=
    hFmeas.comp (hshift_meas.prodMk hplace_meas)
  have hbox : MeasurableSet (box (embedCell i) 1) := box_measurable _ _
  have : IsFiniteMeasure (volume.restrict (box (embedCell i) 1)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.mpr (box_volume_finite _ _)⟩
  have : IsFiniteMeasure ((volume.restrict (box (embedCell i) 1)).prod P) :=
    inferInstance
  have hHint : Integrable H ((volume.restrict (box (embedCell i) 1)).prod P) :=
    Integrable.of_bound hHmeas.aestronglyMeasurable ‖F‖
      (Eventually.of_forall fun p => F.norm_coe_le_norm _)
  have houter : (∫ y in box (embedCell i) 1,
      ∫ ω, F (cellShift (label y) (ballField h n ω), place (frac y)) ∂P ∂volume) =
      ∫ p, H p ∂((volume.restrict (box (embedCell i) 1)).prod P) := by
    rw [← integral_prod H hHint]
  rw [houter]
  rw [integral_prod_symm H hHint]
  have hinner (ω : Ω) : (∫ y in box (embedCell i) 1,
      H (y, ω) ∂volume) =
      ∫ k : UnitCell d, F (cellShift i (ballField h n ω), k) ∂cellUniform d := by
    have hcongr : (∫ y in box (embedCell i) 1, H (y, ω) ∂volume) =
        ∫ y in box (embedCell i) 1,
          F (cellShift i (ballField h n ω), place (frac y)) ∂volume := by
      refine integral_congr_ae ?_
      refine (ae_restrict_mem hbox).mono fun y hy => ?_
      dsimp only [H]
      rw [show label y = i from (grid_partition y i).mp hy]
    rw [hcongr]
    have hf_map : AEStronglyMeasurable
        (fun k : UnitCell d => F (cellShift i (ballField h n ω), k))
        (Measure.map (place ∘ frac) (volume.restrict (box (embedCell i) 1))) := by
      have hmap' : (volume.restrict (box (embedCell i) 1)).map (place ∘ frac) =
          cellUniform d := by
        rw [← cellPart_volume (d := d) i]
        rfl
      rw [hmap']
      exact (hFmeas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    have hmap' : (volume.restrict (box (embedCell i) 1)).map (place ∘ frac) =
        cellUniform d := by
      rw [← cellPart_volume (d := d) i]
      rfl
    rw [← hmap', integral_map (measurable_place.comp measurable_frac).aemeasurable hf_map]
    rfl
  rw [integral_congr_ae (Eventually.of_forall fun ω => hinner ω)]
  let φ : Ω → CellSpace d := fun ω => cellShift i (ballField h n ω)
  have hφ : Measurable φ := (continuous_cellShift i).measurable.comp (measurable_ballField h n)
  let ν : Measure (CellSpace d) := P.map φ
  have : IsProbabilityMeasure ν := SharpTorus.isProbabilityMeasure_map hφ.aemeasurable
  have : IsFiniteMeasure ν := ⟨by simp⟩
  have : IsFiniteMeasure (cellUniform d) := ⟨by simp⟩
  have : IsFiniteMeasure (ν.prod (cellUniform d)) := inferInstance
  have hprod_int : Integrable (fun z : CellSpace d × UnitCell d => F z)
      (ν.prod (cellUniform d)) := F.integrable (μ := ν.prod (cellUniform d))
  change (∫ a, ∫ k, F (φ a, k) ∂cellUniform d ∂P) = ∫ z, F z ∂(ν.prod (cellUniform d))
  rw [integral_prod F hprod_int]
  have hleft_int := hprod_int.integral_prod_left
  rw [integral_map hφ.aemeasurable hleft_int.aestronglyMeasurable]

def gridProductIntegral (h : BrownianSample P W Y (ballInitial d)) (n : ℕ)
    (F : (CellSpace d × UnitCell d) →ᵇ ℝ) (j : Grid d) : ℝ :=
  ∫ z, F z ∂((P.map (fun ω => cellShift j (ballField h n ω))).prod (cellUniform d))

omit [IsProbabilityMeasure P] in
lemma measurable_gridProductIntegral
    (h : BrownianSample P W Y (ballInitial d)) (n : ℕ)
    (F : (CellSpace d × UnitCell d) →ᵇ ℝ) :
    Measurable (fun j : Grid d => gridProductIntegral h n F j) :=
  measurable_of_countable _

lemma prodRootLaw_eq_gridProduct
    (h : BrownianSample P W Y (ballInitial d)) (n : ℕ)
    (F : (CellSpace d × UnitCell d) →ᵇ ℝ) (x : Vec d) :
    (∫ z, F z ∂((ballRootLaw h n x : Measure (CellSpace d)).prod (cellUniform d))) =
      gridProductIntegral h n F (label (ballLength d n • x)) := by
  unfold gridProductIntegral ballRootLaw ballRoot
  rfl

lemma gridProductIntegral_abs_le
    (h : BrownianSample P W Y (ballInitial d)) (n : ℕ)
    (F : (CellSpace d × UnitCell d) →ᵇ ℝ) (j : Grid d) :
    |gridProductIntegral h n F j| ≤ ‖F‖ := by
  unfold gridProductIntegral
  let φ : Ω → CellSpace d := fun ω => cellShift j (ballField h n ω)
  have hφ : Measurable φ := (continuous_cellShift j).measurable.comp (measurable_ballField h n)
  let ν : Measure (CellSpace d) := P.map φ
  have : IsProbabilityMeasure ν := SharpTorus.isProbabilityMeasure_map hφ.aemeasurable
  have : IsFiniteMeasure ν := ⟨by simp⟩
  have : IsFiniteMeasure (cellUniform d) := ⟨by simp⟩
  have : IsFiniteMeasure (ν.prod (cellUniform d)) := inferInstance
  have h1 := norm_integral_le_of_norm_le_const
    (μ := ν.prod (cellUniform d)) (f := fun z => F z) (C := ‖F‖)
    (Eventually.of_forall fun z => F.norm_coe_le_norm _)
  have : IsProbabilityMeasure (ν.prod (cellUniform d)) := inferInstance
  have hp : (ν.prod (cellUniform d)).real Set.univ = 1 := by
    rw [Measure.real_def, measure_univ]
    simp
  rw [hp, mul_one] at h1
  simpa only [Real.norm_eq_abs] using h1

omit [IsProbabilityMeasure P] in
lemma gridProductIntegral_eq_integral_cellProduct
    (h : BrownianSample P W Y (ballInitial d)) (n : ℕ)
    (F : (CellSpace d × UnitCell d) →ᵇ ℝ) (i : Grid d) :
    gridProductIntegral h n F i =
      ∫ z, F z ∂((P.map (fun ω => cellShift i (ballField h n ω))).prod
        (cellUniform d)) := rfl

lemma uniform_x_avg_sub_product_avg_le (hd : 3 ≤ d)
    (h : BrownianSample P W Y (ballInitial d)) {n : ℕ} (hn : 0 < n)
    (F : (CellSpace d × UnitCell d) →ᵇ ℝ) :
    |(volume.real (unitBall d))⁻¹ *
        (∫ x in unitBall d, ∫ ω, F (ballTag h n (ω, x)) ∂P ∂volume) -
      (volume.real (unitBall d))⁻¹ *
        (∫ x in unitBall d,
          (∫ z, F z ∂((ballRootLaw h n x : Measure (CellSpace d)).prod
            (cellUniform d))) ∂volume)| ≤
      2 * ‖F‖ * (volume.real (ballCollar d (ballLength d n) 1) /
        volume.real (openBallAt d (ballLength d n))) := by
  classical
  let S : Set (Vec d) := unitBall d
  let L : ℝ := ballLength d n
  let B : Set (Vec d) := openBallAt d L
  have hL : 0 < L := ballLength_pos hd hn
  have hS : MeasurableSet S := measurableSet_unitBall d
  have hB : MeasurableSet B := measurableSet_openBallAt d L
  have hSvol_pos : 0 < volume.real S := by
    dsimp [S]
    exact ENNReal.toReal_pos (volume_unitBall_pos d).ne' (volume_unitBall_ne_top d)
  have hB_smul : L • S = B := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      change euclideanNorm (L • x) < L
      rw [euclideanNorm_smul_pos hL, mul_lt_iff_lt_one_right hL]
      exact hx
    · intro hy
      refine ⟨L⁻¹ • y, ?_, ?_⟩
      · change euclideanNorm (L⁻¹ • y) < 1
        rw [euclideanNorm_smul_pos (inv_pos.mpr hL), inv_mul_lt_iff₀ hL, mul_one]
        exact hy
      · change L • (L⁻¹ • y) = y
        rw [smul_inv_smul₀ hL.ne']
  have hBvol_fin : volume B ≠ ∞ := volume_openBallAt_ne_top_of_pos d hL
  have hBreal : volume.real B = L ^ d * volume.real S := by
    dsimp [B, L, S]
    simpa [measureReal_def] using ball_dilated_volume hL
  let g : Vec d → ℝ := fun y =>
    ∫ ω, F (cellShift (label y) (ballField h n ω), place (frac y)) ∂P
  let Jf : Grid d → ℝ := fun i => gridProductIntegral h n F i
  let J : Vec d → ℝ := fun y => Jf (label y)
  have hFmeas : Measurable (fun z : CellSpace d × UnitCell d => F z) :=
    F.continuous.measurable
  let H : Vec d × Ω → ℝ := fun p =>
    F (cellShift (label p.1) (ballField h n p.2), place (frac p.1))
  have hshift_cont : Continuous (Function.uncurry (cellShift (d := d))) :=
    continuous_prod_of_discrete_left.mpr continuous_cellShift
  have hHmeas : Measurable H := by
    have hshift_meas : Measurable (fun p : Vec d × Ω =>
        cellShift (label p.1) (ballField h n p.2)) :=
      hshift_cont.measurable.comp
        ((measurable_label.comp measurable_fst).prodMk
          ((measurable_ballField h n).comp measurable_snd))
    have hplace_meas : Measurable (fun p : Vec d × Ω => place (frac p.1)) :=
      measurable_place.comp (measurable_frac.comp measurable_fst)
    exact hFmeas.comp (hshift_meas.prodMk hplace_meas)
  have hg_strong : StronglyMeasurable g := by
    have h1 := hHmeas.stronglyMeasurable.integral_prod_right' (ν := P) (f := H)
    simpa [g, H] using h1
  have hJmeas : Measurable J :=
    (measurable_gridProductIntegral h n F).comp measurable_label
  have hg_bound : ∀ y, |g y| ≤ ‖F‖ := by
    intro y
    dsimp only [g]
    have h1 := norm_integral_le_of_norm_le_const (μ := P)
      (f := fun ω => F (cellShift (label y) (ballField h n ω), place (frac y)))
      (C := ‖F‖) (Eventually.of_forall fun ω => F.norm_coe_le_norm _)
    have hp : P.real Set.univ = 1 := by
      rw [Measure.real_def, measure_univ]
      simp
    rw [hp, mul_one] at h1
    simpa only [Real.norm_eq_abs] using h1
  have hJ_bound : ∀ y, |J y| ≤ ‖F‖ := by
    intro y
    dsimp only [J, Jf]
    exact gridProductIntegral_abs_le h n F (label y)
  have hgB_int : Integrable g (volume.restrict B) := by
    have : IsFiniteMeasure (volume.restrict B) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.mpr hBvol_fin⟩
    exact Integrable.of_bound hg_strong.measurable.aestronglyMeasurable ‖F‖
      (Eventually.of_forall hg_bound)
  have hJB_int : Integrable J (volume.restrict B) := by
    have : IsFiniteMeasure (volume.restrict B) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.mpr hBvol_fin⟩
    exact Integrable.of_bound hJmeas.aestronglyMeasurable ‖F‖
      (Eventually.of_forall hJ_bound)
  have hdiff_bound : ∀ y, |g y - J y| ≤ 2 * ‖F‖ := by
    intro y
    have h1 := abs_le.mp (hg_bound y)
    have h2 := abs_le.mp (hJ_bound y)
    calc
      |g y - J y| ≤ |g y| + |J y| := abs_sub _ _
      _ ≤ ‖F‖ + ‖F‖ := add_le_add (abs_le.mpr h1) (abs_le.mpr h2)
      _ = 2 * ‖F‖ := by ring
  have hU_inner : (∫ x in S, ∫ ω, F (ballTag h n (ω, x)) ∂P ∂volume) =
      ∫ x in S, g (L • x) ∂volume := by
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only [ballTag, ballRoot, g, L]
  have hW_inner : (∫ x in S,
        (∫ z, F z ∂((ballRootLaw h n x : Measure (CellSpace d)).prod
          (cellUniform d))) ∂volume) =
      ∫ x in S, J (L • x) ∂volume := by
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only [J, Jf, L]
    rw [prodRootLaw_eq_gridProduct]
  have hchange (f : Vec d → ℝ) :
      (∫ x in S, f (L • x) ∂volume) = (L ^ d)⁻¹ * ∫ y in B, f y ∂volume := by
    have hc := Measure.setIntegral_comp_smul_of_pos
      (μ := (volume : Measure (Vec d))) (f := f) (s := S) hL
    rw [Module.finrank_fin_fun, smul_eq_mul, hB_smul] at hc
    exact hc
  have hU_eq : (∫ x in S, ∫ ω, F (ballTag h n (ω, x)) ∂P ∂volume) =
      (L ^ d)⁻¹ * ∫ y in B, g y ∂volume := by
    rw [hU_inner, hchange g]
  have hW_eq : (∫ x in S,
        (∫ z, F z ∂((ballRootLaw h n x : Measure (CellSpace d)).prod
          (cellUniform d))) ∂volume) =
      (L ^ d)⁻¹ * ∫ y in B, J y ∂volume := by
    rw [hW_inner, hchange J]
  -- full cell decomposition
  let Full : Grid d → Prop := fun i => box (embedCell i) 1 ⊆ B
  let s : Grid d → Set (Vec d) := fun i =>
    if hi : Full i then box (embedCell i) 1 else ∅
  let Good : Set (Vec d) := ⋃ i : Grid d, s i
  have hs_eq : ∀ i, Full i → s i = box (embedCell i) 1 := by
    intro i hi
    dsimp only [s]
    exact dif_pos hi
  have hs_empty : ∀ i, ¬ Full i → s i = ∅ := by
    intro i hi
    dsimp only [s]
    exact dif_neg hi
  have hgood_meas : MeasurableSet Good := by
    refine MeasurableSet.iUnion fun i => ?_
    by_cases hi : Full i
    · rw [hs_eq i hi]; exact box_measurable _ _
    · rw [hs_empty i hi]; exact MeasurableSet.empty
  have hgood_sub_B : Good ⊆ B := by
    intro y hy
    rcases Set.mem_iUnion.mp hy with ⟨i, hi⟩
    by_cases hfi : Full i
    · rw [hs_eq i hfi] at hi
      exact hfi hi
    · rw [hs_empty i hfi] at hi
      simp at hi
  have hBad_collar : B \ Good ⊆ ballCollar d L 1 := by
    intro y hy
    have hyB : y ∈ B := hy.1
    have hyBad : y ∉ Good := hy.2
    have hbox : y ∈ box (embedCell (label y)) 1 := (grid_partition y _).mpr rfl
    have hnot : ¬ Full (label y) := by
      intro hf
      apply hyBad
      refine Set.mem_iUnion.mpr ⟨label y, ?_⟩
      rw [hs_eq (label y) hf]
      exact hbox
    exact box_in_collar zero_lt_one le_rfl hnot ⟨hyB, hbox⟩
  have hgood_zero : (∫ y in Good, (g y - J y) ∂volume) = 0 := by
    have hsm : ∀ i, MeasurableSet (s i) := by
      intro i
      by_cases hi : Full i
      · rw [hs_eq i hi]; exact box_measurable _ _
      · rw [hs_empty i hi]; exact MeasurableSet.empty
    have hdisj : Pairwise fun i j => Disjoint (s i) (s j) := by
      intro i j hij
      by_cases hi : Full i <;> by_cases hj : Full j
      · rw [hs_eq i hi, hs_eq j hj]
        exact Set.disjoint_left.mpr fun x hx hx' =>
          hij (((grid_partition x i).mp hx).symm.trans ((grid_partition x j).mp hx'))
      · rw [hs_empty j hj]
        exact Set.disjoint_left.mpr fun x _ hx' => hx'
      · rw [hs_empty i hi]
        exact Set.disjoint_left.mpr fun x hx _ => hx
      · rw [hs_empty i hi]
        exact Set.disjoint_left.mpr fun x hx _ => hx
    have hGood_eq : (⋃ i, s i) = Good := rfl
    have hfi : IntegrableOn (fun y => g y - J y) Good volume :=
      IntegrableOn.mono_set (hgB_int.sub hJB_int) hgood_sub_B
    have hterm : ∀ i, (∫ y in s i, (g y - J y) ∂volume) = 0 := by
      intro i
      by_cases hi : Full i
      · have hsi : s i = box (embedCell i) 1 := by simp [s, hi]
        rw [hsi]
        have hboxm : MeasurableSet (box (embedCell i) 1) := box_measurable _ _
        have hg_box : IntegrableOn g (box (embedCell i) 1) volume := by
          have : IsFiniteMeasure (volume.restrict (box (embedCell i) 1)) :=
            ⟨by rw [Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.mpr (box_volume_finite _ _)⟩
          exact Integrable.of_bound hg_strong.measurable.aestronglyMeasurable ‖F‖
            (Eventually.of_forall hg_bound)
        have hJ_box : IntegrableOn J (box (embedCell i) 1) volume := by
          have : IsFiniteMeasure (volume.restrict (box (embedCell i) 1)) :=
            ⟨by rw [Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.mpr (box_volume_finite _ _)⟩
          exact Integrable.of_bound hJmeas.aestronglyMeasurable ‖F‖
            (Eventually.of_forall hJ_bound)
        rw [integral_sub hg_box hJ_box]
        have hg_cell : (∫ y in box (embedCell i) 1, g y ∂volume) =
            gridProductIntegral h n F i := by
          have h1 := integral_cell_ballTag_eq_gridProduct h n F i
          simpa [g, gridProductIntegral] using h1
        have hJ_cell : (∫ y in box (embedCell i) 1, J y ∂volume) =
            gridProductIntegral h n F i := by
          have hae : (fun y => J y) =ᵐ[volume.restrict (box (embedCell i) 1)]
              fun _ => Jf i := by
            filter_upwards [ae_restrict_mem hboxm] with y hy
            dsimp only [J]
            rw [show label y = i from (grid_partition y i).mp hy]
          rw [integral_congr_ae hae, integral_const]
          have hv : (volume.restrict (box (embedCell i) 1)).real Set.univ = 1 := by
            rw [Measure.real_def, Measure.restrict_apply_univ]
            have hbv : volume.real (box (embedCell i) 1) = 1 := by
              simpa using box_real_volume (embedCell i) (show (0 : ℝ) ≤ 1 by norm_num)
            rw [measureReal_def] at hbv
            exact hbv
          rw [hv, one_smul]
        rw [hg_cell, hJ_cell, sub_self]
      · rw [hs_empty i hi]
        simp
    calc
      (∫ y in Good, (g y - J y) ∂volume)
          = ∑' i, ∫ y in s i, (g y - J y) ∂volume := by
            rw [← hGood_eq]
            exact integral_iUnion hsm hdisj hfi
      _ = 0 := by
            have : (fun i => ∫ y in s i, (g y - J y) ∂volume) = fun _ => 0 :=
              funext hterm
            rw [this, tsum_zero]
  have hInt_B_split : (∫ y in B, (g y - J y) ∂volume) =
      ∫ y in Good, (g y - J y) ∂volume +
        ∫ y in B \ Good, (g y - J y) ∂volume := by
    have hfi : IntegrableOn (fun y => g y - J y) B volume := hgB_int.sub hJB_int
    have hgood_int : IntegrableOn (fun y => g y - J y) Good volume :=
      IntegrableOn.mono_set hfi hgood_sub_B
    have hbad_int : IntegrableOn (fun y => g y - J y) (B \ Good) volume :=
      IntegrableOn.mono_set hfi Set.sdiff_subset
    have hdisj : Disjoint Good (B \ Good) :=
      Set.disjoint_left.mpr fun x hx hx' => hx'.2 hx
    have hunion : Good ∪ (B \ Good) = B := by
      ext x
      constructor
      · rintro (hx | hx)
        · exact hgood_sub_B hx
        · exact hx.1
      · intro hx
        by_cases hG : x ∈ Good
        · exact Or.inl hG
        · exact Or.inr ⟨hx, hG⟩
    have hsplit := setIntegral_union (f := fun y => g y - J y) (μ := volume)
      hdisj (hB.diff hgood_meas) hgood_int hbad_int
    rw [hunion] at hsplit
    exact hsplit
  have hI_bound : |∫ y in B, (g y - J y) ∂volume| ≤
      2 * ‖F‖ * volume.real (ballCollar d L 1) := by
    rw [hInt_B_split, hgood_zero, zero_add]
    have hbad_fin : volume (B \ Good) ≠ ∞ := by
      exact ne_top_of_le_ne_top hBvol_fin (measure_mono Set.sdiff_subset)
    have : IsFiniteMeasure (volume.restrict (B \ Good)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.mpr hbad_fin⟩
    have h1 := norm_integral_le_of_norm_le_const
      (μ := volume.restrict (B \ Good)) (f := fun y => g y - J y) (C := 2 * ‖F‖)
      (Eventually.of_forall hdiff_bound)
    have hreal : (volume.restrict (B \ Good)).real Set.univ =
        volume.real (B \ Good) := by
      rw [Measure.real_def, Measure.restrict_apply_univ]
      rfl
    rw [hreal] at h1
    have hcollar_fin : volume (ballCollar d L 1) ≠ ∞ :=
      ne_top_of_le_ne_top hBvol_fin (measure_mono Set.sdiff_subset)
    have hvol_le : volume.real (B \ Good) ≤ volume.real (ballCollar d L 1) :=
      measureReal_mono (μ := (volume : Measure (Vec d))) hBad_collar hcollar_fin
    calc
      ‖∫ y in B \ Good, (g y - J y) ∂volume‖
          ≤ 2 * ‖F‖ * volume.real (B \ Good) := h1
      _ ≤ 2 * ‖F‖ * volume.real (ballCollar d L 1) := by
            gcongr
  have hI_eq : (∫ y in B, (g y - J y) ∂volume) =
      (∫ y in B, g y ∂volume) - ∫ y in B, J y ∂volume :=
    integral_sub hgB_int hJB_int
  rw [hU_eq, hW_eq]
  have halg : (volume.real S)⁻¹ * ((L ^ d)⁻¹ * ∫ y in B, g y ∂volume) -
      (volume.real S)⁻¹ * ((L ^ d)⁻¹ * ∫ y in B, J y ∂volume) =
      (volume.real S)⁻¹ * (L ^ d)⁻¹ * (∫ y in B, (g y - J y) ∂volume) := by
    rw [hI_eq]
    ring
  rw [halg, abs_mul, abs_mul]
  have hVinv : |(volume.real S)⁻¹| = (volume.real S)⁻¹ :=
    abs_of_nonneg (inv_nonneg.mpr hSvol_pos.le)
  have hLinv : |(L ^ d)⁻¹| = (L ^ d)⁻¹ :=
    abs_of_nonneg (inv_nonneg.mpr (pow_nonneg hL.le d))
  rw [hVinv, hLinv]
  have hfactor : (volume.real S)⁻¹ * (L ^ d)⁻¹ * |∫ y in B, (g y - J y) ∂volume| ≤
      (volume.real S)⁻¹ * (L ^ d)⁻¹ * (2 * ‖F‖ * volume.real (ballCollar d L 1)) := by
    gcongr
  refine hfactor.trans ?_
  have hposV : 0 < volume.real S := hSvol_pos
  have hposL : 0 < L ^ d := pow_pos hL d
  have hden : volume.real B = L ^ d * volume.real S := hBreal
  have hneV : volume.real S ≠ 0 := hposV.ne'
  have hneL : L ^ d ≠ 0 := hposL.ne'
  rw [hden]
  dsimp only [L] at *
  field_simp [hneV, hneL]
  exact le_rfl

lemma uniform_x_avg_tendsto (_hd : 3 ≤ d)
    (h : BrownianSample P W Y (ballInitial d)) {R : ProbabilityMeasure (CellSpace d)}
    (hsrc : BallSourceLimit h R) (F : (CellSpace d × UnitCell d) →ᵇ ℝ) :
    Tendsto (fun n : ℕ => (volume.real (unitBall d))⁻¹ *
        (∫ x in unitBall d,
          (∫ z, F z ∂((ballRootLaw h n x : Measure (CellSpace d)).prod
            (cellUniform d))) ∂volume)) atTop
      (𝓝 (∫ z, F z ∂((R : Measure (CellSpace d)).prod (cellUniform d)))) := by
  let S : Set (Vec d) := unitBall d
  let target : ℝ := ∫ z, F z ∂((R : Measure (CellSpace d)).prod (cellUniform d))
  let Jn : ℕ → Vec d → ℝ := fun n x =>
    ∫ z, F z ∂((ballRootLaw h n x : Measure (CellSpace d)).prod (cellUniform d))
  have hVpos : 0 < volume.real S := by
    dsimp [S]
    exact ENNReal.toReal_pos (volume_unitBall_pos d).ne' (volume_unitBall_ne_top d)
  have : IsFiniteMeasure (volume.restrict S) :=
    ⟨by rw [Measure.restrict_apply_univ]
        exact lt_top_iff_ne_top.mpr (volume_unitBall_ne_top d)⟩
  have hmeas : ∀ n, Measurable (Jn n) := by
    intro n
    have h1 : Jn n =
        fun x => gridProductIntegral h n F (label (ballLength d n • x)) := by
      funext x
      dsimp only [Jn]
      exact prodRootLaw_eq_gridProduct h n F x
    rw [h1]
    exact (measurable_gridProductIntegral h n F).comp
      (measurable_label.comp (measurable_const_smul (ballLength d n)))
  have hbound : ∀ n x, ‖Jn n x‖ ≤ ‖F‖ := by
    intro n x
    rw [Real.norm_eq_abs]
    dsimp only [Jn]
    rw [prodRootLaw_eq_gridProduct]
    exact gridProductIntegral_abs_le h n F _
  have hconv : ∀ᵐ x ∂(volume.restrict S),
      Tendsto (fun n => Jn n x) atTop (𝓝 target) := by
    filter_upwards [ae_restrict_mem (measurableSet_unitBall d)] with x hx
    dsimp only [Jn, target, S] at *
    exact hsrc x hx F
  have hlim := tendsto_integral_of_dominated_convergence
    (μ := volume.restrict S) (F := fun n x => Jn n x)
    (f := fun _ : Vec d => target) (bound := fun _ : Vec d => ‖F‖)
    (fun n => (hmeas n).aestronglyMeasurable) (integrable_const _)
    (fun n => Eventually.of_forall fun x => hbound n x) hconv
  have hlim' := hlim.const_mul (volume.real S)⁻¹
  have hconst : ∫ x : Vec d in S, target ∂volume = volume.real S * target := by
    rw [integral_const, Measure.real_def, Measure.restrict_apply_univ, smul_eq_mul]
    rfl
  have hlimS : Tendsto (fun n : ℕ => (volume.real S)⁻¹ *
      ∫ x in S, Jn n x ∂volume) atTop (𝓝 target) := by
    have h := hlim'
    rw [hconst] at h
    have h2 : (volume.real S)⁻¹ * (volume.real S * target) = target := by
      field_simp [hVpos.ne']
    rw [h2] at h
    exact h
  simpa only [S, Jn, target] using hlimS

lemma integral_ballTag_swap
    (h : BrownianSample P W Y (ballInitial d)) (n : ℕ)
    (F : (CellSpace d × UnitCell d) →ᵇ ℝ) :
    (∫ ω, ∫ x in unitBall d, F (ballTag h n (ω, x)) ∂volume ∂P) =
      ∫ x in unitBall d, ∫ ω, F (ballTag h n (ω, x)) ∂P ∂volume := by
  let S : Set (Vec d) := unitBall d
  let H : Ω × Vec d → ℝ := fun p => F (ballTag h n p)
  have hFmeas : Measurable (fun z : CellSpace d × UnitCell d => F z) :=
    F.continuous.measurable
  have hHmeas : Measurable H := hFmeas.comp (measurable_ballTag h n)
  have hvol_fin : volume S ≠ ∞ := volume_unitBall_ne_top d
  have : IsFiniteMeasure (volume.restrict S) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.mpr hvol_fin⟩
  have : IsFiniteMeasure (P.prod (volume.restrict S)) := inferInstance
  have hInt : Integrable H (P.prod (volume.restrict S)) :=
    Integrable.of_bound hHmeas.aestronglyMeasurable ‖F‖
      (Eventually.of_forall fun p => F.norm_coe_le_norm _)
  have h1 := integral_prod H hInt
  have h2 := integral_prod_symm H hInt
  exact h1.symm.trans h2

lemma seenUniform_close_uniform_x_nonneg (hd : 3 ≤ d)
    (h : BrownianSample P W Y (ballInitial d)) {n : ℕ} (hn : 0 < n)
    {G : (CellSpace d × UnitCell d) →ᵇ ℝ} (hG : ∀ z, 0 ≤ G z) :
    |(∫ z, G z ∂seenUniform P (ballOccupation W Y n) (unitBall d)
        (ballTag h n) (ballMass d n)) -
      (volume.real (unitBall d))⁻¹ *
        (∫ ω, ∫ x in unitBall d, G (ballTag h n (ω, x)) ∂volume ∂P)| ≤
      ‖G‖ * ∫ ω, |(ballOccupation W Y n ω (unitBall d)).toReal /
        ballMass d n - 1| ∂P := by
  let S : Set (Vec d) := unitBall d
  let V : ℝ := volume.real S
  let M : ℝ := ballMass d n
  let occFun : Ω → ℝ≥0∞ := fun ω => ballOccupation W Y n ω S
  let m : Ω → ℝ := fun ω => (occFun ω).toReal
  let B : Ω → ℝ := fun ω => ∫ x in S, G (ballTag h n (ω, x)) ∂volume
  have hS : MeasurableSet S := measurableSet_unitBall d
  have hVpos : 0 < V := by
    dsimp [V, S]
    exact ENNReal.toReal_pos (volume_unitBall_pos d).ne' (volume_unitBall_ne_top d)
  have hMpos : 0 < M := by dsimp [M]; exact ballMass_pos_source hd hn
  have hvoltop : volume S ≠ ∞ := volume_unitBall_ne_top d
  have hmeas_occ : AEMeasurable occFun P :=
    (Measure.measurable_coe hS).comp_aemeasurable (brownianSample_aemeasurable_ballOccupation h n)
  have hvol_fin : volume S ≠ ∞ := hvoltop
  have : IsFiniteMeasure (volume.restrict S) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.mpr hvol_fin⟩
  let H : Ω × Vec d → ℝ := fun p => G (ballTag h n p)
  have hFmeas : Measurable (fun z : CellSpace d × UnitCell d => G z) :=
    G.continuous.measurable
  have hHmeas : Measurable H := hFmeas.comp (measurable_ballTag h n)
  have : IsFiniteMeasure (P.prod (volume.restrict S)) := inferInstance
  have hHint : Integrable H (P.prod (volume.restrict S)) :=
    Integrable.of_bound hHmeas.aestronglyMeasurable ‖G‖
      (Eventually.of_forall fun p => G.norm_coe_le_norm _)
  have hB_ae : AEStronglyMeasurable B P := by
    have h1 := hHint.integral_prod_left.aestronglyMeasurable
    simpa [B, H, S] using h1
  have hB_bound : ∀ ω, |B ω| ≤ ‖G‖ * V := by
    intro ω
    dsimp only [B, V]
    have h1 := norm_integral_le_of_norm_le_const (μ := volume.restrict S)
      (f := fun x => G (ballTag h n (ω, x))) (C := ‖G‖)
      (Eventually.of_forall fun x => G.norm_coe_le_norm _)
    have h2 : (volume.restrict S).real Set.univ = volume.real S := by
      rw [Measure.real_def, Measure.restrict_apply_univ]
      rfl
    rw [h2] at h1
    simpa [Real.norm_eq_abs, S] using h1
  have hB_int : Integrable B P :=
    Integrable.of_bound hB_ae (‖G‖ * V) (Eventually.of_forall fun ω => by
      simpa [Real.norm_eq_abs] using hB_bound ω)
  have hocc_int : Integrable m P := by
    have hlin : (∫⁻ ω, occFun ω ∂P) ≠ ∞ := by
      dsimp only [occFun, S]
      rw [ballOccupation_first_moment_unitBall hd h]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hvoltop
    exact integrable_toReal_of_lintegral_ne_top hmeas_occ hlin
  have hocc_nn : ∀ ω, 0 ≤ m ω := fun ω => ENNReal.toReal_nonneg
  have hB_nn : ∀ ω, 0 ≤ B ω := by
    intro ω
    dsimp only [B]
    exact integral_nonneg fun x => hG _
  have hmB_int : Integrable (fun ω => m ω * B ω) P := by
    refine (hocc_int.const_mul (‖G‖ * V)).mono' ?_ ?_
    · exact ((hmeas_occ.ennreal_toReal).aestronglyMeasurable).mul hB_ae
    · filter_upwards with ω
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hocc_nn ω) (hB_nn ω))]
      calc
        m ω * B ω ≤ m ω * (‖G‖ * V) :=
          mul_le_mul_of_nonneg_left (abs_le.mp (hB_bound ω)).2 (hocc_nn ω)
        _ = ‖G‖ * V * m ω := by ring
  have hMB_int : Integrable (fun ω => M * B ω) P := hB_int.const_mul M
  have hMm_int : Integrable (fun ω => m ω - M) P := hocc_int.sub (integrable_const M)
  have hseen := seenUniform_integral_eq_nonneg hd h hn hG
  have hseen' : (∫ z, G z ∂seenUniform P (ballOccupation W Y n) (unitBall d)
      (ballTag h n) (ballMass d n)) =
      (1 / (M * V)) * ∫ ω, m ω * B ω ∂P := by
    rw [hseen]
    change (∫ ω, m ω / V * B ω ∂P) / M =
      (1 / (M * V)) * ∫ ω, m ω * B ω ∂P
    rw [div_eq_mul_inv]
    have hfun : (fun ω => m ω / V * B ω * M⁻¹) =
        fun ω => (1 / (M * V)) * (m ω * B ω) := by
      funext ω
      field_simp [hMpos.ne', hVpos.ne']
    rw [← integral_mul_const, hfun, integral_const_mul]
  have hunif : V⁻¹ * (∫ ω, ∫ x in S, G (ballTag h n (ω, x)) ∂volume ∂P) =
      (1 / (M * V)) * ∫ ω, M * B ω ∂P := by
    rw [← integral_const_mul, ← integral_const_mul]
    congr 1
    funext ω
    dsimp only [B]
    field_simp [hMpos.ne', hVpos.ne']
  have hsub : (∫ z, G z ∂seenUniform P (ballOccupation W Y n) (unitBall d)
        (ballTag h n) (ballMass d n)) -
      V⁻¹ * (∫ ω, ∫ x in S, G (ballTag h n (ω, x)) ∂volume ∂P) =
      (1 / (M * V)) * ∫ ω, (m ω - M) * B ω ∂P := by
    rw [hseen', hunif, ← mul_sub, ← integral_sub hmB_int hMB_int]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    ring
  rw [hsub, abs_mul]
  have hcoef : |1 / (M * V)| = 1 / (M * V) := by
    exact abs_of_nonneg (by positivity)
  rw [hcoef]
  have habs_int : Integrable (fun ω => |m ω - M|) P := hMm_int.abs
  have hbound : |∫ ω, (m ω - M) * B ω ∂P| ≤
      (‖G‖ * V) * ∫ ω, |m ω - M| ∂P := by
    have hpoint : ∀ᵐ ω ∂P,
        ‖(m ω - M) * B ω‖ ≤ (‖G‖ * V) * |m ω - M| := by
      filter_upwards with ω
      rw [Real.norm_eq_abs, abs_mul]
      calc
        |m ω - M| * |B ω| ≤ |m ω - M| * (‖G‖ * V) :=
          mul_le_mul_of_nonneg_left (hB_bound ω) (abs_nonneg _)
        _ = (‖G‖ * V) * |m ω - M| := by ring
    have h1 := norm_integral_le_of_norm_le (habs_int.const_mul (‖G‖ * V)) hpoint
    rw [integral_const_mul] at h1
    simpa [Real.norm_eq_abs] using h1
  have hscale : ∫ ω, |m ω - M| ∂P =
      M * ∫ ω, |m ω / M - 1| ∂P := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    dsimp only
    rw [show m ω / M - 1 = (m ω - M) / M by field_simp [hMpos.ne']]
    rw [abs_div, abs_of_pos hMpos]
    field_simp [hMpos.ne']
  calc
    (1 / (M * V)) * |∫ ω, (m ω - M) * B ω ∂P|
        ≤ (1 / (M * V)) * ((‖G‖ * V) * ∫ ω, |m ω - M| ∂P) := by
          gcongr
    _ = (1 / (M * V)) * ((‖G‖ * V) * (M * ∫ ω, |m ω / M - 1| ∂P)) := by rw [hscale]
    _ = ‖G‖ * ∫ ω, |m ω / M - 1| ∂P := by
          field_simp [hMpos.ne', hVpos.ne']

lemma seenUniform_tendsto_nonneg (hd : 3 ≤ d)
    (h : BrownianSample P W Y (ballInitial d)) {R : ProbabilityMeasure (CellSpace d)}
    (hsrc : BallSourceLimit h R) {G : (CellSpace d × UnitCell d) →ᵇ ℝ}
    (hG : ∀ z, 0 ≤ G z) :
    Tendsto (fun n : ℕ => ∫ z, G z ∂seenUniform P (ballOccupation W Y n) (unitBall d)
        (ballTag h n) (ballMass d n)) atTop
      (𝓝 (∫ z, G z ∂((R : Measure (CellSpace d)).prod (cellUniform d)))) := by
  let S : Set (Vec d) := unitBall d
  let target : ℝ := ∫ z, G z ∂((R : Measure (CellSpace d)).prod (cellUniform d))
  let seen : ℕ → ℝ := fun n => ∫ z, G z ∂seenUniform P (ballOccupation W Y n)
    (unitBall d) (ballTag h n) (ballMass d n)
  let uni : ℕ → ℝ := fun n => (volume.real S)⁻¹ *
    (∫ ω, ∫ x in S, G (ballTag h n (ω, x)) ∂volume ∂P)
  let prod : ℕ → ℝ := fun n => (volume.real S)⁻¹ *
    (∫ x in S,
      (∫ z, G z ∂((ballRootLaw h n x : Measure (CellSpace d)).prod
        (cellUniform d))) ∂volume)
  let l1 : ℕ → ℝ := fun n => ∫ ω, |(ballOccupation W Y n ω (unitBall d)).toReal /
    ballMass d n - 1| ∂P
  let coll : ℕ → ℝ := fun n => volume.real (ballCollar d (ballLength d n) 1) /
    volume.real (openBallAt d (ballLength d n))
  have hl1 := ballOccupation_normalized_tendsto_L1 hd h
  have hcoll : Tendsto coll atTop (𝓝 0) := by
    dsimp only [coll]
    exact (collar_ratio hd zero_lt_one).comp (ballLength_tendsto hd)
  let err : ℕ → ℝ := fun n => ‖G‖ * l1 n + 2 * ‖G‖ * coll n
  have herr : Tendsto err atTop (𝓝 0) := by
    have h1 : Tendsto (fun n => ‖G‖ * l1 n) atTop (𝓝 (‖G‖ * 0)) :=
      hl1.const_mul ‖G‖
    have h2 : Tendsto (fun n => 2 * ‖G‖ * coll n) atTop (𝓝 (2 * ‖G‖ * 0)) :=
      hcoll.const_mul (2 * ‖G‖)
    simpa only [mul_zero, add_zero, err] using h1.add h2
  have hprod : Tendsto prod atTop (𝓝 target) := by
    have h := uniform_x_avg_tendsto hd h hsrc G
    simpa only [prod, target, S] using h
  have hclose : ∀ n, 0 < n → |seen n - uni n| ≤ ‖G‖ * l1 n := by
    intro n hn
    have h1 := seenUniform_close_uniform_x_nonneg hd h hn hG
    simpa only [seen, uni, l1, S] using h1
  have hswap (n : ℕ) : uni n = (volume.real S)⁻¹ *
      (∫ x in S, ∫ ω, G (ballTag h n (ω, x)) ∂P ∂volume) := by
    dsimp only [uni]
    rw [integral_ballTag_swap h n G]
  have hprod_err : ∀ n, 0 < n → |prod n - uni n| ≤ 2 * ‖G‖ * coll n := by
    intro n hn
    have h1 := uniform_x_avg_sub_product_avg_le hd h hn G
    rw [hswap n]
    dsimp only [prod, coll, S]
    rw [abs_sub_comm]
    exact h1
  have hdiff_bound : ∀ n, 0 < n → |seen n - prod n| ≤ err n := by
    intro n hn
    have h1 := hclose n hn
    have h2 := hprod_err n hn
    have hprod_uni : prod n - uni n = -(uni n - prod n) := by ring
    calc
      |seen n - prod n| = |(seen n - uni n) - (prod n - uni n)| := by ring_nf
      _ ≤ |seen n - uni n| + |prod n - uni n| := abs_sub _ _
      _ ≤ ‖G‖ * l1 n + 2 * ‖G‖ * coll n := add_le_add h1 h2
      _ = err n := rfl
  have hseen_prod : Tendsto (fun n => seen n - prod n) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (g := fun n : ℕ => -err n) (h := err)
      ?_ herr ?_ ?_
    · simpa using herr.neg
    · filter_upwards [eventually_gt_atTop 0] with n hn
      have hb := abs_le.mp (hdiff_bound n hn)
      linarith
    · filter_upwards [eventually_gt_atTop 0] with n hn
      exact (abs_le.mp (hdiff_bound n hn)).2
  have hsum : Tendsto (fun n => (seen n - prod n) + prod n) atTop
      (𝓝 target) := by
    simpa only [zero_add] using hseen_prod.add hprod
  have hsum' : Tendsto (fun n => seen n) atTop (𝓝 target) := by
    simpa only [sub_add_cancel] using hsum
  simpa only [seen, target] using hsum'

lemma integral_split_boundedContinuous
    {d : ℕ} {μ : Measure (CellSpace d × UnitCell d)} [IsProbabilityMeasure μ]
    (F : (CellSpace d × UnitCell d) →ᵇ ℝ) (C : ℝ) :
    ((∫ z, (F + BoundedContinuousFunction.const (CellSpace d × UnitCell d) C) z ∂μ) -
      ∫ z, (BoundedContinuousFunction.const (CellSpace d × UnitCell d) C - F) z ∂μ) / 2 =
      ∫ z, F z ∂μ := by
  have hFint : Integrable (fun z : CellSpace d × UnitCell d => F z) μ :=
    F.integrable (μ := μ)
  have hCint : Integrable (fun _ : CellSpace d × UnitCell d => C) μ := integrable_const C
  have h1 : (∫ z, (F + BoundedContinuousFunction.const (CellSpace d × UnitCell d) C) z ∂μ) =
      ∫ z, F z ∂μ + C := by
    change (∫ z, F z + C ∂μ) = _
    rw [integral_add hFint hCint, integral_const, probReal_univ, one_smul]
  have h2 : (∫ z, (BoundedContinuousFunction.const (CellSpace d × UnitCell d) C - F) z ∂μ) =
      C - ∫ z, F z ∂μ := by
    change (∫ z, C - F z ∂μ) = _
    rw [integral_sub hCint hFint, integral_const, probReal_univ, one_smul]
  rw [h1, h2]
  ring

theorem ballSource_tendsto (hd : 3 ≤ d)
    (h : BrownianSample P W Y (ballInitial d)) {R : ProbabilityMeasure (CellSpace d)}
    (hsrc : BallSourceLimit h R) (F : (CellSpace d × UnitCell d) →ᵇ ℝ) :
    Tendsto (fun n : ℕ => ∫ z, F z ∂seenUniform P (ballOccupation W Y n) (unitBall d)
        (ballTag h n) (ballMass d n)) atTop
      (𝓝 (∫ z, F z ∂((R : Measure (CellSpace d)).prod (cellUniform d)))) := by
  let C : ℝ := ‖F‖
  let Gp : (CellSpace d × UnitCell d) →ᵇ ℝ :=
    F + BoundedContinuousFunction.const (CellSpace d × UnitCell d) C
  let Gm : (CellSpace d × UnitCell d) →ᵇ ℝ :=
    BoundedContinuousFunction.const (CellSpace d × UnitCell d) C - F
  have hFnorm : ∀ z : CellSpace d × UnitCell d, |F z| ≤ ‖F‖ := by
    intro z
    simpa [Real.norm_eq_abs] using F.norm_coe_le_norm z
  have hGp_nn : ∀ z, 0 ≤ Gp z := by
    intro z
    change 0 ≤ F z + C
    have := hFnorm z
    dsimp only [C]
    linarith [(abs_le.mp this).1]
  have hGm_nn : ∀ z, 0 ≤ Gm z := by
    intro z
    change 0 ≤ C - F z
    have := hFnorm z
    dsimp only [C]
    linarith [(abs_le.mp this).2]
  have hconvp := seenUniform_tendsto_nonneg hd h hsrc hGp_nn
  have hconvm := seenUniform_tendsto_nonneg hd h hsrc hGm_nn
  let target : Measure (CellSpace d × UnitCell d) :=
    (R : Measure (CellSpace d)).prod (cellUniform d)
  have : IsProbabilityMeasure target := inferInstance
  have hlim : Tendsto (fun n : ℕ =>
      ((∫ z, Gp z ∂seenUniform P (ballOccupation W Y n) (unitBall d)
          (ballTag h n) (ballMass d n)) -
        (∫ z, Gm z ∂seenUniform P (ballOccupation W Y n) (unitBall d)
          (ballTag h n) (ballMass d n))) / 2) atTop
      (𝓝 (((∫ z, Gp z ∂target) - (∫ z, Gm z ∂target)) / 2)) :=
    (hconvp.sub hconvm).div_const 2
  have htarget : ((∫ z, Gp z ∂target) - (∫ z, Gm z ∂target)) / 2 =
      ∫ z, F z ∂target := by
    dsimp only [Gp, Gm, target, C]
    exact integral_split_boundedContinuous F ‖F‖
  have hlim' : Tendsto (fun n : ℕ =>
      ((∫ z, Gp z ∂seenUniform P (ballOccupation W Y n) (unitBall d)
          (ballTag h n) (ballMass d n)) -
        (∫ z, Gm z ∂seenUniform P (ballOccupation W Y n) (unitBall d)
          (ballTag h n) (ballMass d n))) / 2) atTop
      (𝓝 (∫ z, F z ∂target)) := by
    simpa only [htarget] using hlim
  have hlim'' : Tendsto (fun n : ℕ => ∫ z, F z ∂seenUniform P (ballOccupation W Y n)
      (unitBall d) (ballTag h n) (ballMass d n)) atTop
      (𝓝 (∫ z, F z ∂target)) := by
    refine hlim'.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have : IsProbabilityMeasure (seenUniform P (ballOccupation W Y n) (unitBall d)
        (ballTag h n) (ballMass d n)) := isProbabilityMeasure_seenUniform_ball hd h hn
    dsimp only [Gp, Gm, C]
    exact (integral_split_boundedContinuous
      (μ := seenUniform P (ballOccupation W Y n) (unitBall d) (ballTag h n)
        (ballMass d n)) F ‖F‖)
  simpa only [target] using hlim''

end
end SharpTorus
