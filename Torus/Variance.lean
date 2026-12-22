module

public import Torus.BallFirstMoment
public import Torus.PeriodicHeat
public import Torus.Volume
public import Torus.Compat

@[expose] public section

namespace SharpTorus

open Filter MeasureTheory ProbabilityTheory OMA.S_arxiv_2307_10325
open scoped NNReal ENNReal BigOperators Topology

noncomputable section

/-! ### Section 1: Elementary `L^2` centered variance and Cauchy--Schwarz lemmas -/

section L2Variance

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- Variance expansion `∫ (Z - m)^2 = ∫ Z^2 - m^2` for any `L^2` random variable on a
probability space, together with integrability of the centered square. -/
lemma integral_sub_mean_sq_eq [IsProbabilityMeasure P] {Z : Ω → ℝ}
    (hZ1 : Integrable Z P) (hZ2 : Integrable (fun ω => (Z ω) ^ 2) P) :
    Integrable (fun ω => (Z ω - ∫ ω', Z ω' ∂P) ^ 2) P ∧
      ∫ ω, (Z ω - ∫ ω', Z ω' ∂P) ^ 2 ∂P =
        (∫ ω, (Z ω) ^ 2 ∂P) - (∫ ω, Z ω ∂P) ^ 2 := by
  let m : ℝ := ∫ ω, Z ω ∂P
  have hexp : (fun ω => (Z ω - m) ^ 2) =
      fun ω => (Z ω) ^ 2 - (2 * m) * Z ω + m ^ 2 := by
    funext ω
    ring
  have hint_sub : Integrable (fun ω => (Z ω) ^ 2 - (2 * m) * Z ω) P :=
    hZ2.sub (hZ1.const_mul (2 * m))
  have hint_all : Integrable (fun ω => (Z ω - m) ^ 2) P := by
    rw [hexp]
    exact hint_sub.add (integrable_const (m ^ 2))
  refine ⟨hint_all, ?_⟩
  rw [hexp, integral_add hint_sub (integrable_const (m ^ 2)),
    integral_sub hZ2 (hZ1.const_mul (2 * m)), integral_const_mul, integral_const,
    probReal_univ, one_smul]
  dsimp only [m]
  ring

/-- Centered second moment is bounded by raw second moment: `∫ (Z - E[Z])^2 ≤ ∫ Z^2`. -/
lemma integral_sub_mean_sq_le [IsProbabilityMeasure P] {Z : Ω → ℝ}
    (hZ1 : Integrable Z P) (hZ2 : Integrable (fun ω => (Z ω) ^ 2) P) :
    ∫ ω, (Z ω - ∫ ω', Z ω' ∂P) ^ 2 ∂P ≤ ∫ ω, (Z ω) ^ 2 ∂P := by
  rw [(integral_sub_mean_sq_eq hZ1 hZ2).2]
  linarith [sq_nonneg (∫ ω, Z ω ∂P)]

/-- Variance of a finite sum of mutually independent `L^2` random variables equals the sum of
their variances (and is bounded by the sum of their raw second moments). -/
lemma integral_sum_sub_mean_sq_eq [IsProbabilityMeasure P] {ι : Type*}
    {Z : ι → Ω → ℝ} (hInd : iIndepFun Z P) (s : Finset ι)
    (hZ1 : ∀ i ∈ s, Integrable (Z i) P)
    (hZ2 : ∀ i ∈ s, Integrable (fun ω => (Z i ω) ^ 2) P) :
    Integrable (fun ω => (∑ i ∈ s, (Z i ω - ∫ ω', Z i ω' ∂P)) ^ 2) P ∧
      ∫ ω, (∑ i ∈ s, (Z i ω - ∫ ω', Z i ω' ∂P)) ^ 2 ∂P =
        ∑ i ∈ s, ∫ ω, (Z i ω - ∫ ω', Z i ω' ∂P) ^ 2 ∂P := by
  classical
  let m : ι → ℝ := fun i => ∫ ω', Z i ω' ∂P
  let Y : ι → Ω → ℝ := fun i ω => Z i ω - m i
  have hY_ind : iIndepFun Y P :=
    hInd.comp (fun i x => x - m i) (fun _ => measurable_id.sub measurable_const)
  have hY1 : ∀ i ∈ s, Integrable (Y i) P := fun i hi =>
    (hZ1 i hi).sub (integrable_const (m i))
  have hY2 : ∀ i ∈ s, Integrable (fun ω => (Y i ω) ^ 2) P := fun i hi =>
    (integral_sub_mean_sq_eq (hZ1 i hi) (hZ2 i hi)).1
  have hY_mean : ∀ i ∈ s, ∫ ω, Y i ω ∂P = 0 := fun i hi => by
    dsimp only [Y, m]
    rw [integral_sub (hZ1 i hi) (integrable_const _), integral_const, probReal_univ, one_smul,
      sub_self]
  have hprod_int : ∀ i ∈ s, ∀ j ∈ s, Integrable (fun ω => Y i ω * Y j ω) P := by
    intro i hi j hj
    by_cases hij : i = j
    · subst hij
      simpa only [pow_two] using hY2 i hi
    · exact (hY_ind.indepFun hij).integrable_mul (hY1 i hi) (hY1 j hj)
  have hexp : (fun ω => (∑ i ∈ s, Y i ω) ^ 2) =
      fun ω => ∑ i ∈ s, ∑ j ∈ s, Y i ω * Y j ω := by
    funext ω
    rw [pow_two, Finset.sum_mul_sum]
  have hint_all : Integrable (fun ω => (∑ i ∈ s, Y i ω) ^ 2) P := by
    rw [hexp]
    refine integrable_finsetSum s fun i hi => ?_
    exact integrable_finsetSum s fun j hj => hprod_int i hi j hj
  refine ⟨hint_all, ?_⟩
  rw [hexp, integral_finsetSum s fun i hi =>
    integrable_finsetSum s fun j hj => hprod_int i hi j hj]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [integral_finsetSum s fun j hj => hprod_int i hi j hj]
  have hdiag : ∀ j ∈ s, ∫ ω, Y i ω * Y j ω ∂P =
      if j = i then ∫ ω, (Y i ω) ^ 2 ∂P else 0 := by
    intro j hj
    by_cases hji : j = i
    · subst hji
      rw [if_pos rfl]
      simp only [pow_two]
    · rw [if_neg hji]
      have hij : i ≠ j := Ne.symm hji
      rw [(hY_ind.indepFun hij).integral_fun_mul_eq_mul_integral
        (hY1 i hi).aestronglyMeasurable (hY1 j hj).aestronglyMeasurable,
        hY_mean i hi, zero_mul]
  rw [Finset.sum_congr rfl hdiag, Finset.sum_ite_eq' s i, if_pos hi]

/-- Elementary `L^1 ≤ L^2` Cauchy--Schwarz inequality on a probability space:
`∫ |X| ≤ √(∫ X^2)` whenever `X` is measurable and `X^2` is integrable. -/
lemma integral_abs_le_sqrt_sq [IsProbabilityMeasure P] {X : Ω → ℝ}
    (hX_meas : AEStronglyMeasurable X P)
    (hX2 : Integrable (fun ω => (X ω) ^ 2) P) :
    Integrable (fun ω => |X ω|) P ∧
      ∫ ω, |X ω| ∂P ≤ Real.sqrt (∫ ω, (X ω) ^ 2 ∂P) := by
  have hX1 : Integrable (fun ω => |X ω|) P := by
    refine ((integrable_const (1 : ℝ)).add hX2).mono'
      (continuous_abs.comp_aestronglyMeasurable hX_meas) ?_
    refine Filter.Eventually.of_forall fun ω => ?_
    rw [Real.norm_eq_abs, abs_abs]
    change |X ω| ≤ 1 + (X ω) ^ 2
    have hsq : 0 ≤ (|X ω| - 1) ^ 2 := sq_nonneg _
    have habs_sq : |X ω| ^ 2 = (X ω) ^ 2 := sq_abs (X ω)
    nlinarith
  have hX2_abs : Integrable (fun ω => |X ω| ^ 2) P := by
    simpa only [sq_abs] using hX2
  have hvar := (integral_sub_mean_sq_eq hX1 hX2_abs).2
  have hvar_nn : 0 ≤ ∫ ω, (|X ω| - ∫ ω', |X ω'| ∂P) ^ 2 ∂P :=
    integral_nonneg fun ω => sq_nonneg _
  have hsq_le : (∫ ω, |X ω| ∂P) ^ 2 ≤ ∫ ω, (X ω) ^ 2 ∂P := by
    simp only [sq_abs] at hvar
    linarith
  have hmean_nn : 0 ≤ ∫ ω, |X ω| ∂P := integral_nonneg fun ω => abs_nonneg _
  refine ⟨hX1, ?_⟩
  rw [← Real.sqrt_sq hmean_nn]
  exact Real.sqrt_le_sqrt hsq_le

end L2Variance

/-! ### Section 2: `blowUp` set-evaluation and volume-scaling helpers -/

section BlowUpHelpers

variable {d : ℕ}

lemma blowUp_apply_eq (L : ℝ) (μ : Measure (Vec d)) {A : Set (Vec d)} (hA : MeasurableSet A) :
    blowUp L μ A = ENNReal.ofReal (L ^ 2) * μ ((L • ·) ⁻¹' A) := by
  unfold blowUp
  rw [Measure.smul_apply, smul_eq_mul, Measure.map_apply (measurable_const_smul L) hA]

lemma blowUp_apply_toReal (L : ℝ) (μ : Measure (Vec d)) {A : Set (Vec d)} (hA : MeasurableSet A) :
    (blowUp L μ A).toReal = L ^ 2 * (μ ((L • ·) ⁻¹' A)).toReal := by
  rw [blowUp_apply_eq L μ hA, ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg L)]

lemma preimage_smul_volume_eq {L : ℝ} (hL : 0 < L) (A : Set (Vec d)) :
    (volume : Measure (Vec d)) ((L • ·) ⁻¹' A) = ENNReal.ofReal ((L ^ d)⁻¹) * volume A := by
  rw [Measure.addHaar_preimage_smul (volume : Measure (Vec d)) hL.ne' A,
    Module.finrank_fin_fun ℝ, abs_of_pos (inv_pos.mpr (pow_pos hL d))]

lemma preimage_smul_volume_toReal {L : ℝ} (hL : 0 < L) (A : Set (Vec d)) :
    ((volume : Measure (Vec d)) ((L • ·) ⁻¹' A)).toReal = (L ^ d)⁻¹ * volume.real A := by
  rw [preimage_smul_volume_eq hL A, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (inv_nonneg.mpr (pow_nonneg hL.le d)), measureReal_def]

lemma preimage_smul_volume_le {L C r : ℝ} (hL : 0 < L)
    {A : Set (Vec d)} (hvol : volume A ≤ ENNReal.ofReal (C * r ^ d)) :
    (volume : Measure (Vec d)) ((L • ·) ⁻¹' A) ≤ ENNReal.ofReal (C * (r / L) ^ d) := by
  rw [preimage_smul_volume_eq hL A]
  calc
    ENNReal.ofReal ((L ^ d)⁻¹) * volume A
        ≤ ENNReal.ofReal ((L ^ d)⁻¹) * ENNReal.ofReal (C * r ^ d) := by gcongr
    _ = ENNReal.ofReal ((L ^ d)⁻¹ * (C * r ^ d)) := by
          rw [← ENNReal.ofReal_mul (inv_nonneg.mpr (pow_nonneg hL.le d))]
    _ = ENNReal.ofReal (C * (r / L) ^ d) := by
          congr 1
          rw [div_pow]
          ring

lemma preimage_smul_subset_unitBall {L : ℝ} (hL : 0 < L) {A : Set (Vec d)}
    (hAsub : A ⊆ openBallAt d L) :
    (L • ·) ⁻¹' A ⊆ unitBall d := by
  intro x hx
  have hmem : L • x ∈ openBallAt d L := hAsub hx
  change euclideanNorm (L • x) < L at hmem
  change euclideanNorm x < 1
  rwa [euclideanNorm_smul_pos hL, mul_lt_iff_lt_one_right hL] at hmem

lemma preimage_smul_subset_fundamentalCube {L : ℝ} (hL : 0 < L) {A : Set (Vec d)}
    (hAsub : A ⊆ box (0 : Vec d) L) :
    (L • ·) ⁻¹' A ⊆ fundamentalCube d := by
  intro x hx j
  have hmem := mem_box.mp (hAsub hx) j
  simp only [Pi.zero_apply, zero_add, Pi.smul_apply, smul_eq_mul] at hmem
  exact ⟨nonneg_of_mul_nonneg_right hmem.1 hL, (mul_lt_iff_lt_one_right hL).mp hmem.2⟩

end BlowUpHelpers

/-! ### Section 3: Quantitative centered variance for ball occupation (unscaled and `blowUp`) -/

section BallVariance

variable {d : ℕ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  {W : Motion d Ω} {Y : ℕ → Ω → Vec d}

/-- Explicit dimensional constant in the ball centered variance bound. -/
def ballVarConst (d : ℕ) (C : ℝ) : ℝ :=
  2 * (1 + 2 * (C * (2 * Real.pi) ^ (-(d : ℝ) / 2)) / ((d : ℝ) - 2))

lemma ballVarConst_pos {d : ℕ} (hd : 3 ≤ d) {C : ℝ} (hC : 0 ≤ C) :
    0 < ballVarConst d C := by
  have hd_real : (2 : ℝ) < (d : ℝ) := by
    have : 2 < d := by omega
    exact Nat.ofNat_lt_cast.mpr this
  have hsub : (0 : ℝ) < (d : ℝ) - 2 := by linarith
  have hterm : 0 ≤ 2 * (C * (2 * Real.pi) ^ (-(d : ℝ) / 2)) / ((d : ℝ) - 2) := by positivity
  unfold ballVarConst
  linarith

lemma singleOccupation_first_moment_apply (hd : 3 ≤ d)
    (hS : BrownianSample P W Y (ballInitial d)) (i : ℕ)
    {B : Set (Vec d)} (hB : MeasurableSet B) (hBsub : B ⊆ unitBall d) :
    ∫⁻ ω, Measure.map (path W Y i ω) (volume.restrict (Set.Ici (0 : ℝ))) B ∂P =
      ENNReal.ofReal ((ballCapacity d)⁻¹) * volume B := by
  have h := singleOccupation_first_moment_lintegral hd hS i (F := B.indicator 1)
    (measurable_const.indicator hB)
  have hLHS : ∀ ω,
      (∫⁻ y in unitBall d, B.indicator (1 : Vec d → ℝ≥0∞) y
          ∂Measure.map (path W Y i ω) (volume.restrict (Set.Ici (0 : ℝ)))) =
        Measure.map (path W Y i ω) (volume.restrict (Set.Ici (0 : ℝ))) B := by
    intro ω
    rw [lintegral_indicator hB, Measure.restrict_restrict hB, Set.inter_eq_self_of_subset_left hBsub]
    simp only [Pi.one_apply, setLIntegral_one]
  have hRHS :
      (∫⁻ y in unitBall d, B.indicator (1 : Vec d → ℝ≥0∞) y ∂(volume : Measure (Vec d))) =
        volume B := by
    rw [lintegral_indicator hB, Measure.restrict_restrict hB, Set.inter_eq_self_of_subset_left hBsub]
    simp only [Pi.one_apply, setLIntegral_one]
  simp_rw [hLHS] at h
  rwa [hRHS] at h

lemma singleOccupation_first_moment_toReal (hd : 3 ≤ d)
    (hS : BrownianSample P W Y (ballInitial d)) (i : ℕ)
    {B : Set (Vec d)} (hB : MeasurableSet B) (hBsub : B ⊆ unitBall d) :
    Integrable (fun ω => (Measure.map (path W Y i ω)
        (volume.restrict (Set.Ici (0 : ℝ))) B).toReal) P ∧
      ∫ ω, (Measure.map (path W Y i ω) (volume.restrict (Set.Ici (0 : ℝ))) B).toReal ∂P =
        (ballCapacity d)⁻¹ * (volume B).toReal := by
  have hd2 : 2 < d := by omega
  have hcap_pos : 0 < ballCapacity d := ballCapacity_pos hd2
  have hvol_ne : (volume : Measure (Vec d)) B ≠ ⊤ :=
    ne_top_of_le_ne_top (volume_unitBall_ne_top d) (measure_mono hBsub)
  have hmeas : AEMeasurable (fun ω =>
      Measure.map (path W Y i ω) (volume.restrict (Set.Ici (0 : ℝ))) B) P :=
    (Measure.measurable_coe hB).comp_aemeasurable
      (brownianSample_aemeasurable_singleOccupation hS i)
  have hlint := singleOccupation_first_moment_apply hd hS i hB hBsub
  have hlt : ∫⁻ ω, Measure.map (path W Y i ω) (volume.restrict (Set.Ici (0 : ℝ))) B ∂P ≠ ⊤ := by
    rw [hlint]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hvol_ne
  have hfin : ∀ᵐ ω ∂P,
      Measure.map (path W Y i ω) (volume.restrict (Set.Ici (0 : ℝ))) B < ⊤ :=
    ae_lt_top' hmeas hlt
  refine ⟨integrable_toReal_of_lintegral_ne_top hmeas hlt, ?_⟩
  rw [integral_toReal hmeas hfin, hlint, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (inv_nonneg.mpr hcap_pos.le)]

lemma singleOccupation_second_moment_toReal_le (hd : 3 ≤ d)
    (hS : BrownianSample P W Y (ballInitial d)) (i : ℕ)
    {B : Set (Vec d)} (hB : MeasurableSet B) (hBsub : B ⊆ unitBall d)
    {C ρ : ℝ} (hC : 0 ≤ C) (hρ : 0 < ρ)
    (hvol : volume B ≤ ENNReal.ofReal (C * ρ ^ d)) :
    Integrable (fun ω => ((Measure.map (path W Y i ω)
        (volume.restrict (Set.Ici (0 : ℝ))) B).toReal) ^ 2) P ∧
      ∫ ω, ((Measure.map (path W Y i ω)
          (volume.restrict (Set.Ici (0 : ℝ))) B).toReal) ^ 2 ∂P ≤
        ballVarConst d C * ρ ^ 2 * ((ballCapacity d)⁻¹ * (volume B).toReal) := by
  have hd2 : 2 < d := by omega
  have hcap_pos : 0 < ballCapacity d := ballCapacity_pos hd2
  have hvol_ne : (volume : Measure (Vec d)) B ≠ ⊤ :=
    ne_top_of_le_ne_top (volume_unitBall_ne_top d) (measure_mono hBsub)
  have hmeas1 : AEMeasurable (fun ω =>
      Measure.map (path W Y i ω) (volume.restrict (Set.Ici (0 : ℝ))) B) P :=
    (Measure.measurable_coe hB).comp_aemeasurable
      (brownianSample_aemeasurable_singleOccupation hS i)
  have hmeas2 : AEMeasurable (fun ω =>
      (Measure.map (path W Y i ω) (volume.restrict (Set.Ici (0 : ℝ))) B) ^ 2) P :=
    hmeas1.pow_const 2
  have hbound_enn := singleOccupation_second_moment_le hd2 hS i hB hC hρ hvol
  rw [singleOccupation_first_moment_apply hd hS i hB hBsub] at hbound_enn
  have hfactor :
      (2 : ℝ≥0∞) * ENNReal.ofReal
          ((1 + 2 * (C * (2 * Real.pi) ^ (-(d : ℝ) / 2)) / ((d : ℝ) - 2)) * ρ ^ 2) =
        ENNReal.ofReal (ballVarConst d C * ρ ^ 2) := by
    have h2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
    rw [h2, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
    congr 1
    unfold ballVarConst
    ring
  rw [hfactor] at hbound_enn
  have hlt : ∫⁻ ω, (Measure.map (path W Y i ω)
      (volume.restrict (Set.Ici (0 : ℝ))) B) ^ 2 ∂P ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ hbound_enn
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hvol_ne)
  have hfin : ∀ᵐ ω ∂P,
      (Measure.map (path W Y i ω) (volume.restrict (Set.Ici (0 : ℝ))) B) ^ 2 < ⊤ :=
    ae_lt_top' hmeas2 hlt
  have hpow_eq : (fun ω => ((Measure.map (path W Y i ω)
      (volume.restrict (Set.Ici (0 : ℝ))) B).toReal) ^ 2) =
      fun ω => ((Measure.map (path W Y i ω)
        (volume.restrict (Set.Ici (0 : ℝ))) B) ^ 2).toReal := by
    funext ω
    exact (ENNReal.toReal_pow _ 2).symm
  rw [hpow_eq]
  refine ⟨integrable_toReal_of_lintegral_ne_top hmeas2 hlt, ?_⟩
  rw [integral_toReal hmeas2 hfin]
  have hbound_ne : ENNReal.ofReal (ballVarConst d C * ρ ^ 2) *
      (ENNReal.ofReal ((ballCapacity d)⁻¹) * volume B) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hvol_ne)
  have htoReal := ENNReal.toReal_mono hbound_ne hbound_enn
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (mul_nonneg (ballVarConst_pos hd hC).le (sq_nonneg ρ)),
    ENNReal.toReal_ofReal (inv_nonneg.mpr hcap_pos.le)] at htoReal
  exact htoReal

/-- Quantitative centered variance bound for unscaled `ballOccupation W Y n ω B` on any
measurable subset `B ⊆ unitBall d` with `volume B ≤ ENNReal.ofReal (C * ρ ^ d)`. -/
theorem ballOccupation_variance_le (hd : 3 ≤ d)
    (hS : BrownianSample P W Y (ballInitial d)) (n : ℕ)
    {B : Set (Vec d)} (hB : MeasurableSet B) (hBsub : B ⊆ unitBall d)
    {C ρ : ℝ} (hC : 0 ≤ C) (hρ : 0 < ρ)
    (hvol : volume B ≤ ENNReal.ofReal (C * ρ ^ d)) :
    Integrable (fun ω => ((ballOccupation W Y n ω B).toReal -
        ((n : ℝ) / ballCapacity d) * (volume B).toReal) ^ 2) P ∧
      ∫ ω, ((ballOccupation W Y n ω B).toReal -
          ((n : ℝ) / ballCapacity d) * (volume B).toReal) ^ 2 ∂P ≤
        ballVarConst d C * ρ ^ 2 * (((n : ℝ) / ballCapacity d) * (volume B).toReal) := by
  have : IsProbabilityMeasure P := brownianSample_isProbabilityMeasure hS
  let Z : ℕ → Ω → ℝ := fun i ω =>
    (Measure.map (path W Y i ω) (volume.restrict (Set.Ici (0 : ℝ))) B).toReal
  have hInd : iIndepFun Z P :=
    (brownianSample_iIndepFun_singleOccupation hS).comp
      (fun _ ν => (ν B).toReal) (fun _ => ENNReal.measurable_toReal.comp (Measure.measurable_coe hB))
  have hZ1 : ∀ i ∈ Finset.range n, Integrable (Z i) P := fun i _ =>
    (singleOccupation_first_moment_toReal hd hS i hB hBsub).1
  have hZ2 : ∀ i ∈ Finset.range n, Integrable (fun ω => (Z i ω) ^ 2) P := fun i _ =>
    (singleOccupation_second_moment_toReal_le hd hS i hB hBsub hC hρ hvol).1
  have hZ_mean : ∀ i : ℕ, ∫ ω, Z i ω ∂P = (ballCapacity d)⁻¹ * (volume B).toReal := fun i =>
    (singleOccupation_first_moment_toReal hd hS i hB hBsub).2
  have hsum_var := integral_sum_sub_mean_sq_eq hInd (Finset.range n) hZ1 hZ2
  have hvol_ne : (volume : Measure (Vec d)) B ≠ ⊤ :=
    ne_top_of_le_ne_top (volume_unitBall_ne_top d) (measure_mono hBsub)
  have hfin_all : ∀ᵐ ω ∂P, ∀ i ∈ Finset.range n,
      Measure.map (path W Y i ω) (volume.restrict (Set.Ici (0 : ℝ))) B ≠ ⊤ := by
    filter_upwards [ae_ballOccupation_apply_ne_top hd hS n hB hvol_ne] with ω hω i hi
    intro htop
    apply hω
    unfold ballOccupation
    rw [Measure.finsetSum_apply]
    exact eq_top_iff.mpr (htop ▸ Finset.single_le_sum
      (f := fun k => Measure.map (path W Y k ω) (volume.restrict (Set.Ici (0 : ℝ))) B)
      (fun _ _ => zero_le) hi)
  have hae_eq : (fun ω => (∑ i ∈ Finset.range n, (Z i ω - ∫ ω', Z i ω' ∂P)) ^ 2) =ᵐ[P]
      fun ω => ((ballOccupation W Y n ω B).toReal -
        ((n : ℝ) / ballCapacity d) * (volume B).toReal) ^ 2 := by
    filter_upwards [hfin_all] with ω hω
    congr 1
    rw [Finset.sum_sub_distrib]
    simp_rw [hZ_mean]
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hocc : (ballOccupation W Y n ω B).toReal = ∑ i ∈ Finset.range n, Z i ω := by
      unfold ballOccupation
      rw [Measure.finsetSum_apply, ENNReal.toReal_sum hω]
    rw [hocc]
    ring
  refine ⟨hsum_var.1.congr hae_eq, ?_⟩
  rw [← integral_congr_ae hae_eq, hsum_var.2]
  calc
    ∑ i ∈ Finset.range n, ∫ ω, (Z i ω - ∫ ω', Z i ω' ∂P) ^ 2 ∂P
        ≤ ∑ i ∈ Finset.range n, ∫ ω, (Z i ω) ^ 2 ∂P :=
          Finset.sum_le_sum fun i hi => integral_sub_mean_sq_le (hZ1 i hi) (hZ2 i hi)
    _ ≤ ∑ _i ∈ Finset.range n,
          ballVarConst d C * ρ ^ 2 * ((ballCapacity d)⁻¹ * (volume B).toReal) :=
          Finset.sum_le_sum fun i _ =>
            (singleOccupation_second_moment_toReal_le hd hS i hB hBsub hC hρ hvol).2
    _ = ballVarConst d C * ρ ^ 2 * (((n : ℝ) / ballCapacity d) * (volume B).toReal) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          ring

/-- Exact first moment of the blown-up ball occupation on any measurable `A ⊆ openBallAt d L`
at the critical scale `L = lengthAt d (n / ballCapacity d)`. -/
theorem ball_blowUp_first_moment (hd : 3 ≤ d)
    (hS : BrownianSample P W Y (ballInitial d)) {n : ℕ} (hn : 0 < n)
    {A : Set (Vec d)} (hA : MeasurableSet A)
    (hAsub : A ⊆ openBallAt d (lengthAt d ((n : ℝ) / ballCapacity d))) :
    let L := lengthAt d ((n : ℝ) / ballCapacity d)
    ∫ ω, (blowUp L (ballOccupation W Y n ω) A).toReal ∂P = volume.real A := by
  dsimp only
  have hx : 0 < (n : ℝ) / ballCapacity d := div_pos (by positivity) (capacity_pos hd)
  let L : ℝ := lengthAt d ((n : ℝ) / ballCapacity d)
  have hL : 0 < L := Real.rpow_pos_of_pos hx _
  let B : Set (Vec d) := (L • ·) ⁻¹' A
  have hB : MeasurableSet B := hA.preimage (measurable_const_smul L)
  have hBsub : B ⊆ unitBall d := preimage_smul_subset_unitBall hL hAsub
  have hL_eq : L ^ 2 * ((n : ℝ) / ballCapacity d) = L ^ d := time_eq_volume hd hx
  have hLd_pos : 0 < L ^ d := pow_pos hL d
  change ∫ ω, (blowUp L (ballOccupation W Y n ω) A).toReal ∂P = volume.real A
  simp_rw [blowUp_apply_toReal L _ hA]
  rw [integral_const_mul, ballOccupation_first_moment_toReal hd hS n hB hBsub,
    preimage_smul_volume_toReal hL A]
  calc
    L ^ 2 * ((n : ℝ) / ballCapacity d * ((L ^ d)⁻¹ * volume.real A))
        = (L ^ 2 * ((n : ℝ) / ballCapacity d)) * (L ^ d)⁻¹ * volume.real A := by ring
    _ = L ^ d * (L ^ d)⁻¹ * volume.real A := by rw [hL_eq]
    _ = volume.real A := by rw [mul_inv_cancel₀ hLd_pos.ne', one_mul]

/-- Scale-invariant centered variance bound for the blown-up ball occupation on ANY measurable
`A ⊆ openBallAt d L` with `volume A ≤ ENNReal.ofReal (C * r ^ d)` at every local scale `r > 0`. -/
theorem ball_blowUp_variance_le (hd : 3 ≤ d)
    (hS : BrownianSample P W Y (ballInitial d)) {n : ℕ} (hn : 0 < n)
    {A : Set (Vec d)} (hA : MeasurableSet A)
    (hAsub : A ⊆ openBallAt d (lengthAt d ((n : ℝ) / ballCapacity d)))
    {C r : ℝ} (hC : 0 ≤ C) (hr : 0 < r)
    (hvol : volume A ≤ ENNReal.ofReal (C * r ^ d)) :
    let L := lengthAt d ((n : ℝ) / ballCapacity d)
    Integrable (fun ω => ((blowUp L (ballOccupation W Y n ω) A).toReal - volume.real A) ^ 2) P ∧
      ∫ ω, ((blowUp L (ballOccupation W Y n ω) A).toReal - volume.real A) ^ 2 ∂P ≤
        ballVarConst d C * volume.real A * r ^ 2 := by
  dsimp only
  have hx : 0 < (n : ℝ) / ballCapacity d := div_pos (by positivity) (capacity_pos hd)
  let L : ℝ := lengthAt d ((n : ℝ) / ballCapacity d)
  have hL : 0 < L := Real.rpow_pos_of_pos hx _
  have hL_eq : L ^ 2 * ((n : ℝ) / ballCapacity d) = L ^ d := time_eq_volume hd hx
  have hLd_pos : 0 < L ^ d := pow_pos hL d
  let B : Set (Vec d) := (L • ·) ⁻¹' A
  have hB : MeasurableSet B := hA.preimage (measurable_const_smul L)
  have hBsub : B ⊆ unitBall d := preimage_smul_subset_unitBall hL hAsub
  have hBvol : volume B ≤ ENNReal.ofReal (C * (r / L) ^ d) :=
    preimage_smul_volume_le hL hvol
  have hvar := ballOccupation_variance_le hd hS n hB hBsub hC (div_pos hr hL) hBvol
  have hmean_eq : L ^ 2 * (((n : ℝ) / ballCapacity d) * (volume B).toReal) = volume.real A := by
    rw [preimage_smul_volume_toReal hL A]
    calc
      L ^ 2 * ((n : ℝ) / ballCapacity d * ((L ^ d)⁻¹ * volume.real A))
          = (L ^ 2 * ((n : ℝ) / ballCapacity d)) * (L ^ d)⁻¹ * volume.real A := by ring
      _ = L ^ d * (L ^ d)⁻¹ * volume.real A := by rw [hL_eq]
      _ = volume.real A := by rw [mul_inv_cancel₀ hLd_pos.ne', one_mul]
  have hscale_fun :
      (fun ω => ((blowUp L (ballOccupation W Y n ω) A).toReal - volume.real A) ^ 2) =
        fun ω => L ^ 4 * ((ballOccupation W Y n ω B).toReal -
          ((n : ℝ) / ballCapacity d) * (volume B).toReal) ^ 2 := by
    funext ω
    rw [blowUp_apply_toReal L _ hA, ← hmean_eq]
    ring
  rw [hscale_fun]
  refine ⟨hvar.1.const_mul (L ^ 4), ?_⟩
  rw [integral_const_mul]
  calc
    L ^ 4 * ∫ ω, ((ballOccupation W Y n ω B).toReal -
        ((n : ℝ) / ballCapacity d) * (volume B).toReal) ^ 2 ∂P
        ≤ L ^ 4 * (ballVarConst d C * (r / L) ^ 2 *
            (((n : ℝ) / ballCapacity d) * (volume B).toReal)) :=
          mul_le_mul_of_nonneg_left hvar.2 (by positivity)
    _ = ballVarConst d C * (L ^ 2 * (((n : ℝ) / ballCapacity d) * (volume B).toReal)) *
          (L ^ 2 * (r / L) ^ 2) := by ring
    _ = ballVarConst d C * volume.real A * r ^ 2 := by
          rw [hmean_eq, div_pow]
          have hL2 : L ^ 2 * (r ^ 2 / L ^ 2) = r ^ 2 := by field_simp [hL.ne']
          rw [hL2]

/-- Exact first moment of the blown-up ball occupation on any cube `box x r ⊆ openBallAt d L`. -/
theorem ball_blowUp_box_first_moment (hd : 3 ≤ d)
    (hS : BrownianSample P W Y (ballInitial d)) {n : ℕ} (hn : 0 < n)
    {x : Vec d} {r : ℝ} (hr : 0 < r)
    (hsub : box x r ⊆ openBallAt d (lengthAt d ((n : ℝ) / ballCapacity d))) :
    let L := lengthAt d ((n : ℝ) / ballCapacity d)
    ∫ ω, (blowUp L (ballOccupation W Y n ω) (box x r)).toReal ∂P = r ^ d := by
  dsimp only
  rw [ball_blowUp_first_moment hd hS hn (box_measurable x r) hsub, box_real_volume x hr.le]

/-- Quantitative centered variance bound on rescaled cube mass `box x r ⊆ openBallAt d L` for
ball occupation at every local scale `r > 0`:
`E[(ζ_L(box x r) - r^d)^2] ≤ ballVarConst d 1 * r^(d + 2)`. -/
theorem ball_blowUp_box_variance_le (hd : 3 ≤ d)
    (hS : BrownianSample P W Y (ballInitial d)) {n : ℕ} (hn : 0 < n)
    {x : Vec d} {r : ℝ} (hr : 0 < r)
    (hsub : box x r ⊆ openBallAt d (lengthAt d ((n : ℝ) / ballCapacity d))) :
    let L := lengthAt d ((n : ℝ) / ballCapacity d)
    Integrable (fun ω => ((blowUp L (ballOccupation W Y n ω) (box x r)).toReal - r ^ d) ^ 2) P ∧
      ∫ ω, ((blowUp L (ballOccupation W Y n ω) (box x r)).toReal - r ^ d) ^ 2 ∂P ≤
        ballVarConst d 1 * r ^ (d + 2) := by
  dsimp only
  have hvol : (volume : Measure (Vec d)) (box x r) ≤ ENNReal.ofReal (1 * r ^ d) := by
    rw [box_volume, one_mul, ENNReal.ofReal_pow hr.le]
  have hvar := ball_blowUp_variance_le hd hS hn (box_measurable x r) hsub zero_le_one hr hvol
  rw [box_real_volume x hr.le] at hvar
  refine ⟨hvar.1, hvar.2.trans_eq ?_⟩
  rw [pow_add]
  ring

/-- `L^1` cube mass-fluctuation bound for rescaled ball occupation at every local scale `r > 0`:
`E[|ζ_L(box x r) - r^d|] ≤ √(ballVarConst d 1) * r^((d + 2)/2)`. -/
theorem ball_blowUp_box_abs_le (hd : 3 ≤ d)
    (hS : BrownianSample P W Y (ballInitial d)) {n : ℕ} (hn : 0 < n)
    {x : Vec d} {r : ℝ} (hr : 0 < r)
    (hsub : box x r ⊆ openBallAt d (lengthAt d ((n : ℝ) / ballCapacity d))) :
    let L := lengthAt d ((n : ℝ) / ballCapacity d)
    Integrable (fun ω => |(blowUp L (ballOccupation W Y n ω) (box x r)).toReal - r ^ d|) P ∧
      ∫ ω, |(blowUp L (ballOccupation W Y n ω) (box x r)).toReal - r ^ d| ∂P ≤
        Real.sqrt (ballVarConst d 1) * r ^ (((d : ℝ) + 2) / 2) := by
  dsimp only
  have : IsProbabilityMeasure P := brownianSample_isProbabilityMeasure hS
  let L : ℝ := lengthAt d ((n : ℝ) / ballCapacity d)
  have hvar := ball_blowUp_box_variance_le hd hS hn hr hsub
  have hmeas_occ : AEMeasurable (fun ω =>
      (blowUp L (ballOccupation W Y n ω) (box x r)).toReal) P := by
    simp_rw [blowUp_apply_toReal L _ (box_measurable x r)]
    have hB := (box_measurable x r).preimage (measurable_const_smul L)
    exact aemeasurable_const.mul (ENNReal.measurable_toReal.comp_aemeasurable
      ((Measure.measurable_coe hB).comp_aemeasurable
        (brownianSample_aemeasurable_ballOccupation hS n)))
  have hmeas_diff : AEStronglyMeasurable
      (fun ω => (blowUp L (ballOccupation W Y n ω) (box x r)).toReal - r ^ d) P :=
    (hmeas_occ.sub aemeasurable_const).aestronglyMeasurable
  have hcs := integral_abs_le_sqrt_sq hmeas_diff hvar.1
  refine ⟨hcs.1, hcs.2.trans ?_⟩
  calc
    Real.sqrt (∫ ω, ((blowUp L (ballOccupation W Y n ω) (box x r)).toReal - r ^ d) ^ 2 ∂P)
        ≤ Real.sqrt (ballVarConst d 1 * r ^ (d + 2)) := Real.sqrt_le_sqrt hvar.2
    _ = Real.sqrt (ballVarConst d 1) * Real.sqrt (r ^ (d + 2)) :=
          Real.sqrt_mul (ballVarConst_pos hd zero_le_one).le _
    _ = Real.sqrt (ballVarConst d 1) * r ^ (((d : ℝ) + 2) / 2) := by
          congr 1
          rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast r (d + 2), ← Real.rpow_mul hr.le]
          congr 1
          push_cast
          ring

/-- Relative variance bound on rescaled ball cube mass:
`E[((ζ_L(box x r) - r^d) / r^d)^2] ≤ ballVarConst d 1 * r^(2 - d)`. -/
theorem ball_blowUp_box_rel_variance_le (hd : 3 ≤ d)
    (hS : BrownianSample P W Y (ballInitial d)) {n : ℕ} (hn : 0 < n)
    {x : Vec d} {r : ℝ} (hr : 0 < r)
    (hsub : box x r ⊆ openBallAt d (lengthAt d ((n : ℝ) / ballCapacity d))) :
    let L := lengthAt d ((n : ℝ) / ballCapacity d)
    ∫ ω, (((blowUp L (ballOccupation W Y n ω) (box x r)).toReal - r ^ d) / r ^ d) ^ 2 ∂P ≤
      ballVarConst d 1 * r ^ (2 - (d : ℝ)) := by
  dsimp only
  let L : ℝ := lengthAt d ((n : ℝ) / ballCapacity d)
  have hvar := (ball_blowUp_box_variance_le hd hS hn hr hsub).2
  have hrd_pos : 0 < r ^ d := pow_pos hr d
  have hrew : ∀ ω,
      (((blowUp L (ballOccupation W Y n ω) (box x r)).toReal - r ^ d) / r ^ d) ^ 2 =
        (r ^ d) ^ (-2 : ℤ) *
          ((blowUp L (ballOccupation W Y n ω) (box x r)).toReal - r ^ d) ^ 2 := fun ω => by
    rw [div_pow, zpow_neg, zpow_ofNat, div_eq_inv_mul]
  change ∫ ω, (((blowUp L (ballOccupation W Y n ω) (box x r)).toReal - r ^ d) / r ^ d) ^ 2 ∂P ≤ _
  simp_rw [hrew]
  rw [integral_const_mul]
  calc
    (r ^ d) ^ (-2 : ℤ) *
        ∫ ω, ((blowUp L (ballOccupation W Y n ω) (box x r)).toReal - r ^ d) ^ 2 ∂P
        ≤ (r ^ d) ^ (-2 : ℤ) * (ballVarConst d 1 * r ^ (d + 2)) :=
          mul_le_mul_of_nonneg_left hvar (by positivity)
    _ = ballVarConst d 1 * r ^ (2 - (d : ℝ)) := by
          rw [zpow_neg, zpow_ofNat, ← Real.rpow_natCast r d, ← Real.rpow_natCast r (d + 2),
            ← Real.rpow_natCast (r ^ (d : ℝ)) 2, ← Real.rpow_mul hr.le,
            ← Real.rpow_neg hr.le]
          have hmul : r ^ (-((d : ℝ) * (2 : ℕ))) * (ballVarConst d 1 * r ^ ((d + 2 : ℕ) : ℝ)) =
              ballVarConst d 1 * (r ^ (-((d : ℝ) * (2 : ℕ))) * r ^ ((d + 2 : ℕ) : ℝ)) := by ring
          rw [hmul, ← Real.rpow_add hr]
          congr 2
          push_cast
          ring

/-- Excess-mass transport rate per unit volume for rescaled ball cube mass at every scale `r > 0`:
`r^p * E[|ζ_L(box x r) - r^d|] / r^d ≤ √(ballVarConst d 1) * r^(p - (d - 2)/2)`. -/
theorem ball_blowUp_box_excess_cost_le (hd : 3 ≤ d)
    (hS : BrownianSample P W Y (ballInitial d)) {n : ℕ} (hn : 0 < n)
    {x : Vec d} {r : ℝ} (hr : 0 < r) (p : ℝ)
    (hsub : box x r ⊆ openBallAt d (lengthAt d ((n : ℝ) / ballCapacity d))) :
    let L := lengthAt d ((n : ℝ) / ballCapacity d)
    r ^ p * (∫ ω, |(blowUp L (ballOccupation W Y n ω) (box x r)).toReal - r ^ d| ∂P) / r ^ d ≤
      Real.sqrt (ballVarConst d 1) * r ^ (p - ((d : ℝ) - 2) / 2) := by
  dsimp only
  have habs := (ball_blowUp_box_abs_le hd hS hn hr hsub).2
  have hrd_pos : 0 < r ^ d := pow_pos hr d
  have hrp_nn : 0 ≤ r ^ p := Real.rpow_nonneg hr.le p
  calc
    r ^ p * (∫ ω, |(blowUp _ (ballOccupation W Y n ω) (box x r)).toReal - r ^ d| ∂P) / r ^ d
        ≤ r ^ p * (Real.sqrt (ballVarConst d 1) * r ^ (((d : ℝ) + 2) / 2)) / r ^ d := by
          gcongr
    _ = Real.sqrt (ballVarConst d 1) * (r ^ p * r ^ (((d : ℝ) + 2) / 2) / r ^ (d : ℝ)) := by
          rw [Real.rpow_natCast]
          ring
    _ = Real.sqrt (ballVarConst d 1) * r ^ (p - ((d : ℝ) - 2) / 2) := by
          congr 1
          rw [← Real.rpow_add hr, ← Real.rpow_sub hr]
          congr 1
          ring

end BallVariance

/-! ### Section 4: Quantitative centered variance for torus occupation via `PeriodicHeat` -/

section TorusVariance

variable {d : ℕ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  {W : Motion d Ω} {Y : ℕ → Ω → Vec d}

/-- Explicit dimensional constant in the torus centered variance bound, built from
`torusHeatConst d` (from `Torus.PeriodicHeat`). -/
def torusVarConst (d : ℕ) (C : ℝ) : ℝ :=
  4 * (1 + 2 * (torusHeatConst d * C) / ((d : ℝ) - 2))

lemma torusVarConst_pos {d : ℕ} (hd : 3 ≤ d) {C : ℝ} (hC : 0 ≤ C) :
    0 < torusVarConst d C := by
  have hd_real : (2 : ℝ) < (d : ℝ) := by
    have : 2 < d := by omega
    exact Nat.ofNat_lt_cast.mpr this
  have hsub : (0 : ℝ) < (d : ℝ) - 2 := by linarith
  have htc : 0 < torusHeatConst d := torusHeatConst_pos d
  have hterm : 0 ≤ 2 * (torusHeatConst d * C) / ((d : ℝ) - 2) := by positivity
  unfold torusVarConst
  linarith

lemma lintegral_Icc_sub_eq {T : ℝ} (hT : 0 ≤ T) :
    ∫⁻ s : ℝ in Set.Icc (0 : ℝ) T, ENNReal.ofReal (T - s) = ENNReal.ofReal (T ^ 2 / 2) := by
  rw [← Measure.restrict_congr_set Ioc_ae_eq_Icc]
  have hcont : ContinuousOn (fun s : ℝ => T - s) (Set.Icc (0 : ℝ) T) :=
    (continuous_const.sub continuous_id).continuousOn
  have hint : IntegrableOn (fun s : ℝ => T - s) (Set.Ioc (0 : ℝ) T) :=
    hcont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioc (0 : ℝ) T)] (fun s : ℝ => T - s) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    change 0 ≤ T - s
    linarith [hs.2]
  have hid : IntervalIntegrable (fun s : ℝ => s) volume 0 T :=
    continuous_id.intervalIntegrable 0 T
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn, ← intervalIntegral.integral_of_le hT,
    intervalIntegral.integral_sub intervalIntegrable_const hid,
    intervalIntegral.integral_const, integral_id]
  congr 1
  simp only [sub_zero, smul_eq_mul]
  ring

lemma lintegral_Ioc_min_rpow_le {d : ℕ} (hd : 2 < d) {K ρ s T : ℝ} (hK : 0 ≤ K) (hρ : 0 < ρ) :
    ∫⁻ t : ℝ in Set.Ioc s T,
        ENNReal.ofReal (2 * min 1 (K * ρ ^ d * (t - s) ^ (-(d : ℝ) / 2))) ≤
      ENNReal.ofReal (2 * (1 + 2 * K / ((d : ℝ) - 2)) * ρ ^ 2) := by
  let φ : ℝ → ℝ≥0∞ := fun w => ENNReal.ofReal (2 * min 1 (K * ρ ^ d * w ^ (-(d : ℝ) / 2)))
  have hshift_eq : ∫⁻ t : ℝ in Set.Ioc s T, φ (t - s) =
      ∫⁻ w : ℝ in Set.Ioc (0 : ℝ) (T - s), φ w := by
    have hshift := lintegral_add_left_eq_self (μ := (volume : Measure ℝ))
      (fun t => (Set.Ioc s T).indicator (fun t => φ (t - s)) t) s
    rw [← lintegral_indicator measurableSet_Ioc, ← hshift, ← lintegral_indicator measurableSet_Ioc]
    refine lintegral_congr fun w => ?_
    by_cases hw : w ∈ Set.Ioc (0 : ℝ) (T - s)
    · have hsw : s + w ∈ Set.Ioc s T := by
        simp only [Set.mem_Ioc] at hw ⊢
        constructor <;> linarith
      rw [Set.indicator_of_mem hsw, Set.indicator_of_mem hw, add_sub_cancel_left]
    · have hsw : s + w ∉ Set.Ioc s T := by
        intro hmem
        apply hw
        simp only [Set.mem_Ioc] at hmem ⊢
        constructor <;> linarith
      rw [Set.indicator_of_notMem hsw, Set.indicator_of_notMem hw]
  have hsub_Ici : Set.Ioc (0 : ℝ) (T - s) ⊆ Set.Ici (0 : ℝ) := fun w hw => hw.1.le
  have hφ_eq : ∀ w : ℝ,
      φ w = (2 : ℝ≥0∞) * ENNReal.ofReal (min 1 (K * ρ ^ d * w ^ (-(d : ℝ) / 2))) := by
    intro w
    dsimp only [φ]
    rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  calc
    ∫⁻ t : ℝ in Set.Ioc s T, φ (t - s)
        = ∫⁻ w : ℝ in Set.Ioc (0 : ℝ) (T - s), φ w := hshift_eq
    _ ≤ ∫⁻ w : ℝ in Set.Ici (0 : ℝ), φ w := lintegral_mono_set hsub_Ici
    _ = (2 : ℝ≥0∞) * ∫⁻ w : ℝ in Set.Ici (0 : ℝ),
          ENNReal.ofReal (min 1 (K * ρ ^ d * w ^ (-(d : ℝ) / 2))) := by
          simp_rw [hφ_eq]
          exact lintegral_const_mul' (2 : ℝ≥0∞) _ (by simp)
    _ ≤ (2 : ℝ≥0∞) * ENNReal.ofReal ((1 + 2 * K / ((d : ℝ) - 2)) * ρ ^ 2) := by
          gcongr
          exact lintegral_min_one_rpow_le hd hK hρ
    _ = ENNReal.ofReal (2 * (1 + 2 * K / ((d : ℝ) - 2)) * ρ ^ 2) := by
          have h2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
          rw [h2, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
          congr 1
          ring

/-- Pointwise-in-`x` periodic heat kernel bound on `B ⊆ fundamentalCube d` with
`volume B ≤ ENNReal.ofReal (C * ρ ^ d)`:
`∫⁻ y in B, periodicHeatENNReal d u (y - x) ≤ volume B + ENNReal.ofReal (2 * min 1 (torusHeatConst d * C * ρ^d * u^(-d/2)))`. -/
lemma lintegral_periodicHeat_sub_one_le {u : ℝ≥0} (hu : u ≠ 0)
    {B : Set (Vec d)} (hBsub : B ⊆ fundamentalCube d)
    {C ρ : ℝ} (hC : 0 ≤ C) (hρ : 0 ≤ ρ)
    (hvol : volume B ≤ ENNReal.ofReal (C * ρ ^ d)) (x : Vec d) :
    ∫⁻ y : Vec d in B, periodicHeatENNReal d u (y - x) ≤
      volume B +
        ENNReal.ofReal (2 * min 1 (torusHeatConst d * C * ρ ^ d * (u : ℝ) ^ (-(d : ℝ) / 2))) := by
  have hu_pos : (0 : ℝ) < (u : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hu)
  have hpt : ∀ y : Vec d,
      periodicHeatENNReal d u (y - x) ≤
        1 + ENNReal.ofReal |periodicHeatReal d u (y - x) - 1| := by
    intro y
    rw [periodicHeatENNReal_eq_ofReal hu]
    have hle : periodicHeatReal d u (y - x) ≤ 1 + |periodicHeatReal d u (y - x) - 1| := by
      linarith [le_abs_self (periodicHeatReal d u (y - x) - 1)]
    calc
      ENNReal.ofReal (periodicHeatReal d u (y - x))
          ≤ ENNReal.ofReal (1 + |periodicHeatReal d u (y - x) - 1|) := ENNReal.ofReal_le_ofReal hle
      _ = 1 + ENNReal.ofReal |periodicHeatReal d u (y - x) - 1| := by
            rw [ENNReal.ofReal_add zero_le_one (abs_nonneg _), ENNReal.ofReal_one]
  have hsplit : ∫⁻ y : Vec d in B, periodicHeatENNReal d u (y - x) ≤
      volume B + ∫⁻ y : Vec d in B, ENNReal.ofReal |periodicHeatReal d u (y - x) - 1| := by
    calc
      ∫⁻ y : Vec d in B, periodicHeatENNReal d u (y - x)
          ≤ ∫⁻ y : Vec d in B, (1 + ENNReal.ofReal |periodicHeatReal d u (y - x) - 1|) :=
            lintegral_mono hpt
      _ = (∫⁻ _y : Vec d in B, (1 : ℝ≥0∞)) +
            ∫⁻ y : Vec d in B, ENNReal.ofReal |periodicHeatReal d u (y - x) - 1| :=
            lintegral_add_left measurable_const _
      _ = volume B + ∫⁻ y : Vec d in B, ENNReal.ofReal |periodicHeatReal d u (y - x) - 1| := by
            rw [setLIntegral_one]
  refine hsplit.trans (add_le_add le_rfl ?_)
  have hb1 : ∫⁻ y : Vec d in B, ENNReal.ofReal |periodicHeatReal d u (y - x) - 1| ≤
      ENNReal.ofReal 2 := by
    have hint_p := integrableOn_periodicHeatReal hu x
    have hint_one : IntegrableOn (fun _ : Vec d => (1 : ℝ)) (fundamentalCube d) :=
      integrableOn_const (by rw [volume_fundamentalCube d]; exact ENNReal.one_ne_top)
    have hint_abs : IntegrableOn (fun y : Vec d => |periodicHeatReal d u (y - x) - 1|)
        (fundamentalCube d) := (hint_p.sub hint_one).abs
    calc
      ∫⁻ y : Vec d in B, ENNReal.ofReal |periodicHeatReal d u (y - x) - 1|
          ≤ ∫⁻ y : Vec d in fundamentalCube d,
              ENNReal.ofReal |periodicHeatReal d u (y - x) - 1| := lintegral_mono_set hBsub
      _ = ENNReal.ofReal (∫ y : Vec d in fundamentalCube d, |periodicHeatReal d u (y - x) - 1|) :=
            (ofReal_integral_eq_lintegral_ofReal hint_abs
              (Filter.Eventually.of_forall fun _ => abs_nonneg _)).symm
      _ ≤ ENNReal.ofReal 2 := ENNReal.ofReal_le_ofReal (integral_abs_periodicHeatReal_sub_one_le hu x)
  have hb2 : ∫⁻ y : Vec d in B, ENNReal.ofReal |periodicHeatReal d u (y - x) - 1| ≤
      ENNReal.ofReal (torusHeatConst d * C * ρ ^ d * (u : ℝ) ^ (-(d : ℝ) / 2)) := by
    have hK_nn : 0 ≤ torusHeatConst d * (u : ℝ) ^ (-(d : ℝ) / 2) :=
      mul_nonneg (torusHeatConst_pos d).le (Real.rpow_nonneg hu_pos.le _)
    calc
      ∫⁻ y : Vec d in B, ENNReal.ofReal |periodicHeatReal d u (y - x) - 1|
          ≤ ∫⁻ _y : Vec d in B,
              ENNReal.ofReal (torusHeatConst d * (u : ℝ) ^ (-(d : ℝ) / 2)) :=
            lintegral_mono fun y => ENNReal.ofReal_le_ofReal (abs_periodicHeatReal_sub_one_le hu (y - x))
      _ = ENNReal.ofReal (torusHeatConst d * (u : ℝ) ^ (-(d : ℝ) / 2)) * volume B := by
            rw [setLIntegral_const]
      _ ≤ ENNReal.ofReal (torusHeatConst d * (u : ℝ) ^ (-(d : ℝ) / 2)) *
            ENNReal.ofReal (C * ρ ^ d) := by gcongr
      _ = ENNReal.ofReal (torusHeatConst d * C * ρ ^ d * (u : ℝ) ^ (-(d : ℝ) / 2)) := by
            rw [← ENNReal.ofReal_mul hK_nn]
            congr 1
            ring
  have hK_full_nn : 0 ≤ torusHeatConst d * C * ρ ^ d * (u : ℝ) ^ (-(d : ℝ) / 2) := by
    have htc := (torusHeatConst_pos d).le
    positivity
  rcases le_total 1 (torusHeatConst d * C * ρ ^ d * (u : ℝ) ^ (-(d : ℝ) / 2)) with h1 | h1
  · rw [min_eq_left h1, mul_one]
    exact hb1
  · rw [min_eq_right h1]
    exact hb2.trans (ENNReal.ofReal_le_ofReal (by linarith))

lemma torusOccupation_first_moment_toReal
    (hS : BrownianSample P W Y (phase d)) {T : ℝ} (hT : 0 ≤ T)
    {B : Set (Vec d)} (hB : MeasurableSet B) (hBsub : B ⊆ fundamentalCube d) :
    Integrable (fun ω => (torusOccupation W Y T ω B).toReal) P ∧
      ∫ ω, (torusOccupation W Y T ω B).toReal ∂P = T * (volume B).toReal := by
  have hmeas : AEMeasurable (fun ω => torusOccupation W Y T ω B) P :=
    (Measure.measurable_coe hB).comp_aemeasurable
      (brownianSample_aemeasurable_torusOccupation hS T)
  have hlint : ∫⁻ ω, torusOccupation W Y T ω B ∂P = ENNReal.ofReal T * volume B := by
    have h := torus_first_moment_apply hS T hB
    rwa [Set.inter_eq_left.mpr hBsub] at h
  have hvol_ne : (volume : Measure (Vec d)) B ≠ ⊤ :=
    ne_top_of_le_ne_top (by rw [volume_fundamentalCube d]; exact ENNReal.one_ne_top)
      (measure_mono hBsub)
  have hlt : ∫⁻ ω, torusOccupation W Y T ω B ∂P ≠ ⊤ := by
    rw [hlint]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hvol_ne
  have hfin : ∀ᵐ ω ∂P, torusOccupation W Y T ω B < ⊤ := ae_lt_top' hmeas hlt
  refine ⟨integrable_toReal_of_lintegral_ne_top hmeas hlt, ?_⟩
  rw [integral_toReal hmeas hfin, hlint, ENNReal.toReal_mul, ENNReal.toReal_ofReal hT]

/-- Second-moment upper bound for `torusOccupation W Y T ω B` separating the exact mean-square
`(T * (volume B).toReal)^2` from the `O(T * vol(B) * ρ^2)` variance term. -/
lemma torusOccupation_second_moment_le (hd : 3 ≤ d)
    (hS : BrownianSample P W Y (phase d)) {T : ℝ} (hT : 0 ≤ T)
    {B : Set (Vec d)} (hB : MeasurableSet B) (hBsub : B ⊆ fundamentalCube d)
    {C ρ : ℝ} (hC : 0 ≤ C) (hρ : 0 < ρ)
    (hvol : volume B ≤ ENNReal.ofReal (C * ρ ^ d)) :
    Integrable (fun ω => ((torusOccupation W Y T ω B).toReal) ^ 2) P ∧
      ∫ ω, ((torusOccupation W Y T ω B).toReal) ^ 2 ∂P ≤
        (T * (volume B).toReal) ^ 2 +
          torusVarConst d C * ρ ^ 2 * (T * (volume B).toReal) := by
  have hd2 : 2 < d := by omega
  have hvol_ne : (volume : Measure (Vec d)) B ≠ ⊤ :=
    ne_top_of_le_ne_top (by rw [volume_fundamentalCube d]; exact ENNReal.one_ne_top)
      (measure_mono hBsub)
  have hmeas1 : AEMeasurable (fun ω => torusOccupation W Y T ω B) P :=
    (Measure.measurable_coe hB).comp_aemeasurable
      (brownianSample_aemeasurable_torusOccupation hS T)
  have hmeas2 : AEMeasurable (fun ω => (torusOccupation W Y T ω B) ^ 2) P :=
    hmeas1.pow_const 2
  have h2m := torus_second_moment_formula hS T (f := B.indicator 1)
    (measurable_const.indicator hB)
  have hLHS : ∀ ω,
      (∫⁻ x, B.indicator (1 : Vec d → ℝ≥0∞) x ∂torusOccupation W Y T ω) =
        torusOccupation W Y T ω B := fun ω => lintegral_indicator_one hB
  simp_rw [hLHS] at h2m
  let K : ℝ := torusHeatConst d * C
  have hK_nn : 0 ≤ K := mul_nonneg (torusHeatConst_pos d).le hC
  let M : ℝ := 2 * (1 + 2 * K / ((d : ℝ) - 2)) * ρ ^ 2
  have hM_nn : 0 ≤ M := by
    have hd_real : (2 : ℝ) < (d : ℝ) := Nat.ofNat_lt_cast.mpr hd2
    have hsub : (0 : ℝ) < (d : ℝ) - 2 := by linarith
    dsimp only [M]
    positivity
  have hinner_s : ∀ s : ℝ, s ∈ Set.Icc (0 : ℝ) T →
      (∫⁻ t : ℝ in Set.Icc s T,
          ∫⁻ x : Vec d in fundamentalCube d,
            B.indicator (1 : Vec d → ℝ≥0∞) x *
              heatOp (t.toNNReal - s.toNNReal) (B.indicator 1 ∘ wrapCube) x) ≤
        ENNReal.ofReal (T - s) * (volume B) ^ 2 + volume B * ENNReal.ofReal M := by
    intro s hs
    rw [← Measure.restrict_congr_set Ioc_ae_eq_Icc]
    have hinner_t : ∀ t : ℝ, t ∈ Set.Ioc s T →
        (∫⁻ x : Vec d in fundamentalCube d,
            B.indicator (1 : Vec d → ℝ≥0∞) x *
              heatOp (t.toNNReal - s.toNNReal) (B.indicator 1 ∘ wrapCube) x) ≤
          (volume B) ^ 2 +
            volume B * ENNReal.ofReal (2 * min 1 (K * ρ ^ d * (t - s) ^ (-(d : ℝ) / 2))) := by
      intro t ht
      have hst : s < t := ht.1
      have hs0 : 0 ≤ s := hs.1
      have ht0 : 0 ≤ t := le_trans hs0 hst.le
      let u : ℝ≥0 := t.toNNReal - s.toNNReal
      have hu_coe : (u : ℝ) = t - s := by
        have hle : s.toNNReal ≤ t.toNNReal := Real.toNNReal_le_toNNReal hst.le
        dsimp only [u]
        rw [NNReal.coe_sub hle, Real.coe_toNNReal t ht0, Real.coe_toNNReal s hs0]
      have hu_ne : u ≠ 0 := by
        intro h0
        have : (u : ℝ) = 0 := congrArg NNReal.toReal h0
        linarith
      have hx_le : ∀ x : Vec d,
          heatOp u (B.indicator 1 ∘ wrapCube) x ≤
            volume B +
              ENNReal.ofReal (2 * min 1 (K * ρ ^ d * (t - s) ^ (-(d : ℝ) / 2))) := by
        intro x
        have hindB : Measurable (B.indicator (1 : Vec d → ℝ≥0∞)) := measurable_const.indicator hB
        rw [heatOp_wrapCube_eq_periodicHeat hu_ne hindB x]
        have hind_y :
            ∫⁻ y : Vec d in fundamentalCube d,
                B.indicator (1 : Vec d → ℝ≥0∞) y * periodicHeatENNReal d u (y - x) =
              ∫⁻ y : Vec d in B, periodicHeatENNReal d u (y - x) := by
          have hrew : ∀ y : Vec d,
              B.indicator (1 : Vec d → ℝ≥0∞) y * periodicHeatENNReal d u (y - x) =
                B.indicator (fun y => periodicHeatENNReal d u (y - x)) y := fun y => by
            by_cases hy : y ∈ B <;> simp [hy]
          simp_rw [hrew]
          rw [lintegral_indicator hB, Measure.restrict_restrict hB,
            Set.inter_eq_left.mpr hBsub]
        rw [hind_y, ← hu_coe]
        exact lintegral_periodicHeat_sub_one_le hu_ne hBsub hC hρ.le hvol x
      let R : ℝ≥0∞ := volume B +
        ENNReal.ofReal (2 * min 1 (K * ρ ^ d * (t - s) ^ (-(d : ℝ) / 2)))
      calc
        ∫⁻ x : Vec d in fundamentalCube d,
            B.indicator (1 : Vec d → ℝ≥0∞) x * heatOp u (B.indicator 1 ∘ wrapCube) x
            ≤ ∫⁻ x : Vec d in fundamentalCube d, B.indicator (1 : Vec d → ℝ≥0∞) x * R :=
              lintegral_mono fun x => mul_le_mul_of_nonneg_left (hx_le x) zero_le
        _ = ∫⁻ _x : Vec d in B, R := by
              have hrew : ∀ x : Vec d,
                  B.indicator (1 : Vec d → ℝ≥0∞) x * R = B.indicator (fun _ => R) x := fun x => by
                by_cases hx : x ∈ B <;> simp [hx]
              simp_rw [hrew]
              rw [lintegral_indicator hB, Measure.restrict_restrict hB,
                Set.inter_eq_left.mpr hBsub]
        _ = R * volume B := setLIntegral_const B R
        _ = (volume B) ^ 2 +
              volume B * ENNReal.ofReal (2 * min 1 (K * ρ ^ d * (t - s) ^ (-(d : ℝ) / 2))) := by
              dsimp only [R]
              rw [add_mul, pow_two, mul_comm (ENNReal.ofReal _) (volume B)]
    calc
      ∫⁻ t : ℝ in Set.Ioc s T,
          ∫⁻ x : Vec d in fundamentalCube d,
            B.indicator (1 : Vec d → ℝ≥0∞) x *
              heatOp (t.toNNReal - s.toNNReal) (B.indicator 1 ∘ wrapCube) x
          ≤ ∫⁻ t : ℝ in Set.Ioc s T,
              ((volume B) ^ 2 +
                volume B * ENNReal.ofReal (2 * min 1 (K * ρ ^ d * (t - s) ^ (-(d : ℝ) / 2)))) :=
            setLIntegral_mono_ae' measurableSet_Ioc
              (Filter.Eventually.of_forall fun t ht => hinner_t t ht)
      _ = (∫⁻ _t : ℝ in Set.Ioc s T, (volume B) ^ 2) +
            ∫⁻ t : ℝ in Set.Ioc s T,
              volume B * ENNReal.ofReal (2 * min 1 (K * ρ ^ d * (t - s) ^ (-(d : ℝ) / 2))) :=
            lintegral_add_left measurable_const _
      _ = ENNReal.ofReal (T - s) * (volume B) ^ 2 +
            volume B * ∫⁻ t : ℝ in Set.Ioc s T,
              ENNReal.ofReal (2 * min 1 (K * ρ ^ d * (t - s) ^ (-(d : ℝ) / 2))) := by
            rw [setLIntegral_const, Real.volume_Ioc, mul_comm ((volume B) ^ 2),
              lintegral_const_mul' (volume B) _ hvol_ne]
      _ ≤ ENNReal.ofReal (T - s) * (volume B) ^ 2 + volume B * ENNReal.ofReal M := by
            gcongr
            exact lintegral_Ioc_min_rpow_le hd2 hK_nn hρ
  have hbound_enn : ∫⁻ ω, (torusOccupation W Y T ω B) ^ 2 ∂P ≤
      ENNReal.ofReal ((T * (volume B).toReal) ^ 2 +
        torusVarConst d C * ρ ^ 2 * (T * (volume B).toReal)) := by
    rw [h2m]
    have houter :
        ∫⁻ s : ℝ in Set.Icc (0 : ℝ) T,
            (∫⁻ t : ℝ in Set.Icc s T,
              ∫⁻ x : Vec d in fundamentalCube d,
                B.indicator (1 : Vec d → ℝ≥0∞) x *
                  heatOp (t.toNNReal - s.toNNReal) (B.indicator 1 ∘ wrapCube) x) ≤
          ENNReal.ofReal (T ^ 2 / 2) * (volume B) ^ 2 +
            ENNReal.ofReal T * (volume B * ENNReal.ofReal M) := by
      calc
        ∫⁻ s : ℝ in Set.Icc (0 : ℝ) T, _
            ≤ ∫⁻ s : ℝ in Set.Icc (0 : ℝ) T,
                (ENNReal.ofReal (T - s) * (volume B) ^ 2 + volume B * ENNReal.ofReal M) :=
              setLIntegral_mono_ae' measurableSet_Icc
                (Filter.Eventually.of_forall fun s hs => hinner_s s hs)
        _ = (∫⁻ s : ℝ in Set.Icc (0 : ℝ) T, ENNReal.ofReal (T - s) * (volume B) ^ 2) +
              ∫⁻ _s : ℝ in Set.Icc (0 : ℝ) T, volume B * ENNReal.ofReal M :=
              lintegral_add_right _ measurable_const
        _ = ENNReal.ofReal (T ^ 2 / 2) * (volume B) ^ 2 +
              ENNReal.ofReal T * (volume B * ENNReal.ofReal M) := by
              have h1 : ∫⁻ s : ℝ in Set.Icc (0 : ℝ) T, ENNReal.ofReal (T - s) * (volume B) ^ 2 =
                  ENNReal.ofReal (T ^ 2 / 2) * (volume B) ^ 2 := by
                rw [lintegral_mul_const' _ _ (ENNReal.pow_ne_top hvol_ne), lintegral_Icc_sub_eq hT]
              have h2 : ∫⁻ _s : ℝ in Set.Icc (0 : ℝ) T, volume B * ENNReal.ofReal M =
                  ENNReal.ofReal T * (volume B * ENNReal.ofReal M) := by
                rw [setLIntegral_const, Real.volume_Icc, sub_zero, mul_comm]
              rw [h1, h2]
    calc
      (2 : ℝ≥0∞) * ∫⁻ s : ℝ in Set.Icc (0 : ℝ) T, _
          ≤ (2 : ℝ≥0∞) * (ENNReal.ofReal (T ^ 2 / 2) * (volume B) ^ 2 +
              ENNReal.ofReal T * (volume B * ENNReal.ofReal M)) := by gcongr
      _ = ENNReal.ofReal ((T * (volume B).toReal) ^ 2 +
            torusVarConst d C * ρ ^ 2 * (T * (volume B).toReal)) := by
            have h2_eq : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
            have hvol_eq : volume B = ENNReal.ofReal (volume B).toReal :=
              (ENNReal.ofReal_toReal hvol_ne).symm
            conv_lhs =>
              rw [mul_add, h2_eq, hvol_eq, ← ENNReal.ofReal_pow ENNReal.toReal_nonneg]
              rw [← mul_assoc, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
                ← ENNReal.ofReal_mul (by positivity)]
              rw [← mul_assoc, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
                ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
                ← ENNReal.ofReal_mul (by positivity)]
              rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
            congr 1
            dsimp only [M, K]
            unfold torusVarConst
            ring
  have hlt : ∫⁻ ω, (torusOccupation W Y T ω B) ^ 2 ∂P ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hbound_enn
  have hfin : ∀ᵐ ω ∂P, (torusOccupation W Y T ω B) ^ 2 < ⊤ := ae_lt_top' hmeas2 hlt
  have hpow_eq : (fun ω => ((torusOccupation W Y T ω B).toReal) ^ 2) =
      fun ω => ((torusOccupation W Y T ω B) ^ 2).toReal := by
    funext ω
    exact (ENNReal.toReal_pow _ 2).symm
  rw [hpow_eq]
  refine ⟨integrable_toReal_of_lintegral_ne_top hmeas2 hlt, ?_⟩
  rw [integral_toReal hmeas2 hfin]
  have htoReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hbound_enn
  have hrhs_nn : 0 ≤ (T * (volume B).toReal) ^ 2 +
      torusVarConst d C * ρ ^ 2 * (T * (volume B).toReal) := by
    have htv := (torusVarConst_pos hd hC).le
    have hv := ENNReal.toReal_nonneg (a := volume B)
    positivity
  rwa [ENNReal.toReal_ofReal hrhs_nn] at htoReal

/-- Quantitative centered variance bound for unscaled `torusOccupation W Y T ω B` on any
measurable subset `B ⊆ fundamentalCube d` with `volume B ≤ ENNReal.ofReal (C * ρ ^ d)`. -/
theorem torusOccupation_variance_le (hd : 3 ≤ d)
    (hS : BrownianSample P W Y (phase d)) {T : ℝ} (hT : 0 ≤ T)
    {B : Set (Vec d)} (hB : MeasurableSet B) (hBsub : B ⊆ fundamentalCube d)
    {C ρ : ℝ} (hC : 0 ≤ C) (hρ : 0 < ρ)
    (hvol : volume B ≤ ENNReal.ofReal (C * ρ ^ d)) :
    Integrable (fun ω => ((torusOccupation W Y T ω B).toReal -
        T * (volume B).toReal) ^ 2) P ∧
      ∫ ω, ((torusOccupation W Y T ω B).toReal - T * (volume B).toReal) ^ 2 ∂P ≤
        torusVarConst d C * ρ ^ 2 * (T * (volume B).toReal) := by
  have : IsProbabilityMeasure P := brownianSample_isProbabilityMeasure hS
  have h1 := torusOccupation_first_moment_toReal hS hT hB hBsub
  have h2 := torusOccupation_second_moment_le hd hS hT hB hBsub hC hρ hvol
  have hvar := integral_sub_mean_sq_eq h1.1 h2.1
  rw [h1.2] at hvar
  refine ⟨hvar.1, ?_⟩
  rw [hvar.2]
  linarith [h2.2]

/-- Exact first moment of the blown-up torus occupation on any measurable `A ⊆ box 0 L`
at the critical scale `L = lengthAt d T`. -/
theorem torus_blowUp_first_moment (hd : 3 ≤ d)
    (hS : BrownianSample P W Y (phase d)) {T : ℝ} (hT : 0 < T)
    {A : Set (Vec d)} (hA : MeasurableSet A)
    (hAsub : A ⊆ box (0 : Vec d) (lengthAt d T)) :
    let L := lengthAt d T
    ∫ ω, (blowUp L (torusOccupation W Y T ω) A).toReal ∂P = volume.real A := by
  dsimp only
  let L : ℝ := lengthAt d T
  have hL : 0 < L := Real.rpow_pos_of_pos hT _
  have hL_eq : L ^ 2 * T = L ^ d := time_eq_volume hd hT
  have hLd_pos : 0 < L ^ d := pow_pos hL d
  let B : Set (Vec d) := (L • ·) ⁻¹' A
  have hB : MeasurableSet B := hA.preimage (measurable_const_smul L)
  have hBsub : B ⊆ fundamentalCube d := preimage_smul_subset_fundamentalCube hL hAsub
  change ∫ ω, (blowUp L (torusOccupation W Y T ω) A).toReal ∂P = volume.real A
  simp_rw [blowUp_apply_toReal L _ hA]
  rw [integral_const_mul, (torusOccupation_first_moment_toReal hS hT.le hB hBsub).2,
    preimage_smul_volume_toReal hL A]
  calc
    L ^ 2 * (T * ((L ^ d)⁻¹ * volume.real A))
        = (L ^ 2 * T) * (L ^ d)⁻¹ * volume.real A := by ring
    _ = L ^ d * (L ^ d)⁻¹ * volume.real A := by rw [hL_eq]
    _ = volume.real A := by rw [mul_inv_cancel₀ hLd_pos.ne', one_mul]

/-- Scale-invariant centered variance bound for the blown-up torus occupation on ANY measurable
`A ⊆ box 0 L` with `volume A ≤ ENNReal.ofReal (C * r ^ d)` at every local scale `r > 0`,
uniform in `T > 0`. -/
theorem torus_blowUp_variance_le (hd : 3 ≤ d)
    (hS : BrownianSample P W Y (phase d)) {T : ℝ} (hT : 0 < T)
    {A : Set (Vec d)} (hA : MeasurableSet A)
    (hAsub : A ⊆ box (0 : Vec d) (lengthAt d T))
    {C r : ℝ} (hC : 0 ≤ C) (hr : 0 < r)
    (hvol : volume A ≤ ENNReal.ofReal (C * r ^ d)) :
    let L := lengthAt d T
    Integrable (fun ω => ((blowUp L (torusOccupation W Y T ω) A).toReal - volume.real A) ^ 2) P ∧
      ∫ ω, ((blowUp L (torusOccupation W Y T ω) A).toReal - volume.real A) ^ 2 ∂P ≤
        torusVarConst d C * volume.real A * r ^ 2 := by
  dsimp only
  let L : ℝ := lengthAt d T
  have hL : 0 < L := Real.rpow_pos_of_pos hT _
  have hL_eq : L ^ 2 * T = L ^ d := time_eq_volume hd hT
  have hLd_pos : 0 < L ^ d := pow_pos hL d
  let B : Set (Vec d) := (L • ·) ⁻¹' A
  have hB : MeasurableSet B := hA.preimage (measurable_const_smul L)
  have hBsub : B ⊆ fundamentalCube d := preimage_smul_subset_fundamentalCube hL hAsub
  have hBvol : volume B ≤ ENNReal.ofReal (C * (r / L) ^ d) :=
    preimage_smul_volume_le hL hvol
  have hvar := torusOccupation_variance_le hd hS hT.le hB hBsub hC (div_pos hr hL) hBvol
  have hmean_eq : L ^ 2 * (T * (volume B).toReal) = volume.real A := by
    rw [preimage_smul_volume_toReal hL A]
    calc
      L ^ 2 * (T * ((L ^ d)⁻¹ * volume.real A))
          = (L ^ 2 * T) * (L ^ d)⁻¹ * volume.real A := by ring
      _ = L ^ d * (L ^ d)⁻¹ * volume.real A := by rw [hL_eq]
      _ = volume.real A := by rw [mul_inv_cancel₀ hLd_pos.ne', one_mul]
  have hscale_fun :
      (fun ω => ((blowUp L (torusOccupation W Y T ω) A).toReal - volume.real A) ^ 2) =
        fun ω => L ^ 4 * ((torusOccupation W Y T ω B).toReal - T * (volume B).toReal) ^ 2 := by
    funext ω
    rw [blowUp_apply_toReal L _ hA, ← hmean_eq]
    ring
  rw [hscale_fun]
  refine ⟨hvar.1.const_mul (L ^ 4), ?_⟩
  rw [integral_const_mul]
  calc
    L ^ 4 * ∫ ω, ((torusOccupation W Y T ω B).toReal - T * (volume B).toReal) ^ 2 ∂P
        ≤ L ^ 4 * (torusVarConst d C * (r / L) ^ 2 * (T * (volume B).toReal)) :=
          mul_le_mul_of_nonneg_left hvar.2 (by positivity)
    _ = torusVarConst d C * (L ^ 2 * (T * (volume B).toReal)) * (L ^ 2 * (r / L) ^ 2) := by ring
    _ = torusVarConst d C * volume.real A * r ^ 2 := by
          rw [hmean_eq, div_pow]
          have hL2 : L ^ 2 * (r ^ 2 / L ^ 2) = r ^ 2 := by field_simp [hL.ne']
          rw [hL2]

/-- Exact first moment of the blown-up torus occupation on any cube `box x r ⊆ box 0 L`. -/
theorem torus_blowUp_box_first_moment (hd : 3 ≤ d)
    (hS : BrownianSample P W Y (phase d)) {T : ℝ} (hT : 0 < T)
    {x : Vec d} {r : ℝ} (hr : 0 < r)
    (hsub : box x r ⊆ box (0 : Vec d) (lengthAt d T)) :
    let L := lengthAt d T
    ∫ ω, (blowUp L (torusOccupation W Y T ω) (box x r)).toReal ∂P = r ^ d := by
  dsimp only
  rw [torus_blowUp_first_moment hd hS hT (box_measurable x r) hsub, box_real_volume x hr.le]

/-- Quantitative centered variance bound on rescaled cube mass `box x r ⊆ box 0 L` for
torus occupation at every local scale `r > 0`:
`E[(ζ_L(box x r) - r^d)^2] ≤ torusVarConst d 1 * r^(d + 2)`. -/
theorem torus_blowUp_box_variance_le (hd : 3 ≤ d)
    (hS : BrownianSample P W Y (phase d)) {T : ℝ} (hT : 0 < T)
    {x : Vec d} {r : ℝ} (hr : 0 < r)
    (hsub : box x r ⊆ box (0 : Vec d) (lengthAt d T)) :
    let L := lengthAt d T
    Integrable (fun ω => ((blowUp L (torusOccupation W Y T ω) (box x r)).toReal - r ^ d) ^ 2) P ∧
      ∫ ω, ((blowUp L (torusOccupation W Y T ω) (box x r)).toReal - r ^ d) ^ 2 ∂P ≤
        torusVarConst d 1 * r ^ (d + 2) := by
  dsimp only
  have hvol : (volume : Measure (Vec d)) (box x r) ≤ ENNReal.ofReal (1 * r ^ d) := by
    rw [box_volume, one_mul, ENNReal.ofReal_pow hr.le]
  have hvar := torus_blowUp_variance_le hd hS hT (box_measurable x r) hsub zero_le_one hr hvol
  rw [box_real_volume x hr.le] at hvar
  refine ⟨hvar.1, hvar.2.trans_eq ?_⟩
  rw [pow_add]
  ring

/-- `L^1` cube mass-fluctuation bound for rescaled torus occupation at every local scale `r > 0`:
`E[|ζ_L(box x r) - r^d|] ≤ √(torusVarConst d 1) * r^((d + 2)/2)`. -/
theorem torus_blowUp_box_abs_le (hd : 3 ≤ d)
    (hS : BrownianSample P W Y (phase d)) {T : ℝ} (hT : 0 < T)
    {x : Vec d} {r : ℝ} (hr : 0 < r)
    (hsub : box x r ⊆ box (0 : Vec d) (lengthAt d T)) :
    let L := lengthAt d T
    Integrable (fun ω => |(blowUp L (torusOccupation W Y T ω) (box x r)).toReal - r ^ d|) P ∧
      ∫ ω, |(blowUp L (torusOccupation W Y T ω) (box x r)).toReal - r ^ d| ∂P ≤
        Real.sqrt (torusVarConst d 1) * r ^ (((d : ℝ) + 2) / 2) := by
  dsimp only
  have : IsProbabilityMeasure P := brownianSample_isProbabilityMeasure hS
  let L : ℝ := lengthAt d T
  have hvar := torus_blowUp_box_variance_le hd hS hT hr hsub
  have hmeas_occ : AEMeasurable (fun ω =>
      (blowUp L (torusOccupation W Y T ω) (box x r)).toReal) P := by
    simp_rw [blowUp_apply_toReal L _ (box_measurable x r)]
    have hB := (box_measurable x r).preimage (measurable_const_smul L)
    exact aemeasurable_const.mul (ENNReal.measurable_toReal.comp_aemeasurable
      ((Measure.measurable_coe hB).comp_aemeasurable
        (brownianSample_aemeasurable_torusOccupation hS T)))
  have hmeas_diff : AEStronglyMeasurable
      (fun ω => (blowUp L (torusOccupation W Y T ω) (box x r)).toReal - r ^ d) P :=
    (hmeas_occ.sub aemeasurable_const).aestronglyMeasurable
  have hcs := integral_abs_le_sqrt_sq hmeas_diff hvar.1
  refine ⟨hcs.1, hcs.2.trans ?_⟩
  calc
    Real.sqrt (∫ ω, ((blowUp L (torusOccupation W Y T ω) (box x r)).toReal - r ^ d) ^ 2 ∂P)
        ≤ Real.sqrt (torusVarConst d 1 * r ^ (d + 2)) := Real.sqrt_le_sqrt hvar.2
    _ = Real.sqrt (torusVarConst d 1) * Real.sqrt (r ^ (d + 2)) :=
          Real.sqrt_mul (torusVarConst_pos hd zero_le_one).le _
    _ = Real.sqrt (torusVarConst d 1) * r ^ (((d : ℝ) + 2) / 2) := by
          congr 1
          rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast r (d + 2), ← Real.rpow_mul hr.le]
          congr 1
          push_cast
          ring

/-- Relative variance bound on rescaled torus cube mass:
`E[((ζ_L(box x r) - r^d) / r^d)^2] ≤ torusVarConst d 1 * r^(2 - d)`. -/
theorem torus_blowUp_box_rel_variance_le (hd : 3 ≤ d)
    (hS : BrownianSample P W Y (phase d)) {T : ℝ} (hT : 0 < T)
    {x : Vec d} {r : ℝ} (hr : 0 < r)
    (hsub : box x r ⊆ box (0 : Vec d) (lengthAt d T)) :
    let L := lengthAt d T
    ∫ ω, (((blowUp L (torusOccupation W Y T ω) (box x r)).toReal - r ^ d) / r ^ d) ^ 2 ∂P ≤
      torusVarConst d 1 * r ^ (2 - (d : ℝ)) := by
  dsimp only
  let L : ℝ := lengthAt d T
  have hvar := (torus_blowUp_box_variance_le hd hS hT hr hsub).2
  have hrd_pos : 0 < r ^ d := pow_pos hr d
  have hrew : ∀ ω,
      (((blowUp L (torusOccupation W Y T ω) (box x r)).toReal - r ^ d) / r ^ d) ^ 2 =
        (r ^ d) ^ (-2 : ℤ) *
          ((blowUp L (torusOccupation W Y T ω) (box x r)).toReal - r ^ d) ^ 2 := fun ω => by
    rw [div_pow, zpow_neg, zpow_ofNat, div_eq_inv_mul]
  change ∫ ω, (((blowUp L (torusOccupation W Y T ω) (box x r)).toReal - r ^ d) / r ^ d) ^ 2 ∂P ≤ _
  simp_rw [hrew]
  rw [integral_const_mul]
  calc
    (r ^ d) ^ (-2 : ℤ) *
        ∫ ω, ((blowUp L (torusOccupation W Y T ω) (box x r)).toReal - r ^ d) ^ 2 ∂P
        ≤ (r ^ d) ^ (-2 : ℤ) * (torusVarConst d 1 * r ^ (d + 2)) :=
          mul_le_mul_of_nonneg_left hvar (by positivity)
    _ = torusVarConst d 1 * r ^ (2 - (d : ℝ)) := by
          rw [zpow_neg, zpow_ofNat, ← Real.rpow_natCast r d, ← Real.rpow_natCast r (d + 2),
            ← Real.rpow_natCast (r ^ (d : ℝ)) 2, ← Real.rpow_mul hr.le,
            ← Real.rpow_neg hr.le]
          have hmul : r ^ (-((d : ℝ) * (2 : ℕ))) * (torusVarConst d 1 * r ^ ((d + 2 : ℕ) : ℝ)) =
              torusVarConst d 1 * (r ^ (-((d : ℝ) * (2 : ℕ))) * r ^ ((d + 2 : ℕ) : ℝ)) := by ring
          rw [hmul, ← Real.rpow_add hr]
          congr 2
          push_cast
          ring

/-- Excess-mass transport rate per unit volume for rescaled torus cube mass at every scale `r > 0`:
`r^p * E[|ζ_L(box x r) - r^d|] / r^d ≤ √(torusVarConst d 1) * r^(p - (d - 2)/2)`. -/
theorem torus_blowUp_box_excess_cost_le (hd : 3 ≤ d)
    (hS : BrownianSample P W Y (phase d)) {T : ℝ} (hT : 0 < T)
    {x : Vec d} {r : ℝ} (hr : 0 < r) (p : ℝ)
    (hsub : box x r ⊆ box (0 : Vec d) (lengthAt d T)) :
    let L := lengthAt d T
    r ^ p * (∫ ω, |(blowUp L (torusOccupation W Y T ω) (box x r)).toReal - r ^ d| ∂P) / r ^ d ≤
      Real.sqrt (torusVarConst d 1) * r ^ (p - ((d : ℝ) - 2) / 2) := by
  dsimp only
  have habs := (torus_blowUp_box_abs_le hd hS hT hr hsub).2
  have hrd_pos : 0 < r ^ d := pow_pos hr d
  have hrp_nn : 0 ≤ r ^ p := Real.rpow_nonneg hr.le p
  calc
    r ^ p * (∫ ω, |(blowUp _ (torusOccupation W Y T ω) (box x r)).toReal - r ^ d| ∂P) / r ^ d
        ≤ r ^ p * (Real.sqrt (torusVarConst d 1) * r ^ (((d : ℝ) + 2) / 2)) / r ^ d := by
          gcongr
    _ = Real.sqrt (torusVarConst d 1) * (r ^ p * r ^ (((d : ℝ) + 2) / 2) / r ^ (d : ℝ)) := by
          rw [Real.rpow_natCast]
          ring
    _ = Real.sqrt (torusVarConst d 1) * r ^ (p - ((d : ℝ) - 2) / 2) := by
          congr 1
          rw [← Real.rpow_add hr, ← Real.rpow_sub hr]
          congr 1
          ring

end TorusVariance

end

end SharpTorus
