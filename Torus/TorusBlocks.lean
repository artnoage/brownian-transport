module

public import Torus.LocalLimit
public import Torus.ChainCoeff
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Torus.Compat

@[expose] public section

namespace SharpTorus

open Filter MeasureTheory ProbabilityTheory OMA.S_arxiv_2307_10325
open scoped NNReal ENNReal BigOperators Topology

noncomputable section

/-! ### Section 1: Exact simplex-volume formula -/

/-- The `b`-dimensional nonnegative simplex `{s : Fin b → ℝ | (∀ i, 0 ≤ s i) ∧ ∑ i, s i ≤ A}`. -/
def simplexSet (b : ℕ) (A : ℝ) : Set (Fin b → ℝ) :=
  {s | (∀ i : Fin b, 0 ≤ s i) ∧ (∑ i : Fin b, s i) ≤ A}

lemma measurableSet_simplexSet (b : ℕ) (A : ℝ) : MeasurableSet (simplexSet b A) := by
  have h1 : MeasurableSet {s : Fin b → ℝ | ∀ i : Fin b, 0 ≤ s i} := by
    have heq : {s : Fin b → ℝ | ∀ i : Fin b, 0 ≤ s i} =
        ⋂ i : Fin b, {s : Fin b → ℝ | 0 ≤ s i} := by ext s; simp
    rw [heq]
    exact MeasurableSet.iInter fun i => measurableSet_le measurable_const (measurable_pi_apply i)
  have h2 : MeasurableSet {s : Fin b → ℝ | (∑ i : Fin b, s i) ≤ A} :=
    measurableSet_le (Finset.measurable_sum Finset.univ fun i _ => measurable_pi_apply i)
      measurable_const
  exact h1.inter h2

private lemma integral_sub_pow_div_factorial (b : ℕ) (A : ℝ) :
    ∫ s in (0 : ℝ)..A, (A - s) ^ b / (b.factorial : ℝ) =
      A ^ (b + 1) / ((b + 1).factorial : ℝ) := by
  let F : ℝ → ℝ := fun s => -((A - s) ^ (b + 1) / ((b + 1).factorial : ℝ))
  have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) A,
      HasDerivAt F ((A - s) ^ b / (b.factorial : ℝ)) s := by
    intro s _
    have hsub : HasDerivAt (fun t : ℝ => A - t) (-1) s := by
      simpa using (hasDerivAt_id s).const_sub A
    have hpow := hsub.pow (b + 1)
    have hF : HasDerivAt F (-((((b + 1 : ℕ) : ℝ) * (A - s) ^ (b + 1 - 1) * (-1)) /
        ((b + 1).factorial : ℝ))) s :=
      (hpow.div_const ((b + 1).factorial : ℝ)).neg
    refine hF.congr_deriv ?_
    rw [Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul]
    have h1 : ((b + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero b)
    have h2 : (b.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero b)
    field_simp [h1, h2]
  have hint : IntervalIntegrable (fun s : ℝ => (A - s) ^ b / (b.factorial : ℝ)) volume 0 A :=
    (((continuous_const.sub continuous_id).pow b).div_const _).intervalIntegrable 0 A
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  dsimp only [F]
  simp [zero_pow (Nat.succ_ne_zero b)]

/-- Exact `b`-dimensional simplex volume `volume (simplexSet b A) = ENNReal.ofReal (A^b / b!)`
for all `b : ℕ` and `0 ≤ A`. -/
theorem simplexVolume_eq : ∀ (b : ℕ) {A : ℝ}, 0 ≤ A →
    (volume : Measure (Fin b → ℝ)) (simplexSet b A) =
      ENNReal.ofReal (A ^ b / (b.factorial : ℝ))
  | 0, A, hA => by
      have huniv : simplexSet 0 A = Set.univ := by
        ext s
        simp [simplexSet, hA]
      rw [huniv, volume_pi]
      have hpi : (Set.univ : Set (Fin 0 → ℝ)) = Set.univ.pi (fun _ => Set.univ) := by
        ext s; simp
      rw [hpi, Measure.pi_pi]
      simp
  | b + 1, A, hA => by
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (b + 1) => ℝ) 0
      have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (b + 1) => (volume : Measure ℝ)) 0
      let G : ℝ × (Fin b → ℝ) → ℝ≥0∞ := fun p =>
        (Set.Icc (0 : ℝ) A).indicator (fun s₀ =>
          (simplexSet b (A - s₀)).indicator (fun _ => (1 : ℝ≥0∞)) p.2) p.1
      have hG_meas : Measurable G := by
        let H : Set (ℝ × (Fin b → ℝ)) :=
          {p | 0 ≤ p.1 ∧ p.1 ≤ A ∧ (∀ i : Fin b, 0 ≤ p.2 i) ∧ (∑ i : Fin b, p.2 i) ≤ A - p.1}
        have hH_meas : MeasurableSet H := by
          have h1 : MeasurableSet {p : ℝ × (Fin b → ℝ) | 0 ≤ p.1} :=
            measurableSet_le measurable_const measurable_fst
          have h2 : MeasurableSet {p : ℝ × (Fin b → ℝ) | p.1 ≤ A} :=
            measurableSet_le measurable_fst measurable_const
          have h3 : MeasurableSet {p : ℝ × (Fin b → ℝ) | ∀ i : Fin b, 0 ≤ p.2 i} := by
            have heq : {p : ℝ × (Fin b → ℝ) | ∀ i : Fin b, 0 ≤ p.2 i} =
                ⋂ i : Fin b, {p : ℝ × (Fin b → ℝ) | 0 ≤ p.2 i} := by ext p; simp
            rw [heq]
            exact MeasurableSet.iInter fun i =>
              measurableSet_le measurable_const ((measurable_pi_apply i).comp measurable_snd)
          have h4 : MeasurableSet {p : ℝ × (Fin b → ℝ) | (∑ i : Fin b, p.2 i) ≤ A - p.1} :=
            measurableSet_le
              (Finset.measurable_sum Finset.univ fun i _ =>
                (measurable_pi_apply i).comp measurable_snd)
              (measurable_const.sub measurable_fst)
          exact h1.inter (h2.inter (h3.inter h4))
        have hG_eq : G = H.indicator (fun _ => (1 : ℝ≥0∞)) := by
          funext p
          by_cases hp1 : p.1 ∈ Set.Icc (0 : ℝ) A
          · by_cases hp2 : p.2 ∈ simplexSet b (A - p.1)
            · have hpH : p ∈ H := ⟨hp1.1, hp1.2, hp2.1, hp2.2⟩
              simp [G, hp1, hp2, hpH]
            · have hpH : p ∉ H := fun h => hp2 ⟨h.2.2.1, h.2.2.2⟩
              simp [G, hp1, hp2, hpH]
          · have hpH : p ∉ H := fun h => hp1 ⟨h.1, h.2.1⟩
            simp [G, hp1, hpH]
        rw [hG_eq]
        exact measurable_const.indicator hH_meas
      have hcomp : ∀ x : Fin (b + 1) → ℝ,
          (simplexSet (b + 1) A).indicator 1 x = G (e x) := by
        intro x
        change (simplexSet (b + 1) A).indicator (fun _ => (1 : ℝ≥0∞)) x =
          G (x 0, fun i : Fin b => x i.succ)
        by_cases hx : x ∈ simplexSet (b + 1) A
        · have hx0 : 0 ≤ x 0 := hx.1 0
          have hxsucc : ∀ i : Fin b, 0 ≤ x i.succ := fun i => hx.1 i.succ
          have hsum : x 0 + ∑ i : Fin b, x i.succ ≤ A := by
            simpa [Fin.sum_univ_succ] using hx.2
          have hsum_nn : 0 ≤ ∑ i : Fin b, x i.succ := Finset.sum_nonneg fun i _ => hxsucc i
          have hx0A : x 0 ∈ Set.Icc (0 : ℝ) A := ⟨hx0, by linarith⟩
          have hxs' : (fun i : Fin b => x i.succ) ∈ simplexSet b (A - x 0) :=
            ⟨hxsucc, by linarith⟩
          dsimp only [G]
          rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx0A, Set.indicator_of_mem hxs']
        · by_cases hx0A : x 0 ∈ Set.Icc (0 : ℝ) A
          · have hxs' : (fun i : Fin b => x i.succ) ∉ simplexSet b (A - x 0) := by
              intro hmem
              apply hx
              refine ⟨Fin.cases hx0A.1 hmem.1, ?_⟩
              rw [Fin.sum_univ_succ]
              linarith [hmem.2]
            dsimp only [G]
            rw [Set.indicator_of_notMem hx, Set.indicator_of_mem hx0A, Set.indicator_of_notMem hxs']
          · dsimp only [G]
            rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx0A]
      rw [← lintegral_indicator_one (measurableSet_simplexSet (b + 1) A), volume_pi]
      rw [lintegral_congr hcomp]
      rw [hmp.lintegral_comp hG_meas, lintegral_prod _ hG_meas.aemeasurable]
      have hinner : ∀ s₀ : ℝ,
          (∫⁻ s' : Fin b → ℝ, G (s₀, s') ∂Measure.pi (fun _ : Fin b => (volume : Measure ℝ))) =
            (Set.Icc (0 : ℝ) A).indicator
              (fun s₀ => ENNReal.ofReal ((A - s₀) ^ b / (b.factorial : ℝ))) s₀ := by
        intro s₀
        by_cases hs₀ : s₀ ∈ Set.Icc (0 : ℝ) A
        · simp only [G, Set.indicator_of_mem hs₀]
          rw [lintegral_indicator_const (measurableSet_simplexSet b (A - s₀)), one_mul, ← volume_pi]
          exact simplexVolume_eq b (sub_nonneg.mpr hs₀.2)
        · dsimp only [G]
          rw [Set.indicator_of_notMem hs₀]
          simp_rw [Set.indicator_of_notMem hs₀]
          rw [lintegral_zero]
      simp_rw [hinner]
      rw [lintegral_indicator measurableSet_Icc, ← Measure.restrict_congr_set Ioc_ae_eq_Icc]
      have hint_Ioc : IntegrableOn (fun s₀ : ℝ => (A - s₀) ^ b / (b.factorial : ℝ))
          (Set.Ioc (0 : ℝ) A) :=
        (((continuous_const.sub continuous_id).pow b).div_const _).continuousOn.integrableOn_Icc.mono_set
          Set.Ioc_subset_Icc_self
      rw [← ofReal_integral_eq_lintegral_ofReal hint_Ioc]
      · rw [← intervalIntegral.integral_of_le hA, integral_sub_pow_div_factorial b A]
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s₀ hs₀
        exact div_nonneg (pow_nonneg (sub_nonneg.mpr hs₀.2) b) (Nat.cast_nonneg _)

/-- Exact simplex volume for `b ≥ 1` and arbitrary real budget `A : ℝ`. -/
theorem simplexVolume_eq_max {b : ℕ} (hb : 1 ≤ b) (A : ℝ) :
    (volume : Measure (Fin b → ℝ)) (simplexSet b A) =
      ENNReal.ofReal ((max 0 A) ^ b / (b.factorial : ℝ)) := by
  by_cases hA : 0 ≤ A
  · rw [max_eq_right hA]
    exact simplexVolume_eq b hA
  · have hlt : A < 0 := lt_of_not_ge hA
    have hempty : simplexSet b A = ∅ := by
      ext s
      simp only [simplexSet, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro hs
      have hnn : 0 ≤ ∑ i : Fin b, s i := Finset.sum_nonneg fun i _ => hs i
      linarith
    rw [hempty, measure_empty, max_eq_left hlt.le, zero_pow (by omega), zero_div, ENNReal.ofReal_zero]

/-- Scaled simplex volume `(T^b)⁻¹ * volume (simplexSet b (T - S)) = (max 0 (1 - S / T))^b / b!`
for `b ≥ 1`, `T > 0`, and any `S : ℝ` (the auxiliary estimates Eq. (3)). -/
theorem simplexVolume_div_pow {b : ℕ} (hb : 1 ≤ b) {T : ℝ} (hT : 0 < T) (S : ℝ) :
    ENNReal.ofReal ((T ^ b)⁻¹) * (volume : Measure (Fin b → ℝ)) (simplexSet b (T - S)) =
      ENNReal.ofReal ((max 0 (1 - S / T)) ^ b / (b.factorial : ℝ)) := by
  rw [simplexVolume_eq_max hb (T - S), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  have hmax : max 0 (1 - S / T) = max 0 (T - S) / T := by
    by_cases h : S ≤ T
    · have h1 : 0 ≤ T - S := sub_nonneg.mpr h
      have h2 : 0 ≤ 1 - S / T := by rw [sub_nonneg, div_le_one hT]; exact h
      rw [max_eq_right h1, max_eq_right h2, sub_div, div_self hT.ne']
    · have h1 : T - S ≤ 0 := by linarith
      have h2 : 1 - S / T ≤ 0 := by rw [sub_nonpos, one_le_div hT]; linarith
      rw [max_eq_left h1, max_eq_left h2, zero_div]
  rw [hmax, div_pow]
  field_simp [hT.ne']

/-! ### Section 2: `j`-gap torus and free blocks, uniform domination, and fixed-gap convergence -/

/-- The positive orthant `(0, ∞)^j ⊆ (Fin j → ℝ)`. -/
def posOrthant (j : ℕ) : Set (Fin j → ℝ) :=
  Set.univ.pi fun _ : Fin j => Set.Ioi (0 : ℝ)

lemma measurableSet_posOrthant (j : ℕ) : MeasurableSet (posOrthant j) :=
  MeasurableSet.univ_pi fun _ => measurableSet_Ioi

lemma volume_restrict_posOrthant (j : ℕ) :
    (volume : Measure (Fin j → ℝ)).restrict (posOrthant j) =
      Measure.pi (fun _ : Fin j => (volume : Measure ℝ).restrict (Set.Ioi (0 : ℝ))) := by
  rw [volume_pi, posOrthant, Measure.restrict_pi_pi]

/-- Uniform 1-gap torus domination profile `2 B min(1, torusHeatConst d * R^d * t^(-d/2))`. -/
def torusGapBound (d : ℕ) (R B t : ℝ) : ℝ :=
  B * (2 * min 1 (torusHeatConst d * R ^ d * t ^ (-(d : ℝ) / 2)))

/-- Uniform 1-gap free heat kernel domination profile. -/
def freeGapBound (d : ℕ) (R B t : ℝ) : ℝ :=
  B * min 1 ((2 * Real.pi) ^ (-(d : ℝ) / 2) * R ^ d * t ^ (-(d : ℝ) / 2))

/-- Integrated 1-gap torus bound on `(0, ∞)` for `d ≥ 3`. -/
def gapIntBound (d : ℕ) (R B : ℝ) : ℝ :=
  (2 * B) * ((1 + 2 * torusHeatConst d / ((d : ℝ) - 2)) * R ^ 2)

lemma torusGapBound_nonneg {d : ℕ} {R B t : ℝ} (hR : 0 ≤ R) (hB : 0 ≤ B) (ht : 0 ≤ t) :
    0 ≤ torusGapBound d R B t := by
  unfold torusGapBound
  have h1 : 0 ≤ torusHeatConst d * R ^ d * t ^ (-(d : ℝ) / 2) := by
    have := (torusHeatConst_pos d).le
    exact mul_nonneg (mul_nonneg this (pow_nonneg hR d)) (Real.rpow_nonneg ht _)
  exact mul_nonneg hB (mul_nonneg (by norm_num) (le_min zero_le_one h1))

lemma freeGapBound_nonneg {d : ℕ} {R B t : ℝ} (hR : 0 ≤ R) (hB : 0 ≤ B) (ht : 0 ≤ t) :
    0 ≤ freeGapBound d R B t := by
  unfold freeGapBound
  have h1 : 0 ≤ (2 * Real.pi) ^ (-(d : ℝ) / 2) * R ^ d * t ^ (-(d : ℝ) / 2) :=
    mul_nonneg (mul_nonneg (Real.rpow_nonneg (by positivity) _) (pow_nonneg hR d))
      (Real.rpow_nonneg ht _)
  exact mul_nonneg hB (le_min zero_le_one h1)

lemma gapIntBound_nonneg {d : ℕ} (hd : 3 ≤ d) {R B : ℝ} (hB : 0 ≤ B) :
    0 ≤ gapIntBound d R B := by
  unfold gapIntBound
  have hd2 : (0 : ℝ) < (d : ℝ) - 2 := by
    have : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have := (torusHeatConst_pos d).le
  positivity

lemma integrableOn_abs_heatKernelReal_box {d : ℕ} {t : ℝ≥0} (ht : t ≠ 0) (a x : Vec d) (R : ℝ) :
    IntegrableOn (fun y : Vec d => heatKernelReal d t (y - x)) (box a R) := by
  have hmeas : Measurable (fun y : Vec d => heatKernelReal d t (y - x)) :=
    (measurable_heatKernelReal d t).comp (measurable_id.sub measurable_const)
  refine Integrable.mono'
    (integrableOn_const (C := (2 * Real.pi * (t : ℝ)) ^ (-(d : ℝ) / 2)) (box_volume_finite a R))
    hmeas.aestronglyMeasurable ?_
  refine Eventually.of_forall fun y => ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (heatKernelReal_nonneg d t _)]
  exact heatKernelReal_le ht (y - x)

lemma integral_heatKernelReal_box_le_one {d : ℕ} {t : ℝ≥0} (ht : t ≠ 0) (a x : Vec d) (R : ℝ) :
    ∫ y : Vec d in box a R, heatKernelReal d t (y - x) ≤ 1 := by
  have hint := integrableOn_abs_heatKernelReal_box ht a x R
  rw [← ENNReal.ofReal_le_ofReal_iff zero_le_one, ENNReal.ofReal_one,
    ofReal_integral_eq_lintegral_ofReal hint
      (Eventually.of_forall fun y => heatKernelReal_nonneg d t _)]
  have hle : ∫⁻ y : Vec d in box a R, ENNReal.ofReal (heatKernelReal d t (y - x)) ≤
      ∫⁻ y : Vec d, heatKernelENNReal d t (y - x) := by
    calc
      ∫⁻ y : Vec d in box a R, ENNReal.ofReal (heatKernelReal d t (y - x))
          = ∫⁻ y : Vec d in box a R, heatKernelENNReal d t (y - x) := by
            refine lintegral_congr fun y => (heatKernelENNReal_eq_ofReal d t _).symm
      _ ≤ ∫⁻ y : Vec d, heatKernelENNReal d t (y - x) := setLIntegral_le_lintegral _ _
  have hone : ∫⁻ y : Vec d, heatKernelENNReal d t (y - x) = 1 := by
    have h := heatOp_eq_lintegral_kernel ht (f := fun _ : Vec d => (1 : ℝ≥0∞)) measurable_const x
    simp only [one_mul] at h
    rw [← h]
    unfold heatOp
    simp
  exact hle.trans_eq hone

lemma integral_abs_heatKernelReal_box_mul_le_min {d : ℕ} {R B : ℝ}
    (hR : 0 ≤ R) (hB : 0 ≤ B) {t : ℝ≥0} (ht : t ≠ 0) {a : Vec d} {V : Vec d → ℝ}
    (hVB : ∀ y ∈ box a R, |V y| ≤ B) (x : Vec d) :
    ∫ y : Vec d in box a R, |heatKernelReal d t (y - x) * V y| ≤
      freeGapBound d R B (t : ℝ) := by
  have ht_pos : (0 : ℝ) < (t : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr ht)
  have hint := integrableOn_abs_heatKernelReal_box ht a x R
  have hb1 : ∫ y : Vec d in box a R, |heatKernelReal d t (y - x) * V y| ≤ B := by
    calc
      ∫ y : Vec d in box a R, |heatKernelReal d t (y - x) * V y|
          ≤ ∫ y : Vec d in box a R, heatKernelReal d t (y - x) * B := by
            refine integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _)
              (hint.mul_const B) ?_
            filter_upwards [ae_restrict_mem (box_measurable a R)] with y hy
            rw [abs_mul, abs_of_nonneg (heatKernelReal_nonneg d t _)]
            exact mul_le_mul_of_nonneg_left (hVB y hy) (heatKernelReal_nonneg d t _)
      _ = (∫ y : Vec d in box a R, heatKernelReal d t (y - x)) * B := integral_mul_const B _
      _ ≤ 1 * B := mul_le_mul_of_nonneg_right (integral_heatKernelReal_box_le_one ht a x R) hB
      _ = B := one_mul B
  have hb2 : ∫ y : Vec d in box a R, |heatKernelReal d t (y - x) * V y| ≤
      B * ((2 * Real.pi) ^ (-(d : ℝ) / 2) * R ^ d * (t : ℝ) ^ (-(d : ℝ) / 2)) := by
    let K : ℝ := (2 * Real.pi * (t : ℝ)) ^ (-(d : ℝ) / 2) * B
    calc
      ∫ y : Vec d in box a R, |heatKernelReal d t (y - x) * V y|
          ≤ ∫ _y : Vec d in box a R, K := by
            refine integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _)
              (integrableOn_const (box_volume_finite a R)) ?_
            filter_upwards [ae_restrict_mem (box_measurable a R)] with y hy
            rw [abs_mul, abs_of_nonneg (heatKernelReal_nonneg d t _)]
            exact mul_le_mul (heatKernelReal_le ht (y - x)) (hVB y hy) (abs_nonneg _)
              (Real.rpow_nonneg (by positivity) _)
      _ = R ^ d * K := by rw [setIntegral_const, box_real_volume a hR, smul_eq_mul]
      _ = B * ((2 * Real.pi) ^ (-(d : ℝ) / 2) * R ^ d * (t : ℝ) ^ (-(d : ℝ) / 2)) := by
            dsimp only [K]
            rw [two_pi_mul_rpow_neg_half d ht_pos]
            ring
  unfold freeGapBound
  rcases le_total 1 ((2 * Real.pi) ^ (-(d : ℝ) / 2) * R ^ d * (t : ℝ) ^ (-(d : ℝ) / 2)) with h | h
  · rw [min_eq_left h, mul_one]; exact hb1
  · rw [min_eq_right h]; exact hb2

/-- Inductive `j`-gap centered torus tail integral on window `W`. -/
def torusTail (d : ℕ) (L : ℝ) (W : Set (Vec d)) (V : Vec d → ℝ) :
    (j : ℕ) → (Fin j → ℝ≥0) → Vec d → ℝ
  | 0, _, _ => 1
  | j + 1, u, x =>
      ∫ y : Vec d in W, centeredTorusHeat d L (u 0) (y - x) *
        (V y * torusTail d L W V j (fun i => u i.succ) y)

/-- Centered torus `(j + 1)`-point block integral `B_{j + 1, L}(V; u)` (the auxiliary estimates §2). -/
def torusBlock (d : ℕ) (L : ℝ) (W : Set (Vec d)) (V : Vec d → ℝ) (j : ℕ) (u : Fin j → ℝ≥0) : ℝ :=
  ∫ x : Vec d in W, V x * torusTail d L W V j u x

/-- Inductive `j`-gap free heat-kernel tail integral on window `W`. -/
def freeTailReal (d : ℕ) (W : Set (Vec d)) (V : Vec d → ℝ) :
    (j : ℕ) → (Fin j → ℝ≥0) → Vec d → ℝ
  | 0, _, _ => 1
  | j + 1, u, x =>
      ∫ y : Vec d in W, heatKernelReal d (u 0) (y - x) *
        (V y * freeTailReal d W V j (fun i => u i.succ) y)

/-- Free `(j + 1)`-point heat-kernel block integral `B_{j + 1}(V; u)`. -/
def freeBlockReal (d : ℕ) (W : Set (Vec d)) (V : Vec d → ℝ) (j : ℕ) (u : Fin j → ℝ≥0) : ℝ :=
  ∫ x : Vec d in W, V x * freeTailReal d W V j u x

/-- Uniform-in-`L` and uniform-in-`x` product domination of `torusTail`. -/
theorem abs_torusTail_le {d : ℕ} {L R B : ℝ}
    (hL : 0 < L) (hR : 0 ≤ R) (hRL : R ≤ L) (hB : 0 ≤ B)
    {a : Vec d} {V : Vec d → ℝ} (hVB : ∀ y ∈ box a R, |V y| ≤ B) :
    ∀ (j : ℕ) (u : Fin j → ℝ≥0), (∀ i : Fin j, u i ≠ 0) → ∀ x : Vec d,
      |torusTail d L (box a R) V j u x| ≤ ∏ i : Fin j, torusGapBound d R B (u i : ℝ)
  | 0, _, _, _ => by simp [torusTail]
  | j + 1, u, hu, x => by
      let u' : Fin j → ℝ≥0 := fun i => u i.succ
      let M : ℝ := ∏ i : Fin j, torusGapBound d R B (u' i : ℝ)
      have hM_nn : 0 ≤ M :=
        Finset.prod_nonneg fun i _ => torusGapBound_nonneg hR hB (NNReal.coe_nonneg _)
      have hbound : ∀ y ∈ box a R, |V y * torusTail d L (box a R) V j u' y| ≤ B * M := by
        intro y hy
        rw [abs_mul]
        exact mul_le_mul (hVB y hy)
          (abs_torusTail_le hL hR hRL hB hVB j u' (fun i => hu i.succ) y)
          (abs_nonneg _) hB
      have h1 : |torusTail d L (box a R) V (j + 1) u x| ≤
          ∫ y : Vec d in box a R,
            |centeredTorusHeat d L (u 0) (y - x) * (V y * torusTail d L (box a R) V j u' y)| :=
        abs_integral_le_integral_abs
      have h2 := integral_abs_centeredTorusHeat_box_mul_le_min hL hR hRL
        (mul_nonneg hB hM_nn) (hu 0) hbound x
      refine (h1.trans h2).trans_eq ?_
      rw [Fin.prod_univ_succ]
      change B * M * (2 * min 1 (torusHeatConst d * R ^ d * (u 0 : ℝ) ^ (-(d : ℝ) / 2))) =
        torusGapBound d R B (u 0 : ℝ) * M
      unfold torusGapBound
      ring

/-- Uniform-in-`L` product domination of `torusBlock`. -/
theorem abs_torusBlock_le {d : ℕ} {L R B : ℝ}
    (hL : 0 < L) (hR : 0 ≤ R) (hRL : R ≤ L) (hB : 0 ≤ B)
    {a : Vec d} {V : Vec d → ℝ} (hVB : ∀ y ∈ box a R, |V y| ≤ B)
    (j : ℕ) {u : Fin j → ℝ≥0} (hu : ∀ i : Fin j, u i ≠ 0) :
    |torusBlock d L (box a R) V j u| ≤
      (B * R ^ d) * ∏ i : Fin j, torusGapBound d R B (u i : ℝ) := by
  let M : ℝ := ∏ i : Fin j, torusGapBound d R B (u i : ℝ)
  have hM_nn : 0 ≤ M :=
    Finset.prod_nonneg fun i _ => torusGapBound_nonneg hR hB (NNReal.coe_nonneg _)
  unfold torusBlock
  calc
    |∫ x : Vec d in box a R, V x * torusTail d L (box a R) V j u x|
        ≤ ∫ x : Vec d in box a R, |V x * torusTail d L (box a R) V j u x| :=
          abs_integral_le_integral_abs
    _ ≤ ∫ _x : Vec d in box a R, B * M := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _)
            (integrableOn_const (box_volume_finite a R)) ?_
          filter_upwards [ae_restrict_mem (box_measurable a R)] with x hx
          rw [abs_mul]
          exact mul_le_mul (hVB x hx) (abs_torusTail_le hL hR hRL hB hVB j u hu x)
            (abs_nonneg _) hB
    _ = (B * R ^ d) * M := by
          rw [setIntegral_const, box_real_volume a hR, smul_eq_mul]
          ring

/-- Uniform-in-`x` product domination of `freeTailReal`. -/
theorem abs_freeTailReal_le {d : ℕ} {R B : ℝ} (hR : 0 ≤ R) (hB : 0 ≤ B)
    {a : Vec d} {V : Vec d → ℝ} (hVB : ∀ y ∈ box a R, |V y| ≤ B) :
    ∀ (j : ℕ) (u : Fin j → ℝ≥0), (∀ i : Fin j, u i ≠ 0) → ∀ x : Vec d,
      |freeTailReal d (box a R) V j u x| ≤ ∏ i : Fin j, freeGapBound d R B (u i : ℝ)
  | 0, _, _, _ => by simp [freeTailReal]
  | j + 1, u, hu, x => by
      let u' : Fin j → ℝ≥0 := fun i => u i.succ
      let M : ℝ := ∏ i : Fin j, freeGapBound d R B (u' i : ℝ)
      have hM_nn : 0 ≤ M :=
        Finset.prod_nonneg fun i _ => freeGapBound_nonneg hR hB (NNReal.coe_nonneg _)
      have hbound : ∀ y ∈ box a R, |V y * freeTailReal d (box a R) V j u' y| ≤ B * M := by
        intro y hy
        rw [abs_mul]
        exact mul_le_mul (hVB y hy)
          (abs_freeTailReal_le hR hB hVB j u' (fun i => hu i.succ) y)
          (abs_nonneg _) hB
      have h1 : |freeTailReal d (box a R) V (j + 1) u x| ≤
          ∫ y : Vec d in box a R,
            |heatKernelReal d (u 0) (y - x) * (V y * freeTailReal d (box a R) V j u' y)| :=
        abs_integral_le_integral_abs
      have h2 := integral_abs_heatKernelReal_box_mul_le_min hR (mul_nonneg hB hM_nn) (hu 0) hbound x
      refine (h1.trans h2).trans_eq ?_
      rw [Fin.prod_univ_succ]
      change freeGapBound d R (B * M) (u 0 : ℝ) = freeGapBound d R B (u 0 : ℝ) * M
      unfold freeGapBound
      ring

/-- Product domination of `freeBlockReal`. -/
theorem abs_freeBlockReal_le {d : ℕ} {R B : ℝ} (hR : 0 ≤ R) (hB : 0 ≤ B)
    {a : Vec d} {V : Vec d → ℝ} (hVB : ∀ y ∈ box a R, |V y| ≤ B)
    (j : ℕ) {u : Fin j → ℝ≥0} (hu : ∀ i : Fin j, u i ≠ 0) :
    |freeBlockReal d (box a R) V j u| ≤
      (B * R ^ d) * ∏ i : Fin j, freeGapBound d R B (u i : ℝ) := by
  let M : ℝ := ∏ i : Fin j, freeGapBound d R B (u i : ℝ)
  unfold freeBlockReal
  calc
    |∫ x : Vec d in box a R, V x * freeTailReal d (box a R) V j u x|
        ≤ ∫ x : Vec d in box a R, |V x * freeTailReal d (box a R) V j u x| :=
          abs_integral_le_integral_abs
    _ ≤ ∫ _x : Vec d in box a R, B * M := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _)
            (integrableOn_const (box_volume_finite a R)) ?_
          filter_upwards [ae_restrict_mem (box_measurable a R)] with x hx
          rw [abs_mul]
          exact mul_le_mul (hVB x hx) (abs_freeTailReal_le hR hB hVB j u hu x)
            (abs_nonneg _) hB
    _ = (B * R ^ d) * M := by
          rw [setIntegral_const, box_real_volume a hR, smul_eq_mul]
          ring

lemma aestronglyMeasurable_torusTail_x {d : ℕ} {L R : ℝ} (hL : 0 < L)
    {a : Vec d} {V : Vec d → ℝ}
    (hV_meas : AEStronglyMeasurable V (volume.restrict (box a R))) :
    ∀ (j : ℕ) (u : Fin j → ℝ≥0), (∀ i : Fin j, u i ≠ 0) →
      AEStronglyMeasurable (torusTail d L (box a R) V j u) (volume.restrict (box a R))
  | 0, _, _ => aestronglyMeasurable_const
  | j + 1, u, hu =>
      aestronglyMeasurable_inner_centeredTorusHeat_box hL (hu 0)
        (hV_meas.mul (aestronglyMeasurable_torusTail_x hL hV_meas j (fun i => u i.succ)
          (fun i => hu i.succ)))

lemma aestronglyMeasurable_freeTailReal_x {d : ℕ} {R : ℝ}
    {a : Vec d} {V : Vec d → ℝ}
    (hV_meas : AEStronglyMeasurable V (volume.restrict (box a R))) :
    ∀ (j : ℕ) (u : Fin j → ℝ≥0),
      AEStronglyMeasurable (freeTailReal d (box a R) V j u) (volume.restrict (box a R))
  | 0, _ => aestronglyMeasurable_const
  | j + 1, u =>
      aestronglyMeasurable_inner_heatKernelReal_box (u 0)
        (hV_meas.mul (aestronglyMeasurable_freeTailReal_x hV_meas j (fun i => u i.succ)))

/-- Uniform convergence on `box a R` of `torusTail` to `freeTailReal` at any fixed positive gap
tuple `u : Fin j → ℝ≥0`. -/
theorem tendstoUniformlyOn_torusTail {d : ℕ} (hd : 1 ≤ d)
    {a : Vec d} {R B : ℝ} (hR : 0 ≤ R) (hB : 0 ≤ B)
    {V : Vec d → ℝ} (hV_meas : AEStronglyMeasurable V (volume.restrict (box a R)))
    (hVB : ∀ y ∈ box a R, |V y| ≤ B) :
    ∀ (j : ℕ) (u : Fin j → ℝ≥0), (∀ i : Fin j, u i ≠ 0) →
      TendstoUniformlyOn (fun L : ℝ => torusTail d L (box a R) V j u)
        (freeTailReal d (box a R) V j u) atTop (box a R)
  | 0, _, _ => by
      rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      exact Eventually.of_forall fun _ _ _ => by simpa [torusTail, freeTailReal] using hε
  | j + 1, u, hu => by
      let u' : Fin j → ℝ≥0 := fun i => u i.succ
      have hu' : ∀ i : Fin j, u' i ≠ 0 := fun i => hu i.succ
      have hIH := tendstoUniformlyOn_torusTail hd hR hB hV_meas hVB j u' hu'
      let f : Vec d → ℝ := fun y => V y * freeTailReal d (box a R) V j u' y
      let Mf : ℝ := B * ∏ i : Fin j, freeGapBound d R B (u' i : ℝ)
      have hMf_nn : 0 ≤ Mf := mul_nonneg hB
        (Finset.prod_nonneg fun i _ => freeGapBound_nonneg hR hB (NNReal.coe_nonneg _))
      have hf_meas : AEStronglyMeasurable f (volume.restrict (box a R)) :=
        hV_meas.mul (aestronglyMeasurable_freeTailReal_x hV_meas j u')
      have hf_bound : ∀ y ∈ box a R, |f y| ≤ Mf := fun y hy => by
        dsimp only [f, Mf]
        rw [abs_mul]
        exact mul_le_mul (hVB y hy) (abs_freeTailReal_le hR hB hVB j u' hu' y) (abs_nonneg _) hB
      have hkern := tendstoUniformlyOn_integral_centeredTorusHeat_box hd (hu 0) hR hf_meas hf_bound
      rw [Metric.tendstoUniformlyOn_iff] at hIH hkern ⊢
      intro ε hε
      let δ : ℝ := ε / (4 * (B + 1))
      have hδ_pos : 0 < δ := div_pos hε (by linarith)
      filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_ge_atTop R,
        hIH δ hδ_pos, hkern (ε / 2) (half_pos hε)] with L hL hRL htail_err hkern_err x hx
      let fL : Vec d → ℝ := fun y => V y * torusTail d L (box a R) V j u' y
      have hfL_meas : AEStronglyMeasurable fL (volume.restrict (box a R)) :=
        hV_meas.mul (aestronglyMeasurable_torusTail_x hL hV_meas j u' hu')
      have hH_meas : Measurable (fun y : Vec d => centeredTorusHeat d L (u 0) (y - x)) := by
        let tL : ℝ≥0 := u 0 / Real.toNNReal (L ^ 2)
        have htL_ne : tL ≠ 0 := by
          intro h0
          have hpos : (0 : ℝ) < (u 0 : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr (hu 0))
          have hcoe : (tL : ℝ) = (u 0 : ℝ) / L ^ 2 := by
            simp [tL, Real.coe_toNNReal (L ^ 2) (sq_nonneg L)]
          have : (tL : ℝ) = 0 := congrArg NNReal.toReal h0
          rw [hcoe] at this
          linarith [div_pos hpos (sq_pos_of_pos hL)]
        unfold centeredTorusHeat periodicHeatRealL
        exact (measurable_const.mul
          ((measurable_periodicHeatReal htL_ne).comp
            ((measurable_const_smul L⁻¹).comp (measurable_id.sub measurable_const)))).sub
          measurable_const
      let Mt : ℝ := B * ∏ i : Fin j, torusGapBound d R B (u' i : ℝ)
      have hint_fL : IntegrableOn (fun y : Vec d => centeredTorusHeat d L (u 0) (y - x) * fL y)
          (box a R) := by
        refine Integrable.mono'
          (integrableOn_const (C := torusHeatConst d * (u 0 : ℝ) ^ (-(d : ℝ) / 2) * Mt)
            (box_volume_finite a R))
          (hH_meas.aestronglyMeasurable.mul hfL_meas) ?_
        filter_upwards [ae_restrict_mem (box_measurable a R)] with y hy
        rw [Real.norm_eq_abs, abs_mul]
        have hfLy : |fL y| ≤ Mt := by
          dsimp only [fL, Mt]
          rw [abs_mul]
          exact mul_le_mul (hVB y hy) (abs_torusTail_le hL hR hRL hB hVB j u' hu' y)
            (abs_nonneg _) hB
        exact mul_le_mul (abs_centeredTorusHeat_le hL (hu 0) (y - x)) hfLy (abs_nonneg _)
          (mul_nonneg (torusHeatConst_pos d).le (Real.rpow_nonneg (NNReal.coe_nonneg _) _))
      have hint_f : IntegrableOn (fun y : Vec d => centeredTorusHeat d L (u 0) (y - x) * f y)
          (box a R) := by
        refine Integrable.mono'
          (integrableOn_const (C := torusHeatConst d * (u 0 : ℝ) ^ (-(d : ℝ) / 2) * Mf)
            (box_volume_finite a R))
          (hH_meas.aestronglyMeasurable.mul hf_meas) ?_
        filter_upwards [ae_restrict_mem (box_measurable a R)] with y hy
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (abs_centeredTorusHeat_le hL (hu 0) (y - x)) (hf_bound y hy) (abs_nonneg _)
          (mul_nonneg (torusHeatConst_pos d).le (Real.rpow_nonneg (NNReal.coe_nonneg _) _))
      have hdiff1 : |(∫ y : Vec d in box a R, centeredTorusHeat d L (u 0) (y - x) * fL y) -
          (∫ y : Vec d in box a R, centeredTorusHeat d L (u 0) (y - x) * f y)| ≤ ε / 2 := by
        rw [← integral_sub hint_fL hint_f]
        have hpt_diff : ∀ y ∈ box a R, |fL y - f y| ≤ ε / 4 := by
          intro y hy
          dsimp only [fL, f]
          rw [← mul_sub, abs_mul]
          have hty := htail_err y hy
          rw [Real.dist_eq, abs_sub_comm] at hty
          have h1 : |V y| * |torusTail d L (box a R) V j u' y - freeTailReal d (box a R) V j u' y| ≤
              B * δ := mul_le_mul (hVB y hy) hty.le (abs_nonneg _) hB
          have h2 : B * δ ≤ ε / 4 := by
            dsimp only [δ]
            have hdiv : B * (ε / (4 * (B + 1))) = (B / (B + 1)) * (ε / 4) := by
              have hB1 : B + 1 ≠ 0 := by linarith
              field_simp [hB1]
            rw [hdiv]
            have hfrac : B / (B + 1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
            nlinarith
          exact h1.trans h2
        calc
          |∫ y : Vec d in box a R,
              (centeredTorusHeat d L (u 0) (y - x) * fL y -
                centeredTorusHeat d L (u 0) (y - x) * f y)|
              ≤ ∫ y : Vec d in box a R,
                  |centeredTorusHeat d L (u 0) (y - x) * fL y -
                    centeredTorusHeat d L (u 0) (y - x) * f y| :=
                abs_integral_le_integral_abs
          _ ≤ ∫ y : Vec d in box a R, |centeredTorusHeat d L (u 0) (y - x)| * (ε / 4) := by
                refine integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _)
                  ((integrableOn_abs_centeredTorusHeat_box hL (hu 0) a x R).mul_const (ε / 4)) ?_
                filter_upwards [ae_restrict_mem (box_measurable a R)] with y hy
                rw [← mul_sub, abs_mul]
                exact mul_le_mul_of_nonneg_left (hpt_diff y hy) (abs_nonneg _)
          _ = (∫ y : Vec d in box a R, |centeredTorusHeat d L (u 0) (y - x)|) * (ε / 4) :=
                integral_mul_const _ _
          _ ≤ 2 * (ε / 4) := mul_le_mul_of_nonneg_right
                (integral_abs_centeredTorusHeat_box_le hL hRL (hu 0) a x) (by positivity)
          _ = ε / 2 := by ring
      have hdiff2 : |(∫ y : Vec d in box a R, centeredTorusHeat d L (u 0) (y - x) * f y) -
          (∫ y : Vec d in box a R, heatKernelReal d (u 0) (y - x) * f y)| < ε / 2 := by
        have hk := hkern_err x hx
        rw [Real.dist_eq, abs_sub_comm] at hk
        exact hk
      change dist (freeTailReal d (box a R) V (j + 1) u x)
          (torusTail d L (box a R) V (j + 1) u x) < ε
      rw [Real.dist_eq, abs_sub_comm]
      have htri := abs_sub_le
        (∫ y : Vec d in box a R, centeredTorusHeat d L (u 0) (y - x) * fL y)
        (∫ y : Vec d in box a R, centeredTorusHeat d L (u 0) (y - x) * f y)
        (∫ y : Vec d in box a R, heatKernelReal d (u 0) (y - x) * f y)
      change |(∫ y : Vec d in box a R, centeredTorusHeat d L (u 0) (y - x) * fL y) -
          (∫ y : Vec d in box a R, heatKernelReal d (u 0) (y - x) * f y)| < ε
      linarith

/-- Fixed-gap convergence `torusBlock → freeBlockReal` as `L → ∞` (`d ≥ 1`). -/
theorem tendsto_torusBlock_fixed_gaps {d : ℕ} (hd : 1 ≤ d)
    {a : Vec d} {R B : ℝ} (hR : 0 ≤ R) (hB : 0 ≤ B)
    {V : Vec d → ℝ} (hV_meas : AEStronglyMeasurable V (volume.restrict (box a R)))
    (hVB : ∀ y ∈ box a R, |V y| ≤ B)
    (j : ℕ) {u : Fin j → ℝ≥0} (hu : ∀ i : Fin j, u i ≠ 0) :
    Tendsto (fun L : ℝ => torusBlock d L (box a R) V j u) atTop
      (𝓝 (freeBlockReal d (box a R) V j u)) := by
  have hunif := Metric.tendstoUniformlyOn_iff.mp
    (tendstoUniformlyOn_torusTail hd hR hB hV_meas hVB j u hu)
  rw [Metric.tendsto_atTop]
  intro ε hε
  let D : ℝ := B * R ^ d + 1
  have hD_pos : 0 < D := by positivity
  have hev : ∀ᶠ L : ℝ in atTop,
      |torusBlock d L (box a R) V j u - freeBlockReal d (box a R) V j u| < ε := by
    filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_ge_atTop R,
      hunif (ε / D) (div_pos hε hD_pos)] with L hL hRL herr
    let Mt : ℝ := B * ∏ i : Fin j, torusGapBound d R B (u i : ℝ)
    let Mf : ℝ := B * ∏ i : Fin j, freeGapBound d R B (u i : ℝ)
    have hint_t : IntegrableOn (fun x : Vec d => V x * torusTail d L (box a R) V j u x) (box a R) := by
      refine Integrable.mono' (integrableOn_const (C := Mt) (box_volume_finite a R))
        (hV_meas.mul (aestronglyMeasurable_torusTail_x hL hV_meas j u hu)) ?_
      filter_upwards [ae_restrict_mem (box_measurable a R)] with x hx
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hVB x hx) (abs_torusTail_le hL hR hRL hB hVB j u hu x) (abs_nonneg _) hB
    have hint_f : IntegrableOn (fun x : Vec d => V x * freeTailReal d (box a R) V j u x) (box a R) := by
      refine Integrable.mono' (integrableOn_const (C := Mf) (box_volume_finite a R))
        (hV_meas.mul (aestronglyMeasurable_freeTailReal_x hV_meas j u)) ?_
      filter_upwards [ae_restrict_mem (box_measurable a R)] with x hx
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hVB x hx) (abs_freeTailReal_le hR hB hVB j u hu x) (abs_nonneg _) hB
    unfold torusBlock freeBlockReal
    rw [← integral_sub hint_t hint_f]
    calc
      |∫ x : Vec d in box a R,
          (V x * torusTail d L (box a R) V j u x - V x * freeTailReal d (box a R) V j u x)|
          ≤ ∫ x : Vec d in box a R,
              |V x * torusTail d L (box a R) V j u x - V x * freeTailReal d (box a R) V j u x| :=
            abs_integral_le_integral_abs
      _ ≤ ∫ _x : Vec d in box a R, B * (ε / D) := by
            refine integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _)
              (integrableOn_const (box_volume_finite a R)) ?_
            filter_upwards [ae_restrict_mem (box_measurable a R)] with x hx
            rw [← mul_sub, abs_mul]
            have hx_err := herr x hx
            rw [Real.dist_eq, abs_sub_comm] at hx_err
            exact mul_le_mul (hVB x hx) hx_err.le (abs_nonneg _) hB
      _ = (B * R ^ d) * (ε / D) := by
            rw [setIntegral_const, box_real_volume a hR, smul_eq_mul]; ring
      _ < D * (ε / D) := mul_lt_mul_of_pos_right (by dsimp only [D]; linarith) (div_pos hε hD_pos)
      _ = ε := mul_div_cancel₀ ε hD_pos.ne'
  rcases eventually_atTop.mp hev with ⟨L₀, hL₀⟩
  exact ⟨L₀, fun L hL => by rw [Real.dist_eq]; exact hL₀ L hL⟩

/-! ### Section 3: Joint strong measurability and product gap integrability -/

private def thetaJoint (q : ℝ × ℝ) : ℝ :=
  (thetaENNReal q.1.toNNReal q.2).toReal

private lemma measurable_thetaJoint : Measurable thetaJoint := by
  refine ENNReal.measurable_toReal.comp ?_
  unfold thetaENNReal
  exact Measurable.tsum fun k : ℤ =>
    measurable_uncurry_gaussianPDF.comp
      (measurable_const.prodMk
        ((continuous_real_toNNReal.measurable.comp measurable_fst).prodMk
          (measurable_snd.add measurable_const)))

private def torusKernelMeas (d : ℕ) (L : ℝ) (t : ℝ) (z : Vec d) : ℝ :=
  L ^ (-(d : ℝ)) * (∏ j : Fin d, thetaJoint (t / L ^ 2, L⁻¹ * z j)) - L ^ (-(d : ℝ))

private lemma measurable_torusKernelMeas (d : ℕ) (L : ℝ) :
    Measurable (fun p : ℝ × Vec d => torusKernelMeas d L p.1 p.2) := by
  unfold torusKernelMeas
  refine (measurable_const.mul ?_).sub measurable_const
  refine Finset.measurable_prod Finset.univ fun j _ => ?_
  exact measurable_thetaJoint.comp
    ((measurable_fst.div_const (L ^ 2)).prodMk
      (measurable_const.mul ((measurable_pi_apply j).comp measurable_snd)))

private lemma torusKernelMeas_eq {d : ℕ} {L t : ℝ} (hL : 0 < L) (ht : 0 < t) (z : Vec d) :
    torusKernelMeas d L t z = centeredTorusHeat d L t.toNNReal z := by
  have hdiv_eq : t.toNNReal / Real.toNNReal (L ^ 2) = (t / L ^ 2).toNNReal := by
    apply NNReal.eq
    simp [Real.coe_toNNReal t ht.le, Real.coe_toNNReal (L ^ 2) (sq_nonneg L),
      Real.coe_toNNReal (t / L ^ 2) (div_nonneg ht.le (sq_nonneg L))]
  have hdiv_ne : (t / L ^ 2).toNNReal ≠ 0 := by
    intro h0
    have : t / L ^ 2 ≤ 0 := Real.toNNReal_eq_zero.mp h0
    linarith [div_pos ht (sq_pos_of_pos hL)]
  unfold torusKernelMeas centeredTorusHeat periodicHeatRealL periodicHeatReal thetaJoint
  rw [hdiv_eq]
  congr 2
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [thetaENNReal_eq_ofReal hdiv_ne, ENNReal.toReal_ofReal (thetaReal_nonneg _ _)]
  rfl

private def torusTailMeas (d : ℕ) (L : ℝ) (W : Set (Vec d)) (V : Vec d → ℝ) :
    (j : ℕ) → (Fin j → ℝ) → Vec d → ℝ
  | 0, _, _ => 1
  | j + 1, u, x =>
      ∫ y : Vec d in W, torusKernelMeas d L (u 0) (y - x) *
        (V y * torusTailMeas d L W V j (fun i => u i.succ) y)

private def torusBlockMeas (d : ℕ) (L : ℝ) (W : Set (Vec d)) (V : Vec d → ℝ) (j : ℕ)
    (u : Fin j → ℝ) : ℝ :=
  ∫ x : Vec d in W, V x * torusTailMeas d L W V j u x

private lemma torusTailMeas_eq {d : ℕ} {L : ℝ} (hL : 0 < L) (W : Set (Vec d)) (V : Vec d → ℝ) :
    ∀ (j : ℕ) {u : Fin j → ℝ}, u ∈ posOrthant j → ∀ x : Vec d,
      torusTailMeas d L W V j u x = torusTail d L W V j (fun i => (u i).toNNReal) x
  | 0, _, _, _ => rfl
  | j + 1, u, hu, x => by
      have hu0 : 0 < u 0 := hu 0 (Set.mem_univ 0)
      have hu' : (fun i : Fin j => u i.succ) ∈ posOrthant j := fun i _ => hu i.succ (Set.mem_univ _)
      unfold torusTailMeas torusTail
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      dsimp only
      rw [torusKernelMeas_eq hL hu0 (y - x), torusTailMeas_eq hL W V j hu' y]

private lemma torusBlockMeas_eq {d : ℕ} {L : ℝ} (hL : 0 < L) (W : Set (Vec d)) (V : Vec d → ℝ)
    (j : ℕ) {u : Fin j → ℝ} (hu : u ∈ posOrthant j) :
    torusBlockMeas d L W V j u = torusBlock d L W V j (fun i => (u i).toNNReal) := by
  unfold torusBlockMeas torusBlock
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only
  rw [torusTailMeas_eq hL W V j hu x]

private lemma measurable_torusKernelMeas_comp {α : Type*} [MeasurableSpace α] {d : ℕ} (L : ℝ)
    {f : α → ℝ} {g : α → Vec d} (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun a => torusKernelMeas d L (f a) (g a)) := by
  unfold torusKernelMeas
  refine (measurable_const.mul ?_).sub measurable_const
  refine Finset.measurable_prod Finset.univ fun j _ => ?_
  exact measurable_thetaJoint.comp
    ((hf.div_const (L ^ 2)).prodMk (measurable_const.mul ((measurable_pi_apply j).comp hg)))

private lemma stronglyMeasurable_torusTailMeas {d : ℕ} (L : ℝ) (W : Set (Vec d))
    {V : Vec d → ℝ} (hV : Measurable V) (j : ℕ) :
    StronglyMeasurable (fun p : (Fin j → ℝ) × Vec d => torusTailMeas d L W V j p.1 p.2) := by
  induction j with
  | zero => exact stronglyMeasurable_const
  | succ j ih =>
      have hq1 : Measurable (fun q : ((Fin (j + 1) → ℝ) × Vec d) × Vec d => q.1.1 0) :=
        (measurable_pi_apply (0 : Fin (j + 1))).comp (measurable_fst.comp measurable_fst)
      have hq2 : Measurable (fun q : ((Fin (j + 1) → ℝ) × Vec d) × Vec d => q.2 - q.1.2) :=
        measurable_snd.sub (measurable_snd.comp measurable_fst)
      have hker := measurable_torusKernelMeas_comp L hq1 hq2
      have hq3 : Measurable (fun q : ((Fin (j + 1) → ℝ) × Vec d) × Vec d =>
          (fun i : Fin j => q.1.1 i.succ)) :=
        Measurable.of_eval fun i =>
          (measurable_pi_apply i.succ).comp (measurable_fst.comp measurable_fst)
      have htail : Measurable (fun q : ((Fin (j + 1) → ℝ) × Vec d) × Vec d =>
          torusTailMeas d L W V j (fun i => q.1.1 i.succ) q.2) :=
        ih.measurable.comp (hq3.prodMk measurable_snd)
      have hprod : StronglyMeasurable (fun q : ((Fin (j + 1) → ℝ) × Vec d) × Vec d =>
          torusKernelMeas d L (q.1.1 0) (q.2 - q.1.2) *
            (V q.2 * torusTailMeas d L W V j (fun i => q.1.1 i.succ) q.2)) :=
        (hker.mul ((hV.comp measurable_snd).mul htail)).stronglyMeasurable
      change StronglyMeasurable (fun p : (Fin (j + 1) → ℝ) × Vec d =>
        ∫ y : Vec d in W, torusKernelMeas d L (p.1 0) (y - p.2) *
          (V y * torusTailMeas d L W V j (fun i => p.1 i.succ) y))
      exact hprod.integral_prod_right' (ν := volume.restrict W)

private lemma stronglyMeasurable_torusBlockMeas {d : ℕ} (L : ℝ) (W : Set (Vec d))
    {V : Vec d → ℝ} (hV : Measurable V) (j : ℕ) :
    StronglyMeasurable (fun u : Fin j → ℝ => torusBlockMeas d L W V j u) := by
  have htail := stronglyMeasurable_torusTailMeas L W hV j
  have hprod : StronglyMeasurable (fun p : (Fin j → ℝ) × Vec d =>
      V p.2 * torusTailMeas d L W V j p.1 p.2) :=
    ((hV.comp measurable_snd).mul htail.measurable).stronglyMeasurable
  exact hprod.integral_prod_right'

lemma aestronglyMeasurable_torusBlock {d : ℕ} {L : ℝ} (hL : 0 < L) (W : Set (Vec d))
    {V : Vec d → ℝ} (hV : Measurable V) (j : ℕ) :
    AEStronglyMeasurable (fun u : Fin j → ℝ => torusBlock d L W V j (fun i => (u i).toNNReal))
      (volume.restrict (posOrthant j)) := by
  refine (stronglyMeasurable_torusBlockMeas L W hV j).aestronglyMeasurable.congr ?_
  filter_upwards [ae_restrict_mem (measurableSet_posOrthant j)] with u hu
  exact torusBlockMeas_eq hL W V j hu

private lemma measurable_heatKernelReal_uncurry (d : ℕ) :
    Measurable (fun p : ℝ × Vec d => heatKernelReal d p.1.toNNReal p.2) := by
  have heq : (fun p : ℝ × Vec d => heatKernelReal d p.1.toNNReal p.2) =
      fun p => (heatKernelENNReal d p.1.toNNReal p.2).toReal := by
    funext p
    rw [heatKernelENNReal_eq_ofReal, ENNReal.toReal_ofReal (heatKernelReal_nonneg _ _ _)]
  rw [heq]
  refine ENNReal.measurable_toReal.comp ?_
  unfold heatKernelENNReal
  refine Finset.measurable_prod Finset.univ fun j _ => ?_
  exact measurable_uncurry_gaussianPDF.comp
    (measurable_const.prodMk
      ((continuous_real_toNNReal.measurable.comp measurable_fst).prodMk
        ((measurable_pi_apply j).comp measurable_snd)))

private lemma measurable_heatKernelReal_uncurry_comp {α : Type*} [MeasurableSpace α] {d : ℕ}
    {f : α → ℝ} {g : α → Vec d} (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun a => heatKernelReal d (f a).toNNReal (g a)) :=
  (measurable_heatKernelReal_uncurry d).comp (hf.prodMk hg)

lemma stronglyMeasurable_freeTailReal_joint {d : ℕ} (W : Set (Vec d))
    {V : Vec d → ℝ} (hV : Measurable V) (j : ℕ) :
    StronglyMeasurable
      (fun p : (Fin j → ℝ) × Vec d => freeTailReal d W V j (fun i => (p.1 i).toNNReal) p.2) := by
  induction j with
  | zero => exact stronglyMeasurable_const
  | succ j ih =>
      have hq1 : Measurable (fun q : ((Fin (j + 1) → ℝ) × Vec d) × Vec d => q.1.1 0) :=
        (measurable_pi_apply (0 : Fin (j + 1))).comp (measurable_fst.comp measurable_fst)
      have hq2 : Measurable (fun q : ((Fin (j + 1) → ℝ) × Vec d) × Vec d => q.2 - q.1.2) :=
        measurable_snd.sub (measurable_snd.comp measurable_fst)
      have hker := measurable_heatKernelReal_uncurry_comp hq1 hq2
      have hq3 : Measurable (fun q : ((Fin (j + 1) → ℝ) × Vec d) × Vec d =>
          (fun i : Fin j => q.1.1 i.succ)) :=
        Measurable.of_eval fun i =>
          (measurable_pi_apply i.succ).comp (measurable_fst.comp measurable_fst)
      have htail : Measurable (fun q : ((Fin (j + 1) → ℝ) × Vec d) × Vec d =>
          freeTailReal d W V j (fun i => (q.1.1 i.succ).toNNReal) q.2) :=
        ih.measurable.comp (hq3.prodMk measurable_snd)
      have hprod : StronglyMeasurable (fun q : ((Fin (j + 1) → ℝ) × Vec d) × Vec d =>
          heatKernelReal d (q.1.1 0).toNNReal (q.2 - q.1.2) *
            (V q.2 * freeTailReal d W V j (fun i => (q.1.1 i.succ).toNNReal) q.2)) :=
        (hker.mul ((hV.comp measurable_snd).mul htail)).stronglyMeasurable
      change StronglyMeasurable (fun p : (Fin (j + 1) → ℝ) × Vec d =>
        ∫ y : Vec d in W, heatKernelReal d (p.1 0).toNNReal (y - p.2) *
          (V y * freeTailReal d W V j (fun i => (p.1 i.succ).toNNReal) y))
      exact hprod.integral_prod_right' (ν := volume.restrict W)

lemma stronglyMeasurable_freeBlockReal {d : ℕ} (W : Set (Vec d))
    {V : Vec d → ℝ} (hV : Measurable V) (j : ℕ) :
    StronglyMeasurable (fun u : Fin j → ℝ => freeBlockReal d W V j (fun i => (u i).toNNReal)) := by
  have htail := stronglyMeasurable_freeTailReal_joint W hV j
  exact ((hV.comp measurable_snd).mul htail.measurable).stronglyMeasurable.integral_prod_right'

/-- Integrability and explicit upper bound on `posOrthant j` for the `j`-fold product of
`torusGapBound d R B`. -/
theorem integrableOn_prod_torusGapBound {d : ℕ} (hd : 3 ≤ d) {R B : ℝ}
    (hR : 0 < R) (hB : 0 ≤ B) (j : ℕ) :
    IntegrableOn (fun u : Fin j → ℝ => ∏ i : Fin j, torusGapBound d R B (u i)) (posOrthant j) ∧
      (∫ u : Fin j → ℝ in posOrthant j, ∏ i : Fin j, torusGapBound d R B (u i)) ≤
        (gapIntBound d R B) ^ j := by
  have hd2 : 2 < d := by omega
  have h1_meas : Measurable (torusGapBound d R B) :=
    measurable_const.mul (measurable_const.mul
      (measurable_const.min (measurable_const.mul (measurable_id.pow_const _))))
  have hprod_meas : Measurable (fun u : Fin j → ℝ => ∏ i : Fin j, torusGapBound d R B (u i)) :=
    Finset.measurable_prod Finset.univ fun i _ => h1_meas.comp (measurable_pi_apply i)
  have h1_lint : ∫⁻ t : ℝ in Set.Ioi (0 : ℝ), ENNReal.ofReal (torusGapBound d R B t) ≤
      ENNReal.ofReal (gapIntBound d R B) := by
    have hpt : ∀ t : ℝ, ENNReal.ofReal (torusGapBound d R B t) =
        ENNReal.ofReal (2 * B) *
          ENNReal.ofReal (min 1 (torusHeatConst d * R ^ d * t ^ (-(d : ℝ) / 2))) := fun t => by
      unfold torusGapBound
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1; ring
    simp_rw [hpt]
    have hm_min : Measurable (fun t : ℝ =>
        ENNReal.ofReal (min 1 (torusHeatConst d * R ^ d * t ^ (-(d : ℝ) / 2)))) :=
      ENNReal.measurable_ofReal.comp
        (measurable_const.min (measurable_const.mul (measurable_id.pow_const _)))
    rw [lintegral_const_mul _ hm_min]
    have hmin := (lintegral_mono_set Set.Ioi_subset_Ici_self).trans
      (lintegral_min_one_rpow_le hd2 (torusHeatConst_pos d).le hR)
    calc
      ENNReal.ofReal (2 * B) *
          ∫⁻ t : ℝ in Set.Ioi (0 : ℝ),
            ENNReal.ofReal (min 1 (torusHeatConst d * R ^ d * t ^ (-(d : ℝ) / 2)))
          ≤ ENNReal.ofReal (2 * B) *
              ENNReal.ofReal ((1 + 2 * torusHeatConst d / ((d : ℝ) - 2)) * R ^ 2) :=
            mul_le_mul_right hmin _
      _ = ENNReal.ofReal (gapIntBound d R B) := by
            rw [← ENNReal.ofReal_mul (by positivity)]; rfl
  have hlint_prod : ∫⁻ u : Fin j → ℝ in posOrthant j,
      ENNReal.ofReal (∏ i : Fin j, torusGapBound d R B (u i)) ≤
      ENNReal.ofReal ((gapIntBound d R B) ^ j) := by
    have hcongr : (fun u : Fin j → ℝ => ENNReal.ofReal (∏ i : Fin j, torusGapBound d R B (u i))) =ᵐ[
        volume.restrict (posOrthant j)]
        fun u => ∏ i : Fin j, ENNReal.ofReal (torusGapBound d R B (u i)) := by
      filter_upwards [ae_restrict_mem (measurableSet_posOrthant j)] with u hu
      exact ENNReal.ofReal_prod_of_nonneg fun i _ =>
        torusGapBound_nonneg hR.le hB (le_of_lt (hu i (Set.mem_univ i)))
    rw [lintegral_congr_ae hcongr, volume_restrict_posOrthant,
      lintegral_pi_prod_fin (fun _ : Fin j => (volume : Measure ℝ).restrict (Set.Ioi (0 : ℝ)))
        (fun _ t => ENNReal.ofReal (torusGapBound d R B t))
        (fun _ => ENNReal.measurable_ofReal.comp h1_meas)]
    calc
      ∏ _i : Fin j, ∫⁻ t : ℝ in Set.Ioi (0 : ℝ), ENNReal.ofReal (torusGapBound d R B t)
          ≤ ∏ _i : Fin j, ENNReal.ofReal (gapIntBound d R B) :=
            Finset.prod_le_prod fun _ _ => h1_lint
      _ = (ENNReal.ofReal (gapIntBound d R B)) ^ j := by simp
      _ = ENNReal.ofReal ((gapIntBound d R B) ^ j) :=
            (ENNReal.ofReal_pow (gapIntBound_nonneg hd hB) j).symm
  have hnn : ∀ᵐ u : Fin j → ℝ ∂volume.restrict (posOrthant j),
      0 ≤ ∏ i : Fin j, torusGapBound d R B (u i) := by
    filter_upwards [ae_restrict_mem (measurableSet_posOrthant j)] with u hu
    exact Finset.prod_nonneg fun i _ =>
      torusGapBound_nonneg hR.le hB (le_of_lt (hu i (Set.mem_univ i)))
  have hint : IntegrableOn (fun u : Fin j → ℝ => ∏ i : Fin j, torusGapBound d R B (u i))
      (posOrthant j) := by
    refine ⟨hprod_meas.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal hnn]
    exact hlint_prod.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hint, ?_⟩
  rw [← ENNReal.ofReal_le_ofReal_iff (pow_nonneg (gapIntBound_nonneg hd hB) j),
    ofReal_integral_eq_lintegral_ofReal hint hnn]
  exact hlint_prod

/-! ### Section 4: Exact bridge between `freeBlockReal` and `FreeChain.freeChain` -/

/-- The `ℝ≥0∞`-valued box test obtained from a real test `V` on `W`. -/
def boxTestENN {d : ℕ} (W : Set (Vec d)) (V : Vec d → ℝ) : Vec d → ℝ≥0∞ :=
  W.indicator fun x => ENNReal.ofReal (V x)

lemma measurable_boxTestENN {d : ℕ} {W : Set (Vec d)} (hW : MeasurableSet W)
    {V : Vec d → ℝ} (hV : Measurable V) :
    Measurable (boxTestENN W V) :=
  (ENNReal.measurable_ofReal.comp hV).indicator hW

lemma freeTailReal_nonneg {d : ℕ} {W : Set (Vec d)} (hW : MeasurableSet W)
    {V : Vec d → ℝ} (hV_nn : ∀ x ∈ W, 0 ≤ V x) :
    ∀ (j : ℕ) (u : Fin j → ℝ≥0) (x : Vec d), 0 ≤ freeTailReal d W V j u x
  | 0, _, _ => zero_le_one
  | j + 1, u, x => by
      refine integral_nonneg_of_ae ?_
      filter_upwards [ae_restrict_mem hW] with y hy
      exact mul_nonneg (heatKernelReal_nonneg d (u 0) (y - x))
        (mul_nonneg (hV_nn y hy) (freeTailReal_nonneg hW hV_nn j (fun i => u i.succ) y))

/-- Exact Tonelli bridge: integrating `freeTailReal` over `posOrthant j` equals `chainTail`. -/
theorem lintegral_freeTailReal_eq_chainTail {d : ℕ} {a : Vec d} {R B : ℝ}
    (hR : 0 ≤ R) (hB : 0 ≤ B) {V : Vec d → ℝ} (hV : Measurable V)
    (hV_nn : ∀ x ∈ box a R, 0 ≤ V x) (hV_le : ∀ x ∈ box a R, V x ≤ B) (j : ℕ) :
    ∀ (x : Vec d),
      ∫⁻ u : Fin j → ℝ in posOrthant j,
        ENNReal.ofReal (freeTailReal d (box a R) V j (fun i => (u i).toNNReal) x) =
        chainTail (boxTestENN (box a R) V) j x := by
  induction j with
  | zero =>
      intro x
      rw [volume_restrict_posOrthant 0]
      simp only [freeTailReal, chainTail, ENNReal.ofReal_one, lintegral_const, one_mul]
      have h1 : (Set.univ : Set (Fin 0 → ℝ)) = Set.univ.pi (fun _ => Set.univ) := by
        ext u; simp
      rw [h1, Measure.pi_pi]
      simp
  | succ j ih =>
      intro x
      have hVB : ∀ y ∈ box a R, |V y| ≤ B := fun y hy => by
        rw [abs_of_nonneg (hV_nn y hy)]; exact hV_le y hy
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (j + 1) => ℝ) 0
      let μ₁ : Measure ℝ := (volume : Measure ℝ).restrict (Set.Ioi (0 : ℝ))
      let μj : Measure (Fin j → ℝ) := (volume : Measure (Fin j → ℝ)).restrict (posOrthant j)
      have hmp : MeasurePreserving e (volume.restrict (posOrthant (j + 1))) (μ₁.prod μj) := by
        rw [volume_restrict_posOrthant (j + 1), show μj = Measure.pi (fun _ : Fin j => μ₁) from
          volume_restrict_posOrthant j]
        exact measurePreserving_piFinSuccAbove (fun _ : Fin (j + 1) => μ₁) 0
      let G : ℝ × (Fin j → ℝ) → ℝ≥0∞ := fun p =>
        ENNReal.ofReal (∫ y : Vec d in box a R,
          heatKernelReal d p.1.toNNReal (y - x) *
            (V y * freeTailReal d (box a R) V j (fun i => (p.2 i).toNNReal) y))
      have hG_meas : Measurable G := by
        have htail := stronglyMeasurable_freeTailReal_joint (box a R) hV j
        have hq1 : Measurable (fun q : (ℝ × (Fin j → ℝ)) × Vec d => q.1.1) :=
          measurable_fst.comp measurable_fst
        have hq2 : Measurable (fun q : (ℝ × (Fin j → ℝ)) × Vec d => q.2 - x) :=
          measurable_snd.sub measurable_const
        have hker := measurable_heatKernelReal_uncurry_comp hq1 hq2
        have hq3 : Measurable (fun q : (ℝ × (Fin j → ℝ)) × Vec d => q.1.2) :=
          measurable_snd.comp measurable_fst
        have htail2 : Measurable (fun q : (ℝ × (Fin j → ℝ)) × Vec d =>
            freeTailReal d (box a R) V j (fun i => (q.1.2 i).toNNReal) q.2) :=
          htail.measurable.comp (hq3.prodMk measurable_snd)
        have hprod : StronglyMeasurable (fun q : (ℝ × (Fin j → ℝ)) × Vec d =>
            heatKernelReal d q.1.1.toNNReal (q.2 - x) *
              (V q.2 * freeTailReal d (box a R) V j (fun i => (q.1.2 i).toNNReal) q.2)) :=
          (hker.mul ((hV.comp measurable_snd).mul htail2)).stronglyMeasurable
        exact ENNReal.measurable_ofReal.comp
          (hprod.integral_prod_right' (ν := volume.restrict (box a R))).measurable
      have hcomp : ∀ u : Fin (j + 1) → ℝ,
          ENNReal.ofReal (freeTailReal d (box a R) V (j + 1) (fun i => (u i).toNNReal) x) = G (e u) := by
        intro u
        dsimp only [G, e, MeasurableEquiv.piFinSuccAbove_apply, freeTailReal]
        rfl
      rw [lintegral_congr hcomp, hmp.lintegral_comp hG_meas, lintegral_prod _ hG_meas.aemeasurable]
      have hinner_t : ∀ t : ℝ, t ∈ Set.Ioi (0 : ℝ) →
          (∫⁻ u' : Fin j → ℝ, G (t, u') ∂μj) =
            heatOp t.toNNReal
              (fun y => boxTestENN (box a R) V y * chainTail (boxTestENN (box a R) V) j y) x := by
        intro t ht
        have ht_pos : 0 < t := ht
        have ht_ne : t.toNNReal ≠ 0 := (Real.toNNReal_pos.mpr ht_pos).ne'
        have hG_eq : ∀ᵐ u' : Fin j → ℝ ∂μj, G (t, u') =
            ∫⁻ y : Vec d in box a R,
              heatKernelENNReal d t.toNNReal (y - x) *
                (ENNReal.ofReal (V y) *
                  ENNReal.ofReal (freeTailReal d (box a R) V j (fun i => (u' i).toNNReal) y)) := by
          filter_upwards [ae_restrict_mem (measurableSet_posOrthant j)] with u' hu'
          have hu'_ne : ∀ i : Fin j, (u' i).toNNReal ≠ 0 := fun i =>
            (Real.toNNReal_pos.mpr (hu' i (Set.mem_univ i))).ne'
          let M : ℝ := B * ∏ i : Fin j, freeGapBound d R B ((u' i).toNNReal : ℝ)
          have hint_y : IntegrableOn (fun y : Vec d =>
              heatKernelReal d t.toNNReal (y - x) *
                (V y * freeTailReal d (box a R) V j (fun i => (u' i).toNNReal) y)) (box a R) := by
            refine Integrable.mono'
              (integrableOn_const (C := (2 * Real.pi * (t.toNNReal : ℝ)) ^ (-(d : ℝ) / 2) * M)
                (box_volume_finite a R))
              (((measurable_heatKernelReal d t.toNNReal).comp
                (measurable_id.sub measurable_const)).aestronglyMeasurable.mul
                (hV.aestronglyMeasurable.mul
                  (aestronglyMeasurable_freeTailReal_x hV.aestronglyMeasurable j _))) ?_
            filter_upwards [ae_restrict_mem (box_measurable a R)] with y hy
            rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (heatKernelReal_nonneg _ _ _)]
            have h1 := heatKernelReal_le ht_ne (y - x)
            have h2 := mul_le_mul (hVB y hy)
              (abs_freeTailReal_le hR hB hVB j _ hu'_ne y) (abs_nonneg _) hB
            exact mul_le_mul h1 h2 (mul_nonneg (abs_nonneg _) (abs_nonneg _))
              (Real.rpow_nonneg (by positivity) _)
          have hnn_y : ∀ᵐ y : Vec d ∂volume.restrict (box a R),
              0 ≤ heatKernelReal d t.toNNReal (y - x) *
                (V y * freeTailReal d (box a R) V j (fun i => (u' i).toNNReal) y) := by
            filter_upwards [ae_restrict_mem (box_measurable a R)] with y hy
            exact mul_nonneg (heatKernelReal_nonneg _ _ _)
              (mul_nonneg (hV_nn y hy) (freeTailReal_nonneg (box_measurable a R) hV_nn j _ y))
          dsimp only [G]
          rw [ofReal_integral_eq_lintegral_ofReal hint_y hnn_y]
          refine setLIntegral_congr_fun (box_measurable a R) fun y hy => ?_
          rw [ENNReal.ofReal_mul (heatKernelReal_nonneg _ _ _),
            ENNReal.ofReal_mul (hV_nn y hy), heatKernelENNReal_eq_ofReal]
        rw [lintegral_congr_ae hG_eq]
        have hjoint : Measurable (fun p : (Fin j → ℝ) × Vec d =>
            heatKernelENNReal d t.toNNReal (p.2 - x) *
              (ENNReal.ofReal (V p.2) *
                ENNReal.ofReal (freeTailReal d (box a R) V j (fun i => (p.1 i).toNNReal) p.2))) :=
          ((measurable_heatKernelENNReal d t.toNNReal).comp (measurable_snd.sub measurable_const)).mul
            ((ENNReal.measurable_ofReal.comp (hV.comp measurable_snd)).mul
              (ENNReal.measurable_ofReal.comp (stronglyMeasurable_freeTailReal_joint (box a R) hV j).measurable))
        rw [lintegral_lintegral_swap hjoint.aemeasurable]
        have hpull : ∀ y : Vec d,
            (∫⁻ u' : Fin j → ℝ,
                heatKernelENNReal d t.toNNReal (y - x) *
                  (ENNReal.ofReal (V y) *
                    ENNReal.ofReal (freeTailReal d (box a R) V j (fun i => (u' i).toNNReal) y))
                ∂μj) =
              heatKernelENNReal d t.toNNReal (y - x) *
                (ENNReal.ofReal (V y) * chainTail (boxTestENN (box a R) V) j y) := by
          intro y
          have hm_u : Measurable (fun u' : Fin j → ℝ =>
              ENNReal.ofReal (freeTailReal d (box a R) V j (fun i => (u' i).toNNReal) y)) :=
            ENNReal.measurable_ofReal.comp
              ((stronglyMeasurable_freeTailReal_joint (box a R) hV j).measurable.comp
                (measurable_id.prodMk measurable_const))
          have hm_u2 : Measurable (fun u' : Fin j → ℝ =>
              ENNReal.ofReal (V y) *
                ENNReal.ofReal (freeTailReal d (box a R) V j (fun i => (u' i).toNNReal) y)) :=
            measurable_const.mul hm_u
          rw [lintegral_const_mul _ hm_u2, lintegral_const_mul _ hm_u]
          exact congrArg (fun z => heatKernelENNReal d t.toNNReal (y - x) * (ENNReal.ofReal (V y) * z))
            (ih y)
        simp_rw [hpull]
        have hprod_meas : Measurable (fun y : Vec d =>
            boxTestENN (box a R) V y * chainTail (boxTestENN (box a R) V) j y) :=
          (measurable_boxTestENN (box_measurable a R) hV).mul
            (measurable_chainTail (measurable_boxTestENN (box_measurable a R) hV) j)
        rw [heatOp_eq_lintegral_kernel ht_ne hprod_meas x,
          ← lintegral_indicator (box_measurable a R)]
        refine lintegral_congr fun y => ?_
        by_cases hy : y ∈ box a R
        · simp only [Set.indicator_of_mem hy, boxTestENN]
          ring
        · simp [boxTestENN, hy]
      rw [setLIntegral_congr_fun measurableSet_Ioi hinner_t,
        Measure.restrict_congr_set Ioi_ae_eq_Ici]
      rfl

/-- Exact equality between the real integral of `freeBlockReal` over `posOrthant j` and
`(freeChain (boxTestENN (box a R) V) j).toReal`. -/
theorem integral_freeBlockReal_eq_freeChain {d : ℕ} (hd : 3 ≤ d) {a : Vec d} {R B : ℝ}
    (hR : 0 < R) (hB : 0 ≤ B) {V : Vec d → ℝ} (hV : Measurable V)
    (hV_nn : ∀ x ∈ box a R, 0 ≤ V x) (hV_le : ∀ x ∈ box a R, V x ≤ B) (j : ℕ) :
    (∫ u : Fin j → ℝ in posOrthant j,
        freeBlockReal d (box a R) V j (fun i => (u i).toNNReal)) =
      (freeChain (boxTestENN (box a R) V) j).toReal := by
  have hVB : ∀ y ∈ box a R, |V y| ≤ B := fun y hy => by
    rw [abs_of_nonneg (hV_nn y hy)]; exact hV_le y hy
  have hnn_u : ∀ᵐ u : Fin j → ℝ ∂volume.restrict (posOrthant j),
      0 ≤ freeBlockReal d (box a R) V j (fun i => (u i).toNNReal) := by
    filter_upwards [ae_restrict_mem (measurableSet_posOrthant j)] with u _
    refine integral_nonneg_of_ae ?_
    filter_upwards [ae_restrict_mem (box_measurable a R)] with x hx
    exact mul_nonneg (hV_nn x hx) (freeTailReal_nonneg (box_measurable a R) hV_nn j _ x)
  have hlint_eq : ∫⁻ u : Fin j → ℝ in posOrthant j,
      ENNReal.ofReal (freeBlockReal d (box a R) V j (fun i => (u i).toNNReal)) =
      freeChain (boxTestENN (box a R) V) j := by
    have hcongr : ∀ᵐ u : Fin j → ℝ ∂volume.restrict (posOrthant j),
        ENNReal.ofReal (freeBlockReal d (box a R) V j (fun i => (u i).toNNReal)) =
          ∫⁻ x : Vec d in box a R,
            ENNReal.ofReal (V x) *
              ENNReal.ofReal (freeTailReal d (box a R) V j (fun i => (u i).toNNReal) x) := by
      filter_upwards [ae_restrict_mem (measurableSet_posOrthant j)] with u hu
      have hu_ne : ∀ i : Fin j, (u i).toNNReal ≠ 0 := fun i =>
        (Real.toNNReal_pos.mpr (hu i (Set.mem_univ i))).ne'
      let M : ℝ := B * ∏ i : Fin j, freeGapBound d R B ((u i).toNNReal : ℝ)
      have hint_x : IntegrableOn (fun x : Vec d =>
          V x * freeTailReal d (box a R) V j (fun i => (u i).toNNReal) x) (box a R) := by
        refine Integrable.mono' (integrableOn_const (C := M) (box_volume_finite a R))
          (hV.aestronglyMeasurable.mul
            (aestronglyMeasurable_freeTailReal_x hV.aestronglyMeasurable j _)) ?_
        filter_upwards [ae_restrict_mem (box_measurable a R)] with x hx
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (hVB x hx) (abs_freeTailReal_le hR.le hB hVB j _ hu_ne x) (abs_nonneg _) hB
      have hnn_x : ∀ᵐ x : Vec d ∂volume.restrict (box a R),
          0 ≤ V x * freeTailReal d (box a R) V j (fun i => (u i).toNNReal) x := by
        filter_upwards [ae_restrict_mem (box_measurable a R)] with x hx
        exact mul_nonneg (hV_nn x hx) (freeTailReal_nonneg (box_measurable a R) hV_nn j _ x)
      unfold freeBlockReal
      rw [ofReal_integral_eq_lintegral_ofReal hint_x hnn_x]
      refine setLIntegral_congr_fun (box_measurable a R) fun x hx => ?_
      exact ENNReal.ofReal_mul (hV_nn x hx)
    rw [lintegral_congr_ae hcongr]
    have hjoint : Measurable (fun p : (Fin j → ℝ) × Vec d =>
        ENNReal.ofReal (V p.2) *
          ENNReal.ofReal (freeTailReal d (box a R) V j (fun i => (p.1 i).toNNReal) p.2)) :=
      (ENNReal.measurable_ofReal.comp (hV.comp measurable_snd)).mul
        (ENNReal.measurable_ofReal.comp (stronglyMeasurable_freeTailReal_joint (box a R) hV j).measurable)
    rw [lintegral_lintegral_swap hjoint.aemeasurable]
    have hpull : ∀ x : Vec d,
        (∫⁻ u : Fin j → ℝ in posOrthant j,
            ENNReal.ofReal (V x) *
              ENNReal.ofReal (freeTailReal d (box a R) V j (fun i => (u i).toNNReal) x)) =
          ENNReal.ofReal (V x) * chainTail (boxTestENN (box a R) V) j x := by
      intro x
      have hm_u : Measurable (fun u : Fin j → ℝ =>
          ENNReal.ofReal (freeTailReal d (box a R) V j (fun i => (u i).toNNReal) x)) :=
        ENNReal.measurable_ofReal.comp
          ((stronglyMeasurable_freeTailReal_joint (box a R) hV j).measurable.comp
            (measurable_id.prodMk measurable_const))
      rw [lintegral_const_mul _ hm_u, lintegral_freeTailReal_eq_chainTail hR.le hB hV hV_nn hV_le j x]
    simp_rw [hpull]
    unfold freeChain
    rw [← lintegral_indicator (box_measurable a R)]
    refine lintegral_congr fun x => ?_
    by_cases hx : x ∈ box a R
    · simp [boxTestENN, hx]
    · simp [boxTestENN, hx]
  have hfin : freeChain (boxTestENN (box a R) V) j ≠ ∞ := by
    obtain ⟨C, hC_ne, hCle⟩ := freeChain_geometric hd
      (measurable_boxTestENN (box_measurable a R) hV) (box_measurable a R)
      (box_volume_finite a R) (b := ENNReal.ofReal B) ENNReal.ofReal_ne_top (fun x => by
        by_cases hx : x ∈ box a R
        · simp [boxTestENN, hx, ENNReal.ofReal_le_ofReal (hV_le x hx)]
        · simp [boxTestENN, hx])
    exact ne_top_of_le_ne_top (ENNReal.pow_ne_top hC_ne) (hCle j)
  have hint_u : IntegrableOn
      (fun u : Fin j → ℝ => freeBlockReal d (box a R) V j (fun i => (u i).toNNReal))
      (posOrthant j) := by
    refine ⟨(stronglyMeasurable_freeBlockReal (box a R) hV j).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal hnn_u, hlint_eq]
    exact lt_top_iff_ne_top.mpr hfin
  have hnn_int : 0 ≤ ∫ u : Fin j → ℝ in posOrthant j,
      freeBlockReal d (box a R) V j (fun i => (u i).toNNReal) :=
    integral_nonneg_of_ae hnn_u
  rw [← ENNReal.toReal_ofReal hnn_int, ofReal_integral_eq_lintegral_ofReal hint_u hnn_u, hlint_eq]

/-! ### Section 5: Budget-parameterized `torusWeighted` and Eq. (3) → Eq. (4) convergence -/

/-- Budget-parameterized `b`-block simplex-weighted torus composition integral matching the
`(b, k)` recurrence of `ChainCoeff.chainCoeff` (the auxiliary estimates Eq. (3)). -/
def torusWeighted (d : ℕ) (L : ℝ) (W : Set (Vec d)) (V : Vec d → ℝ) (T : ℝ) (m : ℕ) :
    ℕ → ℕ → ℝ → ℝ
  | 0, k, A => if k = 0 ∧ 0 ≤ A then (max 0 (A / T)) ^ m else 0
  | b + 1, k, A =>
      ∑ j ∈ Finset.range k,
        ∫ u : Fin j → ℝ in posOrthant j,
          torusBlock d L W V j (fun i => (u i).toNNReal) *
            torusWeighted d L W V T m b (k - 1 - j) (A - ∑ i : Fin j, u i)

theorem torusWeighted_eq_zero_of_neg {d : ℕ} (L : ℝ) (W : Set (Vec d)) (V : Vec d → ℝ)
    (T : ℝ) (m : ℕ) :
    ∀ (b k : ℕ) {A : ℝ}, A < 0 → torusWeighted d L W V T m b k A = 0
  | 0, k, A, hA => by
      simp [torusWeighted, not_le.mpr hA]
  | b + 1, k, A, hA => by
      unfold torusWeighted
      refine Finset.sum_eq_zero fun j _ => ?_
      have hae : ∀ᵐ u : Fin j → ℝ ∂volume.restrict (posOrthant j),
          torusBlock d L W V j (fun i => (u i).toNNReal) *
            torusWeighted d L W V T m b (k - 1 - j) (A - ∑ i : Fin j, u i) = 0 := by
        filter_upwards [ae_restrict_mem (measurableSet_posOrthant j)] with u hu
        have hsum_nn : 0 ≤ ∑ i : Fin j, u i :=
          Finset.sum_nonneg fun i _ => le_of_lt (hu i (Set.mem_univ i))
        rw [torusWeighted_eq_zero_of_neg L W V T m b (k - 1 - j) (by linarith), mul_zero]
      rw [integral_congr_ae hae, integral_zero]

theorem stronglyMeasurable_torusWeighted {d : ℕ} {L : ℝ} (hL : 0 < L) (W : Set (Vec d))
    {V : Vec d → ℝ} (hV : Measurable V) (T : ℝ) (m : ℕ) (b : ℕ) :
    ∀ (k : ℕ), StronglyMeasurable (fun A : ℝ => torusWeighted d L W V T m b k A) := by
  induction b with
  | zero =>
      intro k
      by_cases hk : k = 0
      · have heq : (fun A : ℝ => torusWeighted d L W V T m 0 k A) =
            fun A => if 0 ≤ A then (max 0 (A / T)) ^ m else 0 := by
          funext A; simp [torusWeighted, hk]
        rw [heq]
        exact (Measurable.ite (measurableSet_le measurable_const measurable_id)
          ((continuous_const.max (continuous_id.div_const T)).pow m).measurable
          measurable_const).stronglyMeasurable
      · have heq : (fun A : ℝ => torusWeighted d L W V T m 0 k A) = fun _ => 0 := by
          funext A; simp [torusWeighted, hk]
        rw [heq]
        exact stronglyMeasurable_const
  | succ b ih =>
      intro k
      change StronglyMeasurable (fun A : ℝ => ∑ j ∈ Finset.range k,
        ∫ u : Fin j → ℝ in posOrthant j,
          torusBlock d L W V j (fun i => (u i).toNNReal) *
            torusWeighted d L W V T m b (k - 1 - j) (A - ∑ i : Fin j, u i))
      refine Finset.stronglyMeasurable_fun_sum (Finset.range k) fun j _ => ?_
      have hIH := ih (k - 1 - j)
      have hsub : Measurable (fun p : ℝ × (Fin j → ℝ) => p.1 - ∑ i : Fin j, p.2 i) :=
        measurable_fst.sub (Finset.measurable_sum Finset.univ fun i _ =>
          (measurable_pi_apply i).comp measurable_snd)
      have hW_meas : StronglyMeasurable (fun p : ℝ × (Fin j → ℝ) =>
          torusBlockMeas d L W V j p.2 *
            torusWeighted d L W V T m b (k - 1 - j) (p.1 - ∑ i : Fin j, p.2 i)) :=
        (((stronglyMeasurable_torusBlockMeas L W hV j).measurable.comp measurable_snd).mul
          (hIH.measurable.comp hsub)).stronglyMeasurable
      have heq : (fun A : ℝ =>
          ∫ u : Fin j → ℝ in posOrthant j,
            torusBlock d L W V j (fun i => (u i).toNNReal) *
              torusWeighted d L W V T m b (k - 1 - j) (A - ∑ i : Fin j, u i)) =
          fun A => ∫ u : Fin j → ℝ in posOrthant j,
            torusBlockMeas d L W V j u *
              torusWeighted d L W V T m b (k - 1 - j) (A - ∑ i : Fin j, u i) := by
        funext A
        refine integral_congr_ae ?_
        filter_upwards [ae_restrict_mem (measurableSet_posOrthant j)] with u hu
        rw [torusBlockMeas_eq hL W V j hu]
      rw [heq]
      exact hW_meas.integral_prod_right' (ν := volume.restrict (posOrthant j))

/-- Uniform bound on `torusWeighted` independent of `L ≥ R`, `T > 0`, `m`, and `A ≤ T`. -/
theorem abs_torusWeighted_le {d : ℕ} (hd : 3 ≤ d) {L R T B : ℝ}
    (hL : 0 < L) (hR : 0 < R) (hRL : R ≤ L) (hT : 0 < T) (hB : 0 ≤ B)
    {a : Vec d} {V : Vec d → ℝ} (hVB : ∀ y ∈ box a R, |V y| ≤ B) (m : ℕ) :
    ∀ (b k : ℕ) {A : ℝ}, A ≤ T →
      |torusWeighted d L (box a R) V T m b k A| ≤
        chainCoeff (fun j => (B * R ^ d) * (gapIntBound d R B) ^ j) b k
  | 0, k, A, hAT => by
      by_cases hk : k = 0
      · by_cases hA : 0 ≤ A
        · simp only [torusWeighted, chainCoeff, if_pos hk, if_pos (And.intro hk hA)]
          have h0 : 0 ≤ max 0 (A / T) := le_max_left 0 _
          have h1 : max 0 (A / T) ≤ 1 := max_le zero_le_one ((div_le_one hT).mpr hAT)
          rw [abs_of_nonneg (pow_nonneg h0 m)]
          exact pow_le_one₀ h0 h1
        · simp [torusWeighted, chainCoeff, hk, hA]
      · simp [torusWeighted, chainCoeff, hk]
  | b + 1, k, A, hAT => by
      unfold torusWeighted chainCoeff
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine Finset.sum_le_sum fun j _ => ?_
      let M_b : ℝ := chainCoeff (fun r => (B * R ^ d) * (gapIntBound d R B) ^ r) b (k - 1 - j)
      have hM_nn : 0 ≤ M_b := by
        have h0 := abs_torusWeighted_le hd hL hR hRL hT hB hVB m b (k - 1 - j) hAT
        exact (abs_nonneg _).trans h0
      obtain ⟨hint_prod, hle_prod⟩ := integrableOn_prod_torusGapBound hd hR hB j
      calc
        |∫ u : Fin j → ℝ in posOrthant j,
            torusBlock d L (box a R) V j (fun i => (u i).toNNReal) *
              torusWeighted d L (box a R) V T m b (k - 1 - j) (A - ∑ i : Fin j, u i)|
            ≤ ∫ u : Fin j → ℝ in posOrthant j,
                |torusBlock d L (box a R) V j (fun i => (u i).toNNReal) *
                  torusWeighted d L (box a R) V T m b (k - 1 - j) (A - ∑ i : Fin j, u i)| :=
              abs_integral_le_integral_abs
        _ ≤ ∫ u : Fin j → ℝ in posOrthant j,
              ((B * R ^ d) * M_b) * ∏ i : Fin j, torusGapBound d R B (u i) := by
              refine integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _)
                (hint_prod.const_mul _) ?_
              filter_upwards [ae_restrict_mem (measurableSet_posOrthant j)] with u hu
              have hu_ne : ∀ i : Fin j, (u i).toNNReal ≠ 0 := fun i =>
                (Real.toNNReal_pos.mpr (hu i (Set.mem_univ i))).ne'
              have hsum_nn : 0 ≤ ∑ i : Fin j, u i :=
                Finset.sum_nonneg fun i _ => le_of_lt (hu i (Set.mem_univ i))
              have hA' : A - ∑ i : Fin j, u i ≤ T := by linarith
              rw [abs_mul]
              have h1 := abs_torusBlock_le hL hR.le hRL hB hVB j hu_ne
              have h1' : |torusBlock d L (box a R) V j (fun i => (u i).toNNReal)| ≤
                  (B * R ^ d) * ∏ i : Fin j, torusGapBound d R B (u i) := by
                refine h1.trans_eq ?_
                congr 1
                refine Finset.prod_congr rfl fun i _ => ?_
                rw [Real.coe_toNNReal (u i) (le_of_lt (hu i (Set.mem_univ i)))]
              have h2 := abs_torusWeighted_le hd hL hR hRL hT hB hVB m b (k - 1 - j) hA'
              have hmul := mul_le_mul h1' h2 (abs_nonneg _)
                (mul_nonneg (by positivity)
                  (Finset.prod_nonneg fun i _ =>
                    torusGapBound_nonneg hR.le hB (le_of_lt (hu i (Set.mem_univ i)))))
              exact hmul.trans_eq (by ring)
        _ = ((B * R ^ d) * M_b) *
              ∫ u : Fin j → ℝ in posOrthant j, ∏ i : Fin j, torusGapBound d R B (u i) :=
              integral_const_mul _ _
        _ ≤ ((B * R ^ d) * M_b) * (gapIntBound d R B) ^ j :=
              mul_le_mul_of_nonneg_left hle_prod (mul_nonneg (by positivity) hM_nn)
        _ = (B * R ^ d) * (gapIntBound d R B) ^ j * M_b := by ring

/-- Dominated convergence of each budget-parameterized `b`-block torus composition integral
to `ChainCoeff.chainCoeff` (the auxiliary estimates Eq. (3) → Eq. (4)). -/
theorem tendsto_torusWeighted {d : ℕ} (hd : 3 ≤ d) {a : Vec d} {R B : ℝ}
    (hR : 0 < R) (hB : 0 ≤ B) {V : Vec d → ℝ} (hV : Measurable V)
    (hV_nn : ∀ x ∈ box a R, 0 ≤ V x) (hV_le : ∀ x ∈ box a R, V x ≤ B)
    {T : ℝ → ℝ} (hT : Tendsto T atTop atTop) (m : ℕ) :
    ∀ (b k : ℕ) {S₀ : ℝ}, 0 ≤ S₀ →
      Tendsto (fun L : ℝ => torusWeighted d L (box a R) V (T L) m b k (T L - S₀)) atTop
        (𝓝 (chainCoeff (fun j => (freeChain (boxTestENN (box a R) V) j).toReal) b k))
  | 0, k, S₀, _ => by
      by_cases hk : k = 0
      · simp only [chainCoeff, if_pos hk]
        have hdiv : Tendsto (fun L : ℝ => (T L - S₀) / T L) atTop (𝓝 1) := by
          have h0 : Tendsto (fun L : ℝ => S₀ / T L) atTop (𝓝 0) :=
            tendsto_const_nhds.div_atTop hT
          have h1 : Tendsto (fun L : ℝ => 1 - S₀ / T L) atTop (𝓝 (1 - 0)) :=
            tendsto_const_nhds.sub h0
          rw [sub_zero] at h1
          refine h1.congr' ?_
          filter_upwards [hT.eventually (eventually_gt_atTop (0 : ℝ))] with L hTL
          rw [sub_div, div_self hTL.ne']
        have hmax : Tendsto (fun L : ℝ => max 0 ((T L - S₀) / T L)) atTop (𝓝 (max 0 1)) :=
          tendsto_const_nhds.max hdiv
        rw [max_eq_right zero_le_one] at hmax
        refine (by simpa using hmax.pow m :
          Tendsto (fun L : ℝ => max 0 ((T L - S₀) / T L) ^ m) atTop (𝓝 1)).congr' ?_
        filter_upwards [hT.eventually (eventually_ge_atTop S₀)] with L hTL
        simp [torusWeighted, hk, sub_nonneg.mpr hTL]
      · have heq : (fun L : ℝ => torusWeighted d L (box a R) V (T L) m 0 k (T L - S₀)) =
            fun _ => 0 := by
          funext L; simp [torusWeighted, hk]
        rw [heq]
        simp only [chainCoeff, if_neg hk]
        exact tendsto_const_nhds
  | b + 1, k, S₀, hS₀ => by
      have hd1 : 1 ≤ d := by omega
      have hVB : ∀ y ∈ box a R, |V y| ≤ B := fun y hy => by
        rw [abs_of_nonneg (hV_nn y hy)]; exact hV_le y hy
      unfold torusWeighted chainCoeff
      refine tendsto_finsetSum (Finset.range k) fun j _ => ?_
      let M_b : ℝ := chainCoeff (fun r => (B * R ^ d) * (gapIntBound d R B) ^ r) b (k - 1 - j)
      have hM_nn : 0 ≤ M_b := by
        have h0 := abs_torusWeighted_le hd hR hR le_rfl zero_lt_one hB hVB m b (k - 1 - j)
          (A := 0) zero_le_one
        exact (abs_nonneg _).trans h0
      let bound : (Fin j → ℝ) → ℝ := fun u =>
        ((B * R ^ d) * M_b) * ∏ i : Fin j, torusGapBound d R B (u i)
      have hbound_int : IntegrableOn bound (posOrthant j) :=
        (integrableOn_prod_torusGapBound hd hR hB j).1.const_mul _
      have hlim_int : Tendsto (fun L : ℝ =>
          ∫ u : Fin j → ℝ in posOrthant j,
            torusBlock d L (box a R) V j (fun i => (u i).toNNReal) *
              torusWeighted d L (box a R) V (T L) m b (k - 1 - j) ((T L - S₀) - ∑ i : Fin j, u i))
          atTop
          (𝓝 (∫ u : Fin j → ℝ in posOrthant j,
            freeBlockReal d (box a R) V j (fun i => (u i).toNNReal) *
              chainCoeff (fun r => (freeChain (boxTestENN (box a R) V) r).toReal) b (k - 1 - j))) := by
        refine tendsto_integral_filter_of_dominated_convergence bound ?_ ?_ hbound_int ?_
        · filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
          have hsub : Measurable (fun u : Fin j → ℝ => (T L - S₀) - ∑ i : Fin j, u i) :=
            measurable_const.sub (Finset.measurable_sum Finset.univ fun i _ => measurable_pi_apply i)
          exact (aestronglyMeasurable_torusBlock hL (box a R) hV j).mul
            ((stronglyMeasurable_torusWeighted hL (box a R) hV (T L) m b (k - 1 - j)).comp_measurable
              hsub).aestronglyMeasurable
        · filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_ge_atTop R,
            hT.eventually (eventually_gt_atTop (0 : ℝ))] with L hL hRL hTL
          filter_upwards [ae_restrict_mem (measurableSet_posOrthant j)] with u hu
          have hu_ne : ∀ i : Fin j, (u i).toNNReal ≠ 0 := fun i =>
            (Real.toNNReal_pos.mpr (hu i (Set.mem_univ i))).ne'
          have hsum_nn : 0 ≤ ∑ i : Fin j, u i :=
            Finset.sum_nonneg fun i _ => le_of_lt (hu i (Set.mem_univ i))
          have hA_le : (T L - S₀) - ∑ i : Fin j, u i ≤ T L := by linarith
          rw [Real.norm_eq_abs, abs_mul]
          have h1 := abs_torusBlock_le hL hR.le hRL hB hVB j hu_ne
          have h1' : |torusBlock d L (box a R) V j (fun i => (u i).toNNReal)| ≤
              (B * R ^ d) * ∏ i : Fin j, torusGapBound d R B (u i) := by
            refine h1.trans_eq ?_
            congr 1
            refine Finset.prod_congr rfl fun i _ => ?_
            rw [Real.coe_toNNReal (u i) (le_of_lt (hu i (Set.mem_univ i)))]
          have h2 := abs_torusWeighted_le hd hL hR hRL hTL hB hVB m b (k - 1 - j) hA_le
          have hmul := mul_le_mul h1' h2 (abs_nonneg _)
            (mul_nonneg (by positivity)
              (Finset.prod_nonneg fun i _ =>
                torusGapBound_nonneg hR.le hB (le_of_lt (hu i (Set.mem_univ i)))))
          exact hmul.trans_eq (by dsimp only [bound]; ring)
        · filter_upwards [ae_restrict_mem (measurableSet_posOrthant j)] with u hu
          have hu_ne : ∀ i : Fin j, (u i).toNNReal ≠ 0 := fun i =>
            (Real.toNNReal_pos.mpr (hu i (Set.mem_univ i))).ne'
          have h1 := tendsto_torusBlock_fixed_gaps hd1 hR.le hB hV.aestronglyMeasurable hVB j hu_ne
          have hsum_nn : 0 ≤ ∑ i : Fin j, u i :=
            Finset.sum_nonneg fun i _ => le_of_lt (hu i (Set.mem_univ i))
          have h2 := tendsto_torusWeighted hd hR hB hV hV_nn hV_le hT m b (k - 1 - j)
            (S₀ := S₀ + ∑ i : Fin j, u i) (add_nonneg hS₀ hsum_nn)
          have hsub_eq : ∀ L : ℝ, (T L - S₀) - ∑ i : Fin j, u i = T L - (S₀ + ∑ i : Fin j, u i) :=
            fun L => by ring
          simp_rw [hsub_eq]
          exact h1.mul h2
      rw [integral_mul_const, integral_freeBlockReal_eq_freeChain hd hR hB hV hV_nn hV_le j] at hlim_int
      exact hlim_int

/-- Full Eq. (3) → Eq. (4) convergence of the simplex-weighted torus moment expansion to
`ChainCoeff.chainMoment` as `L → ∞` for any diverging horizon `T L → ∞`. -/
theorem tendsto_torusMomentExpansion {d : ℕ} (hd : 3 ≤ d) {a : Vec d} {R B : ℝ}
    (hR : 0 < R) (hB : 0 ≤ B) {V : Vec d → ℝ} (hV : Measurable V)
    (hV_nn : ∀ x ∈ box a R, 0 ≤ V x) (hV_le : ∀ x ∈ box a R, V x ≤ B)
    {T : ℝ → ℝ} (hT : Tendsto T atTop atTop) (k : ℕ) :
    Tendsto (fun L : ℝ => (k.factorial : ℝ) * ∑ b ∈ Finset.range (k + 1),
        torusWeighted d L (box a R) V (T L) b b k (T L) / (b.factorial : ℝ))
      atTop
      (𝓝 (chainMoment (fun j => (freeChain (boxTestENN (box a R) V) j).toReal) k)) := by
  unfold chainMoment
  refine (tendsto_finsetSum (Finset.range (k + 1)) fun b _ => ?_).const_mul (k.factorial : ℝ)
  have hb := tendsto_torusWeighted hd hR hB hV hV_nn hV_le hT b b k (S₀ := 0) le_rfl
  simp only [sub_zero] at hb
  exact hb.div_const (b.factorial : ℝ)

end

end SharpTorus
