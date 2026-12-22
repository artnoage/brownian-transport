module

public import Torus.TorusBlocks
public import Torus.ChainBound
public import Torus.Compat

@[expose] public section

namespace SharpTorus

open Filter MeasureTheory ProbabilityTheory OMA.S_arxiv_2307_10325
open scoped NNReal ENNReal BigOperators Topology

noncomputable section

/-! ### Section 1: Exact finite-horizon uncentered periodic `k`-time integrals -/

/-- Exact uncentered periodic `k`-step future integral from position `x` with time budget `A`. -/
def torusFuture (d : ℕ) (L : ℝ) (W : Set (Vec d)) (V : Vec d → ℝ) :
    ℕ → ℝ → Vec d → ℝ
  | 0, A, _ => if 0 ≤ A then 1 else 0
  | k + 1, A, x =>
      ∫ u : ℝ in Set.Ioo (0 : ℝ) A,
        ∫ y : Vec d in W, periodicHeatRealL d L u.toNNReal (y - x) *
          (V y * torusFuture d L W V k (A - u) y)

/-- Exact uncentered periodic `k`-time ordered integral on `[0, A]` with uniform start `L^(-d)`. -/
def torusOrdered (d : ℕ) (L : ℝ) (W : Set (Vec d)) (V : Vec d → ℝ) :
    ℕ → ℝ → ℝ
  | 0, A => if 0 ≤ A then 1 else 0
  | k + 1, A =>
      ∫ s : ℝ in Set.Ioo (0 : ℝ) A,
        L ^ (-(d : ℝ)) * ∫ x : Vec d in W, V x * torusFuture d L W V k (A - s) x

/-- Total Eq. (3) simplex-weighted centered-block sum `∑_{b ≤ k} torusWeighted ... b b k A / b!`. -/
def torusWeightedSum (d : ℕ) (L : ℝ) (W : Set (Vec d)) (V : Vec d → ℝ) (T : ℝ)
    (k : ℕ) (A : ℝ) : ℝ :=
  ∑ b ∈ Finset.range (k + 1), torusWeighted d L W V T b b k A / (b.factorial : ℝ)

lemma torusFuture_eq_zero_of_neg {d : ℕ} (L : ℝ) (W : Set (Vec d)) (V : Vec d → ℝ) :
    ∀ (k : ℕ) {A : ℝ}, A < 0 → ∀ x : Vec d, torusFuture d L W V k A x = 0
  | 0, A, hA, _ => by simp [torusFuture, not_le.mpr hA]
  | k + 1, A, hA, x => by
      have hempty : Set.Ioo (0 : ℝ) A = ∅ := Set.Ioo_eq_empty (not_lt.mpr hA.le)
      simp [torusFuture, hempty]

lemma torusOrdered_eq_zero_of_neg {d : ℕ} (L : ℝ) (W : Set (Vec d)) (V : Vec d → ℝ) :
    ∀ (k : ℕ) {A : ℝ}, A < 0 → torusOrdered d L W V k A = 0
  | 0, A, hA => by simp [torusOrdered, not_le.mpr hA]
  | k + 1, A, hA => by
      have hempty : Set.Ioo (0 : ℝ) A = ∅ := Set.Ioo_eq_empty (not_lt.mpr hA.le)
      simp [torusOrdered, hempty]

lemma torusWeightedSum_eq_zero_of_neg {d : ℕ} (L : ℝ) (W : Set (Vec d)) (V : Vec d → ℝ)
    (T : ℝ) (k : ℕ) {A : ℝ} (hA : A < 0) :
    torusWeightedSum d L W V T k A = 0 := by
  unfold torusWeightedSum
  refine Finset.sum_eq_zero fun b _ => ?_
  rw [torusWeighted_eq_zero_of_neg L W V T b b k hA, zero_div]

lemma torusWeighted_eq_zero_of_nonpos {d : ℕ} (L : ℝ) (W : Set (Vec d)) (V : Vec d → ℝ)
    (T : ℝ) {m : ℕ} (hm : 1 ≤ m) :
    ∀ (b k : ℕ) {A : ℝ}, A ≤ 0 → torusWeighted d L W V T m b k A = 0
  | 0, k, A, hA => by
      by_cases hA0 : A = 0
      · subst hA0
        simp [torusWeighted, zero_pow (by omega : m ≠ 0)]
      · exact torusWeighted_eq_zero_of_neg L W V T m 0 k (lt_of_le_of_ne hA hA0)
  | b + 1, k, A, hA => by
      unfold torusWeighted
      refine Finset.sum_eq_zero fun j _ => ?_
      have hae : ∀ᵐ u : Fin j → ℝ ∂volume.restrict (posOrthant j),
          torusBlock d L W V j (fun i => (u i).toNNReal) *
            torusWeighted d L W V T m b (k - 1 - j) (A - ∑ i : Fin j, u i) = 0 := by
        filter_upwards [ae_restrict_mem (measurableSet_posOrthant j)] with u hu
        have hsum_nn : 0 ≤ ∑ i : Fin j, u i :=
          Finset.sum_nonneg fun i _ => le_of_lt (hu i (Set.mem_univ i))
        rw [torusWeighted_eq_zero_of_nonpos L W V T hm b (k - 1 - j) (by linarith), mul_zero]
      rw [integral_congr_ae hae, integral_zero]

lemma torusWeighted_eq_zero_of_lt {d : ℕ} (L : ℝ) (W : Set (Vec d)) (V : Vec d → ℝ)
    (T : ℝ) (m : ℕ) :
    ∀ (b k : ℕ), k < b → ∀ A : ℝ, torusWeighted d L W V T m b k A = 0
  | 0, _, h, _ => by omega
  | b + 1, k, h, A => by
      unfold torusWeighted
      refine Finset.sum_eq_zero fun j hj => ?_
      have hj_lt : j < k := Finset.mem_range.mp hj
      have h0 : ∀ u : Fin j → ℝ,
          torusWeighted d L W V T m b (k - 1 - j) (A - ∑ i : Fin j, u i) = 0 := fun u =>
        torusWeighted_eq_zero_of_lt L W V T m b (k - 1 - j) (by omega) _
      simp [h0]

/-! ### Section 2: Measurability and uniform bounds for `torusFuture` and `torusOrdered` -/

private def periodicThetaJoint (q : ℝ × ℝ) : ℝ :=
  (thetaENNReal q.1.toNNReal q.2).toReal

private lemma measurable_periodicThetaJoint : Measurable periodicThetaJoint := by
  refine ENNReal.measurable_toReal.comp ?_
  unfold thetaENNReal
  exact Measurable.tsum fun k : ℤ =>
    measurable_uncurry_gaussianPDF.comp
      (measurable_const.prodMk
        ((continuous_real_toNNReal.measurable.comp measurable_fst).prodMk
          (measurable_snd.add measurable_const)))

private def periodicKernelMeas (d : ℕ) (L : ℝ) (t : ℝ) (z : Vec d) : ℝ :=
  L ^ (-(d : ℝ)) * (∏ j : Fin d, periodicThetaJoint (t / L ^ 2, L⁻¹ * z j))

private lemma measurable_periodicKernelMeas_comp {α : Type*} [MeasurableSpace α]
    {d : ℕ} (L : ℝ) {f : α → ℝ} {g : α → Vec d} (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun a => periodicKernelMeas d L (f a) (g a)) := by
  unfold periodicKernelMeas
  refine measurable_const.mul ?_
  refine Finset.measurable_prod Finset.univ fun j _ => ?_
  exact measurable_periodicThetaJoint.comp
    ((hf.div_const (L ^ 2)).prodMk (measurable_const.mul ((measurable_pi_apply j).comp hg)))

private lemma periodicKernelMeas_eq {d : ℕ} {L t : ℝ} (hL : 0 < L) (ht : 0 < t) (z : Vec d) :
    periodicKernelMeas d L t z = periodicHeatRealL d L t.toNNReal z := by
  have hdiv_eq : t.toNNReal / Real.toNNReal (L ^ 2) = (t / L ^ 2).toNNReal := by
    apply NNReal.eq
    simp [Real.coe_toNNReal t ht.le, Real.coe_toNNReal (L ^ 2) (sq_nonneg L),
      Real.coe_toNNReal (t / L ^ 2) (div_nonneg ht.le (sq_nonneg L))]
  have hdiv_ne : (t / L ^ 2).toNNReal ≠ 0 := by
    intro h0
    have : t / L ^ 2 ≤ 0 := Real.toNNReal_eq_zero.mp h0
    linarith [div_pos ht (sq_pos_of_pos hL)]
  unfold periodicKernelMeas periodicHeatRealL periodicHeatReal periodicThetaJoint
  rw [hdiv_eq]
  congr 1
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [thetaENNReal_eq_ofReal hdiv_ne, ENNReal.toReal_ofReal (thetaReal_nonneg _ _)]
  rfl

private def centeredKernelMeas (d : ℕ) (L : ℝ) (t : ℝ) (z : Vec d) : ℝ :=
  periodicKernelMeas d L t z - L ^ (-(d : ℝ))

private lemma measurable_centeredKernelMeas_comp {α : Type*} [MeasurableSpace α]
    {d : ℕ} (L : ℝ) {f : α → ℝ} {g : α → Vec d} (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun a => centeredKernelMeas d L (f a) (g a)) :=
  (measurable_periodicKernelMeas_comp L hf hg).sub measurable_const

private lemma centeredKernelMeas_eq {d : ℕ} {L t : ℝ} (hL : 0 < L) (ht : 0 < t) (z : Vec d) :
    centeredKernelMeas d L t z = centeredTorusHeat d L t.toNNReal z := by
  unfold centeredKernelMeas centeredTorusHeat
  rw [periodicKernelMeas_eq hL ht z]

lemma periodicHeatRealL_nonneg {d : ℕ} {L : ℝ} (hL : 0 < L) (t : ℝ≥0) (z : Vec d) :
    0 ≤ periodicHeatRealL d L t z := by
  unfold periodicHeatRealL
  exact mul_nonneg (Real.rpow_nonneg hL.le _) (periodicHeatReal_nonneg d _ _)

lemma integral_periodicHeatRealL_box_le {d : ℕ} {L R : ℝ} (hL : 0 < L) (hR : 0 ≤ R) (hRL : R ≤ L)
    {t : ℝ≥0} (ht : t ≠ 0) (a x : Vec d) :
    IntegrableOn (fun y : Vec d => periodicHeatRealL d L t (y - x)) (box a R) ∧
      (∫ y : Vec d in box a R, periodicHeatRealL d L t (y - x)) ≤ 3 := by
  have hH_int := integrableOn_abs_centeredTorusHeat_box hL ht a x R
  have hH_le := integral_abs_centeredTorusHeat_box_le hL hRL ht a x
  have hL_pow : L ^ (-(d : ℝ)) * R ^ d ≤ 1 := by
    have hpow : R ^ d ≤ L ^ d := pow_le_pow_left₀ hR hRL d
    have hL_neg : L ^ (-(d : ℝ)) = (L ^ d)⁻¹ := by
      rw [Real.rpow_neg hL.le, Real.rpow_natCast]
    rw [hL_neg, ← div_eq_inv_mul, div_le_one (pow_pos hL d)]
    exact hpow
  have hmeas_p : Measurable (fun y : Vec d => periodicHeatRealL d L t (y - x)) := by
    have ht_pos : (0 : ℝ) < (t : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr ht)
    have hco : (fun y : Vec d => periodicHeatRealL d L t (y - x)) =
        fun y => periodicKernelMeas d L (t : ℝ) (y - x) := by
      funext y
      have h := periodicKernelMeas_eq hL ht_pos (y - x)
      simpa using h.symm
    rw [hco]
    exact measurable_periodicKernelMeas_comp L measurable_const (measurable_id.sub measurable_const)
  have hdom : ∀ y : Vec d, periodicHeatRealL d L t (y - x) ≤
      L ^ (-(d : ℝ)) + |centeredTorusHeat d L t (y - x)| := fun y => by
    have heq : periodicHeatRealL d L t (y - x) =
        L ^ (-(d : ℝ)) + centeredTorusHeat d L t (y - x) := by
      unfold centeredTorusHeat; ring
    linarith [le_abs_self (centeredTorusHeat d L t (y - x))]
  have hint_rhs : IntegrableOn (fun y : Vec d =>
      L ^ (-(d : ℝ)) + |centeredTorusHeat d L t (y - x)|) (box a R) :=
    (integrableOn_const (box_volume_finite a R)).add hH_int
  have hint_p : IntegrableOn (fun y : Vec d => periodicHeatRealL d L t (y - x)) (box a R) := by
    refine hint_rhs.mono' hmeas_p.aestronglyMeasurable ?_
    refine Eventually.of_forall fun y => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (periodicHeatRealL_nonneg hL t (y - x))]
    exact hdom y
  refine ⟨hint_p, ?_⟩
  calc
    ∫ y : Vec d in box a R, periodicHeatRealL d L t (y - x)
        ≤ ∫ y : Vec d in box a R, (L ^ (-(d : ℝ)) + |centeredTorusHeat d L t (y - x)|) :=
          integral_mono hint_p hint_rhs hdom
    _ = (∫ _y : Vec d in box a R, L ^ (-(d : ℝ))) +
          ∫ y : Vec d in box a R, |centeredTorusHeat d L t (y - x)| :=
          integral_add (integrableOn_const (box_volume_finite a R)) hH_int
    _ = L ^ (-(d : ℝ)) * R ^ d + ∫ y : Vec d in box a R, |centeredTorusHeat d L t (y - x)| := by
          rw [setIntegral_const, box_real_volume a hR, smul_eq_mul, mul_comm]
    _ ≤ 1 + 2 := add_le_add hL_pow hH_le
    _ = 3 := by norm_num

lemma stronglyMeasurable_torusFuture {d : ℕ} {L : ℝ} (hL : 0 < L) (W : Set (Vec d))
    {V : Vec d → ℝ} (hV : Measurable V) (k : ℕ) :
    StronglyMeasurable (fun p : ℝ × Vec d => torusFuture d L W V k p.1 p.2) := by
  induction k with
  | zero =>
      exact (Measurable.ite (measurableSet_le measurable_const measurable_fst)
        measurable_const measurable_const).stronglyMeasurable
  | succ k ih =>
      have hker := measurable_periodicKernelMeas_comp L
        (f := fun q : ((ℝ × Vec d) × ℝ) × Vec d => q.1.2)
        (g := fun q : ((ℝ × Vec d) × ℝ) × Vec d => q.2 - q.1.1.2)
        (measurable_snd.comp measurable_fst)
        (measurable_snd.sub (measurable_snd.comp (measurable_fst.comp measurable_fst)))
      have harg_fut : Measurable (fun q : ((ℝ × Vec d) × ℝ) × Vec d =>
          (q.1.1.1 - q.1.2, q.2)) :=
        ((measurable_fst.comp (measurable_fst.comp measurable_fst)).sub
          (measurable_snd.comp measurable_fst)).prodMk measurable_snd
      have hfut : Measurable (fun q : ((ℝ × Vec d) × ℝ) × Vec d =>
          torusFuture d L W V k (q.1.1.1 - q.1.2) q.2) := ih.measurable.comp harg_fut
      have hprod_y : StronglyMeasurable (fun q : ((ℝ × Vec d) × ℝ) × Vec d =>
          periodicKernelMeas d L q.1.2 (q.2 - q.1.1.2) *
            (V q.2 * torusFuture d L W V k (q.1.1.1 - q.1.2) q.2)) :=
        (hker.mul ((hV.comp measurable_snd).mul hfut)).stronglyMeasurable
      have hinner : StronglyMeasurable (fun r : (ℝ × Vec d) × ℝ =>
          ∫ y : Vec d in W, periodicKernelMeas d L r.2 (y - r.1.2) *
            (V y * torusFuture d L W V k (r.1.1 - r.2) y)) :=
        hprod_y.integral_prod_right' (ν := volume.restrict W)
      let S : Set ((ℝ × Vec d) × ℝ) := {r | 0 < r.2 ∧ r.2 < r.1.1}
      have hS_meas : MeasurableSet S :=
        (measurableSet_lt measurable_const measurable_snd).inter
          (measurableSet_lt measurable_snd (measurable_fst.comp measurable_fst))
      have hind : StronglyMeasurable (S.indicator fun r : (ℝ × Vec d) × ℝ =>
          ∫ y : Vec d in W, periodicKernelMeas d L r.2 (y - r.1.2) *
            (V y * torusFuture d L W V k (r.1.1 - r.2) y)) :=
        hinner.indicator hS_meas
      have hout := hind.integral_prod_right' (ν := (volume : Measure ℝ))
      have heq : (fun p : ℝ × Vec d =>
          ∫ u : ℝ, S.indicator (fun r => ∫ y : Vec d in W, periodicKernelMeas d L r.2 (y - r.1.2) *
            (V y * torusFuture d L W V k (r.1.1 - r.2) y)) (p, u)) =
          fun p => torusFuture d L W V (k + 1) p.1 p.2 := by
        funext p
        change (∫ u : ℝ, S.indicator (fun r => ∫ y : Vec d in W, periodicKernelMeas d L r.2 (y - r.1.2) *
            (V y * torusFuture d L W V k (r.1.1 - r.2) y)) (p, u)) =
          ∫ u : ℝ in Set.Ioo (0 : ℝ) p.1, ∫ y : Vec d in W,
            periodicHeatRealL d L u.toNNReal (y - p.2) *
              (V y * torusFuture d L W V k (p.1 - u) y)
        rw [← integral_indicator measurableSet_Ioo]
        refine integral_congr_ae (Eventually.of_forall fun u => ?_)
        by_cases hu : u ∈ Set.Ioo (0 : ℝ) p.1
        · have hpS : (p, u) ∈ S := hu
          dsimp only
          rw [Set.indicator_of_mem hpS, Set.indicator_of_mem hu]
          refine integral_congr_ae (Eventually.of_forall fun y => ?_)
          dsimp only
          rw [periodicKernelMeas_eq hL hu.1 (y - p.2)]
        · have hpS : (p, u) ∉ S := hu
          dsimp only
          rw [Set.indicator_of_notMem hpS, Set.indicator_of_notMem hu]
      rwa [heq] at hout

lemma stronglyMeasurable_torusOrdered {d : ℕ} {L : ℝ} (hL : 0 < L) (W : Set (Vec d))
    {V : Vec d → ℝ} (hV : Measurable V) (k : ℕ) :
    StronglyMeasurable (fun A : ℝ => torusOrdered d L W V k A) := by
  cases k with
  | zero =>
      exact (Measurable.ite (measurableSet_le measurable_const measurable_id)
        measurable_const measurable_const).stronglyMeasurable
  | succ k =>
      have hfut := stronglyMeasurable_torusFuture hL W hV k
      have harg : Measurable (fun q : (ℝ × ℝ) × Vec d => (q.1.1 - q.1.2, q.2)) :=
        ((measurable_fst.comp measurable_fst).sub (measurable_snd.comp measurable_fst)).prodMk
          measurable_snd
      have hprod_x : StronglyMeasurable (fun q : (ℝ × ℝ) × Vec d =>
          V q.2 * torusFuture d L W V k (q.1.1 - q.1.2) q.2) :=
        ((hV.comp measurable_snd).mul (hfut.measurable.comp harg)).stronglyMeasurable
      have hinner : StronglyMeasurable (fun r : ℝ × ℝ =>
          L ^ (-(d : ℝ)) * ∫ x : Vec d in W, V x * torusFuture d L W V k (r.1 - r.2) x) :=
        (measurable_const.mul
          (hprod_x.integral_prod_right' (ν := volume.restrict W)).measurable).stronglyMeasurable
      let S : Set (ℝ × ℝ) := {r | 0 < r.2 ∧ r.2 < r.1}
      have hS_meas : MeasurableSet S :=
        (measurableSet_lt measurable_const measurable_snd).inter
          (measurableSet_lt measurable_snd measurable_fst)
      have hout := (hinner.indicator hS_meas).integral_prod_right' (ν := (volume : Measure ℝ))
      have heq : (fun A : ℝ => ∫ s : ℝ, S.indicator (fun r => L ^ (-(d : ℝ)) *
            ∫ x : Vec d in W, V x * torusFuture d L W V k (r.1 - r.2) x) (A, s)) =
          fun A => torusOrdered d L W V (k + 1) A := by
        funext A
        change (∫ s : ℝ, S.indicator (fun r => L ^ (-(d : ℝ)) *
            ∫ x : Vec d in W, V x * torusFuture d L W V k (r.1 - r.2) x) (A, s)) =
          ∫ s : ℝ in Set.Ioo (0 : ℝ) A,
            L ^ (-(d : ℝ)) * ∫ x : Vec d in W, V x * torusFuture d L W V k (A - s) x
        rw [← integral_indicator measurableSet_Ioo]
        refine integral_congr_ae (Eventually.of_forall fun s => ?_)
        by_cases hs : s ∈ Set.Ioo (0 : ℝ) A
        · have hrS : (A, s) ∈ S := hs
          dsimp only
          rw [Set.indicator_of_mem hrS, Set.indicator_of_mem hs]
        · have hrS : (A, s) ∉ S := hs
          dsimp only
          rw [Set.indicator_of_notMem hrS, Set.indicator_of_notMem hs]
      rwa [heq] at hout

/-- Pointwise nonnegativity and uniform polynomial bound on `torusFuture`. -/
lemma torusFuture_bounds {d : ℕ} {L R B : ℝ} (hL : 0 < L) (hR : 0 ≤ R) (hRL : R ≤ L) (hB : 0 ≤ B)
    {a : Vec d} {V : Vec d → ℝ} (hV_nn : ∀ x ∈ box a R, 0 ≤ V x) (hV_le : ∀ x ∈ box a R, V x ≤ B) :
    ∀ (k : ℕ) (A : ℝ) (x : Vec d),
      0 ≤ torusFuture d L (box a R) V k A x ∧
        torusFuture d L (box a R) V k A x ≤ (3 * B * max 0 A) ^ k
  | 0, A, _ => by
      by_cases hA : 0 ≤ A <;> simp [torusFuture, hA]
  | k + 1, A, x => by
      by_cases hA : 0 < A
      · have hmaxA : max 0 A = A := max_eq_right hA.le
        have hinner_nn : ∀ u ∈ Set.Ioo (0 : ℝ) A,
            0 ≤ ∫ y : Vec d in box a R, periodicHeatRealL d L u.toNNReal (y - x) *
              (V y * torusFuture d L (box a R) V k (A - u) y) := fun u _ => by
          refine integral_nonneg_of_ae ?_
          filter_upwards [ae_restrict_mem (box_measurable a R)] with y hy
          exact mul_nonneg (periodicHeatRealL_nonneg hL _ _)
            (mul_nonneg (hV_nn y hy) (torusFuture_bounds hL hR hRL hB hV_nn hV_le k (A - u) y).1)
        have hinner_le : ∀ u ∈ Set.Ioo (0 : ℝ) A,
            (∫ y : Vec d in box a R, periodicHeatRealL d L u.toNNReal (y - x) *
              (V y * torusFuture d L (box a R) V k (A - u) y)) ≤
              3 * B * (3 * B * max 0 A) ^ k := fun u hu => by
          have hu_ne : u.toNNReal ≠ 0 := (Real.toNNReal_pos.mpr hu.1).ne'
          obtain ⟨hint_p, hle_p⟩ := integral_periodicHeatRealL_box_le hL hR hRL hu_ne a x
          let Ck : ℝ := B * (3 * B * max 0 A) ^ k
          have hCk_nn : 0 ≤ Ck := mul_nonneg hB (pow_nonneg (by positivity) k)
          calc
            ∫ y : Vec d in box a R, periodicHeatRealL d L u.toNNReal (y - x) *
                (V y * torusFuture d L (box a R) V k (A - u) y)
                ≤ ∫ y : Vec d in box a R, periodicHeatRealL d L u.toNNReal (y - x) * Ck := by
                  refine integral_mono_of_nonneg ?_ (hint_p.mul_const Ck) ?_
                  · filter_upwards [ae_restrict_mem (box_measurable a R)] with y hy
                    exact mul_nonneg (periodicHeatRealL_nonneg hL _ _)
                      (mul_nonneg (hV_nn y hy)
                        (torusFuture_bounds hL hR hRL hB hV_nn hV_le k (A - u) y).1)
                  · filter_upwards [ae_restrict_mem (box_measurable a R)] with y hy
                    refine mul_le_mul_of_nonneg_left ?_ (periodicHeatRealL_nonneg hL _ _)
                    have hAu : max 0 (A - u) ≤ max 0 A :=
                      max_le_max_left 0 (by linarith [hu.1])
                    have hf_le := (torusFuture_bounds hL hR hRL hB hV_nn hV_le k (A - u) y).2
                    have hf_le' : torusFuture d L (box a R) V k (A - u) y ≤
                        (3 * B * max 0 A) ^ k :=
                      hf_le.trans (pow_le_pow_left₀ (by positivity)
                        (mul_le_mul_of_nonneg_left hAu (by positivity)) k)
                    exact mul_le_mul (hV_le y hy) hf_le'
                      (torusFuture_bounds hL hR hRL hB hV_nn hV_le k (A - u) y).1 hB
            _ = (∫ y : Vec d in box a R, periodicHeatRealL d L u.toNNReal (y - x)) * Ck :=
                  integral_mul_const Ck _
            _ ≤ 3 * Ck := mul_le_mul_of_nonneg_right hle_p hCk_nn
            _ = 3 * B * (3 * B * max 0 A) ^ k := by dsimp only [Ck]; ring
        constructor
        · exact integral_nonneg_of_ae (by
            filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu using hinner_nn u hu)
        · calc
            torusFuture d L (box a R) V (k + 1) A x
                ≤ ∫ _u : ℝ in Set.Ioo (0 : ℝ) A, (3 * B * (3 * B * max 0 A) ^ k) := by
                  refine integral_mono_of_nonneg ?_
                    (integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)) ?_
                  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu using hinner_nn u hu
                  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu using hinner_le u hu
            _ = A * (3 * B * (3 * B * max 0 A) ^ k) := by
                  rw [setIntegral_const, Measure.real_def, Real.volume_Ioo, sub_zero,
                    ENNReal.toReal_ofReal hA.le, smul_eq_mul]
            _ = (3 * B * max 0 A) ^ (k + 1) := by rw [hmaxA, pow_succ']; ring
      · have hempty : Set.Ioo (0 : ℝ) A = ∅ := Set.Ioo_eq_empty hA
        have h0 : torusFuture d L (box a R) V (k + 1) A x = 0 := by
          simp [torusFuture, hempty]
        rw [h0]
        exact ⟨le_rfl, pow_nonneg (by positivity) _⟩

/-- Monotone polynomial upper bound for `torusOrdered`. -/
def orderedBound (d : ℕ) (L R B : ℝ) (k : ℕ) (A : ℝ) : ℝ :=
  max 1 (L ^ (-(d : ℝ)) * B * R ^ d * max 0 A * (1 + 3 * B * max 0 A) ^ k)

lemma orderedBound_mono {d : ℕ} {L R B : ℝ} (hL : 0 < L) (hR : 0 ≤ R) (hB : 0 ≤ B)
    (k : ℕ) {A₁ A₂ : ℝ} (hA : A₁ ≤ A₂) :
    orderedBound d L R B k A₁ ≤ orderedBound d L R B k A₂ := by
  unfold orderedBound
  refine max_le_max_left 1 ?_
  have hm : max 0 A₁ ≤ max 0 A₂ := max_le_max_left 0 hA
  have h1 : L ^ (-(d : ℝ)) * B * R ^ d * max 0 A₁ ≤ L ^ (-(d : ℝ)) * B * R ^ d * max 0 A₂ :=
    mul_le_mul_of_nonneg_left hm (by positivity)
  have h2 : (1 + 3 * B * max 0 A₁) ^ k ≤ (1 + 3 * B * max 0 A₂) ^ k :=
    pow_le_pow_left₀ (by positivity) (by nlinarith) k
  exact mul_le_mul h1 h2 (pow_nonneg (by positivity) k) (by positivity)

lemma torusOrdered_bounds {d : ℕ} {L R B : ℝ} (hL : 0 < L) (hR : 0 ≤ R) (hRL : R ≤ L) (hB : 0 ≤ B)
    {a : Vec d} {V : Vec d → ℝ} (hV_nn : ∀ x ∈ box a R, 0 ≤ V x) (hV_le : ∀ x ∈ box a R, V x ≤ B)
    (k : ℕ) (A : ℝ) :
    0 ≤ torusOrdered d L (box a R) V k A ∧
      torusOrdered d L (box a R) V k A ≤ orderedBound d L R B k A := by
  cases k with
  | zero =>
      by_cases hA : 0 ≤ A
      · simp only [torusOrdered, if_pos hA]
        exact ⟨zero_le_one, le_max_left 1 _⟩
      · simp only [torusOrdered, if_neg hA]
        exact ⟨le_rfl, zero_le_one.trans (le_max_left 1 _)⟩
  | succ k =>
      by_cases hA : 0 < A
      · have hmaxA : max 0 A = A := max_eq_right hA.le
        have hinner_nn : ∀ s ∈ Set.Ioo (0 : ℝ) A,
            0 ≤ L ^ (-(d : ℝ)) * ∫ x : Vec d in box a R, V x * torusFuture d L (box a R) V k (A - s) x :=
          fun s _ => mul_nonneg (Real.rpow_nonneg hL.le _) (integral_nonneg_of_ae (by
            filter_upwards [ae_restrict_mem (box_measurable a R)] with x hx
            exact mul_nonneg (hV_nn x hx)
              (torusFuture_bounds hL hR hRL hB hV_nn hV_le k (A - s) x).1))
        have hinner_le : ∀ s ∈ Set.Ioo (0 : ℝ) A,
            L ^ (-(d : ℝ)) * ∫ x : Vec d in box a R, V x * torusFuture d L (box a R) V k (A - s) x ≤
              L ^ (-(d : ℝ)) * (B * R ^ d * (1 + 3 * B * max 0 A) ^ (k + 1)) := fun s hs => by
          refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hL.le _)
          calc
            ∫ x : Vec d in box a R, V x * torusFuture d L (box a R) V k (A - s) x
                ≤ ∫ _x : Vec d in box a R, B * (1 + 3 * B * max 0 A) ^ (k + 1) := by
                  refine integral_mono_of_nonneg ?_ (integrableOn_const (box_volume_finite a R)) ?_
                  · filter_upwards [ae_restrict_mem (box_measurable a R)] with x hx
                    exact mul_nonneg (hV_nn x hx)
                      (torusFuture_bounds hL hR hRL hB hV_nn hV_le k (A - s) x).1
                  · filter_upwards [ae_restrict_mem (box_measurable a R)] with x hx
                    have hAs : max 0 (A - s) ≤ max 0 A := max_le_max_left 0 (by linarith [hs.1])
                    have hbase : 3 * B * max 0 (A - s) ≤ 1 + 3 * B * max 0 A := by nlinarith
                    have hf1 := (torusFuture_bounds hL hR hRL hB hV_nn hV_le k (A - s) x).2.trans
                      (pow_le_pow_left₀ (by positivity) hbase k)
                    have hge1 : 1 ≤ 1 + 3 * B * max 0 A := by linarith [mul_nonneg (by positivity : 0 ≤ 3 * B) (le_max_left (0 : ℝ) A)]
                    have hf2 : (1 + 3 * B * max 0 A) ^ k ≤ (1 + 3 * B * max 0 A) ^ (k + 1) := by
                      rw [pow_succ]
                      exact le_mul_of_one_le_right (pow_nonneg (by positivity) k) hge1
                    exact mul_le_mul (hV_le x hx) (hf1.trans hf2)
                      (torusFuture_bounds hL hR hRL hB hV_nn hV_le k (A - s) x).1 hB
            _ = B * R ^ d * (1 + 3 * B * max 0 A) ^ (k + 1) := by
                  rw [setIntegral_const, box_real_volume a hR, smul_eq_mul]; ring
        constructor
        · exact integral_nonneg_of_ae (by
            filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs using hinner_nn s hs)
        · unfold orderedBound
          refine le_trans ?_ (le_max_right 1 _)
          calc
            torusOrdered d L (box a R) V (k + 1) A
                ≤ ∫ _s : ℝ in Set.Ioo (0 : ℝ) A,
                    L ^ (-(d : ℝ)) * (B * R ^ d * (1 + 3 * B * max 0 A) ^ (k + 1)) := by
                  refine integral_mono_of_nonneg ?_
                    (integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)) ?_
                  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs using hinner_nn s hs
                  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs using hinner_le s hs
            _ = A * (L ^ (-(d : ℝ)) * (B * R ^ d * (1 + 3 * B * max 0 A) ^ (k + 1))) := by
                  rw [setIntegral_const, Measure.real_def, Real.volume_Ioo, sub_zero,
                    ENNReal.toReal_ofReal hA.le, smul_eq_mul]
            _ = L ^ (-(d : ℝ)) * B * R ^ d * max 0 A * (1 + 3 * B * max 0 A) ^ (k + 1) := by
                  rw [hmaxA]; ring
      · have hempty : Set.Ioo (0 : ℝ) A = ∅ := Set.Ioo_eq_empty hA
        have h0 : torusOrdered d L (box a R) V (k + 1) A = 0 := by simp [torusOrdered, hempty]
        rw [h0]
        exact ⟨le_rfl, zero_le_one.trans (le_max_left 1 _)⟩

/-! ### Section 3: 1D budget integration of `torusWeighted` and renewal recurrence for `torusWeightedSum` -/

private lemma integral_Ioo_sub_pow (m : ℕ) {A : ℝ} (hA : 0 ≤ A) :
    ∫ s : ℝ in Set.Ioo (0 : ℝ) A, (A - s) ^ m = A ^ (m + 1) / ((m + 1 : ℕ) : ℝ) := by
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hA]
  let F : ℝ → ℝ := fun s => -((A - s) ^ (m + 1) / ((m + 1 : ℕ) : ℝ))
  have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) A, HasDerivAt F ((A - s) ^ m) s := by
    intro s _
    have hsub : HasDerivAt (fun t : ℝ => A - t) (-1) s := by
      simpa using (hasDerivAt_id s).const_sub A
    have hpow := hsub.pow (m + 1)
    have hF : HasDerivAt F (-((((m + 1 : ℕ) : ℝ) * (A - s) ^ (m + 1 - 1) * (-1)) /
        ((m + 1 : ℕ) : ℝ))) s := (hpow.div_const ((m + 1 : ℕ) : ℝ)).neg
    refine hF.congr_deriv ?_
    rw [Nat.add_sub_cancel]
    have h1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
    field_simp [h1]
  have hint : IntervalIntegrable (fun s : ℝ => (A - s) ^ m) volume 0 A :=
    ((continuous_const.sub continuous_id).pow m).intervalIntegrable 0 A
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  dsimp only [F]
  simp [zero_pow (Nat.succ_ne_zero m)]

private lemma integral_Ioo_shrink {f : ℝ → ℝ} {A A' : ℝ} (_hA' : 0 ≤ A') (hle : A' ≤ A)
    (hzero : ∀ s : ℝ, A' < s → f s = 0) :
    (∫ s : ℝ in Set.Ioo (0 : ℝ) A, f s) = ∫ s : ℝ in Set.Ioo (0 : ℝ) A', f s := by
  rw [← integral_indicator measurableSet_Ioo, ← integral_indicator measurableSet_Ioo]
  refine integral_congr_ae ?_
  have hsing : (volume : Measure ℝ) ({A'} : Set ℝ) = 0 := Real.volume_singleton
  filter_upwards [compl_mem_ae_iff.mpr hsing] with s hs
  have hs_ne : s ≠ A' := hs
  by_cases h1 : s ∈ Set.Ioo (0 : ℝ) A'
  · have h2 : s ∈ Set.Ioo (0 : ℝ) A := ⟨h1.1, lt_of_lt_of_le h1.2 hle⟩
    rw [Set.indicator_of_mem h2, Set.indicator_of_mem h1]
  · rw [Set.indicator_of_notMem h1]
    by_cases h2 : s ∈ Set.Ioo (0 : ℝ) A
    · rw [Set.indicator_of_mem h2]
      have hgt : A' < s := by
        by_contra hle'
        exact h1 ⟨h2.1, lt_of_le_of_ne (not_lt.mp hle') hs_ne⟩
      exact hzero s hgt
    · rw [Set.indicator_of_notMem h2]

private lemma ae_prod_restrict_mem {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SFinite μ] [SFinite ν]
    {s : Set α} {t : Set β} (hs : MeasurableSet s) (ht : MeasurableSet t) :
    ∀ᵐ p : α × β ∂((μ.restrict s).prod (ν.restrict t)), p.1 ∈ s ∧ p.2 ∈ t :=
  (Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem hs)).and
    (Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem ht))

/-- Exact 1D budget-integration identity for `torusWeighted`. -/
theorem torusWeighted_integrate_budget {d : ℕ} (hd : 3 ≤ d) {L R B : ℝ}
    (hL : 0 < L) (hR : 0 < R) (hRL : R ≤ L) (hB : 0 ≤ B)
    {a : Vec d} {V : Vec d → ℝ} (hV : Measurable V) (hVB : ∀ y ∈ box a R, |V y| ≤ B)
    (m : ℕ) :
    ∀ (b k : ℕ) {A : ℝ}, 0 ≤ A → A ≤ L ^ d →
      (∫ s : ℝ in Set.Ioo (0 : ℝ) A,
          L ^ (-(d : ℝ)) * torusWeighted d L (box a R) V (L ^ d) m b k (A - s)) =
        torusWeighted d L (box a R) V (L ^ d) (m + 1) b k A / ((m + 1 : ℕ) : ℝ)
  | 0, k, A, hA0, _ => by
      by_cases hk : k = 0
      · have hLd_pos : 0 < L ^ d := pow_pos hL d
        have hcongr : ∀ s ∈ Set.Ioo (0 : ℝ) A,
            L ^ (-(d : ℝ)) * torusWeighted d L (box a R) V (L ^ d) m 0 k (A - s) =
              ((L ^ d) ^ (m + 1))⁻¹ * (A - s) ^ m := by
          intro s hs
          have hAs : 0 ≤ A - s := sub_nonneg.mpr hs.2.le
          simp only [torusWeighted, if_pos (And.intro hk hAs),
            max_eq_right (div_nonneg hAs hLd_pos.le), div_pow]
          have hLneg : L ^ (-(d : ℝ)) = (L ^ d)⁻¹ := by
            rw [Real.rpow_neg hL.le, Real.rpow_natCast]
          rw [hLneg, pow_succ']
          field_simp [hLd_pos.ne']
        rw [setIntegral_congr_fun measurableSet_Ioo hcongr, integral_const_mul,
          integral_Ioo_sub_pow m hA0]
        simp only [torusWeighted, if_pos (And.intro hk hA0),
          max_eq_right (div_nonneg hA0 hLd_pos.le), div_pow]
        field_simp [hLd_pos.ne']
      · simp [torusWeighted, hk]
  | b + 1, k, A, hA0, hAL => by
      have hLd_pos : 0 < L ^ d := pow_pos hL d
      have hsum_push : ∀ s : ℝ,
          L ^ (-(d : ℝ)) * torusWeighted d L (box a R) V (L ^ d) m (b + 1) k (A - s) =
            ∑ j ∈ Finset.range k,
              ∫ u : Fin j → ℝ in posOrthant j,
                L ^ (-(d : ℝ)) * (torusBlock d L (box a R) V j (fun i => (u i).toNNReal) *
                  torusWeighted d L (box a R) V (L ^ d) m b (k - 1 - j) ((A - s) - ∑ i : Fin j, u i)) := by
        intro s
        rw [torusWeighted]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => (integral_const_mul _ _).symm
      simp_rw [hsum_push]
      have hint_j : ∀ j ∈ Finset.range k,
          Integrable (fun p : ℝ × (Fin j → ℝ) =>
            L ^ (-(d : ℝ)) * (torusBlock d L (box a R) V j (fun i => (p.2 i).toNNReal) *
              torusWeighted d L (box a R) V (L ^ d) m b (k - 1 - j)
                ((A - p.1) - ∑ i : Fin j, p.2 i)))
            ((volume.restrict (Set.Ioo (0 : ℝ) A)).prod (volume.restrict (posOrthant j))) := by
        intro j _
        let μ₁ : Measure ℝ := volume.restrict (Set.Ioo (0 : ℝ) A)
        let μ₂ : Measure (Fin j → ℝ) := volume.restrict (posOrthant j)
        have hmeas_b : AEStronglyMeasurable (fun p : ℝ × (Fin j → ℝ) =>
            torusBlock d L (box a R) V j (fun i => (p.2 i).toNNReal)) (μ₁.prod μ₂) :=
          (aestronglyMeasurable_torusBlock hL (box a R) hV j).comp_quasiMeasurePreserving
            Measure.quasiMeasurePreserving_snd
        have harg : Measurable (fun p : ℝ × (Fin j → ℝ) => (A - p.1) - ∑ i : Fin j, p.2 i) :=
          (measurable_const.sub measurable_fst).sub
            (Finset.measurable_sum Finset.univ fun i _ => (measurable_pi_apply i).comp measurable_snd)
        have hmeas_w : AEStronglyMeasurable (fun p : ℝ × (Fin j → ℝ) =>
            torusWeighted d L (box a R) V (L ^ d) m b (k - 1 - j)
              ((A - p.1) - ∑ i : Fin j, p.2 i)) (μ₁.prod μ₂) :=
          ((stronglyMeasurable_torusWeighted hL (box a R) hV (L ^ d) m b (k - 1 - j)).comp_measurable
            harg).aestronglyMeasurable
        let Mb : ℝ := chainCoeff (fun r => (B * R ^ d) * (gapIntBound d R B) ^ r) b (k - 1 - j)
        have hdom_int : Integrable (fun p : ℝ × (Fin j → ℝ) =>
            (L ^ (-(d : ℝ)) * ((B * R ^ d) * Mb)) * ∏ i : Fin j, torusGapBound d R B (p.2 i))
            (μ₁.prod μ₂) := by
          have h1 : Integrable (fun _ : ℝ => L ^ (-(d : ℝ)) * ((B * R ^ d) * Mb)) μ₁ :=
            integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
          have h2 : Integrable (fun u : Fin j → ℝ => ∏ i : Fin j, torusGapBound d R B (u i)) μ₂ :=
            (integrableOn_prod_torusGapBound hd hR hB j).1
          exact h1.mul_prod h2
        refine hdom_int.mono' (aestronglyMeasurable_const.mul (hmeas_b.mul hmeas_w)) ?_
        have hae1 : ∀ᵐ p : ℝ × (Fin j → ℝ) ∂(μ₁.prod μ₂),
            p.1 ∈ Set.Ioo (0 : ℝ) A ∧ p.2 ∈ posOrthant j :=
          ae_prod_restrict_mem measurableSet_Ioo (measurableSet_posOrthant j)
        filter_upwards [hae1] with p hp
        have hu_ne : ∀ i : Fin j, (p.2 i).toNNReal ≠ 0 := fun i =>
          (Real.toNNReal_pos.mpr (hp.2 i (Set.mem_univ i))).ne'
        have hsum_nn : 0 ≤ ∑ i : Fin j, p.2 i :=
          Finset.sum_nonneg fun i _ => le_of_lt (hp.2 i (Set.mem_univ i))
        have hA' : (A - p.1) - ∑ i : Fin j, p.2 i ≤ L ^ d := by linarith [hp.1.1]
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg hL.le _)]
        have h1 := abs_torusBlock_le hL hR.le hRL hB hVB j hu_ne
        have h1' : |torusBlock d L (box a R) V j (fun i => (p.2 i).toNNReal)| ≤
            (B * R ^ d) * ∏ i : Fin j, torusGapBound d R B (p.2 i) := by
          refine h1.trans_eq ?_
          congr 1
          refine Finset.prod_congr rfl fun i _ => ?_
          rw [Real.coe_toNNReal (p.2 i) (le_of_lt (hp.2 i (Set.mem_univ i)))]
        have h2 := abs_torusWeighted_le hd hL hR hRL hLd_pos hB hVB m b (k - 1 - j) hA'
        have hmul := mul_le_mul h1' h2 (abs_nonneg _)
          (mul_nonneg (by positivity) (Finset.prod_nonneg fun i _ =>
            torusGapBound_nonneg hR.le hB (le_of_lt (hp.2 i (Set.mem_univ i)))))
        have hmul2 := mul_le_mul_of_nonneg_left hmul (Real.rpow_nonneg hL.le (-(d : ℝ)))
        exact hmul2.trans_eq (by ring)
      rw [integral_finsetSum (Finset.range k) fun j hj => (hint_j j hj).integral_prod_left]
      rw [torusWeighted]
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [integral_integral_swap (hint_j j hj), ← integral_div]
      refine setIntegral_congr_fun (measurableSet_posOrthant j) fun u hu => ?_
      have hpull : (∫ s : ℝ in Set.Ioo (0 : ℝ) A,
          L ^ (-(d : ℝ)) * (torusBlock d L (box a R) V j (fun i => (u i).toNNReal) *
            torusWeighted d L (box a R) V (L ^ d) m b (k - 1 - j) ((A - s) - ∑ i : Fin j, u i))) =
          torusBlock d L (box a R) V j (fun i => (u i).toNNReal) *
            ∫ s : ℝ in Set.Ioo (0 : ℝ) A,
              L ^ (-(d : ℝ)) * torusWeighted d L (box a R) V (L ^ d) m b (k - 1 - j)
                ((A - ∑ i : Fin j, u i) - s) := by
        rw [← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun s => ?_)
        dsimp only
        have hsub : (A - s) - ∑ i : Fin j, u i = (A - ∑ i : Fin j, u i) - s := by ring
        rw [hsub]; ring
      rw [hpull, mul_div_assoc]
      congr 1
      have hsum_nn : 0 ≤ ∑ i : Fin j, u i :=
        Finset.sum_nonneg fun i _ => le_of_lt (hu i (Set.mem_univ i))
      by_cases hAu : 0 ≤ A - ∑ i : Fin j, u i
      · rw [integral_Ioo_shrink hAu (by linarith) (fun s hs => by
          rw [torusWeighted_eq_zero_of_neg L (box a R) V (L ^ d) m b (k - 1 - j) (by linarith),
            mul_zero])]
        exact torusWeighted_integrate_budget hd hL hR hRL hB hV hVB m b (k - 1 - j) hAu (by linarith)
      · have hneg : A - ∑ i : Fin j, u i < 0 := lt_of_not_ge hAu
        have hL0 : ∫ s : ℝ in Set.Ioo (0 : ℝ) A,
            L ^ (-(d : ℝ)) * torusWeighted d L (box a R) V (L ^ d) m b (k - 1 - j)
              ((A - ∑ i : Fin j, u i) - s) = 0 := by
          have hae : ∀ᵐ s : ℝ ∂volume.restrict (Set.Ioo (0 : ℝ) A),
              L ^ (-(d : ℝ)) * torusWeighted d L (box a R) V (L ^ d) m b (k - 1 - j)
                ((A - ∑ i : Fin j, u i) - s) = 0 := by
            filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
            rw [torusWeighted_eq_zero_of_neg L (box a R) V (L ^ d) m b (k - 1 - j)
              (by linarith [hs.1]), mul_zero]
          rw [integral_congr_ae hae, integral_zero]
        rw [hL0, torusWeighted_eq_zero_of_neg L (box a R) V (L ^ d) (m + 1) b (k - 1 - j) hneg,
          zero_div]

/-- Exact renewal recurrence satisfied by `torusWeightedSum`. -/
theorem torusWeightedSum_succ {d : ℕ} (hd : 3 ≤ d) {L R B : ℝ}
    (hL : 0 < L) (hR : 0 < R) (hRL : R ≤ L) (hB : 0 ≤ B)
    {a : Vec d} {V : Vec d → ℝ} (hV : Measurable V) (hVB : ∀ y ∈ box a R, |V y| ≤ B)
    (k : ℕ) {A : ℝ} (_hA0 : 0 ≤ A) (hAL : A ≤ L ^ d) :
    torusWeightedSum d L (box a R) V (L ^ d) (k + 1) A =
      ∑ j ∈ Finset.range (k + 1),
        ∫ s : ℝ in Set.Ioo (0 : ℝ) A,
          L ^ (-(d : ℝ)) *
            ∫ u : Fin j → ℝ in posOrthant j,
              torusBlock d L (box a R) V j (fun i => (u i).toNNReal) *
                torusWeightedSum d L (box a R) V (L ^ d) (k - j) ((A - s) - ∑ i : Fin j, u i) := by
  have hLd_pos : 0 < L ^ d := pow_pos hL d
  unfold torusWeightedSum
  rw [Finset.sum_range_succ']
  have h0 : torusWeighted d L (box a R) V (L ^ d) 0 0 (k + 1) A / ((0 : ℕ).factorial : ℝ) = 0 := by
    simp [torusWeighted]
  rw [h0, add_zero]
  have hstep : ∀ b ∈ Finset.range (k + 1),
      torusWeighted d L (box a R) V (L ^ d) (b + 1) (b + 1) (k + 1) A / ((b + 1).factorial : ℝ) =
        ∑ j ∈ Finset.range (k + 1),
          ∫ u : Fin j → ℝ in posOrthant j,
            torusBlock d L (box a R) V j (fun i => (u i).toNNReal) *
              ∫ s : ℝ in Set.Ioo (0 : ℝ) A,
                L ^ (-(d : ℝ)) * (torusWeighted d L (box a R) V (L ^ d) b b (k - j)
                  ((A - s) - ∑ i : Fin j, u i) / (b.factorial : ℝ)) := by
    intro b _
    rw [torusWeighted]
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← integral_div]
    refine setIntegral_congr_fun (measurableSet_posOrthant j) fun u hu => ?_
    have hfact : ((b + 1).factorial : ℝ) = ((b + 1 : ℕ) : ℝ) * (b.factorial : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul]
    rw [hfact, Nat.add_sub_cancel, ← div_div, mul_div_assoc, mul_div_assoc]
    congr 1
    have hdiv_out : (∫ s : ℝ in Set.Ioo (0 : ℝ) A,
        L ^ (-(d : ℝ)) * (torusWeighted d L (box a R) V (L ^ d) b b (k - j)
          ((A - s) - ∑ i : Fin j, u i) / (b.factorial : ℝ))) =
        (∫ s : ℝ in Set.Ioo (0 : ℝ) A,
          L ^ (-(d : ℝ)) * torusWeighted d L (box a R) V (L ^ d) b b (k - j)
            ((A - ∑ i : Fin j, u i) - s)) / (b.factorial : ℝ) := by
      rw [← integral_div]
      refine integral_congr_ae (Eventually.of_forall fun s => ?_)
      dsimp only
      have hsub : (A - s) - ∑ i : Fin j, u i = (A - ∑ i : Fin j, u i) - s := by ring
      rw [hsub, mul_div_assoc]
    rw [hdiv_out]
    congr 1
    have hsum_nn : 0 ≤ ∑ i : Fin j, u i :=
      Finset.sum_nonneg fun i _ => le_of_lt (hu i (Set.mem_univ i))
    by_cases hAu : 0 ≤ A - ∑ i : Fin j, u i
    · rw [integral_Ioo_shrink hAu (by linarith) (fun s hs => by
        rw [torusWeighted_eq_zero_of_neg L (box a R) V (L ^ d) b b (k - j) (by linarith),
          mul_zero])]
      exact (torusWeighted_integrate_budget hd hL hR hRL hB hV hVB b b (k - j) hAu (by linarith)).symm
    · have hneg : A - ∑ i : Fin j, u i < 0 := lt_of_not_ge hAu
      have hL0 : ∫ s : ℝ in Set.Ioo (0 : ℝ) A,
          L ^ (-(d : ℝ)) * torusWeighted d L (box a R) V (L ^ d) b b (k - j)
            ((A - ∑ i : Fin j, u i) - s) = 0 := by
        have hae : ∀ᵐ s : ℝ ∂volume.restrict (Set.Ioo (0 : ℝ) A),
            L ^ (-(d : ℝ)) * torusWeighted d L (box a R) V (L ^ d) b b (k - j)
              ((A - ∑ i : Fin j, u i) - s) = 0 := by
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
          rw [torusWeighted_eq_zero_of_neg L (box a R) V (L ^ d) b b (k - j) (by linarith [hs.1]),
            mul_zero]
        rw [integral_congr_ae hae, integral_zero]
      rw [hL0, torusWeighted_eq_zero_of_neg L (box a R) V (L ^ d) (b + 1) b (k - j) hneg, zero_div]
  rw [Finset.sum_congr rfl hstep, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hint_prod : ∀ b ∈ Finset.range (k + 1),
      Integrable (fun p : (Fin j → ℝ) × ℝ =>
        torusBlock d L (box a R) V j (fun i => (p.1 i).toNNReal) *
          (L ^ (-(d : ℝ)) * (torusWeighted d L (box a R) V (L ^ d) b b (k - j)
            ((A - p.2) - ∑ i : Fin j, p.1 i) / (b.factorial : ℝ))))
        ((volume.restrict (posOrthant j)).prod (volume.restrict (Set.Ioo (0 : ℝ) A))) := by
    intro b _
    let μ₁ : Measure (Fin j → ℝ) := volume.restrict (posOrthant j)
    let μ₂ : Measure ℝ := volume.restrict (Set.Ioo (0 : ℝ) A)
    have hmeas_b : AEStronglyMeasurable (fun p : (Fin j → ℝ) × ℝ =>
        torusBlock d L (box a R) V j (fun i => (p.1 i).toNNReal)) (μ₁.prod μ₂) :=
      (aestronglyMeasurable_torusBlock hL (box a R) hV j).comp_quasiMeasurePreserving
        Measure.quasiMeasurePreserving_fst
    have harg : Measurable (fun p : (Fin j → ℝ) × ℝ => (A - p.2) - ∑ i : Fin j, p.1 i) :=
      (measurable_const.sub measurable_snd).sub
        (Finset.measurable_sum Finset.univ fun i _ => (measurable_pi_apply i).comp measurable_fst)
    have hmeas_w : AEStronglyMeasurable (fun p : (Fin j → ℝ) × ℝ =>
        L ^ (-(d : ℝ)) * (torusWeighted d L (box a R) V (L ^ d) b b (k - j)
          ((A - p.2) - ∑ i : Fin j, p.1 i) / (b.factorial : ℝ))) (μ₁.prod μ₂) :=
      (aestronglyMeasurable_const.mul
        (((stronglyMeasurable_torusWeighted hL (box a R) hV (L ^ d) b b (k - j)).measurable.comp
          harg).div_const _).aestronglyMeasurable)
    let Mb : ℝ := chainCoeff (fun r => (B * R ^ d) * (gapIntBound d R B) ^ r) b (k - j)
    have hdom_int : Integrable (fun p : (Fin j → ℝ) × ℝ =>
        (∏ i : Fin j, torusGapBound d R B (p.1 i)) *
          ((B * R ^ d) * (L ^ (-(d : ℝ)) * (Mb / (b.factorial : ℝ))))) (μ₁.prod μ₂) :=
      (integrableOn_prod_torusGapBound hd hR hB j).1.mul_prod
        (integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top))
    refine hdom_int.mono' (hmeas_b.mul hmeas_w) ?_
    have hae1 : ∀ᵐ p : (Fin j → ℝ) × ℝ ∂(μ₁.prod μ₂),
        p.1 ∈ posOrthant j ∧ p.2 ∈ Set.Ioo (0 : ℝ) A :=
      ae_prod_restrict_mem (measurableSet_posOrthant j) measurableSet_Ioo
    filter_upwards [hae1] with p hp
    have hu_ne : ∀ i : Fin j, (p.1 i).toNNReal ≠ 0 := fun i =>
      (Real.toNNReal_pos.mpr (hp.1 i (Set.mem_univ i))).ne'
    have hsum_nn : 0 ≤ ∑ i : Fin j, p.1 i :=
      Finset.sum_nonneg fun i _ => le_of_lt (hp.1 i (Set.mem_univ i))
    have hA' : (A - p.2) - ∑ i : Fin j, p.1 i ≤ L ^ d := by linarith [hp.2.1]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_div,
      abs_of_nonneg (Real.rpow_nonneg hL.le _),
      abs_of_nonneg (Nat.cast_nonneg (α := ℝ) b.factorial)]
    have h1 := abs_torusBlock_le hL hR.le hRL hB hVB j hu_ne
    have h1' : |torusBlock d L (box a R) V j (fun i => (p.1 i).toNNReal)| ≤
        (B * R ^ d) * ∏ i : Fin j, torusGapBound d R B (p.1 i) := by
      refine h1.trans_eq ?_
      congr 1
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [Real.coe_toNNReal (p.1 i) (le_of_lt (hp.1 i (Set.mem_univ i)))]
    have h2 : L ^ (-(d : ℝ)) *
        (|torusWeighted d L (box a R) V (L ^ d) b b (k - j) ((A - p.2) - ∑ i : Fin j, p.1 i)| /
          (b.factorial : ℝ)) ≤ L ^ (-(d : ℝ)) * (Mb / (b.factorial : ℝ)) :=
      mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right
          (abs_torusWeighted_le hd hL hR hRL hLd_pos hB hVB b b (k - j) hA')
          (Nat.cast_nonneg _))
        (Real.rpow_nonneg hL.le _)
    have hmul := mul_le_mul h1' h2 (by positivity)
      (mul_nonneg (by positivity) (Finset.prod_nonneg fun i _ =>
        torusGapBound_nonneg hR.le hB (le_of_lt (hp.1 i (Set.mem_univ i)))))
    exact hmul.trans_eq (by ring)
  have hswap : ∀ b ∈ Finset.range (k + 1),
      (∫ u : Fin j → ℝ in posOrthant j,
          torusBlock d L (box a R) V j (fun i => (u i).toNNReal) *
            ∫ s : ℝ in Set.Ioo (0 : ℝ) A,
              L ^ (-(d : ℝ)) * (torusWeighted d L (box a R) V (L ^ d) b b (k - j)
                ((A - s) - ∑ i : Fin j, u i) / (b.factorial : ℝ))) =
        ∫ s : ℝ in Set.Ioo (0 : ℝ) A,
          ∫ u : Fin j → ℝ in posOrthant j,
            torusBlock d L (box a R) V j (fun i => (u i).toNNReal) *
              (L ^ (-(d : ℝ)) * (torusWeighted d L (box a R) V (L ^ d) b b (k - j)
                ((A - s) - ∑ i : Fin j, u i) / (b.factorial : ℝ))) := fun b hb => by
    have hpull : ∀ u : Fin j → ℝ,
        torusBlock d L (box a R) V j (fun i => (u i).toNNReal) *
            (∫ s : ℝ in Set.Ioo (0 : ℝ) A,
              L ^ (-(d : ℝ)) * (torusWeighted d L (box a R) V (L ^ d) b b (k - j)
                ((A - s) - ∑ i : Fin j, u i) / (b.factorial : ℝ))) =
          ∫ s : ℝ in Set.Ioo (0 : ℝ) A,
            torusBlock d L (box a R) V j (fun i => (u i).toNNReal) *
              (L ^ (-(d : ℝ)) * (torusWeighted d L (box a R) V (L ^ d) b b (k - j)
                ((A - s) - ∑ i : Fin j, u i) / (b.factorial : ℝ))) := fun u =>
      (integral_const_mul _ _).symm
    simp_rw [hpull]
    exact integral_integral_swap (hint_prod b hb)
  rw [Finset.sum_congr rfl hswap, ← integral_finsetSum (Finset.range (k + 1))
    fun b hb => (hint_prod b hb).integral_prod_right]
  refine setIntegral_congr_fun measurableSet_Ioo fun s hs => ?_
  have hint_u : ∀ b ∈ Finset.range (k + 1),
      IntegrableOn (fun u : Fin j → ℝ =>
        torusBlock d L (box a R) V j (fun i => (u i).toNNReal) *
          (L ^ (-(d : ℝ)) * (torusWeighted d L (box a R) V (L ^ d) b b (k - j)
            ((A - s) - ∑ i : Fin j, u i) / (b.factorial : ℝ)))) (posOrthant j) := by
    intro b _
    let Mb : ℝ := chainCoeff (fun r => (B * R ^ d) * (gapIntBound d R B) ^ r) b (k - j)
    have harg : Measurable (fun u : Fin j → ℝ => (A - s) - ∑ i : Fin j, u i) :=
      measurable_const.sub (Finset.measurable_sum Finset.univ fun i _ => measurable_pi_apply i)
    refine ((integrableOn_prod_torusGapBound hd hR hB j).1.const_mul
      ((B * R ^ d) * (L ^ (-(d : ℝ)) * (Mb / (b.factorial : ℝ))))).mono'
      ((aestronglyMeasurable_torusBlock hL (box a R) hV j).mul
        (aestronglyMeasurable_const.mul
          (((stronglyMeasurable_torusWeighted hL (box a R) hV (L ^ d) b b (k - j)).measurable.comp
            harg).div_const _).aestronglyMeasurable)) ?_
    filter_upwards [ae_restrict_mem (measurableSet_posOrthant j)] with u hu
    have hu_ne : ∀ i : Fin j, (u i).toNNReal ≠ 0 := fun i =>
      (Real.toNNReal_pos.mpr (hu i (Set.mem_univ i))).ne'
    have hsum_nn : 0 ≤ ∑ i : Fin j, u i :=
      Finset.sum_nonneg fun i _ => le_of_lt (hu i (Set.mem_univ i))
    have hA' : (A - s) - ∑ i : Fin j, u i ≤ L ^ d := by linarith [hs.1]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_div,
      abs_of_nonneg (Real.rpow_nonneg hL.le _),
      abs_of_nonneg (Nat.cast_nonneg (α := ℝ) b.factorial)]
    have h1 := abs_torusBlock_le hL hR.le hRL hB hVB j hu_ne
    have h1' : |torusBlock d L (box a R) V j (fun i => (u i).toNNReal)| ≤
        (B * R ^ d) * ∏ i : Fin j, torusGapBound d R B (u i) := by
      refine h1.trans_eq ?_
      congr 1
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [Real.coe_toNNReal (u i) (le_of_lt (hu i (Set.mem_univ i)))]
    have h2 : L ^ (-(d : ℝ)) *
        (|torusWeighted d L (box a R) V (L ^ d) b b (k - j) ((A - s) - ∑ i : Fin j, u i)| /
          (b.factorial : ℝ)) ≤ L ^ (-(d : ℝ)) * (Mb / (b.factorial : ℝ)) :=
      mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right
          (abs_torusWeighted_le hd hL hR hRL hLd_pos hB hVB b b (k - j) hA')
          (Nat.cast_nonneg _))
        (Real.rpow_nonneg hL.le _)
    exact (mul_le_mul h1' h2 (by positivity) (mul_nonneg (by positivity)
      (Finset.prod_nonneg fun i _ =>
        torusGapBound_nonneg hR.le hB (le_of_lt (hu i (Set.mem_univ i)))))).trans_eq (by ring)
  rw [← integral_finsetSum (Finset.range (k + 1)) hint_u, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  dsimp only [torusWeightedSum]
  have hsub_sum :
      (∑ b ∈ Finset.range (k + 1),
          torusWeighted d L (box a R) V (L ^ d) b b (k - j) ((A - s) - ∑ i : Fin j, u i) /
            (b.factorial : ℝ)) =
        ∑ b ∈ Finset.range (k - j + 1),
          torusWeighted d L (box a R) V (L ^ d) b b (k - j) ((A - s) - ∑ i : Fin j, u i) /
            (b.factorial : ℝ) := by
    symm
    refine Finset.sum_subset (Finset.range_mono (by omega)) fun b _ hb => ?_
    rw [Finset.mem_range] at hb
    rw [torusWeighted_eq_zero_of_lt L (box a R) V (L ^ d) b b (k - j) (by omega), zero_div]
  have hfactor :
      (∑ b ∈ Finset.range (k + 1),
          torusBlock d L (box a R) V j (fun i => (u i).toNNReal) *
            (L ^ (-(d : ℝ)) * (torusWeighted d L (box a R) V (L ^ d) b b (k - j)
              ((A - s) - ∑ i : Fin j, u i) / (b.factorial : ℝ)))) =
        L ^ (-(d : ℝ)) * (torusBlock d L (box a R) V j (fun i => (u i).toNNReal) *
          ∑ b ∈ Finset.range (k + 1),
            torusWeighted d L (box a R) V (L ^ d) b b (k - j) ((A - s) - ∑ i : Fin j, u i) /
              (b.factorial : ℝ)) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => by ring
  rw [hfactor, hsub_sum]

/-! ### Section 4: Renewal expansion of `torusFuture` and exact identity `torusOrdered = torusWeightedSum` -/

private def torusTailMeasLoc (d : ℕ) (L : ℝ) (W : Set (Vec d)) (V : Vec d → ℝ) :
    (j : ℕ) → (Fin j → ℝ) → Vec d → ℝ
  | 0, _, _ => 1
  | j + 1, u, x =>
      ∫ y : Vec d in W, centeredKernelMeas d L (u 0) (y - x) *
        (V y * torusTailMeasLoc d L W V j (fun i => u i.succ) y)

private lemma torusTailMeasLoc_eq {d : ℕ} {L : ℝ} (hL : 0 < L) (W : Set (Vec d)) (V : Vec d → ℝ) :
    ∀ (j : ℕ) {u : Fin j → ℝ}, u ∈ posOrthant j → ∀ x : Vec d,
      torusTailMeasLoc d L W V j u x = torusTail d L W V j (fun i => (u i).toNNReal) x
  | 0, _, _, _ => rfl
  | j + 1, u, hu, x => by
      have hu0 : 0 < u 0 := hu 0 (Set.mem_univ 0)
      have hu' : (fun i : Fin j => u i.succ) ∈ posOrthant j := fun i _ => hu i.succ (Set.mem_univ _)
      rw [torusTailMeasLoc, torusTail]
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      dsimp only
      rw [centeredKernelMeas_eq hL hu0 (y - x), torusTailMeasLoc_eq hL W V j hu' y]

private lemma stronglyMeasurable_torusTailMeasLoc {d : ℕ} (L : ℝ) (W : Set (Vec d))
    {V : Vec d → ℝ} (hV : Measurable V) (j : ℕ) :
    StronglyMeasurable (fun p : (Fin j → ℝ) × Vec d => torusTailMeasLoc d L W V j p.1 p.2) := by
  induction j with
  | zero => exact stronglyMeasurable_const
  | succ j ih =>
      have hq1 : Measurable (fun q : ((Fin (j + 1) → ℝ) × Vec d) × Vec d => q.1.1 0) :=
        (measurable_pi_apply (0 : Fin (j + 1))).comp (measurable_fst.comp measurable_fst)
      have hq2 : Measurable (fun q : ((Fin (j + 1) → ℝ) × Vec d) × Vec d => q.2 - q.1.2) :=
        measurable_snd.sub (measurable_snd.comp measurable_fst)
      have hker := measurable_centeredKernelMeas_comp L hq1 hq2
      have hq3 : Measurable (fun q : ((Fin (j + 1) → ℝ) × Vec d) × Vec d =>
          (fun i : Fin j => q.1.1 i.succ)) :=
        Measurable.of_eval fun i =>
          (measurable_pi_apply i.succ).comp (measurable_fst.comp measurable_fst)
      have htail : Measurable (fun q : ((Fin (j + 1) → ℝ) × Vec d) × Vec d =>
          torusTailMeasLoc d L W V j (fun i => q.1.1 i.succ) q.2) :=
        ih.measurable.comp (hq3.prodMk measurable_snd)
      have hprod : StronglyMeasurable (fun q : ((Fin (j + 1) → ℝ) × Vec d) × Vec d =>
          centeredKernelMeas d L (q.1.1 0) (q.2 - q.1.2) *
            (V q.2 * torusTailMeasLoc d L W V j (fun i => q.1.1 i.succ) q.2)) :=
        (hker.mul ((hV.comp measurable_snd).mul htail)).stronglyMeasurable
      change StronglyMeasurable (fun p : (Fin (j + 1) → ℝ) × Vec d =>
        ∫ y : Vec d in W, centeredKernelMeas d L (p.1 0) (y - p.2) *
          (V y * torusTailMeasLoc d L W V j (fun i => p.1 i.succ) y))
      exact hprod.integral_prod_right' (ν := volume.restrict W)

/-- Exact renewal expansion of `torusFuture` in terms of `torusTail` and `torusOrdered`. -/
theorem torusFuture_renewal {d : ℕ} (hd : 3 ≤ d) {L R B : ℝ}
    (hL : 0 < L) (hR : 0 < R) (hRL : R ≤ L) (hB : 0 ≤ B)
    {a : Vec d} {V : Vec d → ℝ} (hV : Measurable V)
    (hV_nn : ∀ x ∈ box a R, 0 ≤ V x) (hV_le : ∀ x ∈ box a R, V x ≤ B) :
    ∀ (k : ℕ) {A : ℝ}, 0 ≤ A → ∀ x : Vec d,
      torusFuture d L (box a R) V k A x =
        ∑ j ∈ Finset.range (k + 1),
          ∫ u : Fin j → ℝ in posOrthant j,
            torusTail d L (box a R) V j (fun i => (u i).toNNReal) x *
              torusOrdered d L (box a R) V (k - j) (A - ∑ i : Fin j, u i)
  | 0, A, hA, x => by
      rw [show (0 : ℕ) + 1 = 1 from rfl, Finset.range_one, Finset.sum_singleton]
      simp only [torusFuture, torusOrdered, Nat.sub_zero, torusTail, one_mul,
        Finset.univ_eq_empty, Finset.sum_empty, sub_zero, if_pos hA]
      rw [setIntegral_const, Measure.real_def]
      have hpos0 : posOrthant 0 = Set.univ := by ext u; simp [posOrthant]
      have h1 : (Set.univ : Set (Fin 0 → ℝ)) = Set.univ.pi (fun _ => Set.univ) := by ext u; simp
      rw [hpos0, volume_pi, h1, Measure.pi_pi]
      simp
  | k + 1, A, hA, x => by
      have hVB : ∀ y ∈ box a R, |V y| ≤ B := fun y hy => by
        rw [abs_of_nonneg (hV_nn y hy)]; exact hV_le y hy
      -- Split `periodicHeatRealL = L^(-d) + centeredTorusHeat` inside `torusFuture (k + 1) A x`.
      have hsplit_u : ∀ u ∈ Set.Ioo (0 : ℝ) A,
          (∫ y : Vec d in box a R, periodicHeatRealL d L u.toNNReal (y - x) *
              (V y * torusFuture d L (box a R) V k (A - u) y)) =
            L ^ (-(d : ℝ)) * (∫ y : Vec d in box a R, V y * torusFuture d L (box a R) V k (A - u) y) +
            ∫ y : Vec d in box a R, centeredTorusHeat d L u.toNNReal (y - x) *
              (V y * torusFuture d L (box a R) V k (A - u) y) := by
        intro u hu
        have hu_ne : u.toNNReal ≠ 0 := (Real.toNNReal_pos.mpr hu.1).ne'
        have hfut_meas : AEStronglyMeasurable (fun y : Vec d =>
            V y * torusFuture d L (box a R) V k (A - u) y) (volume.restrict (box a R)) :=
          hV.aestronglyMeasurable.mul
            ((stronglyMeasurable_torusFuture hL (box a R) hV k).comp_measurable
              (measurable_const.prodMk measurable_id)).aestronglyMeasurable
        let Cf : ℝ := B * (3 * B * max 0 A) ^ k
        have hCf_nn : 0 ≤ Cf := by positivity
        have hfut_le : ∀ y ∈ box a R, |V y * torusFuture d L (box a R) V k (A - u) y| ≤ Cf := by
          intro y hy
          have hfb := torusFuture_bounds hL hR.le hRL hB hV_nn hV_le k (A - u) y
          rw [abs_mul, abs_of_nonneg (hV_nn y hy), abs_of_nonneg hfb.1]
          have hAu : max 0 (A - u) ≤ max 0 A := max_le_max_left 0 (by linarith [hu.1])
          exact mul_le_mul (hV_le y hy)
            (hfb.2.trans (pow_le_pow_left₀ (by positivity)
              (mul_le_mul_of_nonneg_left hAu (by positivity)) k)) hfb.1 hB
        have hint_1 : IntegrableOn (fun y : Vec d =>
            L ^ (-(d : ℝ)) * (V y * torusFuture d L (box a R) V k (A - u) y)) (box a R) := by
          refine (integrableOn_const (C := L ^ (-(d : ℝ)) * Cf) (box_volume_finite a R)).mono'
            (aestronglyMeasurable_const.mul hfut_meas) ?_
          filter_upwards [ae_restrict_mem (box_measurable a R)] with y hy
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg hL.le _)]
          exact mul_le_mul_of_nonneg_left (hfut_le y hy) (Real.rpow_nonneg hL.le _)
        have hint_2 : IntegrableOn (fun y : Vec d =>
            centeredTorusHeat d L u.toNNReal (y - x) *
              (V y * torusFuture d L (box a R) V k (A - u) y)) (box a R) := by
          have hH_meas : Measurable (fun y : Vec d => centeredTorusHeat d L u.toNNReal (y - x)) := by
            have heq : (fun y : Vec d => centeredTorusHeat d L u.toNNReal (y - x)) =
                fun y => centeredKernelMeas d L u (y - x) := by
              funext y; exact (centeredKernelMeas_eq hL hu.1 (y - x)).symm
            rw [heq]
            exact measurable_centeredKernelMeas_comp L measurable_const
              (measurable_id.sub measurable_const)
          refine ((integrableOn_abs_centeredTorusHeat_box hL hu_ne a x R).mul_const Cf).mono'
            (hH_meas.aestronglyMeasurable.mul hfut_meas) ?_
          filter_upwards [ae_restrict_mem (box_measurable a R)] with y hy
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul_of_nonneg_left (hfut_le y hy) (abs_nonneg _)
        have hpt : ∀ y : Vec d,
            periodicHeatRealL d L u.toNNReal (y - x) * (V y * torusFuture d L (box a R) V k (A - u) y) =
              L ^ (-(d : ℝ)) * (V y * torusFuture d L (box a R) V k (A - u) y) +
              centeredTorusHeat d L u.toNNReal (y - x) *
                (V y * torusFuture d L (box a R) V k (A - u) y) := fun y => by
          unfold centeredTorusHeat; ring
        simp_rw [hpt]
        rw [integral_add hint_1 hint_2, integral_const_mul]
      have hterm1_int : IntegrableOn (fun u : ℝ =>
          L ^ (-(d : ℝ)) * ∫ y : Vec d in box a R, V y * torusFuture d L (box a R) V k (A - u) y)
          (Set.Ioo (0 : ℝ) A) := by
        have hfut := stronglyMeasurable_torusFuture hL (box a R) hV k
        have hprod : StronglyMeasurable (fun q : ℝ × Vec d =>
            V q.2 * torusFuture d L (box a R) V k (A - q.1) q.2) :=
          ((hV.comp measurable_snd).mul
            (hfut.measurable.comp ((measurable_const.sub measurable_fst).prodMk measurable_snd))).stronglyMeasurable
        have hmeas : StronglyMeasurable (fun u : ℝ =>
            L ^ (-(d : ℝ)) * ∫ y : Vec d in box a R, V y * torusFuture d L (box a R) V k (A - u) y) :=
          (measurable_const.mul
            (hprod.integral_prod_right' (ν := volume.restrict (box a R))).measurable).stronglyMeasurable
        refine (integrableOn_const (C := L ^ (-(d : ℝ)) * (B * R ^ d * (3 * B * max 0 A) ^ k))
          (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)).mono' hmeas.aestronglyMeasurable ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg hL.le _)]
        refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hL.le _)
        calc
          |∫ y : Vec d in box a R, V y * torusFuture d L (box a R) V k (A - u) y|
              ≤ ∫ y : Vec d in box a R, |V y * torusFuture d L (box a R) V k (A - u) y| :=
                abs_integral_le_integral_abs
          _ ≤ ∫ _y : Vec d in box a R, B * (3 * B * max 0 A) ^ k := by
                refine integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _)
                  (integrableOn_const (box_volume_finite a R)) ?_
                filter_upwards [ae_restrict_mem (box_measurable a R)] with y hy
                have hfb := torusFuture_bounds hL hR.le hRL hB hV_nn hV_le k (A - u) y
                rw [abs_mul, abs_of_nonneg (hV_nn y hy), abs_of_nonneg hfb.1]
                have hAu : max 0 (A - u) ≤ max 0 A := max_le_max_left 0 (by linarith [hu.1])
                exact mul_le_mul (hV_le y hy)
                  (hfb.2.trans (pow_le_pow_left₀ (by positivity)
                    (mul_le_mul_of_nonneg_left hAu (by positivity)) k)) hfb.1 hB
          _ = B * R ^ d * (3 * B * max 0 A) ^ k := by
                rw [setIntegral_const, box_real_volume a hR.le, smul_eq_mul]; ring
      have hterm2_int : IntegrableOn (fun u : ℝ =>
          ∫ y : Vec d in box a R, centeredTorusHeat d L u.toNNReal (y - x) *
            (V y * torusFuture d L (box a R) V k (A - u) y)) (Set.Ioo (0 : ℝ) A) := by
        have hfut := stronglyMeasurable_torusFuture hL (box a R) hV k
        have hker := measurable_centeredKernelMeas_comp L
          (f := fun q : ℝ × Vec d => q.1) (g := fun q : ℝ × Vec d => q.2 - x)
          measurable_fst (measurable_snd.sub measurable_const)
        have hprod : StronglyMeasurable (fun q : ℝ × Vec d =>
            centeredKernelMeas d L q.1 (q.2 - x) *
              (V q.2 * torusFuture d L (box a R) V k (A - q.1) q.2)) :=
          (hker.mul ((hV.comp measurable_snd).mul
            (hfut.measurable.comp ((measurable_const.sub measurable_fst).prodMk measurable_snd)))).stronglyMeasurable
        have hmeas : AEStronglyMeasurable (fun u : ℝ =>
            ∫ y : Vec d in box a R, centeredTorusHeat d L u.toNNReal (y - x) *
              (V y * torusFuture d L (box a R) V k (A - u) y)) (volume.restrict (Set.Ioo (0 : ℝ) A)) := by
          refine (hprod.integral_prod_right' (ν := volume.restrict (box a R))).aestronglyMeasurable.congr ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
          refine integral_congr_ae (Eventually.of_forall fun y => ?_)
          dsimp only
          rw [centeredKernelMeas_eq hL hu.1 (y - x)]
        let Cf : ℝ := B * (3 * B * max 0 A) ^ k
        refine (integrableOn_const (C := 2 * Cf)
          (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)).mono' hmeas ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
        have hu_ne : u.toNNReal ≠ 0 := (Real.toNNReal_pos.mpr hu.1).ne'
        rw [Real.norm_eq_abs]
        have hCf_nn : 0 ≤ Cf := by positivity
        have hle_y : ∀ y ∈ box a R, |V y * torusFuture d L (box a R) V k (A - u) y| ≤ Cf := by
          intro y hy
          have hfb := torusFuture_bounds hL hR.le hRL hB hV_nn hV_le k (A - u) y
          rw [abs_mul, abs_of_nonneg (hV_nn y hy), abs_of_nonneg hfb.1]
          have hAu : max 0 (A - u) ≤ max 0 A := max_le_max_left 0 (by linarith [hu.1])
          exact mul_le_mul (hV_le y hy)
            (hfb.2.trans (pow_le_pow_left₀ (by positivity)
              (mul_le_mul_of_nonneg_left hAu (by positivity)) k)) hfb.1 hB
        calc
          |∫ y : Vec d in box a R, centeredTorusHeat d L u.toNNReal (y - x) *
              (V y * torusFuture d L (box a R) V k (A - u) y)|
              ≤ ∫ y : Vec d in box a R, |centeredTorusHeat d L u.toNNReal (y - x) *
                  (V y * torusFuture d L (box a R) V k (A - u) y)| :=
                abs_integral_le_integral_abs
          _ ≤ Cf * (2 * min 1 (torusHeatConst d * R ^ d * (u.toNNReal : ℝ) ^ (-(d : ℝ) / 2))) :=
                integral_abs_centeredTorusHeat_box_mul_le_min hL hR.le hRL hCf_nn hu_ne hle_y x
          _ ≤ Cf * (2 * 1) := mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num)) hCf_nn
          _ = 2 * Cf := by ring
      have hLHS : torusFuture d L (box a R) V (k + 1) A x =
          torusOrdered d L (box a R) V (k + 1) A +
          ∫ u : ℝ in Set.Ioo (0 : ℝ) A,
            ∫ y : Vec d in box a R, centeredTorusHeat d L u.toNNReal (y - x) *
              (V y * torusFuture d L (box a R) V k (A - u) y) := by
        change (∫ u : ℝ in Set.Ioo (0 : ℝ) A, ∫ y : Vec d in box a R,
            periodicHeatRealL d L u.toNNReal (y - x) *
              (V y * torusFuture d L (box a R) V k (A - u) y)) =
          (∫ u : ℝ in Set.Ioo (0 : ℝ) A,
            L ^ (-(d : ℝ)) * ∫ y : Vec d in box a R, V y * torusFuture d L (box a R) V k (A - u) y) + _
        rw [setIntegral_congr_fun measurableSet_Ioo hsplit_u, integral_add hterm1_int hterm2_int]
      rw [hLHS, Finset.sum_range_succ']
      refine (congrArg₂ (· + ·) ?_ ?_).trans (add_comm _ _)
      · -- The `j = 0` term equals `torusOrdered (k + 1) A`.
        simp only [Nat.sub_zero, torusTail, one_mul, Finset.univ_eq_empty, Finset.sum_empty,
          sub_zero, setIntegral_const, Measure.real_def]
        have hpos0 : posOrthant 0 = Set.univ := by ext u; simp [posOrthant]
        have h1 : (Set.univ : Set (Fin 0 → ℝ)) = Set.univ.pi (fun _ => Set.univ) := by ext u; simp
        rw [hpos0, volume_pi, h1, Measure.pi_pi]
        simp
      · -- Expand `torusFuture k (A - u₀) y` via IH inside the `centeredTorusHeat` term.
        have hsub_ih : ∀ u₀ ∈ Set.Ioo (0 : ℝ) A,
            (∫ y : Vec d in box a R, centeredTorusHeat d L u₀.toNNReal (y - x) *
                (V y * torusFuture d L (box a R) V k (A - u₀) y)) =
              ∑ j ∈ Finset.range (k + 1),
                ∫ u' : Fin j → ℝ in posOrthant j,
                  torusTail d L (box a R) V (j + 1) (Fin.cons u₀.toNNReal fun i => (u' i).toNNReal) x *
                    torusOrdered d L (box a R) V (k - j) ((A - u₀) - ∑ i : Fin j, u' i) := by
          intro u₀ hu₀
          have hu₀_ne : u₀.toNNReal ≠ 0 := (Real.toNNReal_pos.mpr hu₀.1).ne'
          have hAu₀ : 0 ≤ A - u₀ := sub_nonneg.mpr hu₀.2.le
          have hrew_y : ∀ y : Vec d,
              centeredTorusHeat d L u₀.toNNReal (y - x) *
                (V y * torusFuture d L (box a R) V k (A - u₀) y) =
                ∑ j ∈ Finset.range (k + 1),
                  ∫ u' : Fin j → ℝ in posOrthant j,
                    centeredTorusHeat d L u₀.toNNReal (y - x) *
                      (V y * (torusTail d L (box a R) V j (fun i => (u' i).toNNReal) y *
                        torusOrdered d L (box a R) V (k - j) ((A - u₀) - ∑ i : Fin j, u' i))) := by
            intro y
            rw [torusFuture_renewal hd hL hR hRL hB hV hV_nn hV_le k hAu₀ y,
              Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [← integral_const_mul, ← integral_const_mul]
          simp_rw [hrew_y]
          have hint_yu' : ∀ j ∈ Finset.range (k + 1),
              Integrable (fun p : Vec d × (Fin j → ℝ) =>
                centeredTorusHeat d L u₀.toNNReal (p.1 - x) *
                  (V p.1 * (torusTail d L (box a R) V j (fun i => (p.2 i).toNNReal) p.1 *
                    torusOrdered d L (box a R) V (k - j) ((A - u₀) - ∑ i : Fin j, p.2 i))))
                ((volume.restrict (box a R)).prod (volume.restrict (posOrthant j))) := by
            intro j _
            let μ₁ : Measure (Vec d) := volume.restrict (box a R)
            let μ₂ : Measure (Fin j → ℝ) := volume.restrict (posOrthant j)
            have hH_meas : Measurable (fun p : Vec d × (Fin j → ℝ) =>
                centeredTorusHeat d L u₀.toNNReal (p.1 - x)) := by
              have heq : (fun p : Vec d × (Fin j → ℝ) => centeredTorusHeat d L u₀.toNNReal (p.1 - x)) =
                  fun p => centeredKernelMeas d L u₀ (p.1 - x) := by
                funext p; exact (centeredKernelMeas_eq hL hu₀.1 (p.1 - x)).symm
              rw [heq]
              exact measurable_centeredKernelMeas_comp L measurable_const
                (measurable_fst.sub measurable_const)
            have htail_meas : AEStronglyMeasurable (fun p : Vec d × (Fin j → ℝ) =>
                torusTail d L (box a R) V j (fun i => (p.2 i).toNNReal) p.1) (μ₁.prod μ₂) := by
              refine ((stronglyMeasurable_torusTailMeasLoc L (box a R) hV j).comp_measurable
                measurable_swap).aestronglyMeasurable.congr ?_
              have hae : ∀ᵐ p : Vec d × (Fin j → ℝ) ∂(μ₁.prod μ₂),
                  p.1 ∈ box a R ∧ p.2 ∈ posOrthant j :=
                ae_prod_restrict_mem (box_measurable a R) (measurableSet_posOrthant j)
              filter_upwards [hae] with p hp
              exact torusTailMeasLoc_eq hL (box a R) V j hp.2 p.1
            have hord_meas : Measurable (fun p : Vec d × (Fin j → ℝ) =>
                torusOrdered d L (box a R) V (k - j) ((A - u₀) - ∑ i : Fin j, p.2 i)) :=
              (stronglyMeasurable_torusOrdered hL (box a R) hV (k - j)).measurable.comp
                (measurable_const.sub
                  (Finset.measurable_sum Finset.univ fun i _ =>
                    (measurable_pi_apply i).comp measurable_snd))
            let Mo : ℝ := orderedBound d L R B (k - j) A
            have hdom : Integrable (fun p : Vec d × (Fin j → ℝ) =>
                (|centeredTorusHeat d L u₀.toNNReal (p.1 - x)| * (B * Mo)) *
                  ∏ i : Fin j, torusGapBound d R B (p.2 i)) (μ₁.prod μ₂) :=
              ((integrableOn_abs_centeredTorusHeat_box hL hu₀_ne a x R).mul_const (B * Mo)).mul_prod
                (integrableOn_prod_torusGapBound hd hR hB j).1
            refine hdom.mono' (hH_meas.aestronglyMeasurable.mul
              ((hV.comp measurable_fst).aestronglyMeasurable.mul
                (htail_meas.mul hord_meas.aestronglyMeasurable))) ?_
            have hae : ∀ᵐ p : Vec d × (Fin j → ℝ) ∂(μ₁.prod μ₂),
                p.1 ∈ box a R ∧ p.2 ∈ posOrthant j :=
              ae_prod_restrict_mem (box_measurable a R) (measurableSet_posOrthant j)
            filter_upwards [hae] with p hp
            have hu'_ne : ∀ i : Fin j, (p.2 i).toNNReal ≠ 0 := fun i =>
              (Real.toNNReal_pos.mpr (hp.2 i (Set.mem_univ i))).ne'
            have hsum_nn : 0 ≤ ∑ i : Fin j, p.2 i :=
              Finset.sum_nonneg fun i _ => le_of_lt (hp.2 i (Set.mem_univ i))
            have hord_b := torusOrdered_bounds hL hR.le hRL hB hV_nn hV_le (k - j)
              ((A - u₀) - ∑ i : Fin j, p.2 i)
            have hord_le : torusOrdered d L (box a R) V (k - j) ((A - u₀) - ∑ i : Fin j, p.2 i) ≤ Mo :=
              hord_b.2.trans (orderedBound_mono hL hR.le hB (k - j) (by linarith [hu₀.1]))
            have ht_le := abs_torusTail_le hL hR.le hRL hB hVB j (fun i => (p.2 i).toNNReal) hu'_ne p.1
            have ht_le' : |torusTail d L (box a R) V j (fun i => (p.2 i).toNNReal) p.1| ≤
                ∏ i : Fin j, torusGapBound d R B (p.2 i) := by
              refine ht_le.trans_eq ?_
              refine Finset.prod_congr rfl fun i _ => ?_
              rw [Real.coe_toNNReal (p.2 i) (le_of_lt (hp.2 i (Set.mem_univ i)))]
            rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
              abs_of_nonneg (hV_nn p.1 hp.1), abs_of_nonneg hord_b.1]
            have hMo_nn : 0 ≤ Mo := zero_le_one.trans (le_max_left 1 _)
            have h1 : V p.1 * (|torusTail d L (box a R) V j (fun i => (p.2 i).toNNReal) p.1| *
                torusOrdered d L (box a R) V (k - j) ((A - u₀) - ∑ i : Fin j, p.2 i)) ≤
                B * ((∏ i : Fin j, torusGapBound d R B (p.2 i)) * Mo) :=
              mul_le_mul (hV_le p.1 hp.1)
                (mul_le_mul ht_le' hord_le hord_b.1
                  (Finset.prod_nonneg fun i _ =>
                    torusGapBound_nonneg hR.le hB (le_of_lt (hp.2 i (Set.mem_univ i)))))
                (mul_nonneg (abs_nonneg _) hord_b.1) hB
            exact (mul_le_mul_of_nonneg_left h1 (abs_nonneg _)).trans_eq (by ring)
          rw [integral_finsetSum (Finset.range (k + 1)) fun j hj => (hint_yu' j hj).integral_prod_left]
          refine Finset.sum_congr rfl fun j hj => ?_
          rw [integral_integral_swap (hint_yu' j hj)]
          refine integral_congr_ae (Eventually.of_forall fun u' => ?_)
          dsimp only
          have hpull_ord :
              (∫ y : Vec d in box a R,
                  centeredTorusHeat d L u₀.toNNReal (y - x) *
                    (V y * (torusTail d L (box a R) V j (fun i => (u' i).toNNReal) y *
                      torusOrdered d L (box a R) V (k - j) ((A - u₀) - ∑ i : Fin j, u' i)))) =
                (∫ y : Vec d in box a R,
                  centeredTorusHeat d L u₀.toNNReal (y - x) *
                    (V y * torusTail d L (box a R) V j (fun i => (u' i).toNNReal) y)) *
                  torusOrdered d L (box a R) V (k - j) ((A - u₀) - ∑ i : Fin j, u' i) := by
            rw [← integral_mul_const]
            refine integral_congr_ae (Eventually.of_forall fun y => by dsimp only; ring)
          rw [hpull_ord]
          rfl
        rw [setIntegral_congr_fun measurableSet_Ioo hsub_ih]
        have hint_u0u' : ∀ j ∈ Finset.range (k + 1),
            Integrable (fun u : Fin (j + 1) → ℝ =>
              torusTail d L (box a R) V (j + 1) (fun i => (u i).toNNReal) x *
                torusOrdered d L (box a R) V (k - j) (A - ∑ i : Fin (j + 1), u i))
              (volume.restrict (posOrthant (j + 1))) := by
          intro j _
          let Mo : ℝ := orderedBound d L R B (k - j) A
          have htail_m : AEStronglyMeasurable (fun u : Fin (j + 1) → ℝ =>
              torusTail d L (box a R) V (j + 1) (fun i => (u i).toNNReal) x)
              (volume.restrict (posOrthant (j + 1))) := by
            refine ((stronglyMeasurable_torusTailMeasLoc L (box a R) hV (j + 1)).comp_measurable
              (measurable_id.prodMk (measurable_const (a := x)))).aestronglyMeasurable.congr ?_
            filter_upwards [ae_restrict_mem (measurableSet_posOrthant (j + 1))] with u hu
            exact torusTailMeasLoc_eq hL (box a R) V (j + 1) hu x
          have hord_m : Measurable (fun u : Fin (j + 1) → ℝ =>
              torusOrdered d L (box a R) V (k - j) (A - ∑ i : Fin (j + 1), u i)) :=
            (stronglyMeasurable_torusOrdered hL (box a R) hV (k - j)).measurable.comp
              (measurable_const.sub (Finset.measurable_sum Finset.univ fun i _ => measurable_pi_apply i))
          refine ((integrableOn_prod_torusGapBound hd hR hB (j + 1)).1.const_mul Mo).mono'
            (htail_m.mul hord_m.aestronglyMeasurable) ?_
          filter_upwards [ae_restrict_mem (measurableSet_posOrthant (j + 1))] with u hu
          have hu_ne : ∀ i : Fin (j + 1), (u i).toNNReal ≠ 0 := fun i =>
            (Real.toNNReal_pos.mpr (hu i (Set.mem_univ i))).ne'
          have hsum_nn : 0 ≤ ∑ i : Fin (j + 1), u i :=
            Finset.sum_nonneg fun i _ => le_of_lt (hu i (Set.mem_univ i))
          have hord_b := torusOrdered_bounds hL hR.le hRL hB hV_nn hV_le (k - j)
            (A - ∑ i : Fin (j + 1), u i)
          have hord_le : torusOrdered d L (box a R) V (k - j) (A - ∑ i : Fin (j + 1), u i) ≤ Mo :=
            hord_b.2.trans (orderedBound_mono hL hR.le hB (k - j) (by linarith))
          have ht_le := abs_torusTail_le hL hR.le hRL hB hVB (j + 1) (fun i => (u i).toNNReal) hu_ne x
          have ht_le' : |torusTail d L (box a R) V (j + 1) (fun i => (u i).toNNReal) x| ≤
              ∏ i : Fin (j + 1), torusGapBound d R B (u i) := by
            refine ht_le.trans_eq ?_
            refine Finset.prod_congr rfl fun i _ => ?_
            rw [Real.coe_toNNReal (u i) (le_of_lt (hu i (Set.mem_univ i)))]
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hord_b.1]
          exact (mul_le_mul ht_le' hord_le hord_b.1
            (Finset.prod_nonneg fun i _ =>
              torusGapBound_nonneg hR.le hB (le_of_lt (hu i (Set.mem_univ i))))).trans_eq (by ring)
        have hsplit_eq : ∀ j ∈ Finset.range (k + 1),
            (∫ u : Fin (j + 1) → ℝ in posOrthant (j + 1),
                torusTail d L (box a R) V (j + 1) (fun i => (u i).toNNReal) x *
                  torusOrdered d L (box a R) V (k - j) (A - ∑ i : Fin (j + 1), u i)) =
              ∫ u₀ : ℝ in Set.Ioo (0 : ℝ) A,
                ∫ u' : Fin j → ℝ in posOrthant j,
                  torusTail d L (box a R) V (j + 1)
                    (Fin.cons u₀.toNNReal fun i => (u' i).toNNReal) x *
                    torusOrdered d L (box a R) V (k - j) ((A - u₀) - ∑ i : Fin j, u' i) := by
          intro j hj
          let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (j + 1) => ℝ) 0
          let μ₁ : Measure ℝ := volume.restrict (Set.Ioi (0 : ℝ))
          let μj : Measure (Fin j → ℝ) := volume.restrict (posOrthant j)
          have hmp : MeasurePreserving e (volume.restrict (posOrthant (j + 1))) (μ₁.prod μj) := by
            rw [volume_restrict_posOrthant (j + 1), show μj = Measure.pi (fun _ : Fin j => μ₁) from
              volume_restrict_posOrthant j]
            exact measurePreserving_piFinSuccAbove (fun _ : Fin (j + 1) => μ₁) 0
          let G : ℝ × (Fin j → ℝ) → ℝ := fun p =>
            torusTail d L (box a R) V (j + 1) (Fin.cons p.1.toNNReal fun i => (p.2 i).toNNReal) x *
              torusOrdered d L (box a R) V (k - j) ((A - p.1) - ∑ i : Fin j, p.2 i)
          have hcomp : ∀ u : Fin (j + 1) → ℝ,
              torusTail d L (box a R) V (j + 1) (fun i => (u i).toNNReal) x *
                torusOrdered d L (box a R) V (k - j) (A - ∑ i : Fin (j + 1), u i) = G (e u) := by
            intro u
            have he1 : (e u).1 = u 0 := rfl
            have he2 : (e u).2 = fun i : Fin j => u i.succ :=
              funext fun i => by simp [e, Fin.tail]
            have hcons : (fun i : Fin (j + 1) => (u i).toNNReal) =
                Fin.cons (u 0).toNNReal (fun i : Fin j => (u i.succ).toNNReal) := by
              funext i
              cases i using Fin.cases with
              | zero => rfl
              | succ r => rfl
            dsimp only [G]
            rw [he1, he2, hcons, Fin.sum_univ_succ, sub_sub]
          have hG_int : Integrable G (μ₁.prod μj) := by
            have h1 := hint_u0u' j hj
            simp_rw [hcomp] at h1
            exact (hmp.integrable_comp_emb e.measurableEmbedding).mp h1
          have hIoi_eq :
              (∫ u : Fin (j + 1) → ℝ in posOrthant (j + 1),
                  torusTail d L (box a R) V (j + 1) (fun i => (u i).toNNReal) x *
                    torusOrdered d L (box a R) V (k - j) (A - ∑ i : Fin (j + 1), u i)) =
                ∫ u₀ : ℝ in Set.Ioi (0 : ℝ), ∫ u' : Fin j → ℝ in posOrthant j, G (u₀, u') := by
            simp_rw [hcomp]
            rw [hmp.integral_comp e.measurableEmbedding G, integral_prod G hG_int]
          rw [hIoi_eq, ← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioo]
          refine integral_congr_ae ?_
          have hsing : (volume : Measure ℝ) ({A} : Set ℝ) = 0 := Real.volume_singleton
          filter_upwards [compl_mem_ae_iff.mpr hsing] with u₀ hu₀
          have hu₀_neA : u₀ ≠ A := hu₀
          by_cases h1 : u₀ ∈ Set.Ioo (0 : ℝ) A
          · have h1_ioi : u₀ ∈ Set.Ioi (0 : ℝ) := h1.1
            rw [Set.indicator_of_mem h1_ioi, Set.indicator_of_mem h1]
          · rw [Set.indicator_of_notMem h1]
            by_cases h2 : u₀ ∈ Set.Ioi (0 : ℝ)
            · rw [Set.indicator_of_mem h2]
              have hgt : A < u₀ := by
                by_contra hle'
                exact h1 ⟨h2, lt_of_le_of_ne (not_lt.mp hle') hu₀_neA⟩
              have hae0 : ∀ᵐ u' : Fin j → ℝ ∂volume.restrict (posOrthant j), G (u₀, u') = 0 := by
                filter_upwards [ae_restrict_mem (measurableSet_posOrthant j)] with u' hu'
                have hsum_nn : 0 ≤ ∑ i : Fin j, u' i :=
                  Finset.sum_nonneg fun i _ => le_of_lt (hu' i (Set.mem_univ i))
                dsimp only [G]
                rw [torusOrdered_eq_zero_of_neg L (box a R) V (k - j) (by linarith), mul_zero]
              rw [integral_congr_ae hae0, integral_zero]
            · rw [Set.indicator_of_notMem h2]
        have hint_u0 : ∀ j ∈ Finset.range (k + 1),
            IntegrableOn (fun u₀ : ℝ =>
              ∫ u' : Fin j → ℝ in posOrthant j,
                torusTail d L (box a R) V (j + 1)
                  (Fin.cons u₀.toNNReal fun i => (u' i).toNNReal) x *
                  torusOrdered d L (box a R) V (k - j) ((A - u₀) - ∑ i : Fin j, u' i))
              (Set.Ioo (0 : ℝ) A) := by
          intro j hj
          let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (j + 1) => ℝ) 0
          let μ₁ : Measure ℝ := volume.restrict (Set.Ioi (0 : ℝ))
          let μj : Measure (Fin j → ℝ) := volume.restrict (posOrthant j)
          have hmp : MeasurePreserving e (volume.restrict (posOrthant (j + 1))) (μ₁.prod μj) := by
            rw [volume_restrict_posOrthant (j + 1), show μj = Measure.pi (fun _ : Fin j => μ₁) from
              volume_restrict_posOrthant j]
            exact measurePreserving_piFinSuccAbove (fun _ : Fin (j + 1) => μ₁) 0
          let G : ℝ × (Fin j → ℝ) → ℝ := fun p =>
            torusTail d L (box a R) V (j + 1) (Fin.cons p.1.toNNReal fun i => (p.2 i).toNNReal) x *
              torusOrdered d L (box a R) V (k - j) ((A - p.1) - ∑ i : Fin j, p.2 i)
          have hcomp : ∀ u : Fin (j + 1) → ℝ,
              torusTail d L (box a R) V (j + 1) (fun i => (u i).toNNReal) x *
                torusOrdered d L (box a R) V (k - j) (A - ∑ i : Fin (j + 1), u i) = G (e u) := by
            intro u
            have he1 : (e u).1 = u 0 := rfl
            have he2 : (e u).2 = fun i : Fin j => u i.succ :=
              funext fun i => by simp [e, Fin.tail]
            have hcons : (fun i : Fin (j + 1) => (u i).toNNReal) =
                Fin.cons (u 0).toNNReal (fun i : Fin j => (u i.succ).toNNReal) := by
              funext i
              cases i using Fin.cases with
              | zero => rfl
              | succ r => rfl
            dsimp only [G]
            rw [he1, he2, hcons, Fin.sum_univ_succ, sub_sub]
          have hG_int : Integrable G (μ₁.prod μj) := by
            have h1 := hint_u0u' j hj
            simp_rw [hcomp] at h1
            exact (hmp.integrable_comp_emb e.measurableEmbedding).mp h1
          exact IntegrableOn.mono_set hG_int.integral_prod_left Set.Ioo_subset_Ioi_self
        rw [integral_finsetSum (Finset.range (k + 1)) hint_u0]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hsub_nat : k + 1 - (j + 1) = k - j := Nat.succ_sub_succ k j
        rw [hsub_nat, hsplit_eq j hj]

/-- Exact Eq. (3) identity: `torusOrdered d L (box a R) V k A = torusWeightedSum d L (box a R) V (L ^ d) k A`
for all `k : ℕ` and all `0 ≤ A ≤ L ^ d`. -/
theorem torusOrdered_eq_torusWeightedSum {d : ℕ} (hd : 3 ≤ d) {L R B : ℝ}
    (hL : 0 < L) (hR : 0 < R) (hRL : R ≤ L) (hB : 0 ≤ B)
    {a : Vec d} {V : Vec d → ℝ} (hV : Measurable V)
    (hV_nn : ∀ x ∈ box a R, 0 ≤ V x) (hV_le : ∀ x ∈ box a R, V x ≤ B) :
    ∀ (k : ℕ) {A : ℝ}, 0 ≤ A → A ≤ L ^ d →
      torusOrdered d L (box a R) V k A = torusWeightedSum d L (box a R) V (L ^ d) k A := by
  have hVB : ∀ y ∈ box a R, |V y| ≤ B := fun y hy => by
    rw [abs_of_nonneg (hV_nn y hy)]; exact hV_le y hy
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
      intro A hA0 hAL
      cases k with
      | zero =>
          simp [torusOrdered, torusWeightedSum, torusWeighted, hA0]
      | succ k =>
          rw [torusWeightedSum_succ hd hL hR hRL hB hV hVB k hA0 hAL]
          change (∫ s : ℝ in Set.Ioo (0 : ℝ) A,
              L ^ (-(d : ℝ)) * ∫ x : Vec d in box a R, V x * torusFuture d L (box a R) V k (A - s) x) = _
          have hstep_s : ∀ s ∈ Set.Ioo (0 : ℝ) A,
              L ^ (-(d : ℝ)) * (∫ x : Vec d in box a R, V x * torusFuture d L (box a R) V k (A - s) x) =
                ∑ j ∈ Finset.range (k + 1),
                  L ^ (-(d : ℝ)) * ∫ u : Fin j → ℝ in posOrthant j,
                    torusBlock d L (box a R) V j (fun i => (u i).toNNReal) *
                      torusWeightedSum d L (box a R) V (L ^ d) (k - j) ((A - s) - ∑ i : Fin j, u i) := by
            intro s hs
            have hAs : 0 ≤ A - s := sub_nonneg.mpr hs.2.le
            have hrew_x : ∀ x : Vec d,
                V x * torusFuture d L (box a R) V k (A - s) x =
                  ∑ j ∈ Finset.range (k + 1),
                    ∫ u : Fin j → ℝ in posOrthant j,
                      V x * (torusTail d L (box a R) V j (fun i => (u i).toNNReal) x *
                        torusOrdered d L (box a R) V (k - j) ((A - s) - ∑ i : Fin j, u i)) := by
              intro x
              rw [torusFuture_renewal hd hL hR hRL hB hV hV_nn hV_le k hAs x, Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ => (integral_const_mul _ _).symm
            simp_rw [hrew_x]
            have hint_xu : ∀ j ∈ Finset.range (k + 1),
                Integrable (fun p : Vec d × (Fin j → ℝ) =>
                  V p.1 * (torusTail d L (box a R) V j (fun i => (p.2 i).toNNReal) p.1 *
                    torusOrdered d L (box a R) V (k - j) ((A - s) - ∑ i : Fin j, p.2 i)))
                  ((volume.restrict (box a R)).prod (volume.restrict (posOrthant j))) := by
              intro j _
              let μ₁ : Measure (Vec d) := volume.restrict (box a R)
              let μ₂ : Measure (Fin j → ℝ) := volume.restrict (posOrthant j)
              have htail_m : AEStronglyMeasurable (fun p : Vec d × (Fin j → ℝ) =>
                  torusTail d L (box a R) V j (fun i => (p.2 i).toNNReal) p.1) (μ₁.prod μ₂) := by
                refine ((stronglyMeasurable_torusTailMeasLoc L (box a R) hV j).comp_measurable
                  measurable_swap).aestronglyMeasurable.congr ?_
                have hae : ∀ᵐ p : Vec d × (Fin j → ℝ) ∂(μ₁.prod μ₂),
                    p.1 ∈ box a R ∧ p.2 ∈ posOrthant j :=
                  ae_prod_restrict_mem (box_measurable a R) (measurableSet_posOrthant j)
                filter_upwards [hae] with p hp
                exact torusTailMeasLoc_eq hL (box a R) V j hp.2 p.1
              have hord_m : Measurable (fun p : Vec d × (Fin j → ℝ) =>
                  torusOrdered d L (box a R) V (k - j) ((A - s) - ∑ i : Fin j, p.2 i)) :=
                (stronglyMeasurable_torusOrdered hL (box a R) hV (k - j)).measurable.comp
                  (measurable_const.sub
                    (Finset.measurable_sum Finset.univ fun i _ =>
                      (measurable_pi_apply i).comp measurable_snd))
              let Mo : ℝ := orderedBound d L R B (k - j) A
              have hdom : Integrable (fun p : Vec d × (Fin j → ℝ) =>
                  (B * Mo) * ∏ i : Fin j, torusGapBound d R B (p.2 i)) (μ₁.prod μ₂) :=
                (integrableOn_const (C := B * Mo) (box_volume_finite a R)).mul_prod
                  (integrableOn_prod_torusGapBound hd hR hB j).1
              refine hdom.mono' ((hV.comp measurable_fst).aestronglyMeasurable.mul
                (htail_m.mul hord_m.aestronglyMeasurable)) ?_
              have hae : ∀ᵐ p : Vec d × (Fin j → ℝ) ∂(μ₁.prod μ₂),
                  p.1 ∈ box a R ∧ p.2 ∈ posOrthant j :=
                ae_prod_restrict_mem (box_measurable a R) (measurableSet_posOrthant j)
              filter_upwards [hae] with p hp
              have hu_ne : ∀ i : Fin j, (p.2 i).toNNReal ≠ 0 := fun i =>
                (Real.toNNReal_pos.mpr (hp.2 i (Set.mem_univ i))).ne'
              have hsum_nn : 0 ≤ ∑ i : Fin j, p.2 i :=
                Finset.sum_nonneg fun i _ => le_of_lt (hp.2 i (Set.mem_univ i))
              have hord_b := torusOrdered_bounds hL hR.le hRL hB hV_nn hV_le (k - j)
                ((A - s) - ∑ i : Fin j, p.2 i)
              have hord_le : torusOrdered d L (box a R) V (k - j) ((A - s) - ∑ i : Fin j, p.2 i) ≤ Mo :=
                hord_b.2.trans (orderedBound_mono hL hR.le hB (k - j) (by linarith [hs.1]))
              have ht_le := abs_torusTail_le hL hR.le hRL hB hVB j (fun i => (p.2 i).toNNReal) hu_ne p.1
              have ht_le' : |torusTail d L (box a R) V j (fun i => (p.2 i).toNNReal) p.1| ≤
                  ∏ i : Fin j, torusGapBound d R B (p.2 i) := by
                refine ht_le.trans_eq ?_
                refine Finset.prod_congr rfl fun i _ => ?_
                rw [Real.coe_toNNReal (p.2 i) (le_of_lt (hp.2 i (Set.mem_univ i)))]
              rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hV_nn p.1 hp.1),
                abs_of_nonneg hord_b.1]
              exact (mul_le_mul (hV_le p.1 hp.1)
                (mul_le_mul ht_le' hord_le hord_b.1
                  (Finset.prod_nonneg fun i _ =>
                    torusGapBound_nonneg hR.le hB (le_of_lt (hp.2 i (Set.mem_univ i)))))
                (mul_nonneg (abs_nonneg _) hord_b.1) hB).trans_eq (by ring)
            rw [integral_finsetSum (Finset.range (k + 1)) fun j hj => (hint_xu j hj).integral_prod_left,
              Finset.mul_sum]
            refine Finset.sum_congr rfl fun j hj => ?_
            congr 1
            rw [integral_integral_swap (hint_xu j hj)]
            refine setIntegral_congr_fun (measurableSet_posOrthant j) fun u hu => ?_
            have hpull : (∫ x : Vec d in box a R,
                V x * (torusTail d L (box a R) V j (fun i => (u i).toNNReal) x *
                  torusOrdered d L (box a R) V (k - j) ((A - s) - ∑ i : Fin j, u i))) =
                torusBlock d L (box a R) V j (fun i => (u i).toNNReal) *
                  torusOrdered d L (box a R) V (k - j) ((A - s) - ∑ i : Fin j, u i) := by
              unfold torusBlock
              rw [← integral_mul_const]
              refine integral_congr_ae (Eventually.of_forall fun x => by dsimp only; ring)
            rw [hpull]
            congr 1
            have hsum_nn : 0 ≤ ∑ i : Fin j, u i :=
              Finset.sum_nonneg fun i _ => le_of_lt (hu i (Set.mem_univ i))
            by_cases hAsu : 0 ≤ (A - s) - ∑ i : Fin j, u i
            · exact ih (k - j) (by omega) hAsu (by linarith [hs.1])
            · have hneg : (A - s) - ∑ i : Fin j, u i < 0 := lt_of_not_ge hAsu
              rw [torusOrdered_eq_zero_of_neg L (box a R) V (k - j) hneg,
                torusWeightedSum_eq_zero_of_neg L (box a R) V (L ^ d) (k - j) hneg]
          rw [setIntegral_congr_fun measurableSet_Ioo hstep_s]
          have hint_s : ∀ j ∈ Finset.range (k + 1),
              IntegrableOn (fun s : ℝ =>
                L ^ (-(d : ℝ)) * ∫ u : Fin j → ℝ in posOrthant j,
                  torusBlock d L (box a R) V j (fun i => (u i).toNNReal) *
                    torusWeightedSum d L (box a R) V (L ^ d) (k - j) ((A - s) - ∑ i : Fin j, u i))
                (Set.Ioo (0 : ℝ) A) := by
            intro j _
            have hLd_pos : 0 < L ^ d := pow_pos hL d
            let Mw : ℝ := ∑ b ∈ Finset.range (k - j + 1),
              chainCoeff (fun r => (B * R ^ d) * (gapIntBound d R B) ^ r) b (k - j) / (b.factorial : ℝ)
            have hmeas_sum : StronglyMeasurable (fun A' : ℝ =>
                torusWeightedSum d L (box a R) V (L ^ d) (k - j) A') := by
              unfold torusWeightedSum
              exact (Finset.measurable_sum _ fun b _ =>
                (stronglyMeasurable_torusWeighted hL (box a R) hV (L ^ d) b b (k - j)).measurable.div_const _).stronglyMeasurable
            have harg : Measurable (fun p : ℝ × (Fin j → ℝ) => (A - p.1) - ∑ i : Fin j, p.2 i) :=
              (measurable_const.sub measurable_fst).sub
                (Finset.measurable_sum Finset.univ fun i _ =>
                  (measurable_pi_apply i).comp measurable_snd)
            let μ₁ : Measure ℝ := volume.restrict (Set.Ioo (0 : ℝ) A)
            let μ₂ : Measure (Fin j → ℝ) := volume.restrict (posOrthant j)
            have hprod_int : Integrable (fun p : ℝ × (Fin j → ℝ) =>
                L ^ (-(d : ℝ)) * (torusBlock d L (box a R) V j (fun i => (p.2 i).toNNReal) *
                  torusWeightedSum d L (box a R) V (L ^ d) (k - j) ((A - p.1) - ∑ i : Fin j, p.2 i)))
                (μ₁.prod μ₂) := by
              have hdom : Integrable (fun p : ℝ × (Fin j → ℝ) =>
                  (L ^ (-(d : ℝ)) * ((B * R ^ d) * Mw)) *
                    ∏ i : Fin j, torusGapBound d R B (p.2 i)) (μ₁.prod μ₂) := by
                have h1 : Integrable (fun _ : ℝ => L ^ (-(d : ℝ)) * ((B * R ^ d) * Mw)) μ₁ :=
                  integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
                exact h1.mul_prod (integrableOn_prod_torusGapBound hd hR hB j).1
              refine hdom.mono'
                (aestronglyMeasurable_const.mul
                  (((aestronglyMeasurable_torusBlock hL (box a R) hV j).comp_quasiMeasurePreserving
                    Measure.quasiMeasurePreserving_snd).mul
                    (hmeas_sum.comp_measurable harg).aestronglyMeasurable)) ?_
              have hae : ∀ᵐ p : ℝ × (Fin j → ℝ) ∂(μ₁.prod μ₂),
                  p.1 ∈ Set.Ioo (0 : ℝ) A ∧ p.2 ∈ posOrthant j :=
                ae_prod_restrict_mem measurableSet_Ioo (measurableSet_posOrthant j)
              filter_upwards [hae] with p hp
              have hu_ne : ∀ i : Fin j, (p.2 i).toNNReal ≠ 0 := fun i =>
                (Real.toNNReal_pos.mpr (hp.2 i (Set.mem_univ i))).ne'
              have hsum_nn : 0 ≤ ∑ i : Fin j, p.2 i :=
                Finset.sum_nonneg fun i _ => le_of_lt (hp.2 i (Set.mem_univ i))
              have hA' : (A - p.1) - ∑ i : Fin j, p.2 i ≤ L ^ d := by linarith [hp.1.1]
              have h1 := abs_torusBlock_le hL hR.le hRL hB hVB j hu_ne
              have h1' : |torusBlock d L (box a R) V j (fun i => (p.2 i).toNNReal)| ≤
                  (B * R ^ d) * ∏ i : Fin j, torusGapBound d R B (p.2 i) := by
                refine h1.trans_eq ?_
                congr 1
                refine Finset.prod_congr rfl fun i _ => ?_
                rw [Real.coe_toNNReal (p.2 i) (le_of_lt (hp.2 i (Set.mem_univ i)))]
              have h2 : |torusWeightedSum d L (box a R) V (L ^ d) (k - j)
                  ((A - p.1) - ∑ i : Fin j, p.2 i)| ≤ Mw := by
                unfold torusWeightedSum
                refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
                refine Finset.sum_le_sum fun b _ => ?_
                rw [abs_div, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) b.factorial)]
                exact div_le_div_of_nonneg_right
                  (abs_torusWeighted_le hd hL hR hRL hLd_pos hB hVB b b (k - j) hA')
                  (Nat.cast_nonneg b.factorial)
              rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg hL.le _)]
              exact (mul_le_mul_of_nonneg_left
                (mul_le_mul h1' h2 (abs_nonneg _)
                  (mul_nonneg (by positivity) (Finset.prod_nonneg fun i _ =>
                    torusGapBound_nonneg hR.le hB (le_of_lt (hp.2 i (Set.mem_univ i))))))
                (Real.rpow_nonneg hL.le _)).trans_eq (by ring)
            have hpull := hprod_int.integral_prod_left
            refine hpull.congr (Eventually.of_forall fun s => ?_)
            exact integral_const_mul _ _
          exact integral_finsetSum (Finset.range (k + 1)) hint_s

/-! ### Section 5: Convergence of `(k! : ℝ) * torusOrdered d L (box a R) V k (L ^ d)` to `chainMoment` -/

/-- Convergence of the exact uncentered periodic `k`-time ordered moment
`(k! : ℝ) * torusOrdered d L (box a R) V k (L ^ d)` to `chainMoment (realChain (boxTestENN (box a R) V)) k`
as `L → ∞` (the auxiliary estimates Eq. (3) → Eq. (4)). -/
theorem tendsto_torusOrdered {d : ℕ} (hd : 3 ≤ d) {a : Vec d} {R B : ℝ}
    (hR : 0 < R) (hB : 0 ≤ B) {V : Vec d → ℝ} (hV : Measurable V)
    (hV_nn : ∀ x ∈ box a R, 0 ≤ V x) (hV_le : ∀ x ∈ box a R, V x ≤ B) (k : ℕ) :
    Tendsto (fun L : ℝ => (k.factorial : ℝ) * torusOrdered d L (box a R) V k (L ^ d)) atTop
      (𝓝 (chainMoment (realChain (boxTestENN (box a R) V)) k)) := by
  have hd_pos : 0 < d := by omega
  have hT : Tendsto (fun L : ℝ => L ^ d) atTop atTop := tendsto_pow_atTop hd_pos.ne'
  have hlim := tendsto_torusMomentExpansion hd hR hB hV hV_nn hV_le hT k
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_ge_atTop R] with L hL hRL
  rw [torusOrdered_eq_torusWeightedSum hd hL hR hRL hB hV hV_nn hV_le k (pow_nonneg hL.le d) le_rfl]
  rfl

end

end SharpTorus
