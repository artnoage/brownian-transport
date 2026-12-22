module

public import Torus.CellMixing
public import Mathlib.Analysis.MeanInequalitiesPow
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Torus.Compat

@[expose] public section

/-! Cancellation of block averages for arbitrary large finite subsets of the
lattice grid.  The proof uses covariance counting for bounded observables,
then convexity (Jensen) and approximation in `L^p` for the tail.

Three routes were considered:
1. Covariance counting for bounded centered approximations plus Jensen for the
   tail (adopted; no geometry of the finite subsets is needed).
2. Hilbert-space density of bounded observables in `L^2` (only gives `p = 2`).
3. A dominated integral proof against the mixing limit (does not control the
   average over an arbitrary large subset uniformly).
-/

namespace SharpTorus
open MeasureTheory ProbabilityTheory Filter OMA.S_arxiv_2307_10325
open scoped ENNReal NNReal Topology BoundedContinuousFunction
noncomputable section

variable {d : ℕ} {R : ProbabilityMeasure (CellSpace d)}

/-- Average of a cell observable over a finite subset of lattice shifts. -/
def blockAverage (g : CellSpace d → ℝ) (S : Finset (Grid d)) :
    CellSpace d → ℝ :=
  fun e => ((S.card : ℝ)⁻¹) * ∑ i ∈ S, g (cellShift i e)

theorem cellShift_neg_cancel_left (i : Grid d) (e : CellSpace d) :
    cellShift (-i) (cellShift i e) = e := by
  rw [cellShift_add, neg_add_cancel, cellShift_zero]

theorem cellShift_neg_cancel_right (i : Grid d) (e : CellSpace d) :
    cellShift i (cellShift (-i) e) = e := by
  rw [cellShift_add, add_neg_cancel, cellShift_zero]

lemma integrable_shift_comp {g : CellSpace d → ℝ} (hgm : Measurable g)
    {B : ℝ} (hgb : ∀ e, |g e| ≤ B) (i : Grid d) :
    Integrable (fun e => g (cellShift i e)) (R : Measure (CellSpace d)) := by
  refine Integrable.of_bound (hgm.comp (continuous_cellShift i).measurable).aestronglyMeasurable B ?_
  filter_upwards with e
  simpa only [Real.norm_eq_abs] using hgb (cellShift i e)

lemma covariance_shift_eq (hs : ShiftInvariant (R : Measure (CellSpace d)))
    {g : CellSpace d → ℝ} (hgm : Measurable g) (i j : Grid d) :
    (∫ e, g (cellShift i e) * g (cellShift j e) ∂(R : Measure (CellSpace d))) =
      ∫ e, g e * g (cellShift (j - i) e) ∂(R : Measure (CellSpace d)) := by
  let μ := (R : Measure (CellSpace d))
  let T : CellSpace d → CellSpace d := cellShift (-i)
  have hT : MeasurePreserving T μ μ := hs (-i)
  let F : CellSpace d → ℝ := fun e => g (cellShift i e) * g (cellShift j e)
  have hFm : Measurable F :=
    (hgm.comp (continuous_cellShift i).measurable).mul
      (hgm.comp (continuous_cellShift j).measurable)
  have hcomp : (∫ e, F e ∂μ) = ∫ e, F (T e) ∂μ := by
    rw [← integral_map (continuous_cellShift (-i)).measurable.aemeasurable hFm.aestronglyMeasurable,
      hT.map_eq]
  rw [hcomp]
  refine integral_congr_ae (Eventually.of_forall fun e => ?_)
  dsimp only [F, T]
  have h1 : cellShift i (cellShift (-i) e) = e := cellShift_neg_cancel_right i e
  have h2 : cellShift j (cellShift (-i) e) = cellShift (j - i) e := by
    rw [cellShift_add, sub_eq_add_neg]
  rw [h1, h2]

lemma covariance_tendsto_cofinite (hmix : CellMixing R)
    {g : CellSpace d → ℝ} (hgm : Measurable g) {B : ℝ} (hB : 0 ≤ B)
    (hgb : ∀ e, |g e| ≤ B)
    (hmean : (∫ e, g e ∂(R : Measure (CellSpace d))) = 0) :
    Tendsto (fun j : Grid d =>
      ∫ e, g e * g (cellShift j e) ∂(R : Measure (CellSpace d))) cofinite (𝓝 0) := by
  have hgi : Integrable g (R : Measure (CellSpace d)) := by
    refine Integrable.of_bound hgm.aestronglyMeasurable B ?_
    filter_upwards with e
    simpa only [Real.norm_eq_abs] using hgb e
  have hcov := hmix g g hgi hgi B hB hgb
  simpa [hmean] using hcov

/-- Sum of a cell observable over a finite set of lattice shifts. -/
def shiftSum (g : CellSpace d → ℝ) (S : Finset (Grid d)) :
    CellSpace d → ℝ :=
  fun e => ∑ i ∈ S, g (cellShift i e)

lemma abs_shiftSum_le {g : CellSpace d → ℝ} {B : ℝ} (hgb : ∀ e, |g e| ≤ B)
    (S : Finset (Grid d)) (e : CellSpace d) :
    |shiftSum g S e| ≤ (S.card : ℝ) * B := by
  unfold shiftSum
  calc
    |∑ i ∈ S, g (cellShift i e)| ≤ ∑ i ∈ S, |g (cellShift i e)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ S, B := Finset.sum_le_sum fun i _ => hgb _
    _ = (S.card : ℝ) * B := by simp [Finset.sum_const, nsmul_eq_mul]

lemma integrable_shift_mul {g : CellSpace d → ℝ} (hgm : Measurable g)
    {B : ℝ} (hgb : ∀ e, |g e| ≤ B) (i j : Grid d) :
    Integrable (fun e => g (cellShift i e) * g (cellShift j e))
      (R : Measure (CellSpace d)) := by
  refine Integrable.of_bound
    (((hgm.comp (continuous_cellShift i).measurable).mul
      (hgm.comp (continuous_cellShift j).measurable)).aestronglyMeasurable)
    (B * B) ?_
  filter_upwards with e
  rw [Real.norm_eq_abs, abs_mul]
  have hB0 : 0 ≤ B := (abs_nonneg (g (cellShift i e))).trans (hgb (cellShift i e))
  exact mul_le_mul (hgb (cellShift i e)) (hgb (cellShift j e)) (abs_nonneg _) hB0

lemma integrable_shiftSum_sq {g : CellSpace d → ℝ} (hgm : Measurable g)
    {B : ℝ} (_hB : 0 ≤ B) (hgb : ∀ e, |g e| ≤ B) (S : Finset (Grid d)) :
    Integrable (fun e => (shiftSum g S e) ^ 2) (R : Measure (CellSpace d)) := by
  have hmeas : Measurable (shiftSum g S) := by
    unfold shiftSum
    exact Finset.measurable_sum S fun i _ =>
      hgm.comp (continuous_cellShift i).measurable
  refine Integrable.of_bound (hmeas.pow_const 2).aestronglyMeasurable
    (((S.card : ℝ) * B) ^ 2) ?_
  filter_upwards with e
  have hle := abs_shiftSum_le hgb S e
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg (shiftSum g S e)) hle 2

lemma integral_shiftSum_sq_eq_sum {g : CellSpace d → ℝ} (hgm : Measurable g) {B : ℝ}
    (hgb : ∀ e, |g e| ≤ B) (S : Finset (Grid d)) :
    (∫ e, (shiftSum g S e) ^ 2 ∂(R : Measure (CellSpace d))) =
      ∑ i ∈ S, ∑ j ∈ S,
        ∫ e, g (cellShift i e) * g (cellShift j e)
          ∂(R : Measure (CellSpace d)) := by
  have hpoint : (fun e => (shiftSum g S e) ^ 2) =
      fun e => ∑ i ∈ S, ∑ j ∈ S, g (cellShift i e) * g (cellShift j e) := by
    funext e
    unfold shiftSum
    rw [sq, Finset.sum_mul_sum]
  rw [hpoint]
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro i hi
    rw [integral_finsetSum]
    intro j hj
    exact integrable_shift_mul hgm hgb i j
  · intro i hi
    exact integrable_finsetSum S fun j hj => integrable_shift_mul hgm hgb i j

lemma abs_integral_shift_mul_le {g : CellSpace d → ℝ} (hgm : Measurable g)
    {B : ℝ} (hB : 0 ≤ B) (hgb : ∀ e, |g e| ≤ B) (i j : Grid d) :
    |∫ e, g (cellShift i e) * g (cellShift j e)
        ∂(R : Measure (CellSpace d))| ≤ B * B := by
  refine abs_integral_le_integral_abs.trans ?_
  have hint := integrable_shift_mul (R := R) hgm hgb i j
  have hmono : (∫ e, |g (cellShift i e) * g (cellShift j e)|
      ∂(R : Measure (CellSpace d))) ≤
      ∫ _e, (B * B : ℝ) ∂(R : Measure (CellSpace d)) := by
    refine integral_mono hint.abs (integrable_const _) fun e => ?_
    rw [abs_mul]
    exact mul_le_mul (hgb _) (hgb _) (abs_nonneg _) hB
  have hconst : (∫ _e, (B * B : ℝ) ∂(R : Measure (CellSpace d))) = B * B := by
    rw [integral_const, probReal_univ, one_smul]
  exact hmono.trans_eq hconst

lemma card_filter_sub_le (S Bad : Finset (Grid d)) (i : Grid d) :
    (S.filter fun j => j - i ∈ Bad).card ≤ Bad.card := by
  let f : Grid d → Grid d := fun j => j - i
  have hinj : Set.InjOn f (↑(S.filter fun j => j - i ∈ Bad)) := by
    intro a ha b hb hab
    dsimp [f] at hab
    ext k
    have hk := congrFun hab k
    change a k - i k = b k - i k at hk
    omega
  have himg : (S.filter fun j => j - i ∈ Bad).image f ⊆ Bad := by
    intro d hd
    rcases Finset.mem_image.mp hd with ⟨j, hj, rfl⟩
    exact (Finset.mem_filter.mp hj).2
  calc
    (S.filter fun j => j - i ∈ Bad).card
        = ((S.filter fun j => j - i ∈ Bad).image f).card :=
          (Finset.card_image_of_injOn hinj).symm
    _ ≤ Bad.card := Finset.card_le_card himg

lemma inner_cov_sum_le (hs : ShiftInvariant (R : Measure (CellSpace d)))
    {g : CellSpace d → ℝ} (hgm : Measurable g) {B δ : ℝ} (hB : 0 ≤ B) (hδ : 0 ≤ δ)
    (hgb : ∀ e, |g e| ≤ B)
    (S Bad : Finset (Grid d)) (i : Grid d)
    (hgood : ∀ q : Grid d, q ∉ Bad →
      |∫ e, g e * g (cellShift q e) ∂(R : Measure (CellSpace d))| ≤ δ) :
    (∑ j ∈ S, ∫ e, g (cellShift i e) * g (cellShift j e)
        ∂(R : Measure (CellSpace d))) ≤
      (Bad.card : ℝ) * (B * B) + (S.card : ℝ) * δ := by
  let C : Grid d → ℝ := fun j =>
    ∫ e, g (cellShift i e) * g (cellShift j e) ∂(R : Measure (CellSpace d))
  have h1 : (∑ j ∈ S, C j) ≤ ∑ j ∈ S, |C j| := by
    refine Finset.sum_le_sum fun j _ => ?_
    exact le_abs_self _
  have hsplit : (∑ j ∈ S, |C j|) =
      (∑ j ∈ S.filter (fun j => j - i ∈ Bad), |C j|) +
        (∑ j ∈ S.filter (fun j => j - i ∉ Bad), |C j|) := by
    rw [Finset.sum_filter_add_sum_filter_not]
  have hbad : (∑ j ∈ S.filter (fun j => j - i ∈ Bad), |C j|) ≤
      (Bad.card : ℝ) * (B * B) := by
    calc
      _ ≤ ∑ _j ∈ S.filter (fun j => j - i ∈ Bad), (B * B) := by
        refine Finset.sum_le_sum fun j _ => ?_
        exact abs_integral_shift_mul_le hgm hB hgb i j
      _ = ((S.filter (fun j => j - i ∈ Bad)).card : ℝ) * (B * B) := by
        simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (Bad.card : ℝ) * (B * B) := by
        have hcard : ((S.filter fun j => j - i ∈ Bad).card : ℝ) ≤ Bad.card := by
          exact_mod_cast card_filter_sub_le S Bad i
        exact mul_le_mul_of_nonneg_right hcard (mul_nonneg hB hB)
  have hgoodsum : (∑ j ∈ S.filter (fun j => j - i ∉ Bad), |C j|) ≤
      (S.card : ℝ) * δ := by
    calc
      _ ≤ ∑ _j ∈ S.filter (fun j => j - i ∉ Bad), δ := by
        refine Finset.sum_le_sum fun j hj => ?_
        have hnot : j - i ∉ Bad := (Finset.mem_filter.mp hj).2
        have hcd := covariance_shift_eq hs hgm i j
        dsimp [C]
        rw [hcd]
        exact hgood (j - i) hnot
      _ = ((S.filter (fun j => j - i ∉ Bad)).card : ℝ) * δ := by
        simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (S.card : ℝ) * δ := by
        have hcardn : ((S.filter (fun j => j - i ∉ Bad)).card : ℝ) ≤ S.card := by
          exact_mod_cast Finset.card_filter_le S _
        exact mul_le_mul_of_nonneg_right hcardn hδ
  calc
    (∑ j ∈ S, C j) ≤ ∑ j ∈ S, |C j| := h1
    _ = (∑ j ∈ S.filter (fun j => j - i ∈ Bad), |C j|) +
          (∑ j ∈ S.filter (fun j => j - i ∉ Bad), |C j|) := hsplit
    _ ≤ _ := add_le_add hbad hgoodsum

lemma shiftSum_sq_integral_le (hs : ShiftInvariant (R : Measure (CellSpace d)))
    {g : CellSpace d → ℝ} (hgm : Measurable g) {B δ : ℝ}
    (hB : 0 ≤ B) (hδ : 0 ≤ δ) (hgb : ∀ e, |g e| ≤ B)
    (S Bad : Finset (Grid d))
    (hgood : ∀ q : Grid d, q ∉ Bad →
      |∫ e, g e * g (cellShift q e) ∂(R : Measure (CellSpace d))| ≤ δ) :
    (∫ e, (shiftSum g S e) ^ 2 ∂(R : Measure (CellSpace d))) ≤
      (S.card : ℝ) * ((Bad.card : ℝ) * (B * B) + (S.card : ℝ) * δ) := by
  rw [integral_shiftSum_sq_eq_sum hgm hgb S]
  calc
    (∑ i ∈ S, ∑ j ∈ S,
        ∫ e, g (cellShift i e) * g (cellShift j e)
          ∂(R : Measure (CellSpace d)))
        ≤ ∑ _i ∈ S, ((Bad.card : ℝ) * (B * B) + (S.card : ℝ) * δ) := by
      refine Finset.sum_le_sum fun i _ => ?_
      exact inner_cov_sum_le hs hgm hB hδ hgb S Bad i hgood
    _ = (S.card : ℝ) * ((Bad.card : ℝ) * (B * B) + (S.card : ℝ) * δ) := by
      simp only [Finset.sum_const, nsmul_eq_mul]

lemma blockAverage_sq_integral_eq {g : CellSpace d → ℝ} (_hgm : Measurable g)
    {B : ℝ} (_hB : 0 ≤ B) (_hgb : ∀ e, |g e| ≤ B) (S : Finset (Grid d)) :
    (∫ e, (blockAverage g S e) ^ 2 ∂(R : Measure (CellSpace d))) =
      ((S.card : ℝ)⁻¹) ^ 2 *
        ∫ e, (shiftSum g S e) ^ 2 ∂(R : Measure (CellSpace d)) := by
  have hfun : (fun e => (blockAverage g S e) ^ 2) =
      fun e => ((S.card : ℝ)⁻¹) ^ 2 * (shiftSum g S e) ^ 2 := by
    funext e
    unfold blockAverage shiftSum
    ring_nf
  rw [hfun, integral_const_mul]

lemma blockAverage_sq_integral_le (hs : ShiftInvariant (R : Measure (CellSpace d)))
    {g : CellSpace d → ℝ} (hgm : Measurable g) {B δ : ℝ}
    (hB : 0 ≤ B) (hδ : 0 ≤ δ) (hgb : ∀ e, |g e| ≤ B)
    (S Bad : Finset (Grid d)) (hS : S.card ≠ 0)
    (hgood : ∀ q : Grid d, q ∉ Bad →
      |∫ e, g e * g (cellShift q e) ∂(R : Measure (CellSpace d))| ≤ δ) :
    (∫ e, (blockAverage g S e) ^ 2 ∂(R : Measure (CellSpace d))) ≤
      (Bad.card : ℝ) * (B * B) / (S.card : ℝ) + δ := by
  rw [blockAverage_sq_integral_eq hgm hB hgb S]
  have hkpos : 0 < (S.card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hS)
  have hle := shiftSum_sq_integral_le hs hgm hB hδ hgb S Bad hgood
  have hmul := mul_le_mul_of_nonneg_left hle (sq_nonneg ((S.card : ℝ)⁻¹))
  have hsimp : ((S.card : ℝ)⁻¹) ^ 2 *
      ((S.card : ℝ) * ((Bad.card : ℝ) * (B * B) + (S.card : ℝ) * δ)) =
      (Bad.card : ℝ) * (B * B) / (S.card : ℝ) + δ := by
    field_simp [ne_of_gt hkpos]
  exact hmul.trans_eq hsimp

lemma bounded_block_second_moment_tendsto (hmix : CellMixing R)
    (hs : ShiftInvariant (R : Measure (CellSpace d)))
    {g : CellSpace d → ℝ} (hgm : Measurable g) {B : ℝ} (hB : 0 ≤ B)
    (hgb : ∀ e, |g e| ≤ B)
    (hmean : (∫ e, g e ∂(R : Measure (CellSpace d))) = 0)
    (S : ℕ → Finset (Grid d))
    (hcard : Tendsto (fun n => (S n).card) atTop atTop) :
    Tendsto (fun n => ∫ e, (blockAverage g (S n) e) ^ 2
      ∂(R : Measure (CellSpace d))) atTop (𝓝 0) := by
  let μ := (R : Measure (CellSpace d))
  let corr : Grid d → ℝ := fun q => ∫ e, g e * g (cellShift q e) ∂μ
  have hcov : Tendsto corr cofinite (𝓝 0) :=
    covariance_tendsto_cofinite hmix hgm hB hgb hmean
  rw [Metric.tendsto_nhds]
  intro ε hε
  let δ : ℝ := ε / 3
  have hδpos : 0 < δ := by positivity
  have hδnonneg : 0 ≤ δ := hδpos.le
  have hevcov : ∀ᶠ q in cofinite, dist (corr q) 0 < δ :=
    Metric.tendsto_nhds.mp hcov δ hδpos
  have hfin : {q : Grid d | ¬ dist (corr q) 0 < δ}.Finite :=
    Filter.eventually_cofinite.mp hevcov
  let Bad : Finset (Grid d) := insert 0 hfin.toFinset
  have hgood_lt : ∀ q : Grid d, q ∉ Bad → dist (corr q) 0 < δ := by
    intro q hq
    by_contra hnot
    have hmem : q ∈ hfin.toFinset := hfin.mem_toFinset.mpr hnot
    exact hq (Finset.mem_insert_of_mem hmem)
  have hgood : ∀ q : Grid d, q ∉ Bad → |corr q| ≤ δ := by
    intro q hq
    have h := hgood_lt q hq
    rw [Real.dist_eq, sub_zero] at h
    exact h.le
  let C : ℝ := (Bad.card : ℝ) * (B * B)
  have hC_nonneg : 0 ≤ C := mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hB hB)
  obtain ⟨N, hN⟩ := exists_nat_gt (C / δ)
  have hNpos : 0 < (N : ℝ) := lt_of_le_of_lt (div_nonneg hC_nonneg hδnonneg) hN
  have hcard_ge : ∀ᶠ n in atTop, N + 1 ≤ (S n).card :=
    hcard.eventually_ge_atTop (N + 1)
  filter_upwards [hcard_ge] with n hn
  have hk_gt_N : N < (S n).card := Nat.lt_of_succ_le hn
  have hkpos_nat : 0 < (S n).card := lt_of_le_of_lt (Nat.zero_le N) hk_gt_N
  have hkpos : 0 < ((S n).card : ℝ) := Nat.cast_pos.mpr hkpos_nat
  have hk_gt : (N : ℝ) < ((S n).card : ℝ) := by exact_mod_cast hk_gt_N
  have hdiv_le : C / ((S n).card : ℝ) ≤ C / (N : ℝ) :=
    div_le_div_of_nonneg_left hC_nonneg hNpos hk_gt.le
  have hCdivN_lt : C / (N : ℝ) < δ := by
    have hNdiv : C < (N : ℝ) * δ := by
      have := (div_lt_iff₀ hδpos).mp hN
      linarith
    rw [div_lt_iff₀ hNpos]
    linarith
  have hdiv_lt : C / ((S n).card : ℝ) < δ := lt_of_le_of_lt hdiv_le hCdivN_lt
  have hbound : (Bad.card : ℝ) * (B * B) / ((S n).card : ℝ) + δ < ε := by
    have h := hdiv_lt
    dsimp [C] at h
    have hδδ : δ + δ < ε := by dsimp [δ]; linarith
    linarith
  have hle := blockAverage_sq_integral_le hs hgm hB hδnonneg hgb (S n) Bad
    (Nat.ne_of_gt hkpos_nat) hgood
  have hdist : dist (∫ e, (blockAverage g (S n) e) ^ 2 ∂μ) 0 =
      ∫ e, (blockAverage g (S n) e) ^ 2 ∂μ := by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg
      (integral_nonneg fun e => sq_nonneg _)]
  rw [hdist]
  exact lt_of_le_of_lt hle hbound

lemma abs_blockAverage_le {g : CellSpace d → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hgb : ∀ e, |g e| ≤ B) (S : Finset (Grid d)) (e : CellSpace d) :
    |blockAverage g S e| ≤ B := by
  unfold blockAverage
  by_cases hS : S.card = 0
  · have hS0 : S = ∅ := Finset.card_eq_zero.mp hS
    simp [hS0, hB]
  · have hkpos : 0 < (S.card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hS)
    have hinv : 0 ≤ ((S.card : ℝ)⁻¹) := inv_nonneg.mpr hkpos.le
    have hsum := abs_shiftSum_le hgb S e
    calc
      |((S.card : ℝ)⁻¹) * ∑ i ∈ S, g (cellShift i e)|
          = ((S.card : ℝ)⁻¹) * |∑ i ∈ S, g (cellShift i e)| := by
        rw [abs_mul, abs_of_nonneg hinv]
      _ ≤ ((S.card : ℝ)⁻¹) * ((S.card : ℝ) * B) :=
        mul_le_mul_of_nonneg_left hsum hinv
      _ = B := by field_simp [ne_of_gt hkpos]

lemma abs_blockAverage_rpow_le {h : CellSpace d → ℝ} {p : ℝ} (hp : 1 ≤ p)
    (S : Finset (Grid d)) (e : CellSpace d) :
    |blockAverage h S e| ^ p ≤
      ((S.card : ℝ)⁻¹) * ∑ i ∈ S, |h (cellShift i e)| ^ p := by
  unfold blockAverage
  by_cases hS : S.card = 0
  · have hS0 : S = ∅ := Finset.card_eq_zero.mp hS
    have hpne : p ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one hp)
    simp [hS0, Real.zero_rpow hpne]
  · have hkpos : 0 < (S.card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hS)
    have hinv : 0 ≤ ((S.card : ℝ)⁻¹) := inv_nonneg.mpr hkpos.le
    have hw' : (∑ _i ∈ S, ((S.card : ℝ)⁻¹)) = 1 := by
      simp only [Finset.sum_const, nsmul_eq_mul]
      field_simp [ne_of_gt hkpos]
    have hz : ∀ i ∈ S, 0 ≤ |h (cellShift i e)| := fun _ _ => abs_nonneg _
    have hstep1 : |((S.card : ℝ)⁻¹) * ∑ i ∈ S, h (cellShift i e)| ≤
        ∑ i ∈ S, ((S.card : ℝ)⁻¹) * |h (cellShift i e)| := by
      rw [abs_mul, abs_of_nonneg hinv]
      calc
        ((S.card : ℝ)⁻¹) * |∑ i ∈ S, h (cellShift i e)|
            ≤ ((S.card : ℝ)⁻¹) * ∑ i ∈ S, |h (cellShift i e)| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hinv
        _ = ∑ i ∈ S, ((S.card : ℝ)⁻¹) * |h (cellShift i e)| := by
          rw [Finset.mul_sum]
    calc
      |((S.card : ℝ)⁻¹) * ∑ i ∈ S, h (cellShift i e)| ^ p
          ≤ (∑ i ∈ S, ((S.card : ℝ)⁻¹) * |h (cellShift i e)|) ^ p :=
        Real.rpow_le_rpow (abs_nonneg _) hstep1 (by linarith)
      _ ≤ ∑ i ∈ S, ((S.card : ℝ)⁻¹) * |h (cellShift i e)| ^ p :=
        Real.rpow_arith_mean_le_arith_mean_rpow S
          (fun _ => ((S.card : ℝ)⁻¹)) (fun i => |h (cellShift i e)|)
          (fun _ _ => hinv) hw' hz hp
      _ = ((S.card : ℝ)⁻¹) * ∑ i ∈ S, |h (cellShift i e)| ^ p := by
        rw [Finset.mul_sum]


lemma integral_comp_cellShift (hs : ShiftInvariant (R : Measure (CellSpace d)))
    {F : CellSpace d → ℝ} (hF : Measurable F) (i : Grid d) :
    (∫ e, F (cellShift i e) ∂(R : Measure (CellSpace d))) =
      ∫ e, F e ∂(R : Measure (CellSpace d)) := by
  rw [← integral_map (continuous_cellShift i).measurable.aemeasurable
    hF.aestronglyMeasurable, (hs i).map_eq]

lemma blockAverage_rpow_integral_le (hs : ShiftInvariant (R : Measure (CellSpace d)))
    {h : CellSpace d → ℝ} (hhm : Measurable h) {p : ℝ} (hp : 1 ≤ p)
    (hint : Integrable (fun e => |h e| ^ p) (R : Measure (CellSpace d)))
    (S : Finset (Grid d)) (hS : S.card ≠ 0) :
    (∫ e, |blockAverage h S e| ^ p ∂(R : Measure (CellSpace d))) ≤
      ∫ e, |h e| ^ p ∂(R : Measure (CellSpace d)) := by
  let μ := (R : Measure (CellSpace d))
  have hkpos : 0 < (S.card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hS)
  have hp0 : 0 ≤ p := le_trans zero_le_one hp
  have hmeas_p : Measurable (fun e : CellSpace d => |h e| ^ p) :=
    (Real.continuous_rpow_const hp0).measurable.comp hhm.abs
  have hmeas_avg : Measurable (fun e : CellSpace d => |blockAverage h S e| ^ p) := by
    have havgm : Measurable (blockAverage h S) := by
      unfold blockAverage
      exact measurable_const.mul (Finset.measurable_sum S fun i _ =>
        hhm.comp (continuous_cellShift i).measurable)
    exact (Real.continuous_rpow_const hp0).measurable.comp havgm.abs
  have hshift_int : ∀ i ∈ S,
      Integrable (fun e => |h (cellShift i e)| ^ p) μ := by
    intro i _
    have h := (hs i).integrable_comp_of_integrable hint
    simpa [Function.comp_def] using h
  have hsum_int : Integrable (fun e =>
      ((S.card : ℝ)⁻¹) * ∑ i ∈ S, |h (cellShift i e)| ^ p) μ := by
    refine Integrable.const_mul ?_ _
    exact integrable_finsetSum S fun i hi => hshift_int i hi
  have hpoint := abs_blockAverage_rpow_le (h := h) hp S
  have hint_left : Integrable (fun e => |blockAverage h S e| ^ p) μ := by
    refine Integrable.mono' hsum_int hmeas_avg.aestronglyMeasurable ?_
    filter_upwards with e
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    exact hpoint e
  have hmono : (∫ e, |blockAverage h S e| ^ p ∂μ) ≤
      ∫ e, ((S.card : ℝ)⁻¹) * ∑ i ∈ S, |h (cellShift i e)| ^ p ∂μ := by
    refine integral_mono hint_left hsum_int fun e => hpoint e
  have hcalc : (∫ e, ((S.card : ℝ)⁻¹) * ∑ i ∈ S, |h (cellShift i e)| ^ p ∂μ)
      = ∫ e, |h e| ^ p ∂μ := by
    rw [integral_const_mul]
    have hsum_eq : (∫ e, ∑ i ∈ S, |h (cellShift i e)| ^ p ∂μ) =
        ∑ i ∈ S, ∫ e, |h (cellShift i e)| ^ p ∂μ := by
      rw [integral_finsetSum S]
      exact fun i hi => hshift_int i hi
    rw [hsum_eq]
    have hshift_eq : ∀ i ∈ S, (∫ e, |h (cellShift i e)| ^ p ∂μ) =
        ∫ e, |h e| ^ p ∂μ := by
      intro i _
      exact integral_comp_cellShift hs hmeas_p i
    rw [Finset.sum_congr rfl (fun i hi => hshift_eq i hi)]
    rw [Finset.sum_const, nsmul_eq_mul]
    field_simp [ne_of_gt hkpos]
  exact hmono.trans_eq hcalc

lemma measurable_blockAverage {g : CellSpace d → ℝ} (hgm : Measurable g)
    (S : Finset (Grid d)) : Measurable (blockAverage g S) := by
  unfold blockAverage
  exact measurable_const.mul (Finset.measurable_sum S fun i _ =>
    hgm.comp (continuous_cellShift i).measurable)

lemma integrable_abs_blockAverage_rpow {g : CellSpace d → ℝ} (hgm : Measurable g)
    {B : ℝ} (hB : 0 ≤ B) (hgb : ∀ e, |g e| ≤ B)
    {p : ℝ} (hp : 0 ≤ p) (S : Finset (Grid d)) :
    Integrable (fun e => |blockAverage g S e| ^ p)
      (R : Measure (CellSpace d)) := by
  refine Integrable.of_bound
    ((Real.continuous_rpow_const hp).measurable.comp
      (measurable_blockAverage hgm S).abs).aestronglyMeasurable (B ^ p) ?_
  filter_upwards with e
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
  exact Real.rpow_le_rpow (abs_nonneg _) (abs_blockAverage_le hB hgb S e) hp

lemma integrable_blockAverage_sq {g : CellSpace d → ℝ} (hgm : Measurable g)
    {B : ℝ} (hB : 0 ≤ B) (hgb : ∀ e, |g e| ≤ B) (S : Finset (Grid d)) :
    Integrable (fun e => (blockAverage g S e) ^ 2)
      (R : Measure (CellSpace d)) := by
  refine Integrable.of_bound ((measurable_blockAverage hgm S).pow_const 2).aestronglyMeasurable
    (B ^ 2) ?_
  filter_upwards with e
  have hle := abs_blockAverage_le (hB := hB) hgb S e
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg (blockAverage g S e)) hle 2

lemma abs_rpow_le_delta {p δ x : ℝ} (hp1 : 1 ≤ p) (hp2 : p ≤ 2) (hδ : 0 < δ) :
    |x| ^ p ≤ δ ^ p + δ ^ (p - 2) * x ^ 2 := by
  by_cases hx : |x| ≤ δ
  · have hpow : |x| ^ p ≤ δ ^ p := Real.rpow_le_rpow (abs_nonneg x) hx (by linarith)
    have hnonneg : 0 ≤ δ ^ (p - 2) * x ^ 2 :=
      mul_nonneg (Real.rpow_nonneg hδ.le _) (sq_nonneg _)
    linarith
  · have hxlt : δ < |x| := lt_of_not_ge hx
    have hxpos : 0 < |x| := lt_trans hδ hxlt
    have hpowle : |x| ^ (p - 2) ≤ δ ^ (p - 2) :=
      Real.rpow_le_rpow_of_nonpos hδ hxlt.le (by linarith)
    have hsplit : |x| ^ p = |x| ^ 2 * |x| ^ (p - 2) := by
      conv_lhs => rw [show p = 2 + (p - 2) by ring]
      rw [Real.rpow_add hxpos]
      simp
    have hx2 : x ^ 2 = |x| ^ 2 := by rw [sq_abs]
    have hmul : |x| ^ 2 * |x| ^ (p - 2) ≤ x ^ 2 * δ ^ (p - 2) := by
      rw [hx2]
      exact mul_le_mul_of_nonneg_left hpowle (sq_nonneg _)
    have hnonneg : 0 ≤ δ ^ p := Real.rpow_nonneg hδ.le _
    have hcomm : x ^ 2 * δ ^ (p - 2) = δ ^ (p - 2) * x ^ 2 := by ring
    have hmain : |x| ^ p ≤ δ ^ (p - 2) * x ^ 2 := by
      rw [hsplit]
      exact hmul.trans_eq hcomm
    linarith

lemma abs_rpow_le_const_mul_sq {p B x : ℝ} (hp : 2 ≤ p) (_hB : 0 ≤ B)
    (hx : |x| ≤ B) :
    |x| ^ p ≤ B ^ (p - 2) * x ^ 2 := by
  by_cases hxpos : 0 < |x|
  · have hpowle : |x| ^ (p - 2) ≤ B ^ (p - 2) :=
      Real.rpow_le_rpow (abs_nonneg x) hx (by linarith)
    have hsplit : |x| ^ p = |x| ^ 2 * |x| ^ (p - 2) := by
      conv_lhs => rw [show p = 2 + (p - 2) by ring]
      rw [Real.rpow_add hxpos]
      simp
    have hx2 : x ^ 2 = |x| ^ 2 := by rw [sq_abs]
    have hmul : |x| ^ 2 * |x| ^ (p - 2) ≤ x ^ 2 * B ^ (p - 2) := by
      rw [hx2]
      exact mul_le_mul_of_nonneg_left hpowle (sq_nonneg _)
    have hcomm : x ^ 2 * B ^ (p - 2) = B ^ (p - 2) * x ^ 2 := by ring
    rw [hsplit]
    exact hmul.trans_eq hcomm
  · have hx0 : |x| = 0 := by
      have : ¬ 0 < |x| := hxpos
      exact le_antisymm (le_of_not_gt hxpos) (abs_nonneg x)
    have hxzero : x = 0 := abs_eq_zero.mp hx0
    have hpne : p ≠ 0 := by linarith
    rw [hxzero]
    simp [abs_zero, Real.zero_rpow hpne]

lemma bounded_block_p_tendsto (hmix : CellMixing R)
    (hs : ShiftInvariant (R : Measure (CellSpace d)))
    {g : CellSpace d → ℝ} (hgm : Measurable g) {B : ℝ} (hB : 0 ≤ B)
    (hgb : ∀ e, |g e| ≤ B)
    (hmean : (∫ e, g e ∂(R : Measure (CellSpace d))) = 0)
    {p : ℝ} (hp : 1 ≤ p)
    (S : ℕ → Finset (Grid d))
    (hcard : Tendsto (fun n => (S n).card) atTop atTop) :
    Tendsto (fun n => ∫ e, |blockAverage g (S n) e| ^ p
      ∂(R : Measure (CellSpace d))) atTop (𝓝 0) := by
  let μ := (R : Measure (CellSpace d))
  have hp0 : 0 ≤ p := le_trans zero_le_one hp
  by_cases hp2eq : p = 2
  · subst p
    have h2 := bounded_block_second_moment_tendsto hmix hs hgm hB hgb hmean S hcard
    have hEq : ∀ n, (∫ e, |blockAverage g (S n) e| ^ (2 : ℝ) ∂μ) =
        ∫ e, (blockAverage g (S n) e) ^ 2 ∂μ := by
      intro n
      refine integral_congr_ae (μ := μ) ?_
      filter_upwards with e
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      exact sq_abs _
    refine h2.congr' ?_
    filter_upwards with n
    exact (hEq n).symm
  · by_cases hp_lt : p < 2
    · -- 1 ≤ p < 2: split the pointwise bound at a small delta.
      rw [Metric.tendsto_nhds]
      intro ε hε
      let δ : ℝ := min 1 (ε / 2)
      have hδpos : 0 < δ := lt_min zero_lt_one (by positivity)
      have hδ1 : δ ≤ 1 := min_le_left _ _
      have hδle : δ ≤ ε / 2 := min_le_right _ _
      have hδp : δ ^ p < ε := by
        have hle : δ ^ p ≤ δ := by
          have := Real.rpow_le_rpow_of_exponent_ge hδpos hδ1 (show (1 : ℝ) ≤ p from hp)
          simpa using this
        linarith
      have hM := bounded_block_second_moment_tendsto hmix hs hgm hB hgb hmean S hcard
      let c : ℝ := δ ^ (p - 2)
      have hc_nonneg : 0 ≤ c := Real.rpow_nonneg hδpos.le _
      have hcM : Tendsto (fun n => c * ∫ e, (blockAverage g (S n) e) ^ 2 ∂μ)
          atTop (𝓝 0) := by
        have h := hM.const_mul c
        simpa [c] using h
      have hev := Metric.tendsto_nhds.mp hcM (ε - δ ^ p) (by linarith)
      filter_upwards [hev] with n hn
      have hM_nonneg : 0 ≤ ∫ e, (blockAverage g (S n) e) ^ 2 ∂μ :=
        integral_nonneg fun e => sq_nonneg _
      have hdistM : dist (c * ∫ e, (blockAverage g (S n) e) ^ 2 ∂μ) 0 =
          c * ∫ e, (blockAverage g (S n) e) ^ 2 ∂μ := by
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg hc_nonneg hM_nonneg)]
      rw [hdistM] at hn
      have hpt : ∀ e, |blockAverage g (S n) e| ^ p ≤
          δ ^ p + δ ^ (p - 2) * (blockAverage g (S n) e) ^ 2 :=
        fun e => abs_rpow_le_delta hp hp_lt.le hδpos
      have hint_left := integrable_abs_blockAverage_rpow (R := R) hgm hB hgb hp0 (S n)
      have hint_sq := integrable_blockAverage_sq (R := R) hgm hB hgb (S n)
      have hint_rhs : Integrable (fun e =>
          δ ^ p + δ ^ (p - 2) * (blockAverage g (S n) e) ^ 2) μ :=
        (integrable_const _).add (hint_sq.const_mul _)
      have hmono := integral_mono hint_left hint_rhs hpt
      have hrhs : (∫ e, (δ ^ p + δ ^ (p - 2) *
          (blockAverage g (S n) e) ^ 2) ∂μ) =
          δ ^ p + δ ^ (p - 2) * ∫ e, (blockAverage g (S n) e) ^ 2 ∂μ := by
        rw [integral_add (integrable_const _) (hint_sq.const_mul _),
          integral_const, probReal_univ, one_smul, integral_const_mul]
      have hbound : (∫ e, |blockAverage g (S n) e| ^ p ∂μ) < ε := by
        refine hmono.trans_eq hrhs |>.trans_lt ?_
        linarith
      have hdist : dist (∫ e, |blockAverage g (S n) e| ^ p ∂μ) 0 =
          ∫ e, |blockAverage g (S n) e| ^ p ∂μ := by
        rw [Real.dist_eq, sub_zero, abs_of_nonneg
          (integral_nonneg fun e => Real.rpow_nonneg (abs_nonneg _) _)]
      rw [hdist]
      exact hbound
    · -- 2 < p: use the L² bound and boundedness of the average.
      have hp_gt : 2 < p := lt_of_le_of_ne (le_of_not_gt hp_lt) (Ne.symm hp2eq)
      have h2 := bounded_block_second_moment_tendsto hmix hs hgm hB hgb hmean S hcard
      have hupper : Tendsto (fun n =>
          B ^ (p - 2) * ∫ e, (blockAverage g (S n) e) ^ 2 ∂μ)
          atTop (𝓝 0) := by
        have h := h2.const_mul (B ^ (p - 2))
        simpa using h
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
        (g := fun _ : ℕ => (0 : ℝ))
        (h := fun n => B ^ (p - 2) * ∫ e, (blockAverage g (S n) e) ^ 2 ∂μ)
        tendsto_const_nhds hupper ?_ ?_
      · filter_upwards with n
        exact integral_nonneg fun e => Real.rpow_nonneg (abs_nonneg _) _
      · filter_upwards with n
        have hint_left := integrable_abs_blockAverage_rpow (R := R) hgm hB hgb hp0 (S n)
        have hint_sq := integrable_blockAverage_sq (R := R) hgm hB hgb (S n)
        have hmono := integral_mono hint_left (hint_sq.const_mul (B ^ (p - 2)))
          (fun e => abs_rpow_le_const_mul_sq hp_gt.le hB
            (abs_blockAverage_le hB hgb (S n) e))
        calc
          (∫ e, |blockAverage g (S n) e| ^ p ∂μ)
              ≤ ∫ e, B ^ (p - 2) * (blockAverage g (S n) e) ^ 2 ∂μ := hmono
          _ = B ^ (p - 2) * ∫ e, (blockAverage g (S n) e) ^ 2 ∂μ := by
            rw [integral_const_mul]

lemma blockAverage_add (a b : CellSpace d → ℝ) (S : Finset (Grid d)) (e : CellSpace d) :
    blockAverage (fun x => a x + b x) S e =
      blockAverage a S e + blockAverage b S e := by
  unfold blockAverage
  rw [← mul_add, ← Finset.sum_add_distrib]

lemma blockAverage_sub (a b : CellSpace d → ℝ) (S : Finset (Grid d)) (e : CellSpace d) :
    blockAverage (fun x => a x - b x) S e =
      blockAverage a S e - blockAverage b S e := by
  unfold blockAverage
  rw [← mul_sub, ← Finset.sum_sub_distrib]

lemma integrable_abs_blockAverage_rpow_of_integrable
    (hs : ShiftInvariant (R : Measure (CellSpace d)))
    {h : CellSpace d → ℝ} (hhm : Measurable h) {p : ℝ} (hp : 1 ≤ p)
    (hint : Integrable (fun e => |h e| ^ p) (R : Measure (CellSpace d)))
    (S : Finset (Grid d)) (hS : S.card ≠ 0) :
    Integrable (fun e => |blockAverage h S e| ^ p)
      (R : Measure (CellSpace d)) := by
  let μ := (R : Measure (CellSpace d))
  have hp0 : 0 ≤ p := le_trans zero_le_one hp
  have hkpos : 0 < (S.card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hS)
  have hmeas_avg : Measurable (fun e : CellSpace d => |blockAverage h S e| ^ p) := by
    exact (Real.continuous_rpow_const hp0).measurable.comp
      (measurable_blockAverage hhm S).abs
  have hmeas_p : Measurable (fun e : CellSpace d => |h e| ^ p) :=
    (Real.continuous_rpow_const hp0).measurable.comp hhm.abs
  have hshift_int : ∀ i ∈ S,
      Integrable (fun e => |h (cellShift i e)| ^ p) μ := by
    intro i _
    have h := (hs i).integrable_comp_of_integrable hint
    simpa [Function.comp_def] using h
  have hsum_int : Integrable (fun e =>
      ((S.card : ℝ)⁻¹) * ∑ i ∈ S, |h (cellShift i e)| ^ p) μ := by
    refine Integrable.const_mul ?_ _
    exact integrable_finsetSum S fun i hi => hshift_int i hi
  refine Integrable.mono' hsum_int hmeas_avg.aestronglyMeasurable ?_
  filter_upwards with e
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
  exact abs_blockAverage_rpow_le (h := h) hp S e

lemma integral_abs_le_rpow_integral {p : ℝ} (hp : 1 ≤ p)
    {h : CellSpace d → ℝ} (hhm : Measurable h)
    (hint : Integrable (fun e => |h e| ^ p) (R : Measure (CellSpace d))) :
    (∫ e, |h e| ∂(R : Measure (CellSpace d))) ≤
      (∫ e, |h e| ^ p ∂(R : Measure (CellSpace d))) ^ (1 / p) := by
  let μ := (R : Measure (CellSpace d))
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
  by_cases hp_eq : p = 1
  · subst p
    simp
  · have hpgt : 1 < p := lt_of_le_of_ne hp (Ne.symm hp_eq)
    let q : ℝ := Real.conjExponent p
    have hpq : p.HolderConjugate q := Real.HolderConjugate.conjExponent hpgt
    have hfmeas : Measurable (fun e : CellSpace d => |h e|) := hhm.abs
    have hf_mem : MemLp (fun e : CellSpace d => |h e|) (ENNReal.ofReal p) μ := by
      refine (integrable_norm_rpow_iff hfmeas.aestronglyMeasurable ?_ ENNReal.ofReal_ne_top).mp ?_
      · simp [ENNReal.ofReal_eq_zero, not_le.mpr hp_pos]
      · simpa [ENNReal.toReal_ofReal hp_pos.le, Real.norm_eq_abs, abs_abs] using hint
    have hg_mem : MemLp (fun _ : CellSpace d => (1 : ℝ)) (ENNReal.ofReal q) μ :=
      memLp_const 1
    have hH := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μ) hpq
      (Eventually.of_forall fun e => abs_nonneg (h e))
      (Eventually.of_forall fun _ => zero_le_one) hf_mem hg_mem
    have hleft : (∫ e, |h e| * 1 ∂μ) = ∫ e, |h e| ∂μ := by simp
    have hright : (∫ e, (fun _ : CellSpace d => (1 : ℝ)) e ^ q ∂μ) = 1 := by
      simp [integral_const, probReal_univ, Real.one_rpow]
    rw [hleft, hright, Real.one_rpow, mul_one] at hH
    exact hH

lemma abs_add_rpow_le {p : ℝ} (hp : 1 ≤ p) (a b : ℝ) :
    |a + b| ^ p ≤ (2 : ℝ) ^ (p - 1) * (|a| ^ p + |b| ^ p) := by
  have h1 : |a + b| ≤ |a| + |b| := abs_add_le a b
  have h2 : |a + b| ^ p ≤ (|a| + |b|) ^ p :=
    Real.rpow_le_rpow (abs_nonneg _) h1 (by linarith)
  have h3 := NNReal.rpow_add_le_mul_rpow_add_rpow (Real.toNNReal |a|)
    (Real.toNNReal |b|) hp
  have h4 : (|a| + |b|) ^ p ≤
      (2 : ℝ) ^ (p - 1) * (|a| ^ p + |b| ^ p) := by
    have h := NNReal.coe_le_coe.mpr h3
    simpa [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_rpow,
      Real.coe_toNNReal |a| (abs_nonneg a), Real.coe_toNNReal |b| (abs_nonneg b)] using h
  exact h2.trans h4

/-- Block-average cancellation for arbitrary finite subsets of the lattice grid
with cardinality tending to infinity. -/
theorem blockCancel (hmix : CellMixing R)
    (hs : ShiftInvariant (R : Measure (CellSpace d)))
    {p : ℝ} (hp : 1 ≤ p) {f : CellSpace d → ℝ} (hfmeas : Measurable f)
    (hfint : Integrable (fun e => |f e| ^ p) (R : Measure (CellSpace d)))
    (hmean : (∫ e, f e ∂(R : Measure (CellSpace d))) = 0)
    (S : ℕ → Finset (Grid d))
    (hcard : Tendsto (fun n => (S n).card) atTop atTop) :
    Tendsto (fun n => ∫ e, |blockAverage f (S n) e| ^ p
      ∂(R : Measure (CellSpace d))) atTop (𝓝 0) := by
  let μ := (R : Measure (CellSpace d))
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hp0 : 0 ≤ p := hp_pos.le
  have hf_norm : Integrable (fun e => ‖f e‖ ^ p) μ := by
    simpa [Real.norm_eq_abs] using hfint
  have hf_memLp : MemLp f (ENNReal.ofReal p) μ := by
    refine (integrable_norm_rpow_iff hfmeas.aestronglyMeasurable ?_ ENNReal.ofReal_ne_top).mp ?_
    · simp [ENNReal.ofReal_eq_zero, not_le.mpr hp_pos]
    · simpa [ENNReal.toReal_ofReal hp0] using hf_norm
  have hf_mem1 : MemLp f 1 μ := by
    refine hf_memLp.mono_exponent ?_
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hp
  have hf_int : Integrable f μ := memLp_one_iff_integrable.mp hf_mem1
  rw [Metric.tendsto_nhds]
  intro ε hε
  let Cpow : ℝ := (2 : ℝ) ^ (p - 1)
  have hCpow_pos : 0 < Cpow := Real.rpow_pos_of_pos (by norm_num) _
  have hCpow_nonneg : 0 ≤ Cpow := hCpow_pos.le
  let η : ℝ := ε / (8 * Cpow ^ 2)
  have hηpos : 0 < η := by
    dsimp [η]
    positivity
  obtain ⟨g, hfg_int, hg_mem⟩ :=
    hf_memLp.exists_boundedContinuous_integral_rpow_sub_le (μ := μ) (p := p) hp_pos hηpos
  have hfgLp_le : (∫ e, |f e - g e| ^ p ∂μ) ≤ η := by
    simpa [Real.norm_eq_abs] using hfg_int
  have hfg_meas : Measurable (fun e : CellSpace d => f e - g e) :=
    hfmeas.sub g.continuous.measurable
  have hg_bound : ∀ e : CellSpace d, |g e| ≤ ‖g‖ := fun e => by
    simpa [Real.norm_eq_abs] using g.norm_coe_le_norm e
  have hg_p_int : Integrable (fun e : CellSpace d => |g e| ^ p) μ := by
    have hmeas : Measurable (fun e : CellSpace d => |g e| ^ p) :=
      (Real.continuous_rpow_const hp0).measurable.comp g.continuous.measurable.abs
    refine Integrable.of_bound hmeas.aestronglyMeasurable (‖g‖ ^ p) ?_
    filter_upwards with e
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    exact Real.rpow_le_rpow (abs_nonneg _) (hg_bound e) hp0
  have hfgLp_int : Integrable (fun e : CellSpace d => |f e - g e| ^ p) μ := by
    have hbound : Integrable (fun e : CellSpace d =>
        Cpow * (|f e| ^ p + |g e| ^ p)) μ :=
      (hfint.add hg_p_int).const_mul Cpow
    have hmeas : Measurable (fun e : CellSpace d => |f e - g e| ^ p) :=
      (Real.continuous_rpow_const hp0).measurable.comp hfg_meas.abs
    refine Integrable.mono' hbound hmeas.aestronglyMeasurable ?_
    filter_upwards with e
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    have h := abs_add_rpow_le hp (f e) (-g e)
    simpa [Cpow, sub_eq_add_neg, abs_neg] using h
  let c : ℝ := ∫ e, g e ∂μ
  let g0 : CellSpace d → ℝ := fun e => g e - c
  have hg_int : Integrable (fun e : CellSpace d => g e) μ := g.integrable (μ := μ)
  have hg0_meas : Measurable g0 := by
    dsimp [g0]
    exact g.continuous.measurable.sub measurable_const
  have hc_bound : |c| ≤ ‖g‖ := by
    have h1 : |∫ e, g e ∂μ| ≤ ∫ e, |g e| ∂μ := abs_integral_le_integral_abs
    have h2 : (∫ e, |g e| ∂μ) ≤ ∫ _e, ‖g‖ ∂μ := by
      refine integral_mono hg_int.abs (integrable_const _) fun e => ?_
      exact hg_bound e
    have h3 : (∫ _e : CellSpace d, ‖g‖ ∂μ) = ‖g‖ := by
      rw [integral_const, probReal_univ, one_smul]
    exact h1.trans (h2.trans_eq h3)
  have hg0_bound : ∀ e : CellSpace d, |g0 e| ≤ 2 * ‖g‖ := by
    intro e
    calc
      |g0 e| = |g e - c| := rfl
      _ ≤ |g e| + |c| := abs_sub _ _
      _ ≤ ‖g‖ + ‖g‖ := add_le_add (hg_bound e) hc_bound
      _ = 2 * ‖g‖ := by ring
  have hB0 : 0 ≤ 2 * ‖g‖ := by positivity
  have hg0_mean : (∫ e, g0 e ∂μ) = 0 := by
    have hsub := integral_sub hg_int (integrable_const c)
    calc
      (∫ e, g0 e ∂μ) = (∫ e, g e ∂μ) - ∫ _e : CellSpace d, c ∂μ := hsub
      _ = c - c := by rw [integral_const, probReal_univ, one_smul]
      _ = 0 := sub_self c
  have hbg := bounded_block_p_tendsto (R := R) hmix hs hg0_meas hB0 hg0_bound
    hg0_mean hp S hcard
  have hc_eq_abs : |c| = |∫ e, f e - g e ∂μ| := by
    have hsub := integral_sub hf_int hg_int
    have hzero : (∫ e, f e ∂μ) = 0 := hmean
    rw [hzero, zero_sub] at hsub
    rw [hsub, abs_neg]
  have hc_le : |c| ≤ η ^ (1 / p) := by
    calc
      |c| = |∫ e, f e - g e ∂μ| := hc_eq_abs
      _ ≤ ∫ e, |f e - g e| ∂μ := abs_integral_le_integral_abs
      _ ≤ (∫ e, |f e - g e| ^ p ∂μ) ^ (1 / p) :=
        integral_abs_le_rpow_integral hp hfg_meas hfgLp_int
      _ ≤ η ^ (1 / p) := by
        refine Real.rpow_le_rpow (integral_nonneg fun e =>
          Real.rpow_nonneg (abs_nonneg _) _) hfgLp_le ?_
        positivity
  have hc_pow_le : |c| ^ p ≤ η := by
    have h1 := Real.rpow_le_rpow (abs_nonneg c) hc_le hp0
    have h2 : (η ^ p⁻¹) ^ p = η := Real.rpow_inv_rpow hηpos.le hp_pos.ne'
    rw [one_div] at h1
    simpa [h2] using h1
  have hfg0_meas : Measurable (fun e : CellSpace d => f e - g0 e) :=
    hfmeas.sub hg0_meas
  have hfg0_point : ∀ e : CellSpace d, |f e - g0 e| ^ p ≤
      Cpow * (|f e - g e| ^ p + |c| ^ p) := by
    intro e
    have hEq : f e - g0 e = (f e - g e) + c := by
      dsimp [g0]; ring
    rw [hEq]
    exact abs_add_rpow_le hp (f e - g e) c
  have hfg0_bound_int : Integrable (fun e : CellSpace d =>
      Cpow * (|f e - g e| ^ p + |c| ^ p)) μ := by
    refine (hfgLp_int.add (integrable_const (|c| ^ p))).const_mul Cpow
  have hfg0_meas_p : Measurable (fun e : CellSpace d => |f e - g0 e| ^ p) :=
    (Real.continuous_rpow_const hp0).measurable.comp hfg0_meas.abs
  have hfg0_int : Integrable (fun e : CellSpace d => |f e - g0 e| ^ p) μ := by
    refine Integrable.mono' hfg0_bound_int hfg0_meas_p.aestronglyMeasurable ?_
    filter_upwards with e
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    exact hfg0_point e
  have hfg0_le : (∫ e, |f e - g0 e| ^ p ∂μ) ≤ Cpow * (2 * η) := by
    have hmono := integral_mono hfg0_int hfg0_bound_int hfg0_point
    have heval : (∫ e, Cpow * (|f e - g e| ^ p + |c| ^ p) ∂μ) =
        Cpow * ((∫ e, |f e - g e| ^ p ∂μ) + |c| ^ p) := by
      rw [integral_const_mul, integral_add hfgLp_int (integrable_const (|c| ^ p)),
        integral_const, probReal_univ, one_smul]
    rw [heval] at hmono
    have hsum : (∫ e, |f e - g e| ^ p ∂μ) + |c| ^ p ≤ η + η :=
      add_le_add hfgLp_le hc_pow_le
    calc
      (∫ e, |f e - g0 e| ^ p ∂μ)
          ≤ Cpow * ((∫ e, |f e - g e| ^ p ∂μ) + |c| ^ p) := hmono
      _ ≤ Cpow * (η + η) := mul_le_mul_of_nonneg_left hsum hCpow_nonneg
      _ = Cpow * (2 * η) := by ring
  have hbg_mul : Tendsto (fun n => Cpow * ∫ e, |blockAverage g0 (S n) e| ^ p ∂μ)
      atTop (𝓝 0) := by
    have h := hbg.const_mul Cpow
    simpa using h
  have hevg0 := Metric.tendsto_nhds.mp hbg_mul (ε / 2) (by positivity)
  have hcard_pos : ∀ᶠ n in atTop, 1 ≤ (S n).card :=
    hcard.eventually_ge_atTop 1
  filter_upwards [hevg0, hcard_pos] with n hng0 hncard
  have hSne : (S n).card ≠ 0 := by omega
  have hint_g0 : Integrable (fun e => |blockAverage g0 (S n) e| ^ p) μ :=
    integrable_abs_blockAverage_rpow (R := R) hg0_meas hB0 hg0_bound hp0 (S n)
  have hint_tail : Integrable (fun e =>
      |blockAverage (fun x => f x - g0 x) (S n) e| ^ p) μ :=
    integrable_abs_blockAverage_rpow_of_integrable hs hfg0_meas hp hfg0_int (S n) hSne
  have hsplit : ∀ e, blockAverage f (S n) e =
      blockAverage g0 (S n) e + blockAverage (fun x => f x - g0 x) (S n) e := by
    intro e
    have h := blockAverage_add g0 (fun x => f x - g0 x) (S n) e
    have hfun : (fun x => g0 x + (f x - g0 x)) = f := by
      funext x; dsimp [g0]; ring
    simpa [hfun] using h
  have hpt : ∀ e, |blockAverage f (S n) e| ^ p ≤
      Cpow * (|blockAverage g0 (S n) e| ^ p +
        |blockAverage (fun x => f x - g0 x) (S n) e| ^ p) := by
    intro e
    rw [hsplit e]
    exact abs_add_rpow_le hp _ _
  have hint_rhs : Integrable (fun e => Cpow *
      (|blockAverage g0 (S n) e| ^ p +
        |blockAverage (fun x => f x - g0 x) (S n) e| ^ p)) μ :=
    (hint_g0.add hint_tail).const_mul Cpow
  have hint_f : Integrable (fun e => |blockAverage f (S n) e| ^ p) μ := by
    have hmeas : Measurable (fun e => |blockAverage f (S n) e| ^ p) :=
      (Real.continuous_rpow_const hp0).measurable.comp
        (measurable_blockAverage hfmeas (S n)).abs
    refine Integrable.mono' hint_rhs hmeas.aestronglyMeasurable ?_
    filter_upwards with e
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    exact hpt e
  have hK_le : (∫ e, |blockAverage f (S n) e| ^ p ∂μ) ≤
      Cpow * ((∫ e, |blockAverage g0 (S n) e| ^ p ∂μ) +
        ∫ e, |blockAverage (fun x => f x - g0 x) (S n) e| ^ p ∂μ) := by
    have hmono := integral_mono hint_f hint_rhs hpt
    have heval : (∫ e, Cpow *
        (|blockAverage g0 (S n) e| ^ p +
          |blockAverage (fun x => f x - g0 x) (S n) e| ^ p) ∂μ) =
        Cpow * ((∫ e, |blockAverage g0 (S n) e| ^ p ∂μ) +
          ∫ e, |blockAverage (fun x => f x - g0 x) (S n) e| ^ p ∂μ) := by
      rw [integral_const_mul, integral_add hint_g0 hint_tail]
    rwa [heval] at hmono
  have htail_le : (∫ e,
      |blockAverage (fun x => f x - g0 x) (S n) e| ^ p ∂μ) ≤
      Cpow * (2 * η) :=
    (blockAverage_rpow_integral_le hs hfg0_meas hp hfg0_int (S n) hSne).trans hfg0_le
  have hI_lt : Cpow * ∫ e, |blockAverage g0 (S n) e| ^ p ∂μ < ε / 2 := by
    have hnn : 0 ≤ ∫ e, |blockAverage g0 (S n) e| ^ p ∂μ :=
      integral_nonneg fun e => Real.rpow_nonneg (abs_nonneg _) _
    have hd := hng0
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg hCpow_nonneg hnn)] at hd
    exact hd
  have htail_lt : Cpow * (∫ e,
      |blockAverage (fun x => f x - g0 x) (S n) e| ^ p ∂μ) < ε / 2 := by
    have hmul := mul_le_mul_of_nonneg_left htail_le hCpow_nonneg
    have hηeq : Cpow * (Cpow * (2 * η)) = ε / 4 := by
      dsimp [η, Cpow]
      field_simp [ne_of_gt hCpow_pos]
      ring
    have hlt : Cpow * (Cpow * (2 * η)) < ε / 2 := by
      rw [hηeq]; linarith
    exact lt_of_le_of_lt hmul hlt
  have hK_lt : (∫ e, |blockAverage f (S n) e| ^ p ∂μ) < ε := by
    have hmul_rhs : Cpow * ((∫ e, |blockAverage g0 (S n) e| ^ p ∂μ) +
        ∫ e, |blockAverage (fun x => f x - g0 x) (S n) e| ^ p ∂μ) =
        Cpow * ∫ e, |blockAverage g0 (S n) e| ^ p ∂μ +
          Cpow * ∫ e, |blockAverage (fun x => f x - g0 x) (S n) e| ^ p ∂μ :=
      mul_add _ _ _
    rw [hmul_rhs] at hK_le
    have hnn : 0 ≤ ∫ e, |blockAverage f (S n) e| ^ p ∂μ :=
      integral_nonneg fun e => Real.rpow_nonneg (abs_nonneg _) _
    nlinarith
  have hdist : dist (∫ e, |blockAverage f (S n) e| ^ p ∂μ) 0 =
      ∫ e, |blockAverage f (S n) e| ^ p ∂μ := by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg
      (integral_nonneg fun e => Real.rpow_nonneg (abs_nonneg _) _)]
  rw [hdist]
  exact hK_lt

end
end SharpTorus
