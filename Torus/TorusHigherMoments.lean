module

public import Torus.TorusRealWindow
public import Torus.BallHigherMoments
public import Mathlib.Algebra.Polynomial.Roots
public import Torus.Compat

@[expose] public section

namespace SharpTorus

open Filter MeasureTheory ProbabilityTheory OMA.S_arxiv_2307_10325
open scoped NNReal ENNReal BigOperators Topology

noncomputable section

/-! ### Section 1: Self-contained Lagrange interpolation and polynomial continuation under integrals -/

section LagrangePoly

/-- Lagrange basis polynomial at node `(i : ℝ)` for the `n + 1` nodes `0, 1, ..., n`. -/
def lagrangeBasis (n : ℕ) (i : Fin (n + 1)) : Polynomial ℝ :=
  ∏ j ∈ Finset.univ.erase i,
    Polynomial.C (((i : ℝ) - (j : ℝ))⁻¹) * (Polynomial.X - Polynomial.C (j : ℝ))

lemma lagrangeBasis_eval_self (n : ℕ) (i : Fin (n + 1)) :
    (lagrangeBasis n i).eval (i : ℝ) = 1 := by
  unfold lagrangeBasis
  rw [Polynomial.eval_prod]
  refine Finset.prod_eq_one fun j hj => ?_
  have hne : j ≠ i := Finset.ne_of_mem_erase hj
  have hsub : (i : ℝ) - (j : ℝ) ≠ 0 := by
    intro h
    apply hne
    apply Fin.ext
    have heq : (i : ℝ) = (j : ℝ) := sub_eq_zero.mp h
    exact (Nat.cast_injective (R := ℝ) heq).symm
  simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X]
  exact inv_mul_cancel₀ hsub

lemma lagrangeBasis_eval_ne (n : ℕ) {i k : Fin (n + 1)} (hki : k ≠ i) :
    (lagrangeBasis n i).eval (k : ℝ) = 0 := by
  unfold lagrangeBasis
  rw [Polynomial.eval_prod]
  refine Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hki, Finset.mem_univ k⟩) ?_
  simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X,
    sub_self, mul_zero]

lemma lagrangeBasis_natDegree_le (n : ℕ) (i : Fin (n + 1)) :
    (lagrangeBasis n i).natDegree ≤ n := by
  unfold lagrangeBasis
  calc
    (∏ j ∈ Finset.univ.erase i,
        Polynomial.C (((i : ℝ) - (j : ℝ))⁻¹) * (Polynomial.X - Polynomial.C (j : ℝ))).natDegree
        ≤ ∑ j ∈ Finset.univ.erase i,
            (Polynomial.C (((i : ℝ) - (j : ℝ))⁻¹) *
              (Polynomial.X - Polynomial.C (j : ℝ))).natDegree :=
          Polynomial.natDegree_prod_le _ _
    _ ≤ ∑ _j ∈ Finset.univ.erase i, 1 := by
          refine Finset.sum_le_sum fun j _ => ?_
          exact (Polynomial.natDegree_C_mul_le _ _).trans
            (by rw [Polynomial.natDegree_X_sub_C])
    _ = n := by
          rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i),
            Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
          omega

lemma natDegree_finset_sum_le {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℝ) (n : ℕ)
    (h : ∀ i ∈ s, (f i).natDegree ≤ n) :
    (∑ i ∈ s, f i).natDegree ≤ n := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (Polynomial.natDegree_add_le _ _).trans
      (max_le (h a (Finset.mem_insert_self a s))
        (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

lemma poly_eq_zero_of_eval_fin {n : ℕ} {Q : Polynomial ℝ} (hdeg : Q.natDegree ≤ n)
    (hval : ∀ k : Fin (n + 1), Q.eval (k : ℝ) = 0) :
    Q = 0 := by
  by_contra hne
  let S : Finset ℝ := Finset.univ.image (fun k : Fin (n + 1) => ((k : ℕ) : ℝ))
  have hinj : Function.Injective (fun k : Fin (n + 1) => ((k : ℕ) : ℝ)) := by
    intro a b hab
    exact Fin.ext (Nat.cast_injective hab)
  have hcard : S.card = n + 1 := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  have hsub : S ⊆ Q.roots.toFinset := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨k, _, rfl⟩
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hne]
    exact hval k
  have hle : S.card ≤ Q.roots.card :=
    (Finset.card_le_card hsub).trans (Multiset.toFinset_card_le Q.roots)
  have hroots : Q.roots.card ≤ Q.natDegree := Polynomial.card_roots' Q
  omega

lemma poly_eq_lagrange_sum {n : ℕ} {P : Polynomial ℝ} (hdeg : P.natDegree ≤ n) :
    P = ∑ i : Fin (n + 1), Polynomial.C (P.eval (i : ℝ)) * lagrangeBasis n i := by
  let R : Polynomial ℝ := ∑ i : Fin (n + 1), Polynomial.C (P.eval (i : ℝ)) * lagrangeBasis n i
  have hRdeg : R.natDegree ≤ n :=
    natDegree_finset_sum_le Finset.univ _ n fun i _ =>
      (Polynomial.natDegree_C_mul_le _ _).trans (lagrangeBasis_natDegree_le n i)
  have hQdeg : (P - R).natDegree ≤ n :=
    (Polynomial.natDegree_sub_le P R).trans (max_le hdeg hRdeg)
  have hQval : ∀ k : Fin (n + 1), (P - R).eval (k : ℝ) = 0 := by
    intro k
    rw [Polynomial.eval_sub, Polynomial.eval_finsetSum]
    have hsum :
        ∑ i : Fin (n + 1), (Polynomial.C (P.eval (i : ℝ)) * lagrangeBasis n i).eval (k : ℝ) =
          P.eval (k : ℝ) := by
      rw [Finset.sum_eq_single k]
      · rw [Polynomial.eval_mul, Polynomial.eval_C, lagrangeBasis_eval_self, mul_one]
      · intro i _ hik
        rw [Polynomial.eval_mul, Polynomial.eval_C, lagrangeBasis_eval_ne n hik.symm, mul_zero]
      · intro hk; exact (hk (Finset.mem_univ k)).elim
    rw [hsum, sub_self]
  exact sub_eq_zero.mp (poly_eq_zero_of_eval_fin hQdeg hQval)

/-- Predicate stating that `φ : ℝ → ℝ` agrees everywhere with a real polynomial of degree `≤ n`. -/
def IsPolyOfDegLe (n : ℕ) (φ : ℝ → ℝ) : Prop :=
  ∃ P : Polynomial ℝ, P.natDegree ≤ n ∧ ∀ t : ℝ, φ t = P.eval t

lemma IsPolyOfDegLe.mono {m n : ℕ} (hmn : m ≤ n) {φ : ℝ → ℝ} (h : IsPolyOfDegLe m φ) :
    IsPolyOfDegLe n φ := by
  rcases h with ⟨P, hdeg, heval⟩
  exact ⟨P, hdeg.trans hmn, heval⟩

lemma IsPolyOfDegLe.const (n : ℕ) (c : ℝ) : IsPolyOfDegLe n (fun _ => c) :=
  ⟨Polynomial.C c, by simp, fun _ => by simp⟩

lemma IsPolyOfDegLe.affine (a b : ℝ) : IsPolyOfDegLe 1 (fun t => a + b * t) := by
  refine ⟨Polynomial.C a + Polynomial.C b * Polynomial.X, ?_, fun t => by simp⟩
  refine (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) ?_)
  exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)

lemma IsPolyOfDegLe.add_id (a : ℝ) : IsPolyOfDegLe 1 (fun t => a + t) := by
  simpa only [one_mul] using IsPolyOfDegLe.affine a 1

lemma IsPolyOfDegLe.mul {m n : ℕ} {φ ψ : ℝ → ℝ}
    (hφ : IsPolyOfDegLe m φ) (hψ : IsPolyOfDegLe n ψ) :
    IsPolyOfDegLe (m + n) (fun t => φ t * ψ t) := by
  rcases hφ with ⟨P, hP, heP⟩
  rcases hψ with ⟨Q, hQ, heQ⟩
  refine ⟨P * Q, (Polynomial.natDegree_mul_le).trans (Nat.add_le_add hP hQ), fun t => ?_⟩
  dsimp only
  rw [Polynomial.eval_mul, heP t, heQ t]

lemma IsPolyOfDegLe.pow {n : ℕ} {φ : ℝ → ℝ} (hφ : IsPolyOfDegLe n φ) (k : ℕ) :
    IsPolyOfDegLe (n * k) (fun t => (φ t) ^ k) := by
  induction k with
  | zero =>
    simpa only [mul_zero, pow_zero] using IsPolyOfDegLe.const 0 1
  | succ k ih =>
    have hmul := ih.mul hφ
    have hrew : n * k + n = n * (k + 1) := by ring
    rw [hrew] at hmul
    simpa only [pow_succ] using hmul

lemma IsPolyOfDegLe.const_mul {n : ℕ} (c : ℝ) {φ : ℝ → ℝ} (hφ : IsPolyOfDegLe n φ) :
    IsPolyOfDegLe n (fun t => c * φ t) := by
  have h := (IsPolyOfDegLe.const 0 c).mul hφ
  rwa [zero_add] at h

lemma IsPolyOfDegLe.div_const {n : ℕ} {φ : ℝ → ℝ} (hφ : IsPolyOfDegLe n φ) (c : ℝ) :
    IsPolyOfDegLe n (fun t => φ t / c) := by
  have heq : (fun t => φ t / c) = fun t => c⁻¹ * φ t := by
    funext t; rw [div_eq_inv_mul]
  rw [heq]
  exact hφ.const_mul c⁻¹

lemma IsPolyOfDegLe.sum {ι : Type*} {s : Finset ι} {n : ℕ} {φ : ι → ℝ → ℝ}
    (h : ∀ i ∈ s, IsPolyOfDegLe n (φ i)) :
    IsPolyOfDegLe n (fun t => ∑ i ∈ s, φ i t) := by
  classical
  induction s using Finset.induction with
  | empty =>
    simpa using IsPolyOfDegLe.const n 0
  | @insert a s ha ih =>
    rcases h a (Finset.mem_insert_self a s) with ⟨Pa, hPa, hea⟩
    rcases ih (fun i hi => h i (Finset.mem_insert_of_mem hi)) with ⟨Ps, hPs, hes⟩
    refine ⟨Pa + Ps, (Polynomial.natDegree_add_le _ _).trans (max_le hPa hPs), fun t => ?_⟩
    dsimp only
    have hest : (∑ i ∈ s, φ i t) = Ps.eval t := hes t
    rw [Finset.sum_insert ha, Polynomial.eval_add, hea t, hest]

/-- Lagrange integral closure: if `t ↦ φ t x` is a polynomial of degree `≤ n` for a.e. `x`
and `x ↦ φ (i : ℝ) x` is integrable for each node `i : Fin (n + 1)`, then `t ↦ ∫ x, φ t x ∂μ`
is a polynomial of degree `≤ n` without needing separate measurability of coefficients. -/
lemma IsPolyOfDegLe.integral {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {n : ℕ} {φ : ℝ → α → ℝ}
    (hpoly : ∀ᵐ x ∂μ, IsPolyOfDegLe n (fun t => φ t x))
    (hint : ∀ i : Fin (n + 1), Integrable (fun x => φ (i : ℝ) x) μ) :
    IsPolyOfDegLe n (fun t => ∫ x, φ t x ∂μ) := by
  refine ⟨∑ i : Fin (n + 1), Polynomial.C (∫ x, φ (i : ℝ) x ∂μ) * lagrangeBasis n i, ?_, ?_⟩
  · exact natDegree_finset_sum_le Finset.univ _ n fun i _ =>
      (Polynomial.natDegree_C_mul_le _ _).trans (lagrangeBasis_natDegree_le n i)
  · intro t
    have hae : (fun x => φ t x) =ᵐ[μ]
        fun x => ∑ i : Fin (n + 1), φ (i : ℝ) x * (lagrangeBasis n i).eval t := by
      filter_upwards [hpoly] with x hx
      rcases hx with ⟨P, hP, heP⟩
      have hlag := poly_eq_lagrange_sum hP
      have heval := congrArg (fun Q : Polynomial ℝ => Q.eval t) hlag
      rw [Polynomial.eval_finsetSum] at heval
      have hePt : φ t x = P.eval t := heP t
      rw [hePt, heval]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hePi : φ (i : ℝ) x = P.eval (i : ℝ) := heP (i : ℝ)
      rw [Polynomial.eval_mul, Polynomial.eval_C, hePi]
    dsimp only
    rw [integral_congr_ae hae,
      integral_finsetSum Finset.univ fun i _ => (hint i).mul_const _,
      Polynomial.eval_finsetSum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_mul_const, Polynomial.eval_mul, Polynomial.eval_C]

/-- Polynomial identity principle from equality on `[0, ∞)`. -/
lemma IsPolyOfDegLe.eq_of_eq_on_nonneg {n : ℕ} {φ ψ : ℝ → ℝ}
    (hφ : IsPolyOfDegLe n φ) (hψ : IsPolyOfDegLe n ψ)
    (heq : ∀ t : ℝ, 0 ≤ t → φ t = ψ t) :
    ∀ t : ℝ, φ t = ψ t := by
  rcases hφ with ⟨P, hP, heP⟩
  rcases hψ with ⟨Q, hQ, heQ⟩
  have hsub : P - Q = 0 := by
    refine poly_eq_zero_of_eval_fin ((Polynomial.natDegree_sub_le P Q).trans (max_le hP hQ)) ?_
    intro k
    rw [Polynomial.eval_sub, ← heP (k : ℝ), ← heQ (k : ℝ),
      heq (k : ℝ) (Nat.cast_nonneg (k : ℕ)), sub_self]
  have hPQ : P = Q := sub_eq_zero.mp hsub
  intro t
  rw [heP t, heQ t, hPQ]

end LagrangePoly

/-! ### Section 2: Polynomiality of `torusWeightedSum` and exact signed Eq. (3) -/

section TorusSignedEq3

variable {d : ℕ}

lemma torusTail_congr_on (L : ℝ) {W : Set (Vec d)} (hW : MeasurableSet W)
    {V₁ V₂ : Vec d → ℝ} (hV : ∀ x ∈ W, V₁ x = V₂ x) :
    ∀ (j : ℕ) (u : Fin j → ℝ≥0) (x : Vec d),
      torusTail d L W V₁ j u x = torusTail d L W V₂ j u x
  | 0, _, _ => rfl
  | j + 1, u, x => by
      unfold torusTail
      refine setIntegral_congr_fun hW fun y hy => ?_
      rw [hV y hy, torusTail_congr_on L hW hV j (fun i => u i.succ) y]

lemma torusBlock_congr_on (L : ℝ) {W : Set (Vec d)} (hW : MeasurableSet W)
    {V₁ V₂ : Vec d → ℝ} (hV : ∀ x ∈ W, V₁ x = V₂ x)
    (j : ℕ) (u : Fin j → ℝ≥0) :
    torusBlock d L W V₁ j u = torusBlock d L W V₂ j u := by
  unfold torusBlock
  refine setIntegral_congr_fun hW fun x hx => ?_
  rw [hV x hx, torusTail_congr_on L hW hV j u x]

lemma torusWeighted_congr_on (L : ℝ) {W : Set (Vec d)} (hW : MeasurableSet W)
    {V₁ V₂ : Vec d → ℝ} (hV : ∀ x ∈ W, V₁ x = V₂ x) (T : ℝ) (m : ℕ) :
    ∀ (b k : ℕ) (A : ℝ),
      torusWeighted d L W V₁ T m b k A = torusWeighted d L W V₂ T m b k A
  | 0, _, _ => rfl
  | b + 1, k, A => by
      unfold torusWeighted
      refine Finset.sum_congr rfl fun j _ => ?_
      refine setIntegral_congr_fun (measurableSet_posOrthant j) fun u _ => ?_
      rw [torusBlock_congr_on L hW hV j _, torusWeighted_congr_on L hW hV T m b (k - 1 - j) _]

lemma torusWeightedSum_congr_on (L : ℝ) {W : Set (Vec d)} (hW : MeasurableSet W)
    {V₁ V₂ : Vec d → ℝ} (hV : ∀ x ∈ W, V₁ x = V₂ x) (T : ℝ) (k : ℕ) (A : ℝ) :
    torusWeightedSum d L W V₁ T k A = torusWeightedSum d L W V₂ T k A := by
  unfold torusWeightedSum
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [torusWeighted_congr_on L hW hV T b b k A]

lemma measurable_centeredTorusHeat_sub {L : ℝ} (hL : 0 < L) {t : ℝ≥0} (ht : t ≠ 0) (x : Vec d) :
    Measurable (fun y : Vec d => centeredTorusHeat d L t (y - x)) := by
  have ht_pos : (0 : ℝ) < (t : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr ht)
  let tL : ℝ≥0 := t / (L ^ 2).toNNReal
  have htL_ne : tL ≠ 0 := by
    intro h0
    have hcoe : (tL : ℝ) = (t : ℝ) / L ^ 2 := by
      simp [tL, Real.coe_toNNReal (L ^ 2) (sq_nonneg L)]
    have h0' : (tL : ℝ) = 0 := congrArg NNReal.toReal h0
    rw [hcoe] at h0'
    linarith [div_pos ht_pos (sq_pos_of_pos hL)]
  unfold centeredTorusHeat periodicHeatRealL
  exact (measurable_const.mul
    ((measurable_periodicHeatReal htL_ne).comp
      ((measurable_const_smul L⁻¹).comp (measurable_id.sub measurable_const)))).sub
    measurable_const

lemma torusTail_isPoly {L : ℝ} (hL : 0 < L) {f : Vec d → ℝ} (hf : Measurable f)
    (hfb : ∀ x ∈ box (0 : Vec d) L, |f x| ≤ 1) :
    ∀ (j : ℕ) (u : Fin j → ℝ), u ∈ posOrthant j → ∀ (x : Vec d),
      IsPolyOfDegLe j (fun t => torusTail d L (box (0 : Vec d) L) (fun y => f y + t) j
        (fun i => (u i).toNNReal) x)
  | 0, _, _, _ => by
      simpa only [torusTail] using IsPolyOfDegLe.const 0 1
  | j + 1, u, hu, x => by
      let u' : Fin j → ℝ := fun i => u i.succ
      have hu' : u' ∈ posOrthant j := fun i _ => hu i.succ (Set.mem_univ _)
      have hu0_pos : 0 < u 0 := hu 0 (Set.mem_univ _)
      have hu0_ne : (u 0).toNNReal ≠ 0 := (Real.toNNReal_pos.mpr hu0_pos).ne'
      have hu'_ne : ∀ i : Fin j, (u' i).toNNReal ≠ 0 := fun i =>
        (Real.toNNReal_pos.mpr (hu' i (Set.mem_univ _))).ne'
      change IsPolyOfDegLe (j + 1) (fun t =>
        ∫ y : Vec d in box (0 : Vec d) L,
          centeredTorusHeat d L (u 0).toNNReal (y - x) *
            ((f y + t) * torusTail d L (box (0 : Vec d) L) (fun z => f z + t) j
              (fun i => (u' i).toNNReal) y))
      refine IsPolyOfDegLe.integral ?_ ?_
      · filter_upwards with y
        have h1 : IsPolyOfDegLe 1 (fun t => f y + t) := IsPolyOfDegLe.add_id (f y)
        have h2 := torusTail_isPoly hL hf hfb j u' hu' y
        have h12 := (h1.mul h2).const_mul (centeredTorusHeat d L (u 0).toNNReal (y - x))
        rwa [add_comm 1 j] at h12
      · intro i
        let t : ℝ := (i : ℝ)
        let B : ℝ := 1 + |t|
        have hB : 0 ≤ B := by positivity
        have hVt_meas : Measurable (fun y : Vec d => f y + t) := hf.add measurable_const
        have hVt_bd : ∀ y ∈ box (0 : Vec d) L, |f y + t| ≤ B := fun y hy =>
          (abs_add_le (f y) t).trans (add_le_add (hfb y hy) le_rfl)
        let M : ℝ := ∏ r : Fin j, torusGapBound d L B ((u' r).toNNReal : ℝ)
        have hM_nn : 0 ≤ M :=
          Finset.prod_nonneg fun r _ => torusGapBound_nonneg hL.le hB (NNReal.coe_nonneg _)
        have hH_meas : Measurable (fun y : Vec d => centeredTorusHeat d L (u 0).toNNReal (y - x)) :=
          measurable_centeredTorusHeat_sub hL hu0_ne x
        have htail_meas : AEStronglyMeasurable
            (torusTail d L (box (0 : Vec d) L) (fun z => f z + t) j (fun r => (u' r).toNNReal))
            (volume.restrict (box (0 : Vec d) L)) :=
          aestronglyMeasurable_torusTail_x hL hVt_meas.aestronglyMeasurable j _ hu'_ne
        have hH_int := integrableOn_abs_centeredTorusHeat_box hL hu0_ne 0 x L
        refine (hH_int.mul_const (B * M)).mono'
          (hH_meas.aestronglyMeasurable.mul (hVt_meas.aestronglyMeasurable.mul htail_meas)) ?_
        filter_upwards [ae_restrict_mem (box_measurable 0 L)] with y hy
        rw [Real.norm_eq_abs, abs_mul, abs_mul]
        have htail_bd := abs_torusTail_le hL hL.le le_rfl hB hVt_bd j _ hu'_ne y
        have hprod_le : |f y + t| * |torusTail d L (box (0 : Vec d) L) (fun z => f z + t) j
            (fun r => (u' r).toNNReal) y| ≤ B * M :=
          mul_le_mul (hVt_bd y hy) htail_bd (abs_nonneg _) hB
        exact mul_le_mul_of_nonneg_left hprod_le (abs_nonneg _)

lemma torusBlock_isPoly {L : ℝ} (hL : 0 < L) {f : Vec d → ℝ} (hf : Measurable f)
    (hfb : ∀ x ∈ box (0 : Vec d) L, |f x| ≤ 1)
    (j : ℕ) {u : Fin j → ℝ} (hu : u ∈ posOrthant j) :
    IsPolyOfDegLe (j + 1) (fun t => torusBlock d L (box (0 : Vec d) L) (fun y => f y + t) j
      (fun i => (u i).toNNReal)) := by
  have hu_ne : ∀ i : Fin j, (u i).toNNReal ≠ 0 := fun i =>
    (Real.toNNReal_pos.mpr (hu i (Set.mem_univ _))).ne'
  unfold torusBlock
  refine IsPolyOfDegLe.integral ?_ ?_
  · filter_upwards with x
    have h1 := IsPolyOfDegLe.add_id (f x)
    have h2 := torusTail_isPoly hL hf hfb j u hu x
    have h12 := h1.mul h2
    rwa [add_comm 1 j] at h12
  · intro i
    let t : ℝ := (i : ℝ)
    let B : ℝ := 1 + |t|
    have hB : 0 ≤ B := by positivity
    have hVt_meas : Measurable (fun y : Vec d => f y + t) := hf.add measurable_const
    have hVt_bd : ∀ y ∈ box (0 : Vec d) L, |f y + t| ≤ B := fun y hy =>
      (abs_add_le (f y) t).trans (add_le_add (hfb y hy) le_rfl)
    let M : ℝ := ∏ r : Fin j, torusGapBound d L B ((u r).toNNReal : ℝ)
    have htail_meas : AEStronglyMeasurable
        (torusTail d L (box (0 : Vec d) L) (fun z => f z + t) j (fun r => (u r).toNNReal))
        (volume.restrict (box (0 : Vec d) L)) :=
      aestronglyMeasurable_torusTail_x hL hVt_meas.aestronglyMeasurable j _ hu_ne
    refine (integrableOn_const (C := B * M) (box_volume_finite 0 L)).mono'
      (hVt_meas.aestronglyMeasurable.mul htail_meas) ?_
    filter_upwards [ae_restrict_mem (box_measurable 0 L)] with x hx
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hVt_bd x hx) (abs_torusTail_le hL hL.le le_rfl hB hVt_bd j _ hu_ne x)
      (abs_nonneg _) hB

lemma torusWeighted_isPoly (hd : 3 ≤ d) {L : ℝ} (hL : 0 < L) {f : Vec d → ℝ} (hf : Measurable f)
    (hfb : ∀ x ∈ box (0 : Vec d) L, |f x| ≤ 1) (m : ℕ) :
    ∀ (b k : ℕ) {A : ℝ}, A ≤ L ^ d →
      IsPolyOfDegLe k (fun t => torusWeighted d L (box (0 : Vec d) L) (fun y => f y + t)
        (L ^ d) m b k A)
  | 0, k, A, _ => by
      unfold torusWeighted
      exact IsPolyOfDegLe.const k _
  | b + 1, k, A, hAL => by
      unfold torusWeighted
      refine IsPolyOfDegLe.sum fun j hj => ?_
      have hj_lt : j < k := Finset.mem_range.mp hj
      have hdeg_eq : (j + 1) + (k - 1 - j) = k := by omega
      have hLd_pos : 0 < L ^ d := pow_pos hL d
      refine IsPolyOfDegLe.integral ?_ ?_
      · filter_upwards [ae_restrict_mem (measurableSet_posOrthant j)] with u hu
        have hsum_nn : 0 ≤ ∑ r : Fin j, u r :=
          Finset.sum_nonneg fun r _ => le_of_lt (hu r (Set.mem_univ _))
        have h1 := torusBlock_isPoly hL hf hfb j hu
        have h2 := torusWeighted_isPoly hd hL hf hfb m b (k - 1 - j) (by linarith : A - ∑ r, u r ≤ L ^ d)
        have h12 := h1.mul h2
        rwa [hdeg_eq] at h12
      · intro i
        let t : ℝ := (i : ℝ)
        let B : ℝ := 1 + |t|
        have hB : 0 ≤ B := by positivity
        have hVt_meas : Measurable (fun y : Vec d => f y + t) := hf.add measurable_const
        have hVt_bd : ∀ y ∈ box (0 : Vec d) L, |f y + t| ≤ B := fun y hy =>
          (abs_add_le (f y) t).trans (add_le_add (hfb y hy) le_rfl)
        have hblk_meas : AEStronglyMeasurable
            (fun u : Fin j → ℝ => torusBlock d L (box (0 : Vec d) L) (fun y => f y + t) j
              (fun r => (u r).toNNReal))
            (volume.restrict (posOrthant j)) :=
          aestronglyMeasurable_torusBlock hL (box (0 : Vec d) L) hVt_meas j
        have hsub_meas : Measurable (fun u : Fin j → ℝ => A - ∑ r : Fin j, u r) :=
          measurable_const.sub (Finset.measurable_sum Finset.univ fun r _ => measurable_pi_apply r)
        have hwt_meas : AEStronglyMeasurable
            (fun u : Fin j → ℝ => torusWeighted d L (box (0 : Vec d) L) (fun y => f y + t)
              (L ^ d) m b (k - 1 - j) (A - ∑ r : Fin j, u r))
            (volume.restrict (posOrthant j)) :=
          ((stronglyMeasurable_torusWeighted hL (box (0 : Vec d) L) hVt_meas (L ^ d) m b
            (k - 1 - j)).comp_measurable hsub_meas).aestronglyMeasurable
        let M_b : ℝ := chainCoeff (fun r => (B * L ^ d) * (gapIntBound d L B) ^ r) b (k - 1 - j)
        have hM_nn : 0 ≤ M_b :=
          (abs_nonneg _).trans (abs_torusWeighted_le hd hL hL le_rfl hLd_pos hB hVt_bd m b
            (k - 1 - j) hAL)
        obtain ⟨hint_prod, _⟩ := integrableOn_prod_torusGapBound hd hL hB j
        refine (hint_prod.const_mul ((B * L ^ d) * M_b)).mono' (hblk_meas.mul hwt_meas) ?_
        filter_upwards [ae_restrict_mem (measurableSet_posOrthant j)] with u hu
        have hu_ne : ∀ r : Fin j, (u r).toNNReal ≠ 0 := fun r =>
          (Real.toNNReal_pos.mpr (hu r (Set.mem_univ _))).ne'
        have hsum_nn : 0 ≤ ∑ r : Fin j, u r :=
          Finset.sum_nonneg fun r _ => le_of_lt (hu r (Set.mem_univ _))
        have hblk_bd := abs_torusBlock_le hL hL.le le_rfl hB hVt_bd j hu_ne
        have hcoe : ∀ r : Fin j, ((u r).toNNReal : ℝ) = u r := fun r =>
          Real.coe_toNNReal (u r) (le_of_lt (hu r (Set.mem_univ _)))
        simp_rw [hcoe] at hblk_bd
        have hwt_bd := abs_torusWeighted_le hd hL hL le_rfl hLd_pos hB hVt_bd m b (k - 1 - j)
          (by linarith : A - ∑ r, u r ≤ L ^ d)
        rw [Real.norm_eq_abs, abs_mul]
        calc
          |torusBlock d L (box (0 : Vec d) L) (fun y => f y + t) j (fun r => (u r).toNNReal)| *
              |torusWeighted d L (box (0 : Vec d) L) (fun y => f y + t) (L ^ d) m b (k - 1 - j)
                (A - ∑ r : Fin j, u r)|
              ≤ ((B * L ^ d) * ∏ r : Fin j, torusGapBound d L B (u r)) * M_b :=
                mul_le_mul hblk_bd hwt_bd (abs_nonneg _)
                  (mul_nonneg (by positivity) (Finset.prod_nonneg fun r _ =>
                    torusGapBound_nonneg hL.le hB (le_of_lt (hu r (Set.mem_univ _)))))
          _ = (B * L ^ d) * M_b * ∏ r : Fin j, torusGapBound d L B (u r) := by ring

lemma torusWeightedSum_isPoly (hd : 3 ≤ d) {L : ℝ} (hL : 0 < L) {f : Vec d → ℝ} (hf : Measurable f)
    (hfb : ∀ x ∈ box (0 : Vec d) L, |f x| ≤ 1) (k : ℕ) :
    IsPolyOfDegLe k (fun t => torusWeightedSum d L (box (0 : Vec d) L) (fun y => f y + t)
      (L ^ d) k (L ^ d)) := by
  unfold torusWeightedSum
  exact IsPolyOfDegLe.sum fun b _ =>
    (torusWeighted_isPoly hd hL hf hfb b b k le_rfl).div_const (b.factorial : ℝ)

lemma preimage_smul_box_zero_eq_fundamentalCube {L : ℝ} (hL : 0 < L) :
    (L • ·) ⁻¹' (box (0 : Vec d) L) = fundamentalCube d := by
  ext x
  simp only [Set.mem_preimage, mem_box, Pi.zero_apply, zero_add, Pi.smul_apply, smul_eq_mul,
    fundamentalCube]
  refine forall_congr' fun j => ?_
  constructor
  · intro ⟨h1, h2⟩
    exact ⟨nonneg_of_mul_nonneg_right h1 hL, (mul_lt_iff_lt_one_right hL).mp h2⟩
  · intro ⟨h1, h2⟩
    exact ⟨mul_nonneg hL.le h1, (mul_lt_iff_lt_one_right hL).mpr h2⟩

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  {W : Motion d Ω} {Y : ℕ → Ω → Vec d}

/-- Almost-sure total blown-up torus mass on `box 0 (lengthAt d T)` equals `ENNReal.ofReal (L ^ d)`. -/
lemma ae_blowUp_torusOccupation_box_eq (hd : 3 ≤ d) {T : ℝ} (hT : 0 < T)
    (hS : BrownianSample P W Y (phase d)) :
    let L := lengthAt d T
    ∀ᵐ ω ∂P, blowUp L (torusOccupation W Y T ω) (box (0 : Vec d) L) = ENNReal.ofReal (L ^ d) := by
  dsimp only
  let L : ℝ := lengthAt d T
  have hL : 0 < L := Real.rpow_pos_of_pos hT _
  have hbud : L ^ 2 * T = L ^ d := lengthAt_budget hd hT
  filter_upwards [ae_torusOccupation_fundamentalCube_eq_of_sample hS T] with ω hω
  rw [blowUp_apply_eq L _ (box_measurable 0 L), preimage_smul_box_zero_eq_fundamentalCube hL, hω,
    ← ENNReal.ofReal_mul (sq_nonneg L), hbud]

/-- Exact signed Eq. (3) moment identity (the auxiliary estimates §2–3) for the centered blown-up
torus occupation on ANY measurable `A ⊆ box 0 (lengthAt d T)` at any positive real horizon `T > 0`,
proved by Lagrange polynomial continuation from `TorusRealWindow.scaledTorusTestReal_moment`. -/
theorem torus_centered_moment_eq_weightedSum (hd : 3 ≤ d) {T : ℝ} (hT : 0 < T)
    (hS : BrownianSample P W Y (phase d))
    {A : Set (Vec d)} (hA : MeasurableSet A) (hAsub : A ⊆ box (0 : Vec d) (lengthAt d T))
    (k : ℕ) :
    let L := lengthAt d T
    let F : Vec d → ℝ := fun x => A.indicator 1 x - volume.real A / L ^ d
    Integrable (fun ω => ((blowUp L (torusOccupation W Y T ω) A).toReal - volume.real A) ^ k) P ∧
      ∫ ω, ((blowUp L (torusOccupation W Y T ω) A).toReal - volume.real A) ^ k ∂P =
        (k.factorial : ℝ) * torusWeightedSum d L (box (0 : Vec d) L) F (L ^ d) k (L ^ d) := by
  dsimp only
  have : IsProbabilityMeasure P := brownianSample_isProbabilityMeasure hS
  let L : ℝ := lengthAt d T
  have hL : 0 < L := Real.rpow_pos_of_pos hT _
  have hLd_pos : 0 < L ^ d := pow_pos hL d
  let X : Ω → ℝ := fun ω => (blowUp L (torusOccupation W Y T ω) A).toReal
  have hX_meas : AEMeasurable X P := by
    have hB : MeasurableSet ((L • ·) ⁻¹' A) := hA.preimage (measurable_const_smul L)
    have heq : X = fun ω => L ^ 2 * (torusOccupation W Y T ω ((L • ·) ⁻¹' A)).toReal := by
      funext ω; exact blowUp_apply_toReal L _ hA
    rw [heq]
    exact aemeasurable_const.mul (ENNReal.measurable_toReal.comp_aemeasurable
      ((Measure.measurable_coe hB).comp_aemeasurable
        (brownianSample_aemeasurable_torusOccupation hS T)))
  have hX_le : ∀ᵐ ω ∂P, X ω ≤ L ^ d := by
    filter_upwards [ae_blowUp_torusOccupation_box_eq hd hT hS] with ω hω
    dsimp only [X]
    have hmono : blowUp L (torusOccupation W Y T ω) A ≤ ENNReal.ofReal (L ^ d) :=
      (measure_mono hAsub).trans_eq hω
    have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hmono
    rwa [ENNReal.toReal_ofReal hLd_pos.le] at htr
  have hX_shift_int : ∀ t : ℝ, Integrable (fun ω => (X ω + t * L ^ d) ^ k) P := by
    intro t
    refine (integrable_const ((L ^ d + |t| * L ^ d) ^ k)).mono'
      (((hX_meas.add aemeasurable_const).pow_const k).aestronglyMeasurable) ?_
    filter_upwards [hX_le] with ω hω
    rw [Real.norm_eq_abs, abs_pow]
    refine pow_le_pow_left₀ (abs_nonneg _) ?_ k
    have hXnn : 0 ≤ X ω := ENNReal.toReal_nonneg
    calc
      |X ω + t * L ^ d| ≤ |X ω| + |t * L ^ d| := abs_add_le _ _
      _ = X ω + |t| * L ^ d := by
            rw [abs_of_nonneg hXnn, abs_mul, abs_of_pos hLd_pos]
      _ ≤ L ^ d + |t| * L ^ d := by linarith
  have hLHS_poly : IsPolyOfDegLe k (fun t => ∫ ω, (X ω + t * L ^ d) ^ k ∂P) := by
    refine IsPolyOfDegLe.integral ?_ (fun i => hX_shift_int (i : ℝ))
    filter_upwards with ω
    have h1 := IsPolyOfDegLe.affine (X ω) (L ^ d)
    have h2 : IsPolyOfDegLe (1 * k) (fun t => (X ω + L ^ d * t) ^ k) := h1.pow k
    rw [one_mul] at h2
    have hcomm : (fun t => (X ω + t * L ^ d) ^ k) = fun t => (X ω + L ^ d * t) ^ k := by
      funext t; ring
    rwa [hcomm]
  let f : Vec d → ℝ := A.indicator (1 : Vec d → ℝ)
  have hf_meas : Measurable f := measurable_const.indicator hA
  have hfb : ∀ x ∈ box (0 : Vec d) L, |f x| ≤ 1 := fun x _ => by
    dsimp only [f]
    by_cases hx : x ∈ A
    · simp [hx]
    · simp [hx]
  have hRHS_poly : IsPolyOfDegLe k (fun t => (k.factorial : ℝ) *
      torusWeightedSum d L (box (0 : Vec d) L) (fun y => f y + t) (L ^ d) k (L ^ d)) :=
    (torusWeightedSum_isPoly hd hL hf_meas hfb k).const_mul (k.factorial : ℝ)
  have heq_nn : ∀ t : ℝ, 0 ≤ t →
      (∫ ω, (X ω + t * L ^ d) ^ k ∂P) =
        (k.factorial : ℝ) *
          torusWeightedSum d L (box (0 : Vec d) L) (fun y => f y + t) (L ^ d) k (L ^ d) := by
    intro t ht
    let Vt : Vec d → ℝ := fun x => f x + t
    let Vt_enn : Vec d → ℝ≥0∞ := boxTestENN (box (0 : Vec d) L) Vt
    have hVt_meas : Measurable Vt := hf_meas.add measurable_const
    have hVt_nn : ∀ x ∈ box (0 : Vec d) L, 0 ≤ Vt x := fun x _ => by
      dsimp only [Vt, f]
      by_cases hx : x ∈ A
      · simp [hx]; linarith
      · simp [hx, ht]
    have hVt_le : ∀ x ∈ box (0 : Vec d) L, Vt x ≤ 1 + t := fun x _ => by
      dsimp only [Vt, f]
      by_cases hx : x ∈ A <;> simp [hx]
    have hVt_enn_meas : Measurable Vt_enn := measurable_boxTestENN (box_measurable 0 L) hVt_meas
    have hVt_enn_le : ∀ x, Vt_enn x ≤ ENNReal.ofReal (1 + t) * (box (0 : Vec d) L).indicator 1 x := by
      intro x
      dsimp only [Vt_enn, boxTestENN]
      by_cases hx : x ∈ box (0 : Vec d) L
      · simp only [Set.indicator_of_mem hx, Pi.one_apply, mul_one]
        exact ENNReal.ofReal_le_ofReal (hVt_le x hx)
      · simp only [Set.indicator_of_notMem hx, mul_zero, le_refl]
    have hmom := (scaledTorusTestReal_moment hd hT hS hL ENNReal.ofReal_ne_top hVt_enn_meas
      hVt_enn_le (a := 0) subset_rfl k).2.2
    have hshift0 : (fun x : Vec d => Vt_enn (-(0 : Vec d) + x)) = Vt_enn := by
      funext x; simp
    rw [hshift0] at hmom
    have hVt_split : ∀ x, Vt_enn x =
        A.indicator (1 : Vec d → ℝ≥0∞) x + ENNReal.ofReal t * (box (0 : Vec d) L).indicator 1 x := by
      intro x
      dsimp only [Vt_enn, boxTestENN, Vt, f]
      by_cases hxL : x ∈ box (0 : Vec d) L
      · by_cases hxA : x ∈ A
        · simp only [Set.indicator_of_mem hxL, Set.indicator_of_mem hxA, Pi.one_apply, mul_one,
            ENNReal.ofReal_add zero_le_one ht, ENNReal.ofReal_one]
        · simp only [Set.indicator_of_mem hxL, Set.indicator_of_notMem hxA, Pi.one_apply,
            zero_add, mul_one]
      · have hxA : x ∉ A := fun h => hxL (hAsub h)
        simp only [Set.indicator_of_notMem hxL, Set.indicator_of_notMem hxA, mul_zero, add_zero]
    have hae_test : (fun ω => scaledTorusTestReal W Y T Vt_enn ω ^ k) =ᵐ[P]
        fun ω => (X ω + t * L ^ d) ^ k := by
      filter_upwards [ae_blowUp_torusOccupation_box_eq hd hT hS] with ω hω
      congr 1
      unfold scaledTorusTestReal
      simp_rw [hVt_split]
      have hA_ind_m : Measurable (A.indicator (1 : Vec d → ℝ≥0∞)) := measurable_const.indicator hA
      have hB_ind_m : Measurable ((box (0 : Vec d) L).indicator (1 : Vec d → ℝ≥0∞)) :=
        measurable_const.indicator (box_measurable 0 L)
      rw [lintegral_add_left hA_ind_m, lintegral_const_mul _ hB_ind_m,
        lintegral_indicator_one hA, lintegral_indicator_one (box_measurable 0 L)]
      have hA_ne : blowUp L (torusOccupation W Y T ω) A ≠ ∞ :=
        ne_top_of_le_ne_top ENNReal.ofReal_ne_top ((measure_mono hAsub).trans_eq hω)
      have hbox_ne : ENNReal.ofReal t * blowUp L (torusOccupation W Y T ω) (box (0 : Vec d) L) ≠ ∞ := by
        rw [hω]
        exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
      rw [ENNReal.toReal_add hA_ne hbox_ne, hω, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal ht, ENNReal.toReal_ofReal hLd_pos.le]
    have htoReal_on : ∀ x ∈ box (0 : Vec d) L, (Vt_enn x).toReal = Vt x := fun x hx => by
      dsimp only [Vt_enn, boxTestENN]
      rw [Set.indicator_of_mem hx, ENNReal.toReal_ofReal (hVt_nn x hx)]
    have htoReal_nn : ∀ x ∈ box (0 : Vec d) L, 0 ≤ (Vt_enn x).toReal := fun x hx => by
      rw [htoReal_on x hx]; exact hVt_nn x hx
    have htoReal_le : ∀ x ∈ box (0 : Vec d) L, (Vt_enn x).toReal ≤ 1 + t := fun x hx => by
      rw [htoReal_on x hx]; exact hVt_le x hx
    have hVtR_meas : Measurable (fun x => (Vt_enn x).toReal) :=
      ENNReal.measurable_toReal.comp hVt_enn_meas
    rw [← integral_congr_ae hae_test, hmom,
      torusOrdered_eq_torusWeightedSum hd hL hL le_rfl (by linarith : 0 ≤ 1 + t)
        hVtR_meas htoReal_nn htoReal_le k hLd_pos.le le_rfl,
      torusWeightedSum_congr_on L (box_measurable 0 L) htoReal_on (L ^ d) k (L ^ d)]
  have heq_all := hLHS_poly.eq_of_eq_on_nonneg hRHS_poly heq_nn
  let c : ℝ := -(volume.real A / L ^ d)
  have hc_mul : c * L ^ d = -volume.real A := by
    dsimp only [c]
    field_simp [hLd_pos.ne']
  have hLHS_c : (fun ω => (X ω + c * L ^ d) ^ k) =
      fun ω => ((blowUp L (torusOccupation W Y T ω) A).toReal - volume.real A) ^ k := by
    funext ω
    rw [hc_mul, sub_eq_add_neg]
  have hF_c : (fun y : Vec d => f y + c) = fun x => A.indicator 1 x - volume.real A / L ^ d := by
    funext x
    dsimp only [f, c]
    ring
  refine ⟨hLHS_c ▸ hX_shift_int c, ?_⟩
  have hspec := heq_all c
  rwa [hLHS_c, hF_c] at hspec

end TorusSignedEq3

section TorusHigherMoments

variable {d : ℕ}

/-- One-gap domination function for the centered indicator `F = 1_A - |A|/L^d` on `box 0 L`
when `volume A ≤ ENNReal.ofReal (C * r ^ d)` (the auxiliary estimates Eq. (2)). -/
def torusFStepBound (d : ℕ) (C r t : ℝ) : ℝ :=
  2 * min 1 (torusHeatConst d * (2 * C) * r ^ d * t ^ (-(d : ℝ) / 2))

/-- Explicit dimensional constant in the time integral of `torusFStepBound`. -/
def torusFStepConst (d : ℕ) (C : ℝ) : ℝ :=
  2 * (1 + 2 * (torusHeatConst d * (2 * C)) / ((d : ℝ) - 2))

lemma torusFStepBound_nonneg {C r t : ℝ} (hC : 0 ≤ C) (hr : 0 ≤ r) (ht : 0 ≤ t) :
    0 ≤ torusFStepBound d C r t := by
  unfold torusFStepBound
  have htc : 0 ≤ torusHeatConst d := (torusHeatConst_pos d).le
  exact mul_nonneg (by norm_num) (le_min zero_le_one
    (mul_nonneg (by positivity) (Real.rpow_nonneg ht _)))

lemma torusFStepConst_ge_one (hd : 3 ≤ d) {C : ℝ} (hC : 0 ≤ C) :
    1 ≤ torusFStepConst d C := by
  have hd2 : (0 : ℝ) < (d : ℝ) - 2 := by
    have : (2 : ℝ) < (d : ℝ) := by exact_mod_cast (show 2 < d by omega)
    linarith
  have htc : 0 ≤ torusHeatConst d := (torusHeatConst_pos d).le
  have hterm : 0 ≤ 2 * (torusHeatConst d * (2 * C)) / ((d : ℝ) - 2) := by positivity
  unfold torusFStepConst
  linarith

lemma torusFStepConst_pos (hd : 3 ≤ d) {C : ℝ} (hC : 0 ≤ C) :
    0 < torusFStepConst d C :=
  lt_of_lt_of_le zero_lt_one (torusFStepConst_ge_one hd hC)

/-- Spatial `min` bound (the auxiliary estimates Eq. (2)) for `F = 1_A - |A|/L^d` on `box 0 L`. -/
lemma integral_abs_centeredTorusHeat_F_le {L C r : ℝ} (hL : 0 < L) (hC : 0 ≤ C) (hr : 0 ≤ r)
    {A : Set (Vec d)} (hA : MeasurableSet A) (hAsub : A ⊆ box (0 : Vec d) L)
    (hvol : volume A ≤ ENNReal.ofReal (C * r ^ d))
    {t : ℝ≥0} (ht : t ≠ 0) (x : Vec d) :
    let F : Vec d → ℝ := fun y => A.indicator 1 y - volume.real A / L ^ d
    ∫ y : Vec d in box (0 : Vec d) L, |centeredTorusHeat d L t (y - x) * F y| ≤
      torusFStepBound d C r (t : ℝ) := by
  dsimp only
  let c : ℝ := volume.real A / L ^ d
  let F : Vec d → ℝ := fun y => A.indicator 1 y - c
  have hLd_pos : 0 < L ^ d := pow_pos hL d
  have hc_nn : 0 ≤ c := div_nonneg ENNReal.toReal_nonneg hLd_pos.le
  have hvol_le_L : volume.real A ≤ L ^ d := by
    have h1 : volume.real A ≤ volume.real (box (0 : Vec d) L) :=
      ENNReal.toReal_mono (box_volume_finite 0 L) (measure_mono hAsub)
    rwa [box_real_volume 0 hL.le] at h1
  have hc_le1 : c ≤ 1 := (div_le_one hLd_pos).mpr hvol_le_L
  have hF_bd : ∀ y ∈ box (0 : Vec d) L, |F y| ≤ 1 := fun y _ => by
    dsimp only [F]
    by_cases hy : y ∈ A
    · rw [Set.indicator_of_mem hy, Pi.one_apply, abs_le]
      constructor <;> linarith
    · rw [Set.indicator_of_notMem hy, zero_sub, abs_neg, abs_of_nonneg hc_nn]
      exact hc_le1
  have hvol_real : volume.real A ≤ C * r ^ d := by
    have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hvol
    rwa [ENNReal.toReal_ofReal (by positivity)] at htr
  have hF_L1 : ∫ y : Vec d in box (0 : Vec d) L, |F y| ≤ 2 * C * r ^ d := by
    have hF_int : IntegrableOn (fun y : Vec d => A.indicator (1 : Vec d → ℝ) y + c)
        (box (0 : Vec d) L) :=
      ((integrableOn_const (C := (1 : ℝ)) (box_volume_finite 0 L)).indicator hA).add
        (integrableOn_const (box_volume_finite 0 L))
    have h1 : ∫ y : Vec d in box (0 : Vec d) L, |F y| ≤
        ∫ y : Vec d in box (0 : Vec d) L, (A.indicator (1 : Vec d → ℝ) y + c) := by
      refine integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _) hF_int ?_
      filter_upwards with y
      dsimp only [F]
      have h1_nn : 0 ≤ A.indicator (1 : Vec d → ℝ) y := by
        by_cases hy : y ∈ A <;> simp [hy]
      calc
        |A.indicator (1 : Vec d → ℝ) y - c| ≤ |A.indicator (1 : Vec d → ℝ) y| + |c| :=
          abs_sub _ _
        _ = A.indicator (1 : Vec d → ℝ) y + c := by
          rw [abs_of_nonneg h1_nn, abs_of_nonneg hc_nn]
    have hI1 : IntegrableOn (A.indicator (1 : Vec d → ℝ)) (box (0 : Vec d) L) :=
      (integrableOn_const (C := (1 : ℝ)) (box_volume_finite 0 L)).indicator hA
    have hIc : IntegrableOn (fun _ : Vec d => c) (box (0 : Vec d) L) :=
      integrableOn_const (C := c) (box_volume_finite 0 L)
    have h2 : ∫ y : Vec d in box (0 : Vec d) L, (A.indicator (1 : Vec d → ℝ) y + c) =
        2 * volume.real A := by
      rw [integral_add hI1 hIc,
        setIntegral_indicator hA, Set.inter_eq_right.mpr hAsub]
      simp only [Pi.one_apply, setIntegral_const, box_real_volume 0 hL.le, smul_eq_mul, mul_one]
      dsimp only [c]
      field_simp [hLd_pos.ne']
      ring
    linarith [h1, h2, hvol_real]
  have hH_int := integrableOn_abs_centeredTorusHeat_box hL ht 0 x L
  have hb1 : ∫ y : Vec d in box (0 : Vec d) L, |centeredTorusHeat d L t (y - x) * F y| ≤ 2 := by
    calc
      ∫ y : Vec d in box (0 : Vec d) L, |centeredTorusHeat d L t (y - x) * F y|
          ≤ ∫ y : Vec d in box (0 : Vec d) L, |centeredTorusHeat d L t (y - x)| := by
            refine integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _) hH_int ?_
            filter_upwards [ae_restrict_mem (box_measurable 0 L)] with y hy
            rw [abs_mul]
            simpa only [mul_one] using mul_le_mul_of_nonneg_left (hF_bd y hy) (abs_nonneg _)
      _ ≤ 2 := integral_abs_centeredTorusHeat_box_le hL le_rfl ht 0 x
  have hK_nn : 0 ≤ torusHeatConst d * (t : ℝ) ^ (-(d : ℝ) / 2) :=
    mul_nonneg (torusHeatConst_pos d).le (Real.rpow_nonneg (NNReal.coe_nonneg t) _)
  have hF_abs_int : IntegrableOn (fun y : Vec d => |F y|) (box (0 : Vec d) L) :=
    (integrableOn_const (C := (1 : ℝ)) (box_volume_finite 0 L)).mono'
      (((measurable_const.indicator hA).sub measurable_const).abs.aestronglyMeasurable)
      (by
        filter_upwards [ae_restrict_mem (box_measurable 0 L)] with y hy
        rw [Real.norm_eq_abs, abs_abs]
        exact hF_bd y hy)
  have hb2 : ∫ y : Vec d in box (0 : Vec d) L, |centeredTorusHeat d L t (y - x) * F y| ≤
      torusHeatConst d * (2 * C) * r ^ d * (t : ℝ) ^ (-(d : ℝ) / 2) := by
    calc
      ∫ y : Vec d in box (0 : Vec d) L, |centeredTorusHeat d L t (y - x) * F y|
          ≤ ∫ y : Vec d in box (0 : Vec d) L,
              (torusHeatConst d * (t : ℝ) ^ (-(d : ℝ) / 2)) * |F y| := by
            refine integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _)
              (hF_abs_int.const_mul _) ?_
            filter_upwards with y
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_right (abs_centeredTorusHeat_le hL ht (y - x)) (abs_nonneg _)
      _ = (torusHeatConst d * (t : ℝ) ^ (-(d : ℝ) / 2)) *
            ∫ y : Vec d in box (0 : Vec d) L, |F y| := integral_const_mul _ _
      _ ≤ (torusHeatConst d * (t : ℝ) ^ (-(d : ℝ) / 2)) * (2 * C * r ^ d) :=
            mul_le_mul_of_nonneg_left hF_L1 hK_nn
      _ = torusHeatConst d * (2 * C) * r ^ d * (t : ℝ) ^ (-(d : ℝ) / 2) := by ring
  unfold torusFStepBound
  rcases le_total 1 (torusHeatConst d * (2 * C) * r ^ d * (t : ℝ) ^ (-(d : ℝ) / 2)) with h1 | h1
  · rw [min_eq_left h1, mul_one]
    exact hb1
  · rw [min_eq_right h1]
    have hnn : 0 ≤ torusHeatConst d * (2 * C) * r ^ d * (t : ℝ) ^ (-(d : ℝ) / 2) := by
      have := (torusHeatConst_pos d).le; positivity
    linarith

lemma integrableOn_prod_torusFStepBound (hd : 3 ≤ d) {C r : ℝ} (hC : 0 ≤ C) (hr : 0 < r) (j : ℕ) :
    IntegrableOn (fun u : Fin j → ℝ => ∏ i : Fin j, torusFStepBound d C r (u i)) (posOrthant j) ∧
      ∫ u : Fin j → ℝ in posOrthant j, ∏ i : Fin j, torusFStepBound d C r (u i) ≤
        (torusFStepConst d C * r ^ 2) ^ j := by
  have hd2 : 2 < d := by omega
  have hK_nn : 0 ≤ torusHeatConst d * (2 * C) := by
    have := (torusHeatConst_pos d).le; positivity
  have h1_meas : Measurable (fun t : ℝ => torusFStepBound d C r t) := by
    unfold torusFStepBound
    exact measurable_const.mul
      (measurable_const.min (measurable_const.mul (measurable_id.pow_const _)))
  have hprod_meas : Measurable (fun u : Fin j → ℝ => ∏ i : Fin j, torusFStepBound d C r (u i)) :=
    Finset.measurable_prod Finset.univ fun i _ => h1_meas.comp (measurable_pi_apply i)
  have h1_lint : ∫⁻ t : ℝ in Set.Ioi (0 : ℝ), ENNReal.ofReal (torusFStepBound d C r t) ≤
      ENNReal.ofReal (torusFStepConst d C * r ^ 2) := by
    have heq : ∀ t : ℝ, ENNReal.ofReal (torusFStepBound d C r t) =
        ENNReal.ofReal 2 * ENNReal.ofReal
          (min 1 (torusHeatConst d * (2 * C) * r ^ d * t ^ (-(d : ℝ) / 2))) := fun t => by
      unfold torusFStepBound
      exact ENNReal.ofReal_mul (by norm_num)
    simp_rw [heq]
    have hm_min : Measurable (fun t : ℝ =>
        ENNReal.ofReal (min 1 (torusHeatConst d * (2 * C) * r ^ d * t ^ (-(d : ℝ) / 2)))) :=
      ENNReal.measurable_ofReal.comp
        (measurable_const.min (measurable_const.mul (measurable_id.pow_const _)))
    rw [lintegral_const_mul _ hm_min]
    have hmin := (lintegral_mono_set Set.Ioi_subset_Ici_self).trans
      (lintegral_min_one_rpow_le hd2 hK_nn hr)
    calc
      ENNReal.ofReal 2 *
          ∫⁻ t : ℝ in Set.Ioi (0 : ℝ),
            ENNReal.ofReal (min 1 (torusHeatConst d * (2 * C) * r ^ d * t ^ (-(d : ℝ) / 2)))
          ≤ ENNReal.ofReal 2 *
              ENNReal.ofReal ((1 + 2 * (torusHeatConst d * (2 * C)) / ((d : ℝ) - 2)) * r ^ 2) :=
            mul_le_mul_right hmin _
      _ = ENNReal.ofReal (torusFStepConst d C * r ^ 2) := by
            rw [← ENNReal.ofReal_mul (by norm_num)]
            congr 1
            unfold torusFStepConst
            ring
  have hlint_prod : ∫⁻ u : Fin j → ℝ in posOrthant j,
      ENNReal.ofReal (∏ i : Fin j, torusFStepBound d C r (u i)) ≤
      ENNReal.ofReal ((torusFStepConst d C * r ^ 2) ^ j) := by
    have hcongr : (fun u : Fin j → ℝ => ENNReal.ofReal (∏ i : Fin j, torusFStepBound d C r (u i))) =ᵐ[
        volume.restrict (posOrthant j)]
        fun u => ∏ i : Fin j, ENNReal.ofReal (torusFStepBound d C r (u i)) := by
      filter_upwards [ae_restrict_mem (measurableSet_posOrthant j)] with u hu
      exact ENNReal.ofReal_prod_of_nonneg fun i _ =>
        torusFStepBound_nonneg hC hr.le (le_of_lt (hu i (Set.mem_univ i)))
    rw [lintegral_congr_ae hcongr, volume_restrict_posOrthant,
      lintegral_pi_prod_fin (fun _ : Fin j => (volume : Measure ℝ).restrict (Set.Ioi (0 : ℝ)))
        (fun _ t => ENNReal.ofReal (torusFStepBound d C r t))
        (fun _ => ENNReal.measurable_ofReal.comp h1_meas)]
    calc
      ∏ _i : Fin j, ∫⁻ t : ℝ in Set.Ioi (0 : ℝ), ENNReal.ofReal (torusFStepBound d C r t)
          ≤ ∏ _i : Fin j, ENNReal.ofReal (torusFStepConst d C * r ^ 2) :=
            Finset.prod_le_prod fun _ _ => h1_lint
      _ = (ENNReal.ofReal (torusFStepConst d C * r ^ 2)) ^ j := by simp
      _ = ENNReal.ofReal ((torusFStepConst d C * r ^ 2) ^ j) :=
            (ENNReal.ofReal_pow (mul_nonneg (torusFStepConst_pos hd hC).le (sq_nonneg r)) j).symm
  have hnn : ∀ᵐ u : Fin j → ℝ ∂volume.restrict (posOrthant j),
      0 ≤ ∏ i : Fin j, torusFStepBound d C r (u i) := by
    filter_upwards [ae_restrict_mem (measurableSet_posOrthant j)] with u hu
    exact Finset.prod_nonneg fun i _ =>
      torusFStepBound_nonneg hC hr.le (le_of_lt (hu i (Set.mem_univ i)))
  have hint : IntegrableOn (fun u : Fin j → ℝ => ∏ i : Fin j, torusFStepBound d C r (u i))
      (posOrthant j) := by
    refine ⟨hprod_meas.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal hnn]
    exact hlint_prod.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hint, ?_⟩
  rw [← ENNReal.ofReal_le_ofReal_iff
      (pow_nonneg (mul_nonneg (torusFStepConst_pos hd hC).le (sq_nonneg r)) j),
    ofReal_integral_eq_lintegral_ofReal hint hnn]
  exact hlint_prod

/-- Product domination of `torusTail` for the centered indicator `F = 1_A - |A|/L^d`. -/
lemma abs_torusTail_F_le {L C r : ℝ} (hL : 0 < L) (hC : 0 ≤ C) (hr : 0 ≤ r)
    {A : Set (Vec d)} (hA : MeasurableSet A) (hAsub : A ⊆ box (0 : Vec d) L)
    (hvol : volume A ≤ ENNReal.ofReal (C * r ^ d)) :
    let F : Vec d → ℝ := fun y => A.indicator 1 y - volume.real A / L ^ d
    ∀ (j : ℕ) (u : Fin j → ℝ≥0), (∀ i : Fin j, u i ≠ 0) → ∀ x : Vec d,
      |torusTail d L (box (0 : Vec d) L) F j u x| ≤
        ∏ i : Fin j, torusFStepBound d C r (u i : ℝ)
  | 0, _, _, _ => by simp [torusTail]
  | j + 1, u, hu, x => by
      let F : Vec d → ℝ := fun y => A.indicator 1 y - volume.real A / L ^ d
      let u' : Fin j → ℝ≥0 := fun i => u i.succ
      let M : ℝ := ∏ i : Fin j, torusFStepBound d C r (u' i : ℝ)
      have hM_nn : 0 ≤ M :=
        Finset.prod_nonneg fun i _ => torusFStepBound_nonneg hC hr (NNReal.coe_nonneg _)
      have hH_int := integrableOn_abs_centeredTorusHeat_box hL (hu 0) 0 x L
      have hF_bd : ∀ y ∈ box (0 : Vec d) L, |F y| ≤ 1 := fun y _ => by
        have hLd_pos : 0 < L ^ d := pow_pos hL d
        have hc_nn : 0 ≤ volume.real A / L ^ d := div_nonneg ENNReal.toReal_nonneg hLd_pos.le
        have hvol_le_L : volume.real A ≤ L ^ d := by
          have h1 : volume.real A ≤ volume.real (box (0 : Vec d) L) :=
            ENNReal.toReal_mono (box_volume_finite 0 L) (measure_mono hAsub)
          rwa [box_real_volume 0 hL.le] at h1
        have hc_le1 : volume.real A / L ^ d ≤ 1 := (div_le_one hLd_pos).mpr hvol_le_L
        dsimp only [F]
        by_cases hy : y ∈ A
        · rw [Set.indicator_of_mem hy, Pi.one_apply, abs_le]; constructor <;> linarith
        · rw [Set.indicator_of_notMem hy, zero_sub, abs_neg, abs_of_nonneg hc_nn]; exact hc_le1
      have hHF_int : IntegrableOn (fun y : Vec d => |centeredTorusHeat d L (u 0) (y - x) * F y|)
          (box (0 : Vec d) L) := by
        refine hH_int.mono'
          ((measurable_centeredTorusHeat_sub hL (hu 0) x).mul
            ((measurable_const.indicator hA).sub measurable_const)).abs.aestronglyMeasurable ?_
        filter_upwards [ae_restrict_mem (box_measurable 0 L)] with y hy
        rw [Real.norm_eq_abs, abs_abs, abs_mul]
        simpa only [mul_one] using mul_le_mul_of_nonneg_left (hF_bd y hy) (abs_nonneg _)
      have h1 : |torusTail d L (box (0 : Vec d) L) F (j + 1) u x| ≤
          ∫ y : Vec d in box (0 : Vec d) L,
            |centeredTorusHeat d L (u 0) (y - x) * (F y * torusTail d L (box (0 : Vec d) L) F j u' y)| :=
        abs_integral_le_integral_abs
      have h2 : ∫ y : Vec d in box (0 : Vec d) L,
            |centeredTorusHeat d L (u 0) (y - x) * (F y * torusTail d L (box (0 : Vec d) L) F j u' y)| ≤
          (∫ y : Vec d in box (0 : Vec d) L, |centeredTorusHeat d L (u 0) (y - x) * F y|) * M := by
        rw [← integral_mul_const]
        refine integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _)
          (hHF_int.mul_const M) ?_
        filter_upwards with y
        rw [← mul_assoc, abs_mul]
        exact mul_le_mul_of_nonneg_left
          (abs_torusTail_F_le hL hC hr hA hAsub hvol j u' (fun i => hu i.succ) y) (abs_nonneg _)
      have h3 := integral_abs_centeredTorusHeat_F_le hL hC hr hA hAsub hvol (hu 0) x
      calc
        |torusTail d L (box (0 : Vec d) L) F (j + 1) u x|
            ≤ (∫ y : Vec d in box (0 : Vec d) L, |centeredTorusHeat d L (u 0) (y - x) * F y|) * M :=
              h1.trans h2
        _ ≤ torusFStepBound d C r (u 0 : ℝ) * M := mul_le_mul_of_nonneg_right h3 hM_nn
        _ = ∏ i : Fin (j + 1), torusFStepBound d C r (u i : ℝ) := by
              rw [Fin.prod_univ_succ]

/-- Singleton blocks vanish identically for the mean-zero test `F = 1_A - |A|/L^d`. -/
lemma torusBlock_F_zero {L : ℝ} (hL : 0 < L) {A : Set (Vec d)} (hA : MeasurableSet A)
    (hAsub : A ⊆ box (0 : Vec d) L) (u : Fin 0 → ℝ≥0) :
    torusBlock d L (box (0 : Vec d) L) (fun y => A.indicator 1 y - volume.real A / L ^ d) 0 u = 0 := by
  have hLd_pos : 0 < L ^ d := pow_pos hL d
  unfold torusBlock torusTail
  simp only [mul_one]
  have hI1 : IntegrableOn (A.indicator (1 : Vec d → ℝ)) (box (0 : Vec d) L) :=
    (integrableOn_const (C := (1 : ℝ)) (box_volume_finite 0 L)).indicator hA
  have hIc : IntegrableOn (fun _ : Vec d => volume.real A / L ^ d) (box (0 : Vec d) L) :=
    integrableOn_const (C := volume.real A / L ^ d) (box_volume_finite 0 L)
  rw [integral_sub hI1 hIc,
    setIntegral_indicator hA, Set.inter_eq_right.mpr hAsub]
  simp only [Pi.one_apply, setIntegral_const, box_real_volume 0 hL.le, smul_eq_mul, mul_one]
  field_simp [hLd_pos.ne']
  ring

/-- Product domination of `torusBlock` for `F = 1_A - |A|/L^d`. -/
lemma abs_torusBlock_F_le {L C r : ℝ} (hL : 0 < L) (hC : 0 ≤ C) (hr : 0 ≤ r)
    {A : Set (Vec d)} (hA : MeasurableSet A) (hAsub : A ⊆ box (0 : Vec d) L)
    (hvol : volume A ≤ ENNReal.ofReal (C * r ^ d))
    (j : ℕ) {u : Fin j → ℝ≥0} (hu : ∀ i : Fin j, u i ≠ 0) :
    let F : Vec d → ℝ := fun y => A.indicator 1 y - volume.real A / L ^ d
    |torusBlock d L (box (0 : Vec d) L) F j u| ≤
      (2 * C * r ^ d) * ∏ i : Fin j, torusFStepBound d C r (u i : ℝ) := by
  dsimp only
  let F : Vec d → ℝ := fun y => A.indicator 1 y - volume.real A / L ^ d
  let M : ℝ := ∏ i : Fin j, torusFStepBound d C r (u i : ℝ)
  have hM_nn : 0 ≤ M :=
    Finset.prod_nonneg fun i _ => torusFStepBound_nonneg hC hr (NNReal.coe_nonneg _)
  have hLd_pos : 0 < L ^ d := pow_pos hL d
  have hc_nn : 0 ≤ volume.real A / L ^ d := div_nonneg ENNReal.toReal_nonneg hLd_pos.le
  have hvol_le_L : volume.real A ≤ L ^ d := by
    have h1 : volume.real A ≤ volume.real (box (0 : Vec d) L) :=
      ENNReal.toReal_mono (box_volume_finite 0 L) (measure_mono hAsub)
    rwa [box_real_volume 0 hL.le] at h1
  have hc_le1 : volume.real A / L ^ d ≤ 1 := (div_le_one hLd_pos).mpr hvol_le_L
  have hvol_real : volume.real A ≤ C * r ^ d := by
    have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hvol
    rwa [ENNReal.toReal_ofReal (by positivity)] at htr
  have hF_bd : ∀ y ∈ box (0 : Vec d) L, |F y| ≤ 1 := fun y _ => by
    dsimp only [F]
    by_cases hy : y ∈ A
    · rw [Set.indicator_of_mem hy, Pi.one_apply, abs_le]; constructor <;> linarith
    · rw [Set.indicator_of_notMem hy, zero_sub, abs_neg, abs_of_nonneg hc_nn]; exact hc_le1
  have hF_abs_int : IntegrableOn (fun y : Vec d => |F y|) (box (0 : Vec d) L) :=
    (integrableOn_const (C := (1 : ℝ)) (box_volume_finite 0 L)).mono'
      (((measurable_const.indicator hA).sub measurable_const).abs.aestronglyMeasurable)
      (by
        filter_upwards [ae_restrict_mem (box_measurable 0 L)] with y hy
        rw [Real.norm_eq_abs, abs_abs]
        exact hF_bd y hy)
  have hF_L1 : ∫ y : Vec d in box (0 : Vec d) L, |F y| ≤ 2 * C * r ^ d := by
    have hF_int : IntegrableOn (fun y : Vec d => A.indicator (1 : Vec d → ℝ) y +
        volume.real A / L ^ d) (box (0 : Vec d) L) :=
      ((integrableOn_const (C := (1 : ℝ)) (box_volume_finite 0 L)).indicator hA).add
        (integrableOn_const (box_volume_finite 0 L))
    have h1 : ∫ y : Vec d in box (0 : Vec d) L, |F y| ≤
        ∫ y : Vec d in box (0 : Vec d) L,
          (A.indicator (1 : Vec d → ℝ) y + volume.real A / L ^ d) := by
      refine integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _) hF_int ?_
      filter_upwards with y
      dsimp only [F]
      have h1_nn : 0 ≤ A.indicator (1 : Vec d → ℝ) y := by
        by_cases hy : y ∈ A <;> simp [hy]
      calc
        |A.indicator (1 : Vec d → ℝ) y - volume.real A / L ^ d|
            ≤ |A.indicator (1 : Vec d → ℝ) y| + |volume.real A / L ^ d| := abs_sub _ _
        _ = A.indicator (1 : Vec d → ℝ) y + volume.real A / L ^ d := by
          rw [abs_of_nonneg h1_nn, abs_of_nonneg hc_nn]
    have hI1 : IntegrableOn (A.indicator (1 : Vec d → ℝ)) (box (0 : Vec d) L) :=
      (integrableOn_const (C := (1 : ℝ)) (box_volume_finite 0 L)).indicator hA
    have hIc : IntegrableOn (fun _ : Vec d => volume.real A / L ^ d) (box (0 : Vec d) L) :=
      integrableOn_const (C := volume.real A / L ^ d) (box_volume_finite 0 L)
    have h2 : ∫ y : Vec d in box (0 : Vec d) L,
        (A.indicator (1 : Vec d → ℝ) y + volume.real A / L ^ d) = 2 * volume.real A := by
      rw [integral_add hI1 hIc,
        setIntegral_indicator hA, Set.inter_eq_right.mpr hAsub]
      simp only [Pi.one_apply, setIntegral_const, box_real_volume 0 hL.le, smul_eq_mul, mul_one]
      field_simp [hLd_pos.ne']
      ring
    linarith [h1, h2, hvol_real]
  unfold torusBlock
  calc
    |∫ x : Vec d in box (0 : Vec d) L, F x * torusTail d L (box (0 : Vec d) L) F j u x|
        ≤ ∫ x : Vec d in box (0 : Vec d) L, |F x * torusTail d L (box (0 : Vec d) L) F j u x| :=
          abs_integral_le_integral_abs
    _ ≤ ∫ x : Vec d in box (0 : Vec d) L, |F x| * M := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _)
            (hF_abs_int.mul_const M) ?_
          filter_upwards with x
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (abs_torusTail_F_le hL hC hr hA hAsub hvol j u hu x)
            (abs_nonneg _)
    _ = (∫ x : Vec d in box (0 : Vec d) L, |F x|) * M := integral_mul_const M _
    _ ≤ (2 * C * r ^ d) * M := mul_le_mul_of_nonneg_right hF_L1 hM_nn

/-- Inductive scale-invariant bound on `torusWeighted` for the mean-zero test `F = 1_A - |A|/L^d`:
every singleton block vanishes, so every surviving block has length `j + 1 ≥ 2` and scales as
`Q^(j + 1)` with `Q = max (2 * C) 1 * torusFStepConst d C * r^((d + 2) / 2)`. -/
lemma abs_torusWeighted_F_le (hd : 3 ≤ d) {L C r : ℝ} (hL : 0 < L) (hC : 0 ≤ C) (hr : 1 ≤ r)
    {A : Set (Vec d)} (hA : MeasurableSet A) (hAsub : A ⊆ box (0 : Vec d) L)
    (hvol : volume A ≤ ENNReal.ofReal (C * r ^ d)) (m : ℕ) :
    let F : Vec d → ℝ := fun y => A.indicator 1 y - volume.real A / L ^ d
    let Q : ℝ := max (2 * C) 1 * torusFStepConst d C * r ^ (((d : ℝ) + 2) / 2)
    ∀ (b k : ℕ) {B : ℝ}, B ≤ L ^ d →
      |torusWeighted d L (box (0 : Vec d) L) F (L ^ d) m b k B| ≤ Q ^ k * (k : ℝ) ^ b
  | 0, k, B, hBL => by
      have hLd_pos : 0 < L ^ d := pow_pos hL d
      have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one hr
      have hQ_nn : 0 ≤ max (2 * C) 1 * torusFStepConst d C * r ^ (((d : ℝ) + 2) / 2) := by
        have h1 : (0 : ℝ) ≤ max (2 * C) 1 := le_trans zero_le_one (le_max_right _ _)
        exact mul_nonneg (mul_nonneg h1 (torusFStepConst_pos hd hC).le)
          (Real.rpow_nonneg hr_pos.le _)
      by_cases hk : k = 0
      · subst hk
        by_cases hB : 0 ≤ B
        · simp only [torusWeighted, true_and, hB, if_true, pow_zero, mul_one]
          have h0 : 0 ≤ max 0 (B / L ^ d) := le_max_left 0 _
          have h1 : max 0 (B / L ^ d) ≤ 1 := max_le zero_le_one ((div_le_one hLd_pos).mpr hBL)
          rw [abs_of_nonneg (pow_nonneg h0 m)]
          exact pow_le_one₀ h0 h1
        · simp [torusWeighted, hB]
      · simp only [torusWeighted, hk, false_and, if_false, abs_zero, pow_zero, mul_one]
        exact pow_nonneg hQ_nn k
  | b + 1, k, B, hBL => by
      let F : Vec d → ℝ := fun y => A.indicator 1 y - volume.real A / L ^ d
      let Q : ℝ := max (2 * C) 1 * torusFStepConst d C * r ^ (((d : ℝ) + 2) / 2)
      have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one hr
      have hstep_ge1 : 1 ≤ torusFStepConst d C := torusFStepConst_ge_one hd hC
      have hQ_nn : 0 ≤ Q := by
        have h1 : (0 : ℝ) ≤ max (2 * C) 1 := le_trans zero_le_one (le_max_right _ _)
        exact mul_nonneg (mul_nonneg h1 (torusFStepConst_pos hd hC).le)
          (Real.rpow_nonneg hr_pos.le _)
      unfold torusWeighted
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hterm : ∀ j ∈ Finset.range k,
          |∫ u : Fin j → ℝ in posOrthant j,
              torusBlock d L (box (0 : Vec d) L) F j (fun i => (u i).toNNReal) *
                torusWeighted d L (box (0 : Vec d) L) F (L ^ d) m b (k - 1 - j)
                  (B - ∑ i : Fin j, u i)| ≤
            Q ^ k * (k : ℝ) ^ b := by
        intro j hj
        have hj_lt : j < k := Finset.mem_range.mp hj
        cases j with
        | zero =>
            have h0 : ∀ u : Fin 0 → ℝ,
                torusBlock d L (box (0 : Vec d) L) F 0 (fun i => (u i).toNNReal) = 0 :=
              fun u => torusBlock_F_zero hL hA hAsub _
            simp only [h0, zero_mul, integral_zero, abs_zero]
            exact mul_nonneg (pow_nonneg hQ_nn k) (pow_nonneg (Nat.cast_nonneg k) b)
        | succ j' =>
            let j : ℕ := j' + 1
            have hj1 : 1 ≤ j := Nat.succ_pos j'
            let M_b : ℝ := Q ^ (k - 1 - j) * ((k - 1 - j : ℕ) : ℝ) ^ b
            have hM_nn : 0 ≤ M_b :=
              mul_nonneg (pow_nonneg hQ_nn _) (pow_nonneg (Nat.cast_nonneg _) b)
            obtain ⟨hint_prod, hle_prod⟩ := integrableOn_prod_torusFStepBound hd hC hr_pos j
            have h1 :
                |∫ u : Fin j → ℝ in posOrthant j,
                    torusBlock d L (box (0 : Vec d) L) F j (fun i => (u i).toNNReal) *
                      torusWeighted d L (box (0 : Vec d) L) F (L ^ d) m b (k - 1 - j)
                        (B - ∑ i : Fin j, u i)| ≤
                  ∫ u : Fin j → ℝ in posOrthant j,
                    ((2 * C * r ^ d) * M_b) * ∏ i : Fin j, torusFStepBound d C r (u i) := by
              refine (abs_integral_le_integral_abs).trans ?_
              refine integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _)
                (hint_prod.const_mul _) ?_
              filter_upwards [ae_restrict_mem (measurableSet_posOrthant j)] with u hu
              have hu_ne : ∀ i : Fin j, (u i).toNNReal ≠ 0 := fun i =>
                (Real.toNNReal_pos.mpr (hu i (Set.mem_univ _))).ne'
              have hsum_nn : 0 ≤ ∑ i : Fin j, u i :=
                Finset.sum_nonneg fun i _ => le_of_lt (hu i (Set.mem_univ _))
              have hblk := abs_torusBlock_F_le hL hC hr_pos.le hA hAsub hvol j hu_ne
              have hcoe : ∀ i : Fin j, ((u i).toNNReal : ℝ) = u i := fun i =>
                Real.coe_toNNReal (u i) (le_of_lt (hu i (Set.mem_univ _)))
              simp_rw [hcoe] at hblk
              have hwt := abs_torusWeighted_F_le hd hL hC hr hA hAsub hvol m b (k - 1 - j)
                (by linarith : B - ∑ i, u i ≤ L ^ d)
              rw [abs_mul]
              calc
                |torusBlock d L (box (0 : Vec d) L) F j (fun i => (u i).toNNReal)| *
                    |torusWeighted d L (box (0 : Vec d) L) F (L ^ d) m b (k - 1 - j)
                      (B - ∑ i : Fin j, u i)|
                    ≤ ((2 * C * r ^ d) * ∏ i : Fin j, torusFStepBound d C r (u i)) * M_b :=
                      mul_le_mul hblk hwt (abs_nonneg _)
                        (mul_nonneg (by positivity) (Finset.prod_nonneg fun i _ =>
                          torusFStepBound_nonneg hC hr_pos.le (le_of_lt (hu i (Set.mem_univ _)))))
                _ = ((2 * C * r ^ d) * M_b) * ∏ i : Fin j, torusFStepBound d C r (u i) := by ring
            have h2C_le : 2 * C ≤ (max (2 * C) 1) ^ (j + 1) := by
              have h1 : 1 ≤ max (2 * C) 1 := le_max_right _ _
              calc
                2 * C ≤ max (2 * C) 1 := le_max_left _ _
                _ = (max (2 * C) 1) ^ 1 := (pow_one _).symm
                _ ≤ (max (2 * C) 1) ^ (j + 1) := pow_le_pow_right₀ h1 (by omega)
            have hstep_le : (torusFStepConst d C) ^ j ≤ (torusFStepConst d C) ^ (j + 1) :=
              pow_le_pow_right₀ hstep_ge1 (Nat.le_succ j)
            have hr_le : r ^ d * (r ^ 2) ^ j ≤ (r ^ (((d : ℝ) + 2) / 2)) ^ (j + 1) := by
              have ha : r ^ d * (r ^ 2) ^ j = r ^ (d + 2 * j) := by
                rw [← pow_mul, ← pow_add]
              have hb : (r ^ (((d : ℝ) + 2) / 2)) ^ (j + 1) =
                  r ^ ((((d : ℝ) + 2) / 2) * ((j + 1 : ℕ) : ℝ)) := by
                rw [← Real.rpow_natCast (r ^ (((d : ℝ) + 2) / 2)) (j + 1),
                  ← Real.rpow_mul hr_pos.le]
              have hexp : ((d + 2 * j : ℕ) : ℝ) ≤ (((d : ℝ) + 2) / 2) * ((j + 1 : ℕ) : ℝ) := by
                have hj1' : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj1
                have hd3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
                push_cast
                nlinarith
              rw [ha, hb, ← Real.rpow_natCast r (d + 2 * j)]
              exact Real.rpow_le_rpow_of_exponent_le hr hexp
            have hQblk : (2 * C * r ^ d) * (torusFStepConst d C * r ^ 2) ^ j ≤ Q ^ (j + 1) := by
              dsimp only [Q]
              rw [mul_pow, mul_pow, mul_pow]
              have hstep_nn : 0 ≤ (torusFStepConst d C) ^ j :=
                pow_nonneg (torusFStepConst_pos hd hC).le j
              have hr_nn : 0 ≤ r ^ d * (r ^ 2) ^ j := by positivity
              calc
                (2 * C * r ^ d) * (torusFStepConst d C ^ j * (r ^ 2) ^ j)
                    = (2 * C) * torusFStepConst d C ^ j * (r ^ d * (r ^ 2) ^ j) := by ring
                _ ≤ (max (2 * C) 1) ^ (j + 1) * (torusFStepConst d C) ^ (j + 1) *
                      (r ^ (((d : ℝ) + 2) / 2)) ^ (j + 1) := by
                    have h12 := mul_le_mul h2C_le hstep_le hstep_nn (by positivity)
                    exact mul_le_mul h12 hr_le hr_nn (by positivity)
            have hkb : ((k - 1 - j : ℕ) : ℝ) ^ b ≤ (k : ℝ) ^ b := by
              refine pow_le_pow_left₀ (Nat.cast_nonneg _) ?_ b
              exact_mod_cast (show k - 1 - j ≤ k by omega)
            have hexp_k : (j + 1) + (k - 1 - j) = k := by omega
            calc
              |∫ u : Fin j → ℝ in posOrthant j,
                  torusBlock d L (box (0 : Vec d) L) F j (fun i => (u i).toNNReal) *
                    torusWeighted d L (box (0 : Vec d) L) F (L ^ d) m b (k - 1 - j)
                      (B - ∑ i : Fin j, u i)|
                  ≤ ∫ u : Fin j → ℝ in posOrthant j,
                      ((2 * C * r ^ d) * M_b) * ∏ i : Fin j, torusFStepBound d C r (u i) := h1
              _ = ((2 * C * r ^ d) * M_b) *
                    ∫ u : Fin j → ℝ in posOrthant j, ∏ i : Fin j, torusFStepBound d C r (u i) :=
                    integral_const_mul _ _
              _ ≤ ((2 * C * r ^ d) * M_b) * (torusFStepConst d C * r ^ 2) ^ j :=
                    mul_le_mul_of_nonneg_left hle_prod (by positivity)
              _ = ((2 * C * r ^ d) * (torusFStepConst d C * r ^ 2) ^ j) * M_b := by ring
              _ ≤ Q ^ (j + 1) * M_b := mul_le_mul_of_nonneg_right hQblk hM_nn
              _ = (Q ^ (j + 1) * Q ^ (k - 1 - j)) * ((k - 1 - j : ℕ) : ℝ) ^ b := by
                    dsimp only [M_b]; ring
              _ = Q ^ k * ((k - 1 - j : ℕ) : ℝ) ^ b := by rw [← pow_add, hexp_k]
              _ ≤ Q ^ k * (k : ℝ) ^ b := mul_le_mul_of_nonneg_left hkb (pow_nonneg hQ_nn k)
      calc
        ∑ j ∈ Finset.range k,
            |∫ u : Fin j → ℝ in posOrthant j,
                torusBlock d L (box (0 : Vec d) L) F j (fun i => (u i).toNNReal) *
                  torusWeighted d L (box (0 : Vec d) L) F (L ^ d) m b (k - 1 - j)
                    (B - ∑ i : Fin j, u i)|
            ≤ ∑ _j ∈ Finset.range k, Q ^ k * (k : ℝ) ^ b := Finset.sum_le_sum hterm
        _ = (k : ℝ) * (Q ^ k * (k : ℝ) ^ b) := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ = Q ^ k * (k : ℝ) ^ (b + 1) := by rw [pow_succ']; ring

/-- Explicit constant in the even-order `2 * m` centered moment bound for blown-up torus
occupation. Depends only on `d`, `C`, and `m`. -/
def torusHigherMomentConst (d : ℕ) (C : ℝ) (m : ℕ) : ℝ :=
  ((2 * m).factorial : ℝ) * Real.exp ((2 * m : ℕ) : ℝ) *
    (max (2 * C) 1 * torusFStepConst d C) ^ (2 * m)

lemma torusHigherMomentConst_pos (hd : 3 ≤ d) {C : ℝ} (hC : 0 ≤ C) (m : ℕ) :
    0 < torusHigherMomentConst d C m := by
  unfold torusHigherMomentConst
  have hstep : 0 < torusFStepConst d C := torusFStepConst_pos hd hC
  have hmax : (0 : ℝ) < max (2 * C) 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hfac : (0 : ℝ) < ((2 * m).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos (2 * m)
  positivity

/-- Explicit constant in the real-order `h ≥ 1` centered moment bound for blown-up torus
occupation. Depends only on `d`, `C`, and `h`. -/
def torusRpowMomentConst (d : ℕ) (C h : ℝ) : ℝ :=
  (torusHigherMomentConst d C (Nat.ceil (h / 2))) ^
    (h / (2 * (Nat.ceil (h / 2) : ℝ)))

lemma torusRpowMomentConst_pos (hd : 3 ≤ d) {C : ℝ} (hC : 0 ≤ C) (h : ℝ) :
    0 < torusRpowMomentConst d C h :=
  Real.rpow_pos_of_pos (torusHigherMomentConst_pos hd hC _) _

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  {W : Motion d Ω} {Y : ℕ → Ω → Vec d}

/-- Even-order centered moment bound (the auxiliary estimates §3) for the blown-up torus occupation
measure on ANY Borel subset `A ⊆ box 0 (lengthAt d T)` with
`volume A ≤ ENNReal.ofReal (C * r ^ d)` (`1 ≤ r`), with no lower bound on `volume A` and
explicit constant uniform in real horizons `T > 0`, `r ≥ 1`, `A`, and `(P, W, Y)`. -/
theorem torus_blowUp_even_moment_le (hd : 3 ≤ d) {T : ℝ} (hT : 0 < T)
    (hS : BrownianSample P W Y (phase d))
    {A : Set (Vec d)} (hA : MeasurableSet A)
    (hAsub : A ⊆ box (0 : Vec d) (lengthAt d T))
    {C r : ℝ} (hC : 0 ≤ C) (hr : 1 ≤ r)
    (hvol : volume A ≤ ENNReal.ofReal (C * r ^ d)) (m : ℕ) :
    Integrable (fun ω => ((blowUp (lengthAt d T) (torusOccupation W Y T ω) A).toReal -
        volume.real A) ^ (2 * m)) P ∧
      ∫ ω, ((blowUp (lengthAt d T) (torusOccupation W Y T ω) A).toReal -
          volume.real A) ^ (2 * m) ∂P ≤
        torusHigherMomentConst d C m * r ^ ((d + 2) * m) := by
  let L : ℝ := lengthAt d T
  have hL : 0 < L := Real.rpow_pos_of_pos hT _
  have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one hr
  have hexact := torus_centered_moment_eq_weightedSum hd hT hS hA hAsub (2 * m)
  refine ⟨hexact.1, ?_⟩
  rw [hexact.2]
  let F : Vec d → ℝ := fun y => A.indicator 1 y - volume.real A / L ^ d
  let Q : ℝ := max (2 * C) 1 * torusFStepConst d C * r ^ (((d : ℝ) + 2) / 2)
  have hQ_nn : 0 ≤ Q := by
    have h1 : (0 : ℝ) ≤ max (2 * C) 1 := le_trans zero_le_one (le_max_right _ _)
    exact mul_nonneg (mul_nonneg h1 (torusFStepConst_pos hd hC).le) (Real.rpow_nonneg hr_pos.le _)
  have hsum_le : |torusWeightedSum d L (box (0 : Vec d) L) F (L ^ d) (2 * m) (L ^ d)| ≤
      Q ^ (2 * m) * Real.exp ((2 * m : ℕ) : ℝ) := by
    unfold torusWeightedSum
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hterm : ∀ b ∈ Finset.range (2 * m + 1),
        |torusWeighted d L (box (0 : Vec d) L) F (L ^ d) b b (2 * m) (L ^ d) / (b.factorial : ℝ)| ≤
          Q ^ (2 * m) * (((2 * m : ℕ) : ℝ) ^ b / (b.factorial : ℝ)) := by
      intro b _
      have hfac_abs : |(b.factorial : ℝ)| = (b.factorial : ℝ) :=
        abs_of_nonneg (Nat.cast_nonneg _)
      rw [abs_div, hfac_abs, ← mul_div_assoc]
      exact div_le_div_of_nonneg_right
        (abs_torusWeighted_F_le hd hL hC hr hA hAsub hvol b b (2 * m) le_rfl)
        (Nat.cast_nonneg _)
    calc
      ∑ b ∈ Finset.range (2 * m + 1),
          |torusWeighted d L (box (0 : Vec d) L) F (L ^ d) b b (2 * m) (L ^ d) / (b.factorial : ℝ)|
          ≤ ∑ b ∈ Finset.range (2 * m + 1),
              Q ^ (2 * m) * (((2 * m : ℕ) : ℝ) ^ b / (b.factorial : ℝ)) :=
            Finset.sum_le_sum hterm
      _ = Q ^ (2 * m) * ∑ b ∈ Finset.range (2 * m + 1),
            ((2 * m : ℕ) : ℝ) ^ b / (b.factorial : ℝ) := (Finset.mul_sum _ _ _).symm
      _ ≤ Q ^ (2 * m) * Real.exp ((2 * m : ℕ) : ℝ) :=
            mul_le_mul_of_nonneg_left
              (Real.sum_le_exp_of_nonneg (Nat.cast_nonneg (2 * m)) (2 * m + 1))
              (pow_nonneg hQ_nn (2 * m))
  have hQ2m :
      Q ^ (2 * m) = (max (2 * C) 1 * torusFStepConst d C) ^ (2 * m) * r ^ ((d + 2) * m) := by
    dsimp only [Q]
    rw [mul_pow, ← Real.rpow_natCast (r ^ (((d : ℝ) + 2) / 2)) (2 * m),
      ← Real.rpow_mul hr_pos.le, ← Real.rpow_natCast r ((d + 2) * m)]
    congr 2
    push_cast
    ring
  calc
    ((2 * m).factorial : ℝ) *
        torusWeightedSum d L (box (0 : Vec d) L) F (L ^ d) (2 * m) (L ^ d)
        ≤ ((2 * m).factorial : ℝ) *
            |torusWeightedSum d L (box (0 : Vec d) L) F (L ^ d) (2 * m) (L ^ d)| :=
          mul_le_mul_of_nonneg_left (le_abs_self _) (Nat.cast_nonneg _)
    _ ≤ ((2 * m).factorial : ℝ) * (Q ^ (2 * m) * Real.exp ((2 * m : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left hsum_le (Nat.cast_nonneg _)
    _ = torusHigherMomentConst d C m * r ^ ((d + 2) * m) := by
          rw [hQ2m]
          unfold torusHigherMomentConst
          ring

/-- Real-order `h ≥ 1` centered moment bound (the auxiliary estimates §3) for the blown-up torus
occupation measure on ANY Borel subset `A ⊆ box 0 (lengthAt d T)` with
`volume A ≤ ENNReal.ofReal (C * r ^ d)` (`1 ≤ r`), uniform in real horizons `T > 0`. -/
theorem torus_blowUp_rpow_moment_le (hd : 3 ≤ d) {T : ℝ} (hT : 0 < T)
    (hS : BrownianSample P W Y (phase d))
    {A : Set (Vec d)} (hA : MeasurableSet A)
    (hAsub : A ⊆ box (0 : Vec d) (lengthAt d T))
    {C r h : ℝ} (hC : 0 ≤ C) (hr : 1 ≤ r) (hh : 1 ≤ h)
    (hvol : volume A ≤ ENNReal.ofReal (C * r ^ d)) :
    Integrable (fun ω => |(blowUp (lengthAt d T) (torusOccupation W Y T ω) A).toReal -
        volume.real A| ^ h) P ∧
      ∫ ω, |(blowUp (lengthAt d T) (torusOccupation W Y T ω) A).toReal -
          volume.real A| ^ h ∂P ≤
        torusRpowMomentConst d C h * r ^ ((((d : ℝ) + 2) / 2) * h) := by
  have : IsProbabilityMeasure P := brownianSample_isProbabilityMeasure hS
  have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one hr
  have hh_pos : 0 < h := lt_of_lt_of_le zero_lt_one hh
  let m : ℕ := Nat.ceil (h / 2)
  have hm_ge1 : 1 ≤ m := by
    change 1 ≤ Nat.ceil (h / 2)
    exact Nat.ceil_pos.mpr (by linarith)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hm_ge1)
  have hle_2m : h ≤ (2 * m : ℝ) := by
    have hceil : h / 2 ≤ (m : ℝ) := Nat.le_ceil (h / 2)
    linarith
  have heven := torus_blowUp_even_moment_le hd hT hS hA hAsub hC hr hvol m
  have hmeas_occ : AEMeasurable (fun ω =>
      (blowUp (lengthAt d T) (torusOccupation W Y T ω) A).toReal) P := by
    simp_rw [blowUp_apply_toReal (lengthAt d T) _ hA]
    have hB : MeasurableSet ((lengthAt d T • ·) ⁻¹' A) :=
      hA.preimage (measurable_const_smul (lengthAt d T))
    exact aemeasurable_const.mul (ENNReal.measurable_toReal.comp_aemeasurable
      ((Measure.measurable_coe hB).comp_aemeasurable
        (brownianSample_aemeasurable_torusOccupation hS T)))
  have hmeas_diff : AEStronglyMeasurable
      (fun ω => (blowUp (lengthAt d T) (torusOccupation W Y T ω) A).toReal - volume.real A) P :=
    (hmeas_occ.sub aemeasurable_const).aestronglyMeasurable
  have hlyap := integral_abs_rpow_le_even_moment hmeas_diff hh_pos hm_ge1 hle_2m heven.1
  refine ⟨hlyap.1, hlyap.2.trans ?_⟩
  have hθ_nn : 0 ≤ h / (2 * (m : ℝ)) := by positivity
  have hI_nn : 0 ≤ ∫ ω, ((blowUp (lengthAt d T) (torusOccupation W Y T ω) A).toReal -
      volume.real A) ^ (2 * m) ∂P :=
    integral_nonneg fun ω => by
      rw [pow_mul]
      exact pow_nonneg (sq_nonneg _) m
  have hpow := Real.rpow_le_rpow hI_nn heven.2 hθ_nn
  refine hpow.trans_eq ?_
  rw [Real.mul_rpow (torusHigherMomentConst_pos hd hC m).le (pow_nonneg hr_pos.le _),
    ← Real.rpow_natCast r ((d + 2) * m), ← Real.rpow_mul hr_pos.le]
  congr 1
  congr 1
  push_cast
  field_simp [hm_pos.ne']

/-- Specialized even-order centered moment bound on any cube `box x r ⊆ box 0 (lengthAt d T)`. -/
theorem torus_blowUp_box_even_moment_le (hd : 3 ≤ d) {T : ℝ} (hT : 0 < T)
    (hS : BrownianSample P W Y (phase d))
    {x : Vec d} {r : ℝ} (hr : 1 ≤ r)
    (hsub : box x r ⊆ box (0 : Vec d) (lengthAt d T)) (m : ℕ) :
    Integrable (fun ω => ((blowUp (lengthAt d T) (torusOccupation W Y T ω) (box x r)).toReal -
        r ^ d) ^ (2 * m)) P ∧
      ∫ ω, ((blowUp (lengthAt d T) (torusOccupation W Y T ω) (box x r)).toReal -
          r ^ d) ^ (2 * m) ∂P ≤
        torusHigherMomentConst d 1 m * r ^ ((d + 2) * m) := by
  have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one hr
  have hvol : (volume : Measure (Vec d)) (box x r) ≤ ENNReal.ofReal (1 * r ^ d) := by
    rw [box_volume, one_mul, ENNReal.ofReal_pow hr_pos.le]
  have h := torus_blowUp_even_moment_le hd hT hS (box_measurable x r) hsub zero_le_one hr hvol m
  rwa [box_real_volume x hr_pos.le] at h

/-- Specialized real-order `h ≥ 1` centered moment bound on any cube
`box x r ⊆ box 0 (lengthAt d T)` at scale `1 ≤ r`. -/
theorem torus_blowUp_box_rpow_moment_le (hd : 3 ≤ d) {T : ℝ} (hT : 0 < T)
    (hS : BrownianSample P W Y (phase d))
    {x : Vec d} {r h : ℝ} (hr : 1 ≤ r) (hh : 1 ≤ h)
    (hsub : box x r ⊆ box (0 : Vec d) (lengthAt d T)) :
    Integrable (fun ω => |(blowUp (lengthAt d T) (torusOccupation W Y T ω) (box x r)).toReal -
        r ^ d| ^ h) P ∧
      ∫ ω, |(blowUp (lengthAt d T) (torusOccupation W Y T ω) (box x r)).toReal -
          r ^ d| ^ h ∂P ≤
        torusRpowMomentConst d 1 h * r ^ ((((d : ℝ) + 2) / 2) * h) := by
  have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one hr
  have hvol : (volume : Measure (Vec d)) (box x r) ≤ ENNReal.ofReal (1 * r ^ d) := by
    rw [box_volume, one_mul, ENNReal.ofReal_pow hr_pos.le]
  have hres := torus_blowUp_rpow_moment_le hd hT hS (box_measurable x r) hsub zero_le_one hr hh hvol
  rwa [box_real_volume x hr_pos.le] at hres

/-- Markov deviation tail bound for blown-up torus occupation on any measurable
`A ⊆ box 0 (lengthAt d T)` with `volume A ≤ ENNReal.ofReal (C * r ^ d)` (`1 ≤ r`). -/
theorem torus_blowUp_dev_prob_le (hd : 3 ≤ d) {T : ℝ} (hT : 0 < T)
    (hS : BrownianSample P W Y (phase d))
    {A : Set (Vec d)} (hA : MeasurableSet A)
    (hAsub : A ⊆ box (0 : Vec d) (lengthAt d T))
    {C r δ : ℝ} (hC : 0 ≤ C) (hr : 1 ≤ r) (hδ : 0 < δ)
    (hvol : volume A ≤ ENNReal.ofReal (C * r ^ d)) (m : ℕ) :
    (P {ω | δ ≤ |(blowUp (lengthAt d T) (torusOccupation W Y T ω) A).toReal -
        volume.real A|}).toReal ≤
      torusHigherMomentConst d C m * r ^ ((d + 2) * m) / δ ^ (2 * m) := by
  have heven := torus_blowUp_even_moment_le hd hT hS hA hAsub hC hr hvol m
  exact (prob_abs_ge_le_even_moment hδ m heven.1).trans
    (div_le_div_of_nonneg_right heven.2 (pow_nonneg hδ.le (2 * m)))

/-- Polynomial-in-`r⁻¹` Markov bound on the low-mass event `ζ_L(box x r) < r^d / 2` for blown-up
torus occupation at any positive real horizon `T > 0`. -/
theorem torus_blowUp_box_low_mass_prob_le (hd : 3 ≤ d) {T : ℝ} (hT : 0 < T)
    (hS : BrownianSample P W Y (phase d))
    {x : Vec d} {r : ℝ} (hr : 1 ≤ r)
    (hsub : box x r ⊆ box (0 : Vec d) (lengthAt d T)) (m : ℕ) :
    (P {ω | (blowUp (lengthAt d T) (torusOccupation W Y T ω) (box x r)).toReal < r ^ d / 2}).toReal ≤
      (2 : ℝ) ^ (2 * m) * torusHigherMomentConst d 1 m * r ^ (-(((d - 2) * m : ℕ) : ℝ)) := by
  have : IsProbabilityMeasure P := brownianSample_isProbabilityMeasure hS
  have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one hr
  have hδ : 0 < r ^ d / 2 := div_pos (pow_pos hr_pos d) two_pos
  have hvol : (volume : Measure (Vec d)) (box x r) ≤ ENNReal.ofReal (1 * r ^ d) := by
    rw [box_volume, one_mul, ENNReal.ofReal_pow hr_pos.le]
  have hsub_ev :
      {ω | (blowUp (lengthAt d T) (torusOccupation W Y T ω) (box x r)).toReal < r ^ d / 2} ⊆
        {ω | r ^ d / 2 ≤ |(blowUp (lengthAt d T) (torusOccupation W Y T ω) (box x r)).toReal -
          volume.real (box x r)|} := by
    intro ω hω
    change (blowUp (lengthAt d T) (torusOccupation W Y T ω) (box x r)).toReal < r ^ d / 2 at hω
    change r ^ d / 2 ≤ |(blowUp (lengthAt d T) (torusOccupation W Y T ω) (box x r)).toReal -
      volume.real (box x r)|
    rw [box_real_volume x hr_pos.le]
    have hle : r ^ d / 2 ≤
        -((blowUp (lengthAt d T) (torusOccupation W Y T ω) (box x r)).toReal - r ^ d) := by
      linarith
    exact hle.trans (neg_le_abs _)
  have hmono :
      (P {ω | (blowUp (lengthAt d T) (torusOccupation W Y T ω) (box x r)).toReal < r ^ d / 2}).toReal ≤
        (P {ω | r ^ d / 2 ≤ |(blowUp (lengthAt d T) (torusOccupation W Y T ω) (box x r)).toReal -
          volume.real (box x r)|}).toReal :=
    ENNReal.toReal_mono (measure_ne_top P _) (measure_mono hsub_ev)
  have hdev := torus_blowUp_dev_prob_le hd hT hS (box_measurable x r) hsub zero_le_one hr hδ hvol m
  refine (hmono.trans hdev).trans_eq ?_
  have hexp : (((d + 2) * m : ℕ) : ℝ) - ((d * (2 * m) : ℕ) : ℝ) = -(((d - 2) * m : ℕ) : ℝ) := by
    have hd2 : 2 ≤ d := by omega
    have hsub_d : ((d - 2 : ℕ) : ℝ) = (d : ℝ) - 2 := Nat.cast_sub hd2
    push_cast
    rw [hsub_d]
    ring
  calc
    torusHigherMomentConst d 1 m * r ^ ((d + 2) * m) / (r ^ d / 2) ^ (2 * m)
        = (2 : ℝ) ^ (2 * m) * torusHigherMomentConst d 1 m *
            (r ^ (((d + 2) * m : ℕ) : ℝ) / r ^ ((d * (2 * m) : ℕ) : ℝ)) := by
          rw [div_pow, ← pow_mul, Real.rpow_natCast, Real.rpow_natCast]
          field_simp
    _ = (2 : ℝ) ^ (2 * m) * torusHigherMomentConst d 1 m * r ^ (-(((d - 2) * m : ℕ) : ℝ)) := by
          rw [← Real.rpow_sub hr_pos, hexp]

end TorusHigherMoments

end

end SharpTorus
