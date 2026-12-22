module

public import Torus.Weak
public import Torus.Compat

@[expose] public section

/-!
# Finite-mesh transport interfaces

Routes ranked before formalizing the mesh reduction:

1. **Abstract continuous mesh functional + second-moment weak convergence (adopted).**
   For a fixed finite grid, the mesh Euclidean cost is a continuous function of
   the vector of cell masses.  Its linear growth in the total mass, together
   with a uniform second moment of that total mass, makes truncation and weak
   convergence of the mass vectors sufficient.  This file proves that generic
   convergence theorem first, with the exact interfaces needed downstream.
2. **Direct finite linear-program continuity of each mesh cost.**
   One can prove Lipschitz continuity of the finite transport cost in the mass
   vector by trimming rows and columns.  This is the next layer and is not
   needed for the generic weak-convergence statement.
3. **Portmanteau directly on laws of random finite measures.**
   This avoids finite-dimensional mass charts but needs a topology and moment
   theory on measures on the box already before the mesh approximation.

The theorem below is the first compiled component: it converges expectations
of any continuous functional `F` of a finite mass vector, assuming linear
growth in the total absolute mass and a uniform second-moment bound.  Applying
it to the finite-mesh Euclidean cost functional is the next step.
-/

namespace SharpTorus
open Filter MeasureTheory Topology
open scoped ENNReal NNReal Topology BoundedContinuousFunction
noncomputable section

variable {ι : Type} [Fintype ι]

/-- Total absolute mass of a finite mass vector. -/
def absMass (x : ι → ℝ) : ℝ := ∑ i, |x i|

lemma continuous_absMass : Continuous (absMass (ι := ι)) := by
  unfold absMass
  exact continuous_finsetSum _ fun i _ => (continuous_apply i).abs

lemma absMass_nonneg (x : ι → ℝ) : 0 ≤ absMass x := by
  unfold absMass
  exact Finset.sum_nonneg fun i _ => abs_nonneg (x i)

private def clamp (M y : ℝ) : ℝ := max (-M) (min y M)

private lemma abs_clamp_le {M y : ℝ} (hM : 0 ≤ M) : |clamp M y| ≤ M := by
  apply abs_le.mpr
  constructor
  · exact le_max_left (-M) (min y M)
  · dsimp [clamp]
    exact max_le (by linarith) (min_le_right _ _)

private lemma clamp_eq_self {M y : ℝ} (hy : |y| ≤ M) : clamp M y = y := by
  have hy' : -M ≤ y ∧ y ≤ M := abs_le.mp hy
  dsimp [clamp]
  rw [min_eq_left hy'.2, max_eq_right hy'.1]

private lemma abs_sub_clamp_le_sq_div {M y : ℝ} (hM : 0 < M) :
    |y - clamp M y| ≤ y ^ 2 / M := by
  by_cases hy : |y| ≤ M
  · rw [clamp_eq_self hy, sub_self, abs_zero]
    positivity
  · have hy' : M < |y| := lt_of_not_ge hy
    have hsq_nonneg : 0 ≤ y ^ 2 := sq_nonneg y
    rw [le_div_iff₀ hM]
    rcases le_or_gt 0 y with hy0 | hyneg
    · have hyM : M < y := by
        rw [abs_of_nonneg hy0] at hy'
        exact hy'
      have hclamp : clamp M y = M := by
        dsimp [clamp]
        rw [min_eq_right hyM.le, max_eq_right (by linarith)]
      rw [hclamp, abs_of_nonneg (by linarith : 0 ≤ y - M)]
      nlinarith [sq_nonneg (y - M / 2), hM, hyM]
    · have hyM : y < -M := by
        rw [abs_of_neg hyneg] at hy'
        linarith
      have hclamp : clamp M y = -M := by
        dsimp [clamp]
        rw [min_eq_left (by linarith : y ≤ M), max_eq_left hyM.le]
      rw [hclamp, abs_of_neg (by linarith : y - (-M) < 0)]
      have hpos : 0 ≤ -y - M := by linarith
      have habs : -(y - -M) = -y - M := by ring
      rw [habs]
      nlinarith [sq_nonneg ((-y) - M / 2), hM, hyM, neg_pos.mpr hyneg]

lemma integrable_absMass_of_second
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ι → ℝ} (hX : Measurable X)
    (h2 : Integrable (fun ω => (absMass (X ω)) ^ 2) P) :
    Integrable (fun ω => absMass (X ω)) P := by
  have hmeas : Measurable (fun ω => absMass (X ω)) :=
    continuous_absMass.measurable.comp hX
  have hg : Integrable (fun ω => (1 / 2) * (1 + (absMass (X ω)) ^ 2)) P :=
    ((integrable_const (1 : ℝ)).add h2).const_mul (1 / 2)
  refine Integrable.mono' hg hmeas.aestronglyMeasurable ?_
  filter_upwards with ω
  have hnn : 0 ≤ absMass (X ω) := absMass_nonneg _
  have hsq : 0 ≤ (absMass (X ω) - 1) ^ 2 := sq_nonneg _
  rw [Real.norm_eq_abs, abs_of_nonneg hnn]
  nlinarith

lemma integrable_one_add_absMass_of_second
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ι → ℝ} (hX : Measurable X)
    (h2 : Integrable (fun ω => (absMass (X ω)) ^ 2) P) :
    Integrable (fun ω => 1 + absMass (X ω)) P := by
  exact ((integrable_absMass_of_second hX h2).add (integrable_const (1 : ℝ))).congr
    (Eventually.of_forall fun ω => by simp [Pi.add_apply, add_comm])

theorem tendsto_integral_of_weak_mass
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ι → ℝ} {Qn : ℕ → ProbabilityMeasure (ι → ℝ)}
    {Q : ProbabilityMeasure (ι → ℝ)} {F : (ι → ℝ) → ℝ}
    (hX : ∀ n, Measurable (X n))
    (hmap : ∀ n, (Qn n : Measure (ι → ℝ)) = P.map (X n))
    (hconv : Tendsto Qn atTop (𝓝 Q))
    {K : ℝ} (hK : 0 ≤ K)
    (h2 : ∀ n, Integrable (fun ω => (absMass (X n ω)) ^ 2) P ∧
      ∫ ω, (absMass (X n ω)) ^ 2 ∂P ≤ K)
    (hFcont : Continuous F)
    {C : ℝ} (hC : 0 < C)
    (hFbound : ∀ x : ι → ℝ, |F x| ≤ C * (1 + absMass x)) :
    Tendsto (fun n => ∫ ω, F (X n ω) ∂P) atTop
      (𝓝 (∫ x, F x ∂(Q : Measure (ι → ℝ)))) := by
  let B : (ι → ℝ) → ℝ := fun x => 1 + absMass x
  have hBcont : Continuous B := continuous_const.add continuous_absMass
  have hBnonneg : ∀ x, 0 ≤ B x := fun x => by
    dsimp [B]
    linarith [absMass_nonneg x]
  let K2 : ℝ := 2 * (1 + K)
  have hK2 : 0 ≤ K2 := by dsimp [K2]; positivity

  have hB2_int_P : ∀ n, Integrable (fun ω => (B (X n ω)) ^ 2) P := by
    intro n
    have hA := integrable_absMass_of_second (hX n) (h2 n).1
    have hAsq := (h2 n).1
    have h1 : Integrable (fun ω => 1 + 2 * absMass (X n ω) +
        (absMass (X n ω)) ^ 2) P :=
      ((integrable_const (1 : ℝ)).add (hA.const_mul 2)).add hAsq
    convert h1 using 1
    ext ω
    dsimp [B]
    ring
  have hB2_bound_P : ∀ n, ∫ ω, (B (X n ω)) ^ 2 ∂P ≤ K2 := by
    intro n
    have hA := integrable_absMass_of_second (hX n) (h2 n).1
    have hAsq := (h2 n).1
    have hg : Integrable (fun ω => 2 * (1 + (absMass (X n ω)) ^ 2)) P :=
      ((integrable_const (1 : ℝ)).add hAsq).const_mul 2
    have hle : ∀ ω, (B (X n ω)) ^ 2 ≤ 2 * (1 + (absMass (X n ω)) ^ 2) := by
      intro ω
      dsimp [B]
      have hnn := absMass_nonneg (X n ω)
      have hsq : 0 ≤ (absMass (X n ω) - 1) ^ 2 := sq_nonneg _
      nlinarith
    calc
      ∫ ω, (B (X n ω)) ^ 2 ∂P
          ≤ ∫ ω, 2 * (1 + (absMass (X n ω)) ^ 2) ∂P :=
            integral_mono_ae (hB2_int_P n) hg (Eventually.of_forall hle)
      _ = 2 * (1 + ∫ ω, (absMass (X n ω)) ^ 2 ∂P) := by
            rw [integral_const_mul, integral_add (integrable_const (1 : ℝ)) hAsq]
            simp
      _ ≤ 2 * (1 + K) := by gcongr; exact (h2 n).2
      _ = K2 := rfl

  have hB2_seq_lim_Q : Integrable (fun x : ι → ℝ => (B x) ^ 2)
      (Q : Measure (ι → ℝ)) ∧
      ∫ x, (B x) ^ 2 ∂(Q : Measure (ι → ℝ)) ≤ K2 := by
    have hcont : Continuous (fun x : ι → ℝ => (B x) ^ 2) := hBcont.pow 2
    have hnn : ∀ x : ι → ℝ, 0 ≤ (B x) ^ 2 := fun x => sq_nonneg _
    have hint_Qn : ∀ n, Integrable (fun x : ι → ℝ => (B x) ^ 2)
        (Qn n : Measure (ι → ℝ)) := by
      intro n
      rw [hmap n]
      refine (integrable_map_measure hcont.measurable.aestronglyMeasurable
        (hX n).aemeasurable).mpr ?_
      simpa [Function.comp_def, B] using hB2_int_P n
    have hcost_Qn : ∀ n, ∫ x, (B x) ^ 2 ∂(Qn n : Measure (ι → ℝ)) ≤ K2 := by
      intro n
      rw [hmap n]
      rw [integral_map (hX n).aemeasurable hcont.measurable.aestronglyMeasurable]
      simpa [Function.comp_def, B] using hB2_bound_P n
    exact moment_of_weak_limit hconv hcont hnn hK2 tendsto_const_nhds
      hint_Qn hcost_Qn

  have hB2_int_Q : Integrable (fun x : ι → ℝ => (B x) ^ 2) (Q : Measure (ι → ℝ)) :=
    hB2_seq_lim_Q.1
  have hB2_bound_Q : ∫ x, (B x) ^ 2 ∂(Q : Measure (ι → ℝ)) ≤ K2 :=
    hB2_seq_lim_Q.2

  have hF_int_P : ∀ n, Integrable (fun ω => F (X n ω)) P := by
    intro n
    have hB := integrable_one_add_absMass_of_second (hX n) (h2 n).1
    have hg : Integrable (fun ω => C * (1 + absMass (X n ω))) P := hB.const_mul C
    have hmeas : AEStronglyMeasurable (fun ω => F (X n ω)) P :=
      (hFcont.measurable.comp (hX n)).aestronglyMeasurable
    refine Integrable.mono' hg hmeas ?_
    filter_upwards with ω
    have hb := hFbound (X n ω)
    rw [Real.norm_eq_abs]
    have hBnn : 0 ≤ 1 + absMass (X n ω) := by
      linarith [absMass_nonneg (X n ω)]
    calc
      |F (X n ω)| ≤ C * (1 + absMass (X n ω)) := hb
      _ = C * (1 + absMass (X n ω)) := rfl

  have hF_int_Q : Integrable (fun x : ι → ℝ => F x) (Q : Measure (ι → ℝ)) := by
    have hB_Q : Integrable (fun x : ι → ℝ => B x) (Q : Measure (ι → ℝ)) := by
      have h2sq := hB2_int_Q
      have hmeas : Measurable (B : (ι → ℝ) → ℝ) := hBcont.measurable
      have hg : Integrable (fun x : ι → ℝ => (1 / 2) * (1 + (B x) ^ 2))
          (Q : Measure (ι → ℝ)) :=
        ((integrable_const (1 : ℝ)).add h2sq).const_mul (1 / 2)
      refine Integrable.mono' hg hmeas.aestronglyMeasurable ?_
      filter_upwards with x
      have hnn : 0 ≤ B x := hBnonneg x
      have hsq : 0 ≤ (B x - 1) ^ 2 := sq_nonneg _
      rw [Real.norm_eq_abs, abs_of_nonneg hnn]
      nlinarith
    have hg : Integrable (fun x : ι → ℝ => C * B x) (Q : Measure (ι → ℝ)) :=
      hB_Q.const_mul C
    refine Integrable.mono' hg (hFcont.measurable.aestronglyMeasurable) ?_
    filter_upwards with x
    have hb := hFbound x
    rw [Real.norm_eq_abs]
    exact hb

  have hFsq_bound : ∀ x : ι → ℝ, (F x) ^ 2 ≤ C ^ 2 * (B x) ^ 2 := by
    intro x
    have h1 := pow_le_pow_left₀ (abs_nonneg (F x)) (hFbound x) 2
    rw [sq_abs, mul_pow] at h1
    exact h1

  -- Truncated bounded continuous function for a fixed M.
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨M, hMbig⟩ := exists_nat_gt (max 1 (4 * C ^ 2 * K2 / ε))
  have hMposNat : 0 < M := by
    have h1 : 0 < max 1 (4 * C ^ 2 * K2 / ε) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    exact_mod_cast h1.trans_le hMbig.le
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hMposNat
  have hM1 : 1 ≤ (M : ℝ) := by exact_mod_cast hMposNat
  have hMerr : C ^ 2 * K2 / (M : ℝ) < ε / 4 := by
    have hden : 0 < 4 * C ^ 2 * K2 / ε := by
      have : 0 < C ^ 2 := sq_pos_of_pos hC
      positivity
    have hlt : 4 * C ^ 2 * K2 / ε < (M : ℝ) := lt_of_le_of_lt (le_max_right _ _) hMbig
    have h1 : 4 * C ^ 2 * K2 < (M : ℝ) * ε := (div_lt_iff₀ hε).mp hlt
    rw [div_lt_iff₀ hMpos]
    linarith

  let clampFun : (ι → ℝ) → ℝ := fun x => clamp (M : ℝ) (F x)
  have hclamp_cont : Continuous clampFun := by
    dsimp [clampFun, clamp]
    exact continuous_const.max (hFcont.min continuous_const)
  have hclamp_bound : ∀ x : ι → ℝ, |clampFun x| ≤ (M : ℝ) := by
    intro x
    dsimp [clampFun]
    exact abs_clamp_le hMpos.le
  let φM : (ι → ℝ) →ᵇ ℝ :=
    BoundedContinuousFunction.mkOfBound
      ⟨clampFun, hclamp_cont⟩ (2 * (M : ℝ))
      (by
        intro x y
        change dist (clampFun x) (clampFun y) ≤ 2 * (M : ℝ)
        rw [Real.dist_eq]
        have hx := abs_le.mp (hclamp_bound x)
        have hy := abs_le.mp (hclamp_bound y)
        rw [abs_le]
        constructor <;> linarith [hx.1, hx.2, hy.1, hy.2])
  have hφ_eq : ∀ x : ι → ℝ, φM x = clamp (M : ℝ) (F x) := fun x => rfl

  have htrunc_lim_nat : Tendsto
      (fun n : ℕ => ∫ x, φM x ∂(Qn n : Measure (ι → ℝ))) atTop
      (𝓝 (∫ x, φM x ∂(Q : Measure (ι → ℝ)))) :=
    ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hconv φM
  have htrunc_eq_Qn : ∀ n,
      (∫ x, φM x ∂(Qn n : Measure (ι → ℝ))) =
        ∫ ω, clampFun (X n ω) ∂P := by
    intro n
    rw [hmap n]
    exact integral_map (hX n).aemeasurable φM.continuous.measurable.aestronglyMeasurable
  have htrunc_lim_P : Tendsto
      (fun n : ℕ => ∫ ω, clampFun (X n ω) ∂P) atTop
      (𝓝 (∫ x, clampFun x ∂(Q : Measure (ι → ℝ)))) := by
    have hlimQ : Tendsto
        (fun n : ℕ => ∫ x, φM x ∂(Qn n : Measure (ι → ℝ))) atTop
        (𝓝 (∫ x, clampFun x ∂(Q : Measure (ι → ℝ)))) := by
      change Tendsto (fun n : ℕ => ∫ x, φM x ∂(Qn n : Measure (ι → ℝ))) atTop
        (𝓝 (∫ x, φM x ∂(Q : Measure (ι → ℝ))))
      exact htrunc_lim_nat
    have heq_fun : (fun n : ℕ => ∫ x, φM x ∂(Qn n : Measure (ι → ℝ))) =ᶠ[atTop]
        (fun n : ℕ => ∫ ω, clampFun (X n ω) ∂P) :=
      Eventually.of_forall fun n => htrunc_eq_Qn n
    exact Tendsto.congr' heq_fun hlimQ

  have hclamp_int_P : ∀ n, Integrable (fun ω => clampFun (X n ω)) P := by
    intro n
    refine Integrable.of_bound ?_ (M : ℝ) ?_
    · exact (hclamp_cont.measurable.comp (hX n)).aestronglyMeasurable
    · filter_upwards with ω
      rw [Real.norm_eq_abs]
      exact hclamp_bound (X n ω)
  have hclamp_int_Q : Integrable (fun x : ι → ℝ => clampFun x)
      (Q : Measure (ι → ℝ)) := by
    exact φM.integrable (Q : Measure (ι → ℝ))

  have herr_P : ∀ n,
      |(∫ ω, F (X n ω) ∂P) - (∫ ω, clampFun (X n ω) ∂P)|
        ≤ C ^ 2 * K2 / (M : ℝ) := by
    intro n
    have hsub : (∫ ω, F (X n ω) ∂P) - (∫ ω, clampFun (X n ω) ∂P) =
        ∫ ω, (F (X n ω) - clampFun (X n ω)) ∂P := by
      rw [integral_sub (hF_int_P n) (hclamp_int_P n)]
    rw [hsub]
    have hbd : (fun ω => |F (X n ω) - clampFun (X n ω)|)
        ≤ᵐ[P] (fun ω => (C ^ 2 / (M : ℝ)) * (B (X n ω)) ^ 2) := by
      filter_upwards with ω
      have hc := abs_sub_clamp_le_sq_div (M := (M : ℝ)) (y := F (X n ω)) hMpos
      have hb := hFbound (X n ω)
      have hBsq : (F (X n ω)) ^ 2 ≤ C ^ 2 * (B (X n ω)) ^ 2 :=
        hFsq_bound (X n ω)
      calc
        |F (X n ω) - clampFun (X n ω)| ≤ (F (X n ω)) ^ 2 / (M : ℝ) := hc
        _ ≤ C ^ 2 * (B (X n ω)) ^ 2 / (M : ℝ) := by
              exact div_le_div_of_nonneg_right hBsq hMpos.le
        _ = (C ^ 2 / (M : ℝ)) * (B (X n ω)) ^ 2 := by ring
    have hrint : Integrable (fun ω => (C ^ 2 / (M : ℝ)) * (B (X n ω)) ^ 2) P :=
      (hB2_int_P n).const_mul (C ^ 2 / (M : ℝ))
    have hleft_int : Integrable (fun ω => |F (X n ω) - clampFun (X n ω)|) P :=
      (hF_int_P n).sub (hclamp_int_P n) |>.abs
    calc
      |∫ ω, (F (X n ω) - clampFun (X n ω)) ∂P|
          ≤ ∫ ω, |F (X n ω) - clampFun (X n ω)| ∂P :=
            abs_integral_le_integral_abs
      _ ≤ ∫ ω, (C ^ 2 / (M : ℝ)) * (B (X n ω)) ^ 2 ∂P :=
            integral_mono_ae hleft_int hrint hbd
      _ = (C ^ 2 / (M : ℝ)) * ∫ ω, (B (X n ω)) ^ 2 ∂P := by
            rw [integral_const_mul]
      _ ≤ (C ^ 2 / (M : ℝ)) * K2 :=
            mul_le_mul_of_nonneg_left (hB2_bound_P n) (by positivity)
      _ = C ^ 2 * K2 / (M : ℝ) := by ring

  have herr_Q :
      |(∫ x, clampFun x ∂(Q : Measure (ι → ℝ))) -
        (∫ x, F x ∂(Q : Measure (ι → ℝ)))|
        ≤ C ^ 2 * K2 / (M : ℝ) := by
    have hsub : (∫ x, clampFun x ∂(Q : Measure (ι → ℝ))) -
        (∫ x, F x ∂(Q : Measure (ι → ℝ))) =
        ∫ x, (clampFun x - F x) ∂(Q : Measure (ι → ℝ)) := by
      rw [integral_sub hclamp_int_Q hF_int_Q]
    rw [hsub]
    have hbd : (fun x : ι → ℝ => |clampFun x - F x|)
        ≤ᵐ[(Q : Measure (ι → ℝ))] (fun x : ι → ℝ => (C ^ 2 / (M : ℝ)) * (B x) ^ 2) := by
      filter_upwards with x
      have hc := abs_sub_clamp_le_sq_div (M := (M : ℝ)) (y := F x) hMpos
      have hsymm : |clampFun x - F x| = |F x - clampFun x| := by
        rw [abs_sub_comm]
      have hb := hFbound x
      have hBsq : (F x) ^ 2 ≤ C ^ 2 * (B x) ^ 2 :=
        hFsq_bound x
      rw [hsymm]
      calc
        |F x - clampFun x| ≤ (F x) ^ 2 / (M : ℝ) := hc
        _ ≤ C ^ 2 * (B x) ^ 2 / (M : ℝ) := by
              exact div_le_div_of_nonneg_right hBsq hMpos.le
        _ = (C ^ 2 / (M : ℝ)) * (B x) ^ 2 := by ring
    have hrint : Integrable (fun x : ι → ℝ => (C ^ 2 / (M : ℝ)) * (B x) ^ 2)
        (Q : Measure (ι → ℝ)) :=
      hB2_int_Q.const_mul (C ^ 2 / (M : ℝ))
    have hleft_int : Integrable (fun x : ι → ℝ => |clampFun x - F x|)
        (Q : Measure (ι → ℝ)) :=
      (hclamp_int_Q.sub hF_int_Q).abs
    calc
      |∫ x, (clampFun x - F x) ∂(Q : Measure (ι → ℝ))|
          ≤ ∫ x, |clampFun x - F x| ∂(Q : Measure (ι → ℝ)) :=
            abs_integral_le_integral_abs
      _ ≤ ∫ x, (C ^ 2 / (M : ℝ)) * (B x) ^ 2 ∂(Q : Measure (ι → ℝ)) :=
            integral_mono_ae hleft_int hrint hbd
      _ = (C ^ 2 / (M : ℝ)) * ∫ x, (B x) ^ 2 ∂(Q : Measure (ι → ℝ)) := by
            rw [integral_const_mul]
      _ ≤ (C ^ 2 / (M : ℝ)) * K2 :=
            mul_le_mul_of_nonneg_left hB2_bound_Q (by positivity)
      _ = C ^ 2 * K2 / (M : ℝ) := by ring

  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp htrunc_lim_P (ε / 2) (by positivity)
  refine ⟨N, fun n hn => ?_⟩
  have hmid : |(∫ ω, clampFun (X n ω) ∂P) -
      (∫ x, clampFun x ∂(Q : Measure (ι → ℝ)))| < ε / 2 := by
    simpa [Real.dist_eq] using hN n hn
  have h1 := herr_P n
  have h2q := herr_Q
  have htri : |(∫ ω, F (X n ω) ∂P) - (∫ x, F x ∂(Q : Measure (ι → ℝ)))| ≤
      |(∫ ω, F (X n ω) ∂P) - (∫ ω, clampFun (X n ω) ∂P)| +
      |(∫ ω, clampFun (X n ω) ∂P) - (∫ x, clampFun x ∂(Q : Measure (ι → ℝ)))| +
      |(∫ x, clampFun x ∂(Q : Measure (ι → ℝ))) - (∫ x, F x ∂(Q : Measure (ι → ℝ)))| := by
    let A := (∫ ω, F (X n ω) ∂P) - (∫ ω, clampFun (X n ω) ∂P)
    let B := (∫ ω, clampFun (X n ω) ∂P) - (∫ x, clampFun x ∂(Q : Measure (ι → ℝ)))
    let D := (∫ x, clampFun x ∂(Q : Measure (ι → ℝ))) - (∫ x, F x ∂(Q : Measure (ι → ℝ)))
    have heq : (∫ ω, F (X n ω) ∂P) - (∫ x, F x ∂(Q : Measure (ι → ℝ))) = A + B + D := by
      dsimp [A, B, D]
      ring
    rw [heq]
    calc
      |A + B + D| = |(A + B) + D| := by ring_nf
      _ ≤ |A + B| + |D| := abs_add_le _ _
      _ ≤ (|A| + |B|) + |D| := add_le_add (abs_add_le A B) le_rfl
      _ = |A| + |B| + |D| := by ring
  have hbound : |(∫ ω, F (X n ω) ∂P) - (∫ x, F x ∂(Q : Measure (ι → ℝ)))| < ε := by
    linarith [htri, h1, h2q, hmid, hMerr]
  simpa [Real.dist_eq] using hbound

end
end SharpTorus
