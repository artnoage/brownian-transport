module

public import Torus.Weak
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Topology.ContinuousMap.StoneWeierstrass
public import Torus.Compat

@[expose] public section

namespace SharpTorus

open Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped ENNReal NNReal BigOperators Topology BoundedContinuousFunction

noncomputable section

/-! ### Section 1: Elementary factorial and 1D tilted-moment propagation -/

/-- Nonnegative integer linear combination of coordinates on `Fin m → ℝ`. -/
def natLinComb {m : ℕ} (c : Fin m → ℕ) (x : Fin m → ℝ) : ℝ :=
  ∑ i : Fin m, (c i : ℝ) * x i

lemma continuous_natLinComb {m : ℕ} (c : Fin m → ℕ) :
    Continuous (natLinComb c) := by
  unfold natLinComb
  exact continuous_finsetSum Finset.univ fun i _ =>
    continuous_const.mul (continuous_apply i)

lemma measurable_natLinComb {m : ℕ} (c : Fin m → ℕ) :
    Measurable (natLinComb c) :=
  (continuous_natLinComb c).measurable

lemma natLinComb_nonneg {m : ℕ} (c : Fin m → ℕ) {x : Fin m → ℝ}
    (hx : ∀ i : Fin m, 0 ≤ x i) : 0 ≤ natLinComb c x :=
  Finset.sum_nonneg fun i _ => mul_nonneg (Nat.cast_nonneg (c i)) (hx i)

private lemma choose_le_two_pow (n k : ℕ) : n.choose k ≤ 2 ^ n := by
  by_cases hk : k ≤ n
  · rw [← Nat.sum_range_choose n]
    exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
  · rw [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hk)]
    exact Nat.zero_le _

private lemma factorial_add_div_le (j k : ℕ) :
    ((j + k).factorial : ℝ) / (k.factorial : ℝ) ≤
      (j.factorial : ℝ) * (2 : ℝ) ^ j * (2 : ℝ) ^ k := by
  have hk_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have hmul_nat : (j + k).choose k * k.factorial * j.factorial = (j + k).factorial := by
    have h := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left k j)
    simpa [Nat.add_sub_cancel] using h
  have hmul : ((j + k).factorial : ℝ) =
      ((j + k).choose k : ℝ) * (k.factorial : ℝ) * (j.factorial : ℝ) := by
    exact_mod_cast hmul_nat.symm
  rw [hmul]
  have hdiv : ((j + k).choose k : ℝ) * (k.factorial : ℝ) * (j.factorial : ℝ) / (k.factorial : ℝ) =
      (j.factorial : ℝ) * ((j + k).choose k : ℝ) := by
    field_simp [hk_pos.ne']
  rw [hdiv]
  have hch : ((j + k).choose k : ℝ) ≤ (2 : ℝ) ^ (j + k) := by
    exact_mod_cast choose_le_two_pow (j + k) k
  calc
    (j.factorial : ℝ) * ((j + k).choose k : ℝ)
        ≤ (j.factorial : ℝ) * (2 : ℝ) ^ (j + k) :=
          mul_le_mul_of_nonneg_left hch (Nat.cast_nonneg _)
    _ = (j.factorial : ℝ) * (2 : ℝ) ^ j * (2 : ℝ) ^ k := by
          rw [pow_add]; ring

private lemma integrable_pow_mul_exp_neg {μ : Measure ℝ}
    (hnn : ∀ᵐ x ∂μ, 0 ≤ x) {s : ℝ} (hs : 0 ≤ s) {j : ℕ}
    (hint : Integrable (fun x : ℝ => x ^ j) μ) :
    Integrable (fun x : ℝ => x ^ j * Real.exp (-s * x)) μ := by
  refine hint.mono' ?_ ?_
  · exact ((continuous_pow j).mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).aestronglyMeasurable
  · filter_upwards [hnn] with x hx
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hx _),
      abs_of_nonneg (Real.exp_pos _).le]
    have hexp : Real.exp (-s * x) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      nlinarith
    calc
      x ^ j * Real.exp (-s * x) ≤ x ^ j * 1 :=
        mul_le_mul_of_nonneg_left hexp (pow_nonneg hx _)
      _ = x ^ j := mul_one _

private lemma hasSum_tilted_step_single {μ : Measure ℝ}
    (hnn : ∀ᵐ x ∂μ, 0 ≤ x) {C : ℝ} (hC : 1 ≤ C)
    (hint : ∀ k : ℕ, Integrable (fun x : ℝ => x ^ k) μ)
    (hle : ∀ k : ℕ, (∫ x, x ^ k ∂μ) ≤ (k.factorial : ℝ) * C ^ k)
    {s h : ℝ} (hs : 0 ≤ s) (hh0 : 0 ≤ h) (hh : h ≤ (4 * C)⁻¹) (j : ℕ) :
    HasSum (fun k : ℕ =>
        ((-h) ^ k / (k.factorial : ℝ)) * ∫ x, x ^ (j + k) * Real.exp (-s * x) ∂μ)
      (∫ x, x ^ j * Real.exp (-(s + h) * x) ∂μ) := by
  let F : ℕ → ℝ → ℝ := fun k x =>
    ((-h) ^ k / (k.factorial : ℝ)) * (x ^ (j + k) * Real.exp (-s * x))
  have hF_int : ∀ k : ℕ, Integrable (F k) μ := fun k =>
    (integrable_pow_mul_exp_neg hnn hs (hint (j + k))).const_mul _
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one hC
  have hhC : h * C ≤ (1 : ℝ) / 4 := by
    have hmul := mul_le_mul_of_nonneg_right hh hC_pos.le
    have hinv : (4 * C)⁻¹ * C = (1 : ℝ) / 4 := by field_simp [hC_pos.ne']
    linarith
  have hnorm_bound : ∀ k : ℕ,
      (∫ x, ‖F k x‖ ∂μ) ≤ ((j.factorial : ℝ) * (2 * C) ^ j) * ((1 : ℝ) / 2) ^ k := by
    intro k
    have hk_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
    have hpt : ∀ᵐ x ∂μ, ‖F k x‖ ≤ (h ^ k / (k.factorial : ℝ)) * x ^ (j + k) := by
      filter_upwards [hnn] with x hx
      dsimp only [F]
      rw [Real.norm_eq_abs, abs_mul, abs_div, abs_pow, abs_neg, abs_of_nonneg hh0,
        abs_of_nonneg hk_pos.le, abs_mul, abs_of_nonneg (pow_nonneg hx _),
        abs_of_nonneg (Real.exp_pos _).le]
      have hexp : Real.exp (-s * x) ≤ 1 := by
        rw [Real.exp_le_one_iff]; nlinarith
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      calc
        x ^ (j + k) * Real.exp (-s * x) ≤ x ^ (j + k) * 1 :=
          mul_le_mul_of_nonneg_left hexp (pow_nonneg hx _)
        _ = x ^ (j + k) := mul_one _
    have hint_rhs : Integrable (fun x : ℝ => (h ^ k / (k.factorial : ℝ)) * x ^ (j + k)) μ :=
      (hint (j + k)).const_mul _
    calc
      ∫ x, ‖F k x‖ ∂μ
          ≤ ∫ x, (h ^ k / (k.factorial : ℝ)) * x ^ (j + k) ∂μ :=
            integral_mono_ae (hF_int k).norm hint_rhs hpt
      _ = (h ^ k / (k.factorial : ℝ)) * ∫ x, x ^ (j + k) ∂μ := integral_const_mul _ _
      _ ≤ (h ^ k / (k.factorial : ℝ)) * (((j + k).factorial : ℝ) * C ^ (j + k)) :=
            mul_le_mul_of_nonneg_left (hle (j + k)) (by positivity)
      _ = C ^ j * (((j + k).factorial : ℝ) / (k.factorial : ℝ)) * (h * C) ^ k := by
            rw [pow_add, mul_pow]; ring
      _ ≤ C ^ j * ((j.factorial : ℝ) * (2 : ℝ) ^ j * (2 : ℝ) ^ k) * ((1 : ℝ) / 4) ^ k := by
            have h1 := factorial_add_div_le j k
            have h2 : (h * C) ^ k ≤ ((1 : ℝ) / 4) ^ k :=
              pow_le_pow_left₀ (mul_nonneg hh0 hC_pos.le) hhC k
            have h3 : 0 ≤ C ^ j * (((j + k).factorial : ℝ) / (k.factorial : ℝ)) := by positivity
            have h4 : 0 ≤ ((1 : ℝ) / 4) ^ k := by positivity
            have h5 : C ^ j * (((j + k).factorial : ℝ) / (k.factorial : ℝ)) ≤
                C ^ j * ((j.factorial : ℝ) * (2 : ℝ) ^ j * (2 : ℝ) ^ k) :=
              mul_le_mul_of_nonneg_left h1 (pow_nonneg hC_pos.le j)
            exact mul_le_mul h5 h2 (pow_nonneg (mul_nonneg hh0 hC_pos.le) k)
              (mul_nonneg (pow_nonneg hC_pos.le j) (by positivity))
      _ = (j.factorial : ℝ) * ((2 : ℝ) ^ j * C ^ j) * ((2 : ℝ) ^ k * ((1 : ℝ) / 4) ^ k) := by
            ring
      _ = ((j.factorial : ℝ) * (2 * C) ^ j) * ((1 : ℝ) / 2) ^ k := by
            rw [← mul_pow (2 : ℝ) C j, ← mul_pow (2 : ℝ) ((1 : ℝ) / 4) k]
            norm_num
  have hF_sum : Summable fun k : ℕ => ∫ x, ‖F k x‖ ∂μ := by
    refine Summable.of_nonneg_of_le (fun k => integral_nonneg fun x => norm_nonneg (F k x))
      hnorm_bound ?_
    exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have hhas := hasSum_integral_of_summable_integral_norm hF_int hF_sum
  have hpoint : ∀ x : ℝ, (∑' k : ℕ, F k x) = x ^ j * Real.exp (-(s + h) * x) := by
    intro x
    have hexp : Real.exp (-h * x) = ∑' k : ℕ, ((k.factorial : ℝ)⁻¹) * (-h * x) ^ k := by
      rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum ℝ]
      rfl
    have hmul_sum : (∑' k : ℕ, F k x) = (x ^ j * Real.exp (-s * x)) * Real.exp (-h * x) := by
      rw [hexp, ← tsum_mul_left]
      refine tsum_congr fun k => ?_
      dsimp only [F]
      rw [mul_pow, pow_add]
      ring
    rw [hmul_sum, mul_assoc, ← Real.exp_add]
    congr 2
    ring
  have hterm : ∀ k : ℕ, (∫ x, F k x ∂μ) =
      ((-h) ^ k / (k.factorial : ℝ)) * ∫ x, x ^ (j + k) * Real.exp (-s * x) ∂μ := fun k =>
    integral_const_mul _ _
  simpa only [hterm, hpoint] using hhas

/-- Single-step propagation of tilted moments from `s` to `s + h` for `0 ≤ h ≤ (4 C)⁻¹`. -/
theorem tilted_moment_step {μ ν : Measure ℝ}
    (hμ_nn : ∀ᵐ x ∂μ, 0 ≤ x) (hν_nn : ∀ᵐ x ∂ν, 0 ≤ x)
    {C : ℝ} (hC : 1 ≤ C)
    (hμ_int : ∀ k : ℕ, Integrable (fun x : ℝ => x ^ k) μ)
    (hν_int : ∀ k : ℕ, Integrable (fun x : ℝ => x ^ k) ν)
    (hμ_le : ∀ k : ℕ, (∫ x, x ^ k ∂μ) ≤ (k.factorial : ℝ) * C ^ k)
    (hν_le : ∀ k : ℕ, (∫ x, x ^ k ∂ν) ≤ (k.factorial : ℝ) * C ^ k)
    {s h : ℝ} (hs : 0 ≤ s) (hh0 : 0 ≤ h) (hh : h ≤ (4 * C)⁻¹)
    (heq : ∀ j : ℕ, (∫ x, x ^ j * Real.exp (-s * x) ∂μ) =
      ∫ x, x ^ j * Real.exp (-s * x) ∂ν) :
    ∀ j : ℕ, (∫ x, x ^ j * Real.exp (-(s + h) * x) ∂μ) =
      ∫ x, x ^ j * Real.exp (-(s + h) * x) ∂ν := by
  intro j
  have h1 := hasSum_tilted_step_single hμ_nn hC hμ_int hμ_le hs hh0 hh j
  have h2 := hasSum_tilted_step_single hν_nn hC hν_int hν_le hs hh0 hh j
  have hcongr : (fun k : ℕ =>
      ((-h) ^ k / (k.factorial : ℝ)) * ∫ x, x ^ (j + k) * Real.exp (-s * x) ∂μ) =
      fun k : ℕ =>
      ((-h) ^ k / (k.factorial : ℝ)) * ∫ x, x ^ (j + k) * Real.exp (-s * x) ∂ν := by
    funext k
    rw [heq (j + k)]
  rw [hcongr] at h1
  exact h1.unique h2

/-- Matching factorial-bounded moments on `[0, ∞)` force all tilted moments `∫ x^j e^{-s x}`
to agree for every `s ≥ 0` and `j : ℕ`. -/
theorem tilted_moments_eq_of_moments_eq {μ ν : Measure ℝ}
    (hμ_nn : ∀ᵐ x ∂μ, 0 ≤ x) (hν_nn : ∀ᵐ x ∂ν, 0 ≤ x)
    {C : ℝ} (hC : 0 ≤ C)
    (hμ_int : ∀ k : ℕ, Integrable (fun x : ℝ => x ^ k) μ)
    (hν_int : ∀ k : ℕ, Integrable (fun x : ℝ => x ^ k) ν)
    (heq : ∀ k : ℕ, (∫ x, x ^ k ∂μ) = ∫ x, x ^ k ∂ν)
    (hle : ∀ k : ℕ, (∫ x, x ^ k ∂μ) ≤ (k.factorial : ℝ) * C ^ k) :
    ∀ s : ℝ, 0 ≤ s → ∀ j : ℕ,
      (∫ x, x ^ j * Real.exp (-s * x) ∂μ) = ∫ x, x ^ j * Real.exp (-s * x) ∂ν := by
  let C₁ : ℝ := max 1 C
  have hC₁ : 1 ≤ C₁ := le_max_left 1 C
  have hCC₁ : C ≤ C₁ := le_max_right 1 C
  have hμ_le : ∀ k : ℕ, (∫ x, x ^ k ∂μ) ≤ (k.factorial : ℝ) * C₁ ^ k := fun k =>
    (hle k).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hC hCC₁ k) (Nat.cast_nonneg _))
  have hν_le : ∀ k : ℕ, (∫ x, x ^ k ∂ν) ≤ (k.factorial : ℝ) * C₁ ^ k := fun k => by
    rw [← heq k]; exact hμ_le k
  let step : ℝ := (4 * C₁)⁻¹
  have hstep_pos : 0 < step := by
    dsimp only [step]
    have : 0 < C₁ := lt_of_lt_of_le zero_lt_one hC₁
    positivity
  have hgrid : ∀ n : ℕ, ∀ j : ℕ,
      (∫ x, x ^ j * Real.exp (-((n : ℝ) * step) * x) ∂μ) =
        ∫ x, x ^ j * Real.exp (-((n : ℝ) * step) * x) ∂ν := by
    intro n
    induction n with
    | zero =>
        intro j
        simpa using heq j
    | succ m ih =>
        intro j
        have hsucc : (((m + 1 : ℕ) : ℝ) * step) = (m : ℝ) * step + step := by
          push_cast; ring
        rw [hsucc]
        exact tilted_moment_step hμ_nn hν_nn hC₁ hμ_int hν_int hμ_le hν_le
          (mul_nonneg (Nat.cast_nonneg m) hstep_pos.le) hstep_pos.le le_rfl ih j
  intro s hs j
  let n : ℕ := ⌊s / step⌋₊
  let r : ℝ := s - (n : ℝ) * step
  have hr0 : 0 ≤ r := by
    dsimp only [r, n]
    have hfl : (⌊s / step⌋₊ : ℝ) ≤ s / step := Nat.floor_le (div_nonneg hs hstep_pos.le)
    have hmul := mul_le_mul_of_nonneg_right hfl hstep_pos.le
    rw [div_mul_cancel₀ s hstep_pos.ne'] at hmul
    linarith
  have hr_le : r ≤ step := by
    dsimp only [r, n]
    have hlt : s / step < (⌊s / step⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one (s / step)
    have hmul := mul_lt_mul_of_pos_right hlt hstep_pos
    rw [div_mul_cancel₀ s hstep_pos.ne'] at hmul
    linarith
  have hs_eq : (n : ℝ) * step + r = s := by dsimp only [r]; ring
  rw [← hs_eq]
  exact tilted_moment_step hμ_nn hν_nn hC₁ hμ_int hν_int hμ_le hν_le
    (mul_nonneg (Nat.cast_nonneg n) hstep_pos.le) hr0 hr_le (hgrid n) j

/-- Laplace transform equality on `[0, ∞)` from matching factorial-bounded moments. -/
theorem laplace_eq_of_factorial_moments {μ ν : Measure ℝ}
    (hμ_nn : ∀ᵐ x ∂μ, 0 ≤ x) (hν_nn : ∀ᵐ x ∂ν, 0 ≤ x)
    {C : ℝ} (hC : 0 ≤ C)
    (hμ_int : ∀ k : ℕ, Integrable (fun x : ℝ => x ^ k) μ)
    (hν_int : ∀ k : ℕ, Integrable (fun x : ℝ => x ^ k) ν)
    (heq : ∀ k : ℕ, (∫ x, x ^ k ∂μ) = ∫ x, x ^ k ∂ν)
    (hle : ∀ k : ℕ, (∫ x, x ^ k ∂μ) ≤ (k.factorial : ℝ) * C ^ k)
    {s : ℝ} (hs : 0 ≤ s) :
    (∫ x, Real.exp (-s * x) ∂μ) = ∫ x, Real.exp (-s * x) ∂ν := by
  simpa using tilted_moments_eq_of_moments_eq hμ_nn hν_nn hC hμ_int hν_int heq hle s hs 0

/-! ### Section 2: Multivariate compactification `[0, ∞)^m → [0, 1]^m` and Stone–Weierstrass -/

/-- The compact unit cube `[0, 1]^m`. -/
abbrev ExpCube (m : ℕ) := Fin m → Set.Icc (0 : ℝ) 1

/-- Global continuous compactification sending `[0, ∞)^m` injectively into `[0, 1]^m`. -/
def expCompact {m : ℕ} (x : Fin m → ℝ) : ExpCube m :=
  fun i => ⟨Real.exp (-max 0 (x i)), (Real.exp_pos _).le,
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (le_max_left 0 (x i)))⟩

/-- Explicit global measurable left-inverse of `expCompact` on `[0, ∞)^m`. -/
def expCompactInv {m : ℕ} (y : ExpCube m) : Fin m → ℝ :=
  fun i => -Real.log (y i : ℝ)

lemma continuous_expCompact (m : ℕ) : Continuous (expCompact (m := m)) := by
  refine continuous_pi fun i => Continuous.subtype_mk ?_ _
  exact Real.continuous_exp.comp
    (continuous_neg.comp (continuous_const.max (continuous_apply i)))

lemma measurable_expCompactInv (m : ℕ) : Measurable (expCompactInv (m := m)) := by
  refine Measurable.of_eval fun i => ?_
  exact (Real.measurable_log.comp (measurable_subtype_coe.comp (measurable_pi_apply i))).neg

lemma expCompactInv_expCompact {m : ℕ} {x : Fin m → ℝ} (hx : ∀ i : Fin m, 0 ≤ x i) :
    expCompactInv (expCompact x) = x := by
  funext i
  simp [expCompactInv, expCompact, max_eq_right (hx i)]

/-- Continuous monomial `y ↦ ∏ i, (y i)^(c i)` on `ExpCube m`. -/
def cubeMonomial {m : ℕ} (c : Fin m → ℕ) : C(ExpCube m, ℝ) :=
  ⟨fun y => ∏ i : Fin m, (y i : ℝ) ^ (c i),
    continuous_finsetProd Finset.univ fun i _ =>
      (continuous_subtypeVal.comp (continuous_apply i)).pow (c i)⟩

lemma cubeMonomial_zero (m : ℕ) : cubeMonomial (0 : Fin m → ℕ) = 1 := by
  ext y
  simp [cubeMonomial]

lemma cubeMonomial_mul {m : ℕ} (c₁ c₂ : Fin m → ℕ) :
    cubeMonomial c₁ * cubeMonomial c₂ = cubeMonomial (c₁ + c₂) := by
  ext y
  change (∏ i : Fin m, (y i : ℝ) ^ (c₁ i)) * (∏ i : Fin m, (y i : ℝ) ^ (c₂ i)) =
    ∏ i : Fin m, (y i : ℝ) ^ (c₁ i + c₂ i)
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => (pow_add _ _ _).symm

/-- Subalgebra of multivariate polynomials on `ExpCube m`, spanned by `cubeMonomial`. -/
def polySubalgebra (m : ℕ) : Subalgebra ℝ C(ExpCube m, ℝ) where
  carrier := (Submodule.span ℝ (Set.range (cubeMonomial (m := m))) : Set C(ExpCube m, ℝ))
  one_mem' := by
    rw [← cubeMonomial_zero m]
    exact Submodule.subset_span (Set.mem_range_self 0)
  mul_mem' := by
    intro f g hf hg
    change f ∈ Submodule.span ℝ (Set.range (cubeMonomial (m := m))) at hf
    change g ∈ Submodule.span ℝ (Set.range (cubeMonomial (m := m))) at hg
    refine Submodule.span_induction (p := fun u _ =>
      u * g ∈ Submodule.span ℝ (Set.range (cubeMonomial (m := m)))) ?_ ?_ ?_ ?_ hf
    · rintro _ ⟨c₁, rfl⟩
      refine Submodule.span_induction (p := fun v _ =>
        cubeMonomial c₁ * v ∈ Submodule.span ℝ (Set.range (cubeMonomial (m := m))))
        ?_ ?_ ?_ ?_ hg
      · rintro _ ⟨c₂, rfl⟩
        rw [cubeMonomial_mul]
        exact Submodule.subset_span (Set.mem_range_self (c₁ + c₂))
      · rw [mul_zero]; exact Submodule.zero_mem _
      · intro v₁ v₂ _ _ h₁ h₂
        rw [mul_add]; exact Submodule.add_mem _ h₁ h₂
      · intro r v _ hv
        rw [mul_smul_comm]; exact Submodule.smul_mem _ r hv
    · rw [zero_mul]; exact Submodule.zero_mem _
    · intro u₁ u₂ _ _ h₁ h₂
      rw [add_mul]; exact Submodule.add_mem _ h₁ h₂
    · intro r u _ hu
      rw [smul_mul_assoc]; exact Submodule.smul_mem _ r hu
  zero_mem' := Submodule.zero_mem _
  add_mem' := fun hf hg => Submodule.add_mem _ hf hg
  algebraMap_mem' := fun r => by
    have h1 : (1 : C(ExpCube m, ℝ)) ∈ Submodule.span ℝ (Set.range (cubeMonomial (m := m))) := by
      rw [← cubeMonomial_zero m]
      exact Submodule.subset_span (Set.mem_range_self 0)
    have hsmul : algebraMap ℝ C(ExpCube m, ℝ) r = r • (1 : C(ExpCube m, ℝ)) :=
      Algebra.algebraMap_eq_smul_one r
    rw [hsmul]
    exact Submodule.smul_mem _ r h1

lemma polySubalgebra_separatesPoints (m : ℕ) : (polySubalgebra m).SeparatesPoints := by
  intro y₁ y₂ hne
  have hex : ∃ i : Fin m, y₁ i ≠ y₂ i := by
    by_contra h
    push Not at h
    exact hne (funext h)
  rcases hex with ⟨i, hi⟩
  refine ⟨cubeMonomial (Pi.single i 1), ?_, ?_⟩
  · exact ⟨cubeMonomial (Pi.single i 1),
      Submodule.subset_span (Set.mem_range_self (Pi.single i 1)), rfl⟩
  · have heval : ∀ y : ExpCube m, cubeMonomial (Pi.single i 1) y = (y i : ℝ) := by
      intro y
      change (∏ j : Fin m, (y j : ℝ) ^ (Pi.single i (1 : ℕ) j)) = (y i : ℝ)
      rw [Finset.prod_eq_single i]
      · simp
      · intro j _ hji
        simp [Pi.single_eq_of_ne hji]
      · intro hi'; exact absurd (Finset.mem_univ i) hi'
    rw [heval y₁, heval y₂]
    exact fun h => hi (Subtype.ext h)

private lemma continuous_integral_continuousMap {m : ℕ} (μ : Measure (ExpCube m))
    [IsFiniteMeasure μ] :
    Continuous (fun f : C(ExpCube m, ℝ) => ∫ y, f y ∂μ) := by
  rw [Metric.continuous_iff]
  intro f ε hε
  let M : ℝ := (μ Set.univ).toReal + 1
  have hM_pos : 0 < M := by positivity
  refine ⟨ε / M, div_pos hε hM_pos, fun g hg => ?_⟩
  rw [Real.dist_eq]
  have hf_int : Integrable f μ := f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)
  have hg_int : Integrable g μ := g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace g)
  rw [← integral_sub hg_int hf_int]
  have hnorm : |∫ y, (g y - f y) ∂μ| ≤ (μ Set.univ).toReal * dist g f := by
    calc
      |∫ y, (g y - f y) ∂μ|
          = ‖∫ y, (g y - f y) ∂μ‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ y, ‖g y - f y‖ ∂μ := norm_integral_le_integral_norm _
      _ ≤ ∫ _y, dist g f ∂μ := by
            refine integral_mono (hg_int.sub hf_int).norm (integrable_const _) fun y => ?_
            rw [Real.norm_eq_abs, ← Real.dist_eq]
            exact ContinuousMap.dist_apply_le_dist y
      _ = (μ Set.univ).toReal * dist g f := by
            rw [integral_const, Measure.real_def, smul_eq_mul]
  have hM_ge : (μ Set.univ).toReal ≤ M := by dsimp only [M]; linarith
  calc
    |∫ y, (g y - f y) ∂μ| ≤ (μ Set.univ).toReal * dist g f := hnorm
    _ ≤ M * dist g f := mul_le_mul_of_nonneg_right hM_ge dist_nonneg
    _ < M * (ε / M) := mul_lt_mul_of_pos_left hg hM_pos
    _ = ε := mul_div_cancel₀ ε hM_pos.ne'

/-- Finite Borel measures on `ExpCube m` are uniquely determined by their monomial moments. -/
theorem eq_of_forall_monomial_integral_eq {m : ℕ} {μ ν : Measure (ExpCube m)}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ c : Fin m → ℕ, (∫ y, cubeMonomial c y ∂μ) = ∫ y, cubeMonomial c y ∂ν) :
    μ = ν := by
  have hpoly : ∀ f ∈ polySubalgebra m, (∫ y, f y ∂μ) = ∫ y, f y ∂ν := by
    intro f hf
    change f ∈ Submodule.span ℝ (Set.range (cubeMonomial (m := m))) at hf
    refine Submodule.span_induction (p := fun u _ => (∫ y, u y ∂μ) = ∫ y, u y ∂ν)
      ?_ ?_ ?_ ?_ hf
    · rintro _ ⟨c, rfl⟩
      exact h c
    · simp
    · intro u v _ _ hu hv
      have huμ : Integrable u μ := u.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace u)
      have hvμ : Integrable v μ := v.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace v)
      have huν : Integrable u ν := u.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace u)
      have hvν : Integrable v ν := v.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace v)
      change (∫ y, (u y + v y) ∂μ) = ∫ y, (u y + v y) ∂ν
      rw [integral_add huμ hvμ, integral_add huν hvν, hu, hv]
    · intro r u _ hu
      change (∫ y, (r * u y) ∂μ) = ∫ y, (r * u y) ∂ν
      rw [integral_const_mul, integral_const_mul, hu]
  have hclosed : IsClosed {f : C(ExpCube m, ℝ) | (∫ y, f y ∂μ) = ∫ y, f y ∂ν} :=
    isClosed_eq (continuous_integral_continuousMap μ) (continuous_integral_continuousMap ν)
  have hdense : (polySubalgebra m).topologicalClosure = ⊤ :=
    ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints
      (polySubalgebra m) (polySubalgebra_separatesPoints m)
  have hall_C : ∀ f : C(ExpCube m, ℝ), (∫ y, f y ∂μ) = ∫ y, f y ∂ν := by
    intro f
    have hf_mem : f ∈ (polySubalgebra m).topologicalClosure := by rw [hdense]; trivial
    have hsub : ((polySubalgebra m).topologicalClosure : Set C(ExpCube m, ℝ)) ⊆
        {g : C(ExpCube m, ℝ) | (∫ y, g y ∂μ) = ∫ y, g y ∂ν} :=
      closure_minimal (fun g hg => hpoly g hg) hclosed
    exact hsub hf_mem
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => ?_
  exact hall_C f.toContinuousMap

/-- Multivariate moment uniqueness on `[0, ∞)^m`: two finite Borel measures on `Fin m → ℝ`
supported on `[0, ∞)^m` whose nonnegative integer linear combinations have matching
factorial-bounded moments are equal. -/
theorem measure_eq_of_factorial_moments {m : ℕ} {μ ν : Measure (Fin m → ℝ)}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ_nn : ∀ᵐ x ∂μ, ∀ i : Fin m, 0 ≤ x i)
    (hν_nn : ∀ᵐ x ∂ν, ∀ i : Fin m, 0 ≤ x i)
    (hmom : ∀ c : Fin m → ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ,
      Integrable (fun x : Fin m → ℝ => natLinComb c x ^ k) μ ∧
      Integrable (fun x : Fin m → ℝ => natLinComb c x ^ k) ν ∧
      (∫ x, natLinComb c x ^ k ∂μ) = (∫ x, natLinComb c x ^ k ∂ν) ∧
      (∫ x, natLinComb c x ^ k ∂μ) ≤ (k.factorial : ℝ) * C ^ k) :
    μ = ν := by
  have hψ_meas : Measurable (expCompact (m := m)) := (continuous_expCompact m).measurable
  have hmap_eq : μ.map (expCompact (m := m)) = ν.map (expCompact (m := m)) := by
    have : IsFiniteMeasure (μ.map (expCompact (m := m))) := Measure.isFiniteMeasure_map _ _
    have : IsFiniteMeasure (ν.map (expCompact (m := m))) := Measure.isFiniteMeasure_map _ _
    refine eq_of_forall_monomial_integral_eq fun c => ?_
    obtain ⟨C, hC, hc⟩ := hmom c
    have hLc_meas : Measurable (natLinComb c) := measurable_natLinComb c
    have h1D_μ_nn : ∀ᵐ t ∂(μ.map (natLinComb c)), 0 ≤ t := by
      rw [ae_map_iff hLc_meas.aemeasurable measurableSet_Ici]
      filter_upwards [hμ_nn] with x hx using natLinComb_nonneg c hx
    have h1D_ν_nn : ∀ᵐ t ∂(ν.map (natLinComb c)), 0 ≤ t := by
      rw [ae_map_iff hLc_meas.aemeasurable measurableSet_Ici]
      filter_upwards [hν_nn] with x hx using natLinComb_nonneg c hx
    have h1D_μ_int : ∀ k : ℕ, Integrable (fun t : ℝ => t ^ k) (μ.map (natLinComb c)) := fun k =>
      (integrable_map_measure (continuous_pow k).aestronglyMeasurable hLc_meas.aemeasurable).mpr
        (hc k).1
    have h1D_ν_int : ∀ k : ℕ, Integrable (fun t : ℝ => t ^ k) (ν.map (natLinComb c)) := fun k =>
      (integrable_map_measure (continuous_pow k).aestronglyMeasurable hLc_meas.aemeasurable).mpr
        (hc k).2.1
    have h1D_eq : ∀ k : ℕ,
        (∫ t, t ^ k ∂(μ.map (natLinComb c))) = ∫ t, t ^ k ∂(ν.map (natLinComb c)) := fun k => by
      rw [integral_map hLc_meas.aemeasurable (continuous_pow k).aestronglyMeasurable,
        integral_map hLc_meas.aemeasurable (continuous_pow k).aestronglyMeasurable]
      exact (hc k).2.2.1
    have h1D_le : ∀ k : ℕ,
        (∫ t, t ^ k ∂(μ.map (natLinComb c))) ≤ (k.factorial : ℝ) * C ^ k := fun k => by
      rw [integral_map hLc_meas.aemeasurable (continuous_pow k).aestronglyMeasurable]
      exact (hc k).2.2.2
    have hlap := laplace_eq_of_factorial_moments h1D_μ_nn h1D_ν_nn hC h1D_μ_int h1D_ν_int
      h1D_eq h1D_le zero_le_one
    have hexp_cont : Continuous (fun t : ℝ => Real.exp (-1 * t)) :=
      Real.continuous_exp.comp (continuous_const.mul continuous_id)
    rw [integral_map hLc_meas.aemeasurable hexp_cont.aestronglyMeasurable,
      integral_map hLc_meas.aemeasurable hexp_cont.aestronglyMeasurable] at hlap
    rw [integral_map hψ_meas.aemeasurable (cubeMonomial c).continuous.aestronglyMeasurable,
      integral_map hψ_meas.aemeasurable (cubeMonomial c).continuous.aestronglyMeasurable]
    have hpt_eq : ∀ x : Fin m → ℝ, (∀ i : Fin m, 0 ≤ x i) →
        cubeMonomial c (expCompact x) = Real.exp (-1 * natLinComb c x) := by
      intro x hx
      change (∏ i : Fin m, (Real.exp (-max 0 (x i))) ^ (c i)) =
        Real.exp (-1 * ∑ i : Fin m, (c i : ℝ) * x i)
      have hterm : ∀ i : Fin m, (Real.exp (-max 0 (x i))) ^ (c i) =
          Real.exp (-((c i : ℝ) * x i)) := by
        intro i
        rw [max_eq_right (hx i), ← Real.exp_natCast_mul]
        congr 1; ring
      simp_rw [hterm, ← Real.exp_sum]
      congr 1
      rw [neg_one_mul, ← Finset.sum_neg_distrib]
    rw [integral_congr_ae (hμ_nn.mono fun x hx => hpt_eq x hx),
      integral_congr_ae (hν_nn.mono fun x hx => hpt_eq x hx)]
    exact hlap
  have hleft_μ : (μ.map (expCompact (m := m))).map (expCompactInv (m := m)) = μ := by
    rw [Measure.map_map (measurable_expCompactInv m) hψ_meas]
    have hae : (expCompactInv (m := m) ∘ expCompact (m := m)) =ᵐ[μ] id :=
      hμ_nn.mono fun x hx => expCompactInv_expCompact hx
    rw [Measure.map_congr hae, Measure.map_id]
  have hleft_ν : (ν.map (expCompact (m := m))).map (expCompactInv (m := m)) = ν := by
    rw [Measure.map_map (measurable_expCompactInv m) hψ_meas]
    have hae : (expCompactInv (m := m) ∘ expCompact (m := m)) =ᵐ[ν] id :=
      hν_nn.mono fun x hx => expCompactInv_expCompact hx
    rw [Measure.map_congr hae, Measure.map_id]
  rw [← hleft_μ, ← hleft_ν, hmap_eq]

/-! ### Section 3: Tightness, moment passage under weak limits, and full weak convergence -/

/-- Tightness of nonnegative probability laws on `Fin m → ℝ` from a uniform first-moment bound
on the coordinate sum. -/
theorem isTight_of_nonneg_first_moment_bound {m : ℕ}
    (μs : ℕ → ProbabilityMeasure (Fin m → ℝ))
    (hnn : ∀ n : ℕ, ∀ᵐ x ∂(μs n : Measure (Fin m → ℝ)), ∀ i : Fin m, 0 ≤ x i)
    {B : ℝ} (hB : 0 ≤ B)
    (hint : ∀ n : ℕ, Integrable (fun x : Fin m → ℝ => ∑ i : Fin m, x i)
      (μs n : Measure (Fin m → ℝ)))
    (hle : ∀ n : ℕ, (∫ x, ∑ i : Fin m, x i ∂(μs n : Measure (Fin m → ℝ))) ≤ B) :
    IsTightMeasureSet (Set.range fun n : ℕ => (μs n : Measure (Fin m → ℝ))) := by
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε hε
  by_cases hε_top : ε = ∞
  · exact ⟨∅, isCompact_empty, fun _ _ => hε_top ▸ le_top⟩
  have hε_pos : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' hε_top
  let R : ℝ := (B + 1) / ε.toReal
  have hR_pos : 0 < R := div_pos (by linarith) hε_pos
  let K : Set (Fin m → ℝ) := Set.univ.pi fun _ : Fin m => Set.Icc (0 : ℝ) R
  have hK_compact : IsCompact K := isCompact_univ_pi fun _ => isCompact_Icc
  refine ⟨K, hK_compact, ?_⟩
  rintro _ ⟨n, rfl⟩
  let μ : Measure (Fin m → ℝ) := (μs n : Measure (Fin m → ℝ))
  have hsub : ∀ᵐ x ∂μ, (Kᶜ).indicator (fun _ => (1 : ℝ≥0∞)) x ≤
      ENNReal.ofReal ((∑ i : Fin m, x i) / R) := by
    filter_upwards [hnn n] with x hx
    by_cases hxK : x ∈ K
    · rw [Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hxK)]
      exact zero_le
    · rw [Set.indicator_of_mem (Set.mem_compl hxK)]
      have hex : ∃ i : Fin m, R < x i := by
        by_contra h
        push Not at h
        exact hxK fun i _ => ⟨hx i, h i⟩
      rcases hex with ⟨i₀, hi₀⟩
      have hsum_gt : R ≤ ∑ i : Fin m, x i :=
        le_trans hi₀.le (Finset.single_le_sum (fun i _ => hx i) (Finset.mem_univ i₀))
      have hdiv_ge : 1 ≤ (∑ i : Fin m, x i) / R := (one_le_div hR_pos).mpr hsum_gt
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal hdiv_ge
  have hK_meas : MeasurableSet K := MeasurableSet.univ_pi fun _ => measurableSet_Icc
  have hint_div : Integrable (fun x : Fin m → ℝ => (∑ i : Fin m, x i) / R) μ :=
    (hint n).div_const R
  have hnn_div : ∀ᵐ x ∂μ, 0 ≤ (∑ i : Fin m, x i) / R :=
    (hnn n).mono fun x hx => div_nonneg (Finset.sum_nonneg fun i _ => hx i) hR_pos.le
  calc
    μ Kᶜ = ∫⁻ x, (Kᶜ).indicator (fun _ => (1 : ℝ≥0∞)) x ∂μ := by
          rw [lintegral_indicator_const hK_meas.compl, one_mul]
    _ ≤ ∫⁻ x, ENNReal.ofReal ((∑ i : Fin m, x i) / R) ∂μ := lintegral_mono_ae hsub
    _ = ENNReal.ofReal (∫ x, (∑ i : Fin m, x i) / R ∂μ) :=
          (ofReal_integral_eq_lintegral_ofReal hint_div hnn_div).symm
    _ = ENNReal.ofReal ((∫ x, ∑ i : Fin m, x i ∂μ) / R) := by rw [integral_div]
    _ ≤ ENNReal.ofReal ((B + 1) / R) := by
          refine ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right ?_ hR_pos.le)
          linarith [hle n]
    _ = ENNReal.ofReal ε.toReal := by
          congr 1
          dsimp only [R]
          have hB1 : B + 1 ≠ 0 := by linarith
          field_simp [hB1, hε_pos.ne']
    _ = ε := ENNReal.ofReal_toReal hε_top

/-- Support on `[0, ∞)^m` passes to any weak limit of probability measures. -/
theorem ae_nonneg_of_tendsto {m : ℕ} {μs : ℕ → ProbabilityMeasure (Fin m → ℝ)}
    {μ : ProbabilityMeasure (Fin m → ℝ)}
    (ht : Tendsto μs atTop (𝓝 μ))
    (hnn : ∀ n : ℕ, ∀ᵐ x ∂(μs n : Measure (Fin m → ℝ)), ∀ i : Fin m, 0 ≤ x i) :
    ∀ᵐ x ∂(μ : Measure (Fin m → ℝ)), ∀ i : Fin m, 0 ≤ x i := by
  let S : Set (Fin m → ℝ) := {x | ∀ i : Fin m, 0 ≤ x i}
  have hS_closed : IsClosed S := by
    have heq : S = ⋂ i : Fin m, {x : Fin m → ℝ | 0 ≤ x i} := by ext x; simp [S]
    rw [heq]
    exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
  have hS_one : ∀ n : ℕ, (μs n : Measure (Fin m → ℝ)) S = 1 := by
    intro n
    have hcompl : (μs n : Measure (Fin m → ℝ)) Sᶜ = 0 := by
      have hn := hnn n
      rw [ae_iff] at hn
      exact hn
    have hadd := measure_add_measure_compl (μ := (μs n : Measure (Fin m → ℝ))) hS_closed.measurableSet
    rw [hcompl, add_zero, measure_univ] at hadd
    exact hadd
  have hlim := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto ht hS_closed
  have hge : (1 : ℝ≥0∞) ≤ (μ : Measure (Fin m → ℝ)) S := by
    refine le_trans ?_ hlim
    have hconst : (fun n : ℕ => (μs n : Measure (Fin m → ℝ)) S) = fun _ => (1 : ℝ≥0∞) :=
      funext hS_one
    rw [hconst, limsup_const]
  have hle : (μ : Measure (Fin m → ℝ)) S ≤ 1 := by
    simpa [measure_univ] using measure_mono (μ := (μ : Measure (Fin m → ℝ))) (Set.subset_univ S)
  have hμS : (μ : Measure (Fin m → ℝ)) S = 1 := le_antisymm hle hge
  rw [ae_iff]
  change (μ : Measure (Fin m → ℝ)) Sᶜ = 0
  have hadd := measure_add_measure_compl (μ := (μ : Measure (Fin m → ℝ))) hS_closed.measurableSet
  rw [hμS, measure_univ] at hadd
  exact (ENNReal.add_right_inj ENNReal.one_ne_top).mp (by simpa using hadd)

private lemma real_le_min_add_sq_div {a T : ℝ} (ha : 0 ≤ a) (hT : 0 < T) :
    a ≤ min a T + a ^ 2 / T := by
  by_cases hle : a ≤ T
  · rw [min_eq_left hle]
    linarith [div_nonneg (sq_nonneg a) hT.le]
  · rw [min_eq_right (le_of_not_ge hle)]
    have hgt : T < a := lt_of_not_ge hle
    have h1 : a ≤ a ^ 2 / T := by
      rw [le_div_iff₀ hT]
      nlinarith
    linarith

/-- Truncated continuous bounded power `(max 0 (natLinComb c x))^k ∧ T`. -/
private def truncPowerBCF {m : ℕ} (c : Fin m → ℕ) (k : ℕ) (T : ℝ) (hT : 0 ≤ T) :
    (Fin m → ℝ) →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun x => min ((max 0 (natLinComb c x)) ^ k) T,
      (((continuous_const.max (continuous_natLinComb c)).pow k).min continuous_const)⟩
    T (by
      intro x y
      rw [Real.dist_eq, abs_le]
      have hx0 : 0 ≤ min ((max 0 (natLinComb c x)) ^ k) T :=
        le_min (pow_nonneg (le_max_left _ _) _) hT
      have hxT : min ((max 0 (natLinComb c x)) ^ k) T ≤ T := min_le_right _ _
      have hy0 : 0 ≤ min ((max 0 (natLinComb c y)) ^ k) T :=
        le_min (pow_nonneg (le_max_left _ _) _) hT
      have hyT : min ((max 0 (natLinComb c y)) ^ k) T ≤ T := min_le_right _ _
      change -T ≤ min ((max 0 (natLinComb c x)) ^ k) T - min ((max 0 (natLinComb c y)) ^ k) T ∧
        min ((max 0 (natLinComb c x)) ^ k) T - min ((max 0 (natLinComb c y)) ^ k) T ≤ T
      constructor <;> linarith)

/-- Exact passage of `k`-th moments of `natLinComb c` to a weak limit under a uniform
`(2 * k)`-th moment bound. -/
theorem weak_limit_moment_eq {m : ℕ} {μs : ℕ → ProbabilityMeasure (Fin m → ℝ)}
    {μ : ProbabilityMeasure (Fin m → ℝ)}
    (ht : Tendsto μs atTop (𝓝 μ))
    (hnn : ∀ n : ℕ, ∀ᵐ x ∂(μs n : Measure (Fin m → ℝ)), ∀ i : Fin m, 0 ≤ x i)
    (c : Fin m → ℕ) (k : ℕ) {M B₂ : ℝ} (hB₂ : 0 ≤ B₂)
    (hint1 : ∀ n : ℕ, Integrable (fun x : Fin m → ℝ => natLinComb c x ^ k)
      (μs n : Measure (Fin m → ℝ)))
    (hint2 : ∀ n : ℕ, Integrable (fun x : Fin m → ℝ => natLinComb c x ^ (2 * k))
      (μs n : Measure (Fin m → ℝ)))
    (hlim : Tendsto (fun n : ℕ => ∫ x, natLinComb c x ^ k ∂(μs n : Measure (Fin m → ℝ)))
      atTop (𝓝 M))
    (hle2 : ∀ n : ℕ, (∫ x, natLinComb c x ^ (2 * k) ∂(μs n : Measure (Fin m → ℝ))) ≤ B₂) :
    Integrable (fun x : Fin m → ℝ => natLinComb c x ^ k) (μ : Measure (Fin m → ℝ)) ∧
      (∫ x, natLinComb c x ^ k ∂(μ : Measure (Fin m → ℝ))) = M := by
  have hμ_nn : ∀ᵐ x ∂(μ : Measure (Fin m → ℝ)), ∀ i : Fin m, 0 ≤ x i :=
    ae_nonneg_of_tendsto ht hnn
  let p1 : (Fin m → ℝ) → ℝ := fun x => (max 0 (natLinComb c x)) ^ k
  let p2 : (Fin m → ℝ) → ℝ := fun x => (max 0 (natLinComb c x)) ^ (2 * k)
  have hp1_cont : Continuous p1 := (continuous_const.max (continuous_natLinComb c)).pow k
  have hp2_cont : Continuous p2 := (continuous_const.max (continuous_natLinComb c)).pow (2 * k)
  have hp1_nn : ∀ x, 0 ≤ p1 x := fun x => pow_nonneg (le_max_left _ _) _
  have hp2_nn : ∀ x, 0 ≤ p2 x := fun x => pow_nonneg (le_max_left _ _) _
  have hp1_ae_n : ∀ n, p1 =ᵐ[(μs n : Measure (Fin m → ℝ))] (fun x => natLinComb c x ^ k) :=
    fun n => (hnn n).mono fun x hx => by
      dsimp only [p1]; rw [max_eq_right (natLinComb_nonneg c hx)]
  have hp2_ae_n : ∀ n, p2 =ᵐ[(μs n : Measure (Fin m → ℝ))] (fun x => natLinComb c x ^ (2 * k)) :=
    fun n => (hnn n).mono fun x hx => by
      dsimp only [p2]; rw [max_eq_right (natLinComb_nonneg c hx)]
  have hp1_ae_μ : p1 =ᵐ[(μ : Measure (Fin m → ℝ))] (fun x => natLinComb c x ^ k) :=
    hμ_nn.mono fun x hx => by
      dsimp only [p1]; rw [max_eq_right (natLinComb_nonneg c hx)]
  have hM_nn : 0 ≤ M := ge_of_tendsto hlim (.of_forall fun n =>
    integral_nonneg_of_ae ((hnn n).mono fun x hx => pow_nonneg (natLinComb_nonneg c hx) k))
  have hm1 := moment_of_weak_limit ht hp1_cont hp1_nn hM_nn hlim
    (fun n => (hint1 n).congr (hp1_ae_n n).symm)
    (fun n => by rw [integral_congr_ae (hp1_ae_n n)])
  have hm2 := moment_of_weak_limit ht hp2_cont hp2_nn hB₂ tendsto_const_nhds
    (fun n => (hint2 n).congr (hp2_ae_n n).symm)
    (fun n => by rw [integral_congr_ae (hp2_ae_n n)]; exact hle2 n)
  have hint_μ : Integrable (fun x : Fin m → ℝ => natLinComb c x ^ k)
      (μ : Measure (Fin m → ℝ)) := hm1.1.congr hp1_ae_μ
  refine ⟨hint_μ, ?_⟩
  rw [← integral_congr_ae hp1_ae_μ]
  refine eq_of_forall_dist_le fun ε hε => ?_
  let T : ℝ := (2 * B₂ + 1) / (ε / 2)
  have hT_pos : 0 < T := div_pos (by linarith) (half_pos hε)
  let F : (Fin m → ℝ) →ᵇ ℝ := truncPowerBCF c k T hT_pos.le
  have hF_lim : Tendsto (fun n : ℕ => ∫ x, F x ∂(μs n : Measure (Fin m → ℝ)))
      atTop (𝓝 (∫ x, F x ∂(μ : Measure (Fin m → ℝ)))) :=
    ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp ht F
  have hgap_μ : 0 ≤ (∫ x, p1 x ∂(μ : Measure (Fin m → ℝ))) -
      (∫ x, F x ∂(μ : Measure (Fin m → ℝ))) ∧
      (∫ x, p1 x ∂(μ : Measure (Fin m → ℝ))) -
      (∫ x, F x ∂(μ : Measure (Fin m → ℝ))) ≤ B₂ / T := by
    have hF_int : Integrable (fun x => F x) (μ : Measure (Fin m → ℝ)) :=
      F.integrable (μ := (μ : Measure (Fin m → ℝ)))
    constructor
    · rw [sub_nonneg]
      exact integral_mono hF_int hm1.1 fun x => min_le_left _ _
    · have hle_pt : ∀ x, p1 x ≤ F x + p2 x / T := fun x => by
        have hsq : p1 x ^ 2 = p2 x := by
          dsimp only [p1, p2]; rw [← pow_mul, mul_comm k 2]
        rw [← hsq]
        exact real_le_min_add_sq_div (hp1_nn x) hT_pos
      have hint_rhs : Integrable (fun x => F x + p2 x / T) (μ : Measure (Fin m → ℝ)) :=
        hF_int.add (hm2.1.div_const T)
      have h1 := integral_mono hm1.1 hint_rhs hle_pt
      rw [integral_add hF_int (hm2.1.div_const T), integral_div] at h1
      have hdiv : (∫ x, p2 x ∂(μ : Measure (Fin m → ℝ))) / T ≤ B₂ / T :=
        div_le_div_of_nonneg_right hm2.2 hT_pos.le
      linarith
  have hgap_n : ∀ n : ℕ, 0 ≤ (∫ x, p1 x ∂(μs n : Measure (Fin m → ℝ))) -
      (∫ x, F x ∂(μs n : Measure (Fin m → ℝ))) ∧
      (∫ x, p1 x ∂(μs n : Measure (Fin m → ℝ))) -
      (∫ x, F x ∂(μs n : Measure (Fin m → ℝ))) ≤ B₂ / T := by
    intro n
    have hF_int : Integrable (fun x => F x) (μs n : Measure (Fin m → ℝ)) :=
      F.integrable (μ := (μs n : Measure (Fin m → ℝ)))
    have hp1_int : Integrable p1 (μs n : Measure (Fin m → ℝ)) := (hint1 n).congr (hp1_ae_n n).symm
    have hp2_int : Integrable p2 (μs n : Measure (Fin m → ℝ)) := (hint2 n).congr (hp2_ae_n n).symm
    constructor
    · rw [sub_nonneg]
      exact integral_mono hF_int hp1_int fun x => min_le_left _ _
    · have hle_pt : ∀ x, p1 x ≤ F x + p2 x / T := fun x => by
        have hsq : p1 x ^ 2 = p2 x := by
          dsimp only [p1, p2]; rw [← pow_mul, mul_comm k 2]
        rw [← hsq]
        exact real_le_min_add_sq_div (hp1_nn x) hT_pos
      have hint_rhs : Integrable (fun x => F x + p2 x / T) (μs n : Measure (Fin m → ℝ)) :=
        hF_int.add (hp2_int.div_const T)
      have h1 := integral_mono hp1_int hint_rhs hle_pt
      rw [integral_add hF_int (hp2_int.div_const T), integral_div,
        integral_congr_ae (hp2_ae_n n)] at h1
      have hdiv : (∫ x, natLinComb c x ^ (2 * k) ∂(μs n : Measure (Fin m → ℝ))) / T ≤ B₂ / T :=
        div_le_div_of_nonneg_right (hle2 n) hT_pos.le
      linarith
  have hlim_p1 : Tendsto (fun n : ℕ => ∫ x, p1 x ∂(μs n : Measure (Fin m → ℝ))) atTop (𝓝 M) :=
    hlim.congr fun n => (integral_congr_ae (hp1_ae_n n)).symm
  have hsub_lim : Tendsto (fun n : ℕ =>
      (∫ x, p1 x ∂(μs n : Measure (Fin m → ℝ))) - (∫ x, F x ∂(μs n : Measure (Fin m → ℝ))))
      atTop (𝓝 (M - ∫ x, F x ∂(μ : Measure (Fin m → ℝ)))) :=
    hlim_p1.sub hF_lim
  have hMF_nn : 0 ≤ M - ∫ x, F x ∂(μ : Measure (Fin m → ℝ)) :=
    ge_of_tendsto hsub_lim (.of_forall fun n => (hgap_n n).1)
  have hMF_le : M - ∫ x, F x ∂(μ : Measure (Fin m → ℝ)) ≤ B₂ / T :=
    le_of_tendsto hsub_lim (.of_forall fun n => (hgap_n n).2)
  have hBT_le : 2 * (B₂ / T) ≤ ε := by
    have hB1 : 2 * B₂ + 1 ≠ 0 := by linarith
    have hcalc : B₂ / T = B₂ / (2 * B₂ + 1) * (ε / 2) := by
      dsimp only [T]
      field_simp [hB1, (half_pos hε).ne']
    have hfrac : B₂ / (2 * B₂ + 1) ≤ 1 := by
      rw [div_le_one (by linarith)]
      linarith
    nlinarith
  rw [Real.dist_eq, abs_le]
  constructor <;> linarith

private lemma bounded_of_tendsto {u : ℕ → ℝ} {L : ℝ} (h : Tendsto u atTop (𝓝 L)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n : ℕ, u n ≤ B := by
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp h 1 zero_lt_one
  let S : Finset ℝ := (Finset.range N).image u
  let M₀ : ℝ := Finset.sup' (insert (L + 1) S) (Finset.insert_nonempty _ _) id
  refine ⟨max 0 M₀, le_max_left 0 M₀, fun n => le_trans ?_ (le_max_right 0 M₀)⟩
  by_cases hn : n < N
  · exact Finset.le_sup' id (Finset.mem_insert_of_mem (Finset.mem_image_of_mem u (Finset.mem_range.mpr hn)))
  · have hdist := hN n (not_lt.mp hn)
    rw [Real.dist_eq] at hdist
    have h1 : u n ≤ L + 1 := by linarith [(abs_lt.mp hdist).2]
    exact le_trans h1 (Finset.le_sup' id (Finset.mem_insert_self (L + 1) S))

private lemma exists_strictMono_of_frequently {p : ℕ → Prop} (h : ∀ N : ℕ, ∃ n ≥ N, p n) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∀ k : ℕ, p (ψ k) := by
  classical
  let f : ℕ → ℕ := Nat.rec (Classical.choose (h 0))
    (fun _ prev => Classical.choose (h (prev + 1)))
  have hstep : ∀ k : ℕ, f k < f (k + 1) := fun k =>
    Nat.lt_of_succ_le (Classical.choose_spec (h (f k + 1))).1
  have hp : ∀ k : ℕ, p (f k) := by
    intro k
    cases k with
    | zero => exact (Classical.choose_spec (h 0)).2
    | succ r => exact (Classical.choose_spec (h (f r + 1))).2
  exact ⟨f, strictMono_nat_of_lt_succ hstep, hp⟩

/-- Full weak convergence of nonnegative probability laws on `Fin m → ℝ` from convergence of
all moments of nonnegative integer linear combinations to factorial-bounded limits. -/
theorem tendsto_of_factorial_moments {m : ℕ}
    (μs : ℕ → ProbabilityMeasure (Fin m → ℝ))
    (hnn : ∀ n : ℕ, ∀ᵐ x ∂(μs n : Measure (Fin m → ℝ)), ∀ i : Fin m, 0 ≤ x i)
    (M : (Fin m → ℕ) → ℕ → ℝ)
    (hbound : ∀ c : Fin m → ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ, M c k ≤ (k.factorial : ℝ) * C ^ k)
    (hmom : ∀ c : Fin m → ℕ, ∀ k : ℕ,
      (∀ n : ℕ, Integrable (fun x : Fin m → ℝ => natLinComb c x ^ k)
        (μs n : Measure (Fin m → ℝ))) ∧
      Tendsto (fun n : ℕ => ∫ x, natLinComb c x ^ k ∂(μs n : Measure (Fin m → ℝ)))
        atTop (𝓝 (M c k))) :
    ∃! μ : ProbabilityMeasure (Fin m → ℝ),
      Tendsto μs atTop (𝓝 μ) ∧
      (∀ᵐ x ∂(μ : Measure (Fin m → ℝ)), ∀ i : Fin m, 0 ≤ x i) ∧
      ∀ c : Fin m → ℕ, ∀ k : ℕ,
        Integrable (fun x : Fin m → ℝ => natLinComb c x ^ k) (μ : Measure (Fin m → ℝ)) ∧
        (∫ x, natLinComb c x ^ k ∂(μ : Measure (Fin m → ℝ))) = M c k := by
  have htight : IsTightMeasureSet (Set.range fun n : ℕ => (μs n : Measure (Fin m → ℝ))) := by
    let c1 : Fin m → ℕ := fun _ => 1
    have hsum_eq : (fun x : Fin m → ℝ => natLinComb c1 x ^ 1) = fun x => ∑ i : Fin m, x i := by
      funext x
      simp [natLinComb, c1]
    obtain ⟨hint1, hlim1⟩ := hmom c1 1
    rw [hsum_eq] at hint1 hlim1
    obtain ⟨B, hB, hleB⟩ := bounded_of_tendsto hlim1
    exact isTight_of_nonneg_first_moment_bound μs hnn hB hint1 hleB
  have hsubseq_props : ∀ (ψ : ℕ → ℕ), StrictMono ψ →
      ∀ (ν : ProbabilityMeasure (Fin m → ℝ)), Tendsto (μs ∘ ψ) atTop (𝓝 ν) →
      (∀ᵐ x ∂(ν : Measure (Fin m → ℝ)), ∀ i : Fin m, 0 ≤ x i) ∧
      ∀ c : Fin m → ℕ, ∀ k : ℕ,
        Integrable (fun x : Fin m → ℝ => natLinComb c x ^ k) (ν : Measure (Fin m → ℝ)) ∧
        (∫ x, natLinComb c x ^ k ∂(ν : Measure (Fin m → ℝ))) = M c k := by
    intro ψ hψ ν hν
    refine ⟨ae_nonneg_of_tendsto hν (fun n => hnn (ψ n)), fun c k => ?_⟩
    obtain ⟨hint1, hlim1⟩ := hmom c k
    obtain ⟨hint2, hlim2⟩ := hmom c (2 * k)
    obtain ⟨B₂, hB₂, hleB₂⟩ := bounded_of_tendsto (hlim2.comp hψ.tendsto_atTop)
    exact weak_limit_moment_eq hν (fun n => hnn (ψ n)) c k hB₂
      (fun n => hint1 (ψ n)) (fun n => hint2 (ψ n))
      (hlim1.comp hψ.tendsto_atTop) hleB₂
  have huniq : ∀ (ν₁ ν₂ : ProbabilityMeasure (Fin m → ℝ)),
      (∀ᵐ x ∂(ν₁ : Measure (Fin m → ℝ)), ∀ i : Fin m, 0 ≤ x i) →
      (∀ᵐ x ∂(ν₂ : Measure (Fin m → ℝ)), ∀ i : Fin m, 0 ≤ x i) →
      (∀ c k, Integrable (fun x : Fin m → ℝ => natLinComb c x ^ k) (ν₁ : Measure (Fin m → ℝ)) ∧
        (∫ x, natLinComb c x ^ k ∂(ν₁ : Measure (Fin m → ℝ))) = M c k) →
      (∀ c k, Integrable (fun x : Fin m → ℝ => natLinComb c x ^ k) (ν₂ : Measure (Fin m → ℝ)) ∧
        (∫ x, natLinComb c x ^ k ∂(ν₂ : Measure (Fin m → ℝ))) = M c k) →
      ν₁ = ν₂ := by
    intro ν₁ ν₂ h1nn h2nn h1m h2m
    apply ProbabilityMeasure.toMeasure_injective
    refine measure_eq_of_factorial_moments h1nn h2nn fun c => ?_
    obtain ⟨C, hC, hCle⟩ := hbound c
    refine ⟨C, hC, fun k => ⟨(h1m c k).1, (h2m c k).1, ?_, ?_⟩⟩
    · rw [(h1m c k).2, (h2m c k).2]
    · rw [(h1m c k).2]; exact hCle k
  obtain ⟨μ, φ₀, hφ₀, hμ_sub⟩ := tight_sequence_subseq μs htight
  obtain ⟨hμ_nn, hμ_mom⟩ := hsubseq_props φ₀ hφ₀ μ hμ_sub
  have htend : Tendsto μs atTop (𝓝 μ) := by
    rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
    intro F
    by_contra hnot
    rw [Metric.tendsto_atTop] at hnot
    push Not at hnot
    obtain ⟨ε, hε, hfreq⟩ := hnot
    obtain ⟨ψ, hψ, hbad⟩ := exists_strictMono_of_frequently hfreq
    have htight_ψ : IsTightMeasureSet (Set.range fun n : ℕ =>
        ((μs ∘ ψ) n : Measure (Fin m → ℝ))) := by
      refine htight.subset ?_
      rintro _ ⟨n, rfl⟩
      exact ⟨ψ n, rfl⟩
    obtain ⟨ν, φ, hφ, hν_sub⟩ := tight_sequence_subseq (μs ∘ ψ) htight_ψ
    have hcomp_mono : StrictMono (ψ ∘ φ) := hψ.comp hφ
    have hν_lim : Tendsto (μs ∘ (ψ ∘ φ)) atTop (𝓝 ν) := hν_sub
    obtain ⟨hν_nn, hν_mom⟩ := hsubseq_props (ψ ∘ φ) hcomp_mono ν hν_lim
    have hν_eq : ν = μ := huniq ν μ hν_nn hμ_nn hν_mom hμ_mom
    subst hν_eq
    have hF_sub := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hν_lim F
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hF_sub ε hε
    exact not_lt_of_ge (hbad (φ N)) (hN N le_rfl)
  refine ⟨μ, ⟨htend, hμ_nn, hμ_mom⟩, ?_⟩
  rintro ν ⟨_, hν_nn, hν_mom⟩
  exact huniq ν μ hν_nn hμ_nn hν_mom hμ_mom

/-- Convergence to a prescribed nonnegative probability law `μ` whose factorial-bounded moments
are matched in the limit by `μs`. -/
theorem tendsto_of_factorial_moments_to {m : ℕ}
    (μs : ℕ → ProbabilityMeasure (Fin m → ℝ))
    (μ : ProbabilityMeasure (Fin m → ℝ))
    (hnn : ∀ n : ℕ, ∀ᵐ x ∂(μs n : Measure (Fin m → ℝ)), ∀ i : Fin m, 0 ≤ x i)
    (hμ_nn : ∀ᵐ x ∂(μ : Measure (Fin m → ℝ)), ∀ i : Fin m, 0 ≤ x i)
    (M : (Fin m → ℕ) → ℕ → ℝ)
    (hbound : ∀ c : Fin m → ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ, M c k ≤ (k.factorial : ℝ) * C ^ k)
    (hμ_mom : ∀ c : Fin m → ℕ, ∀ k : ℕ,
      Integrable (fun x : Fin m → ℝ => natLinComb c x ^ k) (μ : Measure (Fin m → ℝ)) ∧
      (∫ x, natLinComb c x ^ k ∂(μ : Measure (Fin m → ℝ))) = M c k)
    (hmom : ∀ c : Fin m → ℕ, ∀ k : ℕ,
      (∀ n : ℕ, Integrable (fun x : Fin m → ℝ => natLinComb c x ^ k)
        (μs n : Measure (Fin m → ℝ))) ∧
      Tendsto (fun n : ℕ => ∫ x, natLinComb c x ^ k ∂(μs n : Measure (Fin m → ℝ)))
        atTop (𝓝 (M c k))) :
    Tendsto μs atTop (𝓝 μ) := by
  obtain ⟨μ₀, ⟨hlim, h0_nn, h0_mom⟩, _⟩ := tendsto_of_factorial_moments μs hnn M hbound hmom
  have heq : μ₀ = μ := by
    apply ProbabilityMeasure.toMeasure_injective
    refine measure_eq_of_factorial_moments h0_nn hμ_nn fun c => ?_
    obtain ⟨C, hC, hCle⟩ := hbound c
    refine ⟨C, hC, fun k => ⟨(h0_mom c k).1, (hμ_mom c k).1, ?_, ?_⟩⟩
    · rw [(h0_mom c k).2, (hμ_mom c k).2]
    · rw [(h0_mom c k).2]; exact hCle k
  rwa [← heq]

/-- Two sequences of nonnegative probability laws on `Fin m → ℝ` whose linear-combination moments
converge to the same factorial-bounded limits converge weakly to the same probability law. -/
theorem tendsto_common_limit_of_factorial_moments {m : ℕ}
    (μs νs : ℕ → ProbabilityMeasure (Fin m → ℝ))
    (hμ_nn : ∀ n : ℕ, ∀ᵐ x ∂(μs n : Measure (Fin m → ℝ)), ∀ i : Fin m, 0 ≤ x i)
    (hν_nn : ∀ n : ℕ, ∀ᵐ x ∂(νs n : Measure (Fin m → ℝ)), ∀ i : Fin m, 0 ≤ x i)
    (M : (Fin m → ℕ) → ℕ → ℝ)
    (hbound : ∀ c : Fin m → ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ, M c k ≤ (k.factorial : ℝ) * C ^ k)
    (hμ_mom : ∀ c : Fin m → ℕ, ∀ k : ℕ,
      (∀ n : ℕ, Integrable (fun x : Fin m → ℝ => natLinComb c x ^ k)
        (μs n : Measure (Fin m → ℝ))) ∧
      Tendsto (fun n : ℕ => ∫ x, natLinComb c x ^ k ∂(μs n : Measure (Fin m → ℝ)))
        atTop (𝓝 (M c k)))
    (hν_mom : ∀ c : Fin m → ℕ, ∀ k : ℕ,
      (∀ n : ℕ, Integrable (fun x : Fin m → ℝ => natLinComb c x ^ k)
        (νs n : Measure (Fin m → ℝ))) ∧
      Tendsto (fun n : ℕ => ∫ x, natLinComb c x ^ k ∂(νs n : Measure (Fin m → ℝ)))
        atTop (𝓝 (M c k))) :
    ∃ μ : ProbabilityMeasure (Fin m → ℝ),
      Tendsto μs atTop (𝓝 μ) ∧ Tendsto νs atTop (𝓝 μ) := by
  obtain ⟨μ, ⟨hlim_μ, hμ0_nn, hμ0_mom⟩, _⟩ :=
    tendsto_of_factorial_moments μs hμ_nn M hbound hμ_mom
  exact ⟨μ, hlim_μ, tendsto_of_factorial_moments_to νs μ hν_nn hμ0_nn M hbound hμ0_mom hν_mom⟩

end

end SharpTorus
