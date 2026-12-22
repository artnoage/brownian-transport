module

public import Torus.BallMoments
public import Torus.Variance
public import Torus.Compat

@[expose] public section

namespace SharpTorus

open Filter MeasureTheory ProbabilityTheory OMA.S_arxiv_2307_10325
open scoped NNReal ENNReal BigOperators Topology

noncomputable section

/-! ### Section 1: Elementary algebraic Jensen, `|a - b|^j`, Lyapunov `L^h ≤ L^(2m)`, and Markov -/

section ElementaryMoments

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- Tangent-line convexity inequality for `x ↦ x^(j + 1)` on `[0, ∞)`. -/
lemma pow_succ_tangent_le {x μ : ℝ} (hx : 0 ≤ x) (hμ : 0 ≤ μ) (j : ℕ) :
    μ ^ (j + 1) + ((j + 1 : ℕ) : ℝ) * μ ^ j * (x - μ) ≤ x ^ (j + 1) := by
  induction j with
  | zero =>
    simp only [zero_add, pow_zero, pow_one, Nat.cast_one, mul_one, one_mul]
    linarith
  | succ j ih =>
    have hD : 0 ≤ x ^ (j + 1) - μ ^ (j + 1) - ((j + 1 : ℕ) : ℝ) * μ ^ j * (x - μ) := by
      linarith
    have hterm : 0 ≤ ((j + 1 : ℕ) : ℝ) * μ ^ j * (x - μ) ^ 2 := by positivity
    have hid :
        x ^ (j + 2) - μ ^ (j + 2) - ((j + 2 : ℕ) : ℝ) * μ ^ (j + 1) * (x - μ) =
          x * (x ^ (j + 1) - μ ^ (j + 1) - ((j + 1 : ℕ) : ℝ) * μ ^ j * (x - μ)) +
            ((j + 1 : ℕ) : ℝ) * μ ^ j * (x - μ) ^ 2 := by
      push_cast
      ring
    have hnn : 0 ≤ x ^ (j + 2) - μ ^ (j + 2) - ((j + 2 : ℕ) : ℝ) * μ ^ (j + 1) * (x - μ) := by
      rw [hid]
      nlinarith
    linarith

/-- Elementary Jensen inequality `(∫ Z)^j ≤ ∫ Z^j` for a nonnegative random variable on a
probability space. -/
lemma pow_integral_le_integral_pow [IsProbabilityMeasure P] {Z : Ω → ℝ}
    (hZnn : ∀ ω, 0 ≤ Z ω) (hZ1 : Integrable Z P) (j : ℕ)
    (hZj : Integrable (fun ω => (Z ω) ^ j) P) :
    (∫ ω, Z ω ∂P) ^ j ≤ ∫ ω, (Z ω) ^ j ∂P := by
  cases j with
  | zero =>
    simp only [pow_zero, integral_const, probReal_univ, one_smul, le_refl]
  | succ j =>
    let μ : ℝ := ∫ ω, Z ω ∂P
    have hμ : 0 ≤ μ := integral_nonneg hZnn
    have hsub_int : Integrable (fun ω => Z ω - μ) P := hZ1.sub (integrable_const μ)
    have hlin : Integrable (fun ω => μ ^ (j + 1) + ((j + 1 : ℕ) : ℝ) * μ ^ j * (Z ω - μ)) P :=
      (integrable_const _).add (hsub_int.const_mul _)
    have hmono :
        ∫ ω, (μ ^ (j + 1) + ((j + 1 : ℕ) : ℝ) * μ ^ j * (Z ω - μ)) ∂P ≤
          ∫ ω, (Z ω) ^ (j + 1) ∂P :=
      integral_mono hlin hZj (fun ω => pow_succ_tangent_le (hZnn ω) hμ j)
    have hval :
        ∫ ω, (μ ^ (j + 1) + ((j + 1 : ℕ) : ℝ) * μ ^ j * (Z ω - μ)) ∂P = μ ^ (j + 1) := by
      rw [integral_add (integrable_const _) (hsub_int.const_mul _),
        integral_const, probReal_univ, one_smul, integral_const_mul,
        integral_sub hZ1 (integrable_const μ), integral_const, probReal_univ, one_smul]
      dsimp only [μ]
      ring
    rw [hval] at hmono
    exact hmono

/-- For nonnegative reals `a, b` and any `j : ℕ`, `|a - b|^j ≤ a^j + b^j`. -/
lemma abs_sub_pow_le_add_pow {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (j : ℕ) :
    |a - b| ^ j ≤ a ^ j + b ^ j := by
  have hab : |a - b| ≤ max a b := by
    rw [abs_le]
    constructor
    · have : -max a b ≤ -b := neg_le_neg (le_max_right a b)
      linarith
    · have : a ≤ max a b := le_max_left a b
      linarith
  calc
    |a - b| ^ j ≤ (max a b) ^ j := pow_le_pow_left₀ (abs_nonneg _) hab j
    _ ≤ a ^ j + b ^ j := by
      rcases le_total a b with h | h
      · rw [max_eq_right h]
        linarith [pow_nonneg ha j]
      · rw [max_eq_left h]
        linarith [pow_nonneg hb j]

/-- Lyapunov / Hölder inequality from an even integer moment `2 * m` down to any real order
`0 < h ≤ 2 * m` on a probability space, proved via weighted AM-GM. -/
theorem integral_abs_rpow_le_even_moment [IsProbabilityMeasure P] {X : Ω → ℝ}
    (hX : AEStronglyMeasurable X P) {h : ℝ} (hh : 0 < h) {m : ℕ} (hm : 1 ≤ m)
    (hle : h ≤ (2 * m : ℝ)) (hXm : Integrable (fun ω => (X ω) ^ (2 * m)) P) :
    Integrable (fun ω => |X ω| ^ h) P ∧
      ∫ ω, |X ω| ^ h ∂P ≤ (∫ ω, (X ω) ^ (2 * m) ∂P) ^ (h / (2 * m : ℝ)) := by
  let q : ℝ := (2 * m : ℝ)
  have hq_pos : 0 < q := by
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hm)
    dsimp only [q]
    linarith
  have hpow_abs : ∀ ω, |X ω| ^ q = (X ω) ^ (2 * m) := fun ω => by
    dsimp only [q]
    have hq_nat : ((2 * m : ℕ) : ℝ) = (2 * m : ℝ) := by push_cast; rfl
    rw [← hq_nat, Real.rpow_natCast, pow_mul, sq_abs, ← pow_mul]
  have hXabs_meas : AEStronglyMeasurable (fun ω => |X ω| ^ h) P :=
    (continuous_abs.rpow_const fun _ => Or.inr hh.le).comp_aestronglyMeasurable hX
  have hXabs_q : Integrable (fun ω => |X ω| ^ q) P := by
    simpa only [hpow_abs] using hXm
  have hInt_eq : ∫ ω, |X ω| ^ q ∂P = ∫ ω, (X ω) ^ (2 * m) ∂P := by
    simp_rw [hpow_abs]
  have hI_nn : 0 ≤ ∫ ω, (X ω) ^ (2 * m) ∂P :=
    integral_nonneg fun ω => by
      rw [← hpow_abs ω]
      exact Real.rpow_nonneg (abs_nonneg _) q
  rcases eq_or_lt_of_le hle with heq | hlt
  · have hdiv : h / q = 1 := (div_eq_one_iff_eq hq_pos.ne').mpr heq
    rw [show h / (2 * (m : ℝ)) = 1 from hdiv, Real.rpow_one]
    have hEq' : (fun ω => |X ω| ^ h) = fun ω => |X ω| ^ q := by
      funext ω; rw [heq]
    rw [hEq']
    exact ⟨hXabs_q, hInt_eq.le⟩
  · let θ : ℝ := h / q
    have hθ_pos : 0 < θ := div_pos hh hq_pos
    have hθ_lt1 : θ < 1 := (div_lt_one hq_pos).mpr hlt
    have h1θ_nn : 0 ≤ 1 - θ := sub_nonneg.mpr hθ_lt1.le
    have hsum1 : θ + (1 - θ) = 1 := add_sub_cancel θ 1
    have hdom_unit : ∀ ω, |X ω| ^ h ≤ θ * |X ω| ^ q + (1 - θ) := fun ω => by
      have hgm := Real.geom_mean_le_arith_mean2_weighted hθ_pos.le h1θ_nn
        (Real.rpow_nonneg (abs_nonneg (X ω)) q) zero_le_one hsum1
      rw [Real.one_rpow, mul_one, mul_one, ← Real.rpow_mul (abs_nonneg (X ω))] at hgm
      have hexp : q * θ = h := mul_div_cancel₀ h hq_pos.ne'
      rwa [hexp] at hgm
    have hXh_int : Integrable (fun ω => |X ω| ^ h) P := by
      refine ((hXabs_q.const_mul θ).add (integrable_const (1 - θ))).mono' hXabs_meas ?_
      filter_upwards with ω
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) h)]
      exact hdom_unit ω
    refine ⟨hXh_int, ?_⟩
    let I : ℝ := ∫ ω, (X ω) ^ (2 * m) ∂P
    rcases eq_or_lt_of_le hI_nn with hI0 | hI_pos
    · have hI0' : ∫ ω, |X ω| ^ q ∂P = 0 := hInt_eq.trans hI0.symm
      have hae0 : (fun ω => |X ω| ^ q) =ᵐ[P] 0 :=
        (integral_eq_zero_iff_of_nonneg (fun ω => Real.rpow_nonneg (abs_nonneg _) q)
          hXabs_q).mp hI0'
      have hae_h : (fun ω => |X ω| ^ h) =ᵐ[P] fun _ => (0 : ℝ) := by
        filter_upwards [hae0] with ω hω
        change |X ω| ^ q = 0 at hω
        have hX0 : |X ω| = 0 := by
          by_contra hne
          have hpos : 0 < |X ω| := lt_of_le_of_ne (abs_nonneg _) (Ne.symm hne)
          exact (Real.rpow_pos_of_pos hpos q).ne' hω
        change |X ω| ^ h = 0
        rw [hX0, Real.zero_rpow hh.ne']
      rw [integral_congr_ae hae_h, integral_zero, ← hI0, Real.zero_rpow hθ_pos.ne']
    · have hdom_I : ∀ ω, |X ω| ^ h ≤ I ^ θ * (θ * (|X ω| ^ q / I) + (1 - θ)) := fun ω => by
        have hgm := Real.geom_mean_le_arith_mean2_weighted hθ_pos.le h1θ_nn
          (div_nonneg (Real.rpow_nonneg (abs_nonneg (X ω)) q) hI_pos.le) zero_le_one hsum1
        rw [Real.one_rpow, mul_one, mul_one,
          Real.div_rpow (Real.rpow_nonneg (abs_nonneg (X ω)) q) hI_pos.le θ,
          ← Real.rpow_mul (abs_nonneg (X ω))] at hgm
        have hexp : q * θ = h := mul_div_cancel₀ h hq_pos.ne'
        rw [hexp] at hgm
        have hIθ_pos : 0 < I ^ θ := Real.rpow_pos_of_pos hI_pos θ
        have hmul := mul_le_mul_of_nonneg_left hgm hIθ_pos.le
        rwa [mul_div_cancel₀ _ hIθ_pos.ne'] at hmul
      have hrhs_int : Integrable (fun ω => I ^ θ * (θ * (|X ω| ^ q / I) + (1 - θ))) P :=
        (((hXabs_q.div_const I).const_mul θ).add (integrable_const (1 - θ))).const_mul (I ^ θ)
      have hint_le := integral_mono hXh_int hrhs_int hdom_I
      rw [integral_const_mul,
        integral_add ((hXabs_q.div_const I).const_mul θ) (integrable_const (1 - θ)),
        integral_const_mul, integral_div, integral_const, probReal_univ, one_smul,
        hInt_eq] at hint_le
      have hII : I / I = 1 := div_self hI_pos.ne'
      change ∫ ω, |X ω| ^ h ∂P ≤ I ^ θ
      calc
        ∫ ω, |X ω| ^ h ∂P ≤ I ^ θ * (θ * (I / I) + (1 - θ)) := hint_le
        _ = I ^ θ := by rw [hII]; ring

/-- Markov inequality from an even integer moment `2 * m`. -/
theorem prob_abs_ge_le_even_moment {X : Ω → ℝ} {δ : ℝ} (hδ : 0 < δ) (m : ℕ)
    (hXm : Integrable (fun ω => (X ω) ^ (2 * m)) P) :
    (P {ω | δ ≤ |X ω|}).toReal ≤ (∫ ω, (X ω) ^ (2 * m) ∂P) / δ ^ (2 * m) := by
  have hpow_pos : 0 < δ ^ (2 * m) := pow_pos hδ (2 * m)
  have hsub : {ω | δ ≤ |X ω|} ⊆ {ω | δ ^ (2 * m) ≤ (X ω) ^ (2 * m)} := by
    intro ω hω
    change δ ≤ |X ω| at hω
    change δ ^ (2 * m) ≤ (X ω) ^ (2 * m)
    have heven : |X ω| ^ (2 * m) = (X ω) ^ (2 * m) := by
      rw [pow_mul, sq_abs, ← pow_mul]
    rw [← heven]
    exact pow_le_pow_left₀ hδ.le hω (2 * m)
  have hnn : 0 ≤ᵐ[P] (fun ω => (X ω) ^ (2 * m)) :=
    Filter.Eventually.of_forall fun ω => by
      change 0 ≤ (X ω) ^ (2 * m)
      rw [pow_mul]
      exact pow_nonneg (sq_nonneg _) m
  have hmark := mul_meas_ge_le_integral_of_nonneg hnn hXm (δ ^ (2 * m))
  have hle_set : (P {ω | δ ≤ |X ω|}).toReal ≤ (P {ω | δ ^ (2 * m) ≤ (X ω) ^ (2 * m)}).toReal := by
    have hfin : P {ω | δ ^ (2 * m) ≤ (X ω) ^ (2 * m)} ≠ ⊤ := by
      intro htop
      have hle_top := mul_meas_ge_le_lintegral₀
        (ENNReal.measurable_ofReal.comp_aemeasurable hXm.aemeasurable)
        (ENNReal.ofReal (δ ^ (2 * m)))
      have hset : {x | ENNReal.ofReal (δ ^ (2 * m)) ≤
            (ENNReal.ofReal ∘ fun ω => (X ω) ^ (2 * m)) x} =
          {ω | δ ^ (2 * m) ≤ (X ω) ^ (2 * m)} := by
        ext ω
        have hωnn : 0 ≤ (X ω) ^ (2 * m) := by rw [pow_mul]; exact pow_nonneg (sq_nonneg _) m
        simp [ENNReal.ofReal_le_ofReal_iff hωnn]
      rw [hset, htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hpow_pos).ne'] at hle_top
      exact (lt_top_iff_ne_top.mpr
        ((hasFiniteIntegral_iff_ofReal hnn).mp hXm.hasFiniteIntegral).ne).not_ge hle_top
    exact ENNReal.toReal_mono hfin (measure_mono hsub)
  rw [le_div_iff₀ hpow_pos]
  calc
    (P {ω | δ ≤ |X ω|}).toReal * δ ^ (2 * m)
        = δ ^ (2 * m) * (P {ω | δ ≤ |X ω|}).toReal := mul_comm _ _
    _ ≤ δ ^ (2 * m) * (P {ω | δ ^ (2 * m) ≤ (X ω) ^ (2 * m)}).toReal :=
          mul_le_mul_of_nonneg_left hle_set hpow_pos.le
    _ ≤ ∫ ω, (X ω) ^ (2 * m) ∂P := by
          simpa only [Measure.real] using hmark

end ElementaryMoments

/-! ### Section 2: Centered independent-sum recurrence `centeredBallChain` -/

section CenteredChain

/-- Scalar recurrence controlling `|∫ (∑_{i < m} Y_i)^k| / (k! * Q^k)` for independent
mean-zero summands whose `j`-th moments (`j ≥ 2`) obey `|∫ Y_i^j| ≤ j! * p * Q^j`. -/
def centeredBallChain (p : ℝ) : ℕ → ℕ → ℝ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | m + 1, k =>
      centeredBallChain p m k +
        ∑ j ∈ Finset.range (k - 1), p * centeredBallChain p m (k - (j + 2))

lemma centeredBallChain_zero_zero (p : ℝ) : centeredBallChain p 0 0 = 1 := rfl

lemma centeredBallChain_zero_succ (p : ℝ) (k : ℕ) : centeredBallChain p 0 (k + 1) = 0 := rfl

lemma centeredBallChain_succ (p : ℝ) (m k : ℕ) :
    centeredBallChain p (m + 1) k =
      centeredBallChain p m k +
        ∑ j ∈ Finset.range (k - 1), p * centeredBallChain p m (k - (j + 2)) := rfl

lemma centeredBallChain_zero_right (p : ℝ) (m : ℕ) : centeredBallChain p m 0 = 1 := by
  induction m with
  | zero => rfl
  | succ m ih => simp [centeredBallChain_succ, ih]

lemma centeredBallChain_one_right (p : ℝ) (m : ℕ) : centeredBallChain p m 1 = 0 := by
  induction m with
  | zero => rfl
  | succ m ih => simp [centeredBallChain_succ, ih]

lemma centeredBallChain_nonneg {p : ℝ} (hp : 0 ≤ p) (m k : ℕ) :
    0 ≤ centeredBallChain p m k := by
  induction m generalizing k with
  | zero =>
    cases k with
    | zero => exact zero_le_one
    | succ k => exact le_rfl
  | succ m ih =>
    rw [centeredBallChain_succ]
    refine add_nonneg (ih k) (Finset.sum_nonneg fun j _ => mul_nonneg hp (ih _))

/-- Elementary polynomial upper bound `centeredBallChain p m k ≤ (1 + k * p)^m`. -/
lemma centeredBallChain_le_pow {p : ℝ} (hp : 0 ≤ p) (m k : ℕ) :
    centeredBallChain p m k ≤ (1 + (k : ℝ) * p) ^ m := by
  induction m generalizing k with
  | zero =>
    cases k with
    | zero => simp [centeredBallChain_zero_zero]
    | succ k => simp [centeredBallChain_zero_succ]
  | succ m ih =>
    rw [centeredBallChain_succ]
    have hsum :
        ∑ j ∈ Finset.range (k - 1), p * centeredBallChain p m (k - (j + 2)) ≤
          ((k - 1 : ℕ) : ℝ) * (p * (1 + (k : ℝ) * p) ^ m) := by
      calc
        ∑ j ∈ Finset.range (k - 1), p * centeredBallChain p m (k - (j + 2))
            ≤ ∑ _j ∈ Finset.range (k - 1), p * (1 + (k : ℝ) * p) ^ m := by
              refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ hp
              have hle : k - (j + 2) ≤ k := Nat.sub_le k (j + 2)
              have hle' : ((k - (j + 2) : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast hle
              exact (ih (k - (j + 2))).trans (pow_le_pow_left₀ (by positivity)
                (by nlinarith) m)
        _ = ((k - 1 : ℕ) : ℝ) * (p * (1 + (k : ℝ) * p) ^ m) := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hk1 : ((k - 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.sub_le k 1
    have hpow_nn : 0 ≤ (1 + (k : ℝ) * p) ^ m := by positivity
    calc
      centeredBallChain p m k +
          ∑ j ∈ Finset.range (k - 1), p * centeredBallChain p m (k - (j + 2))
          ≤ (1 + (k : ℝ) * p) ^ m + ((k - 1 : ℕ) : ℝ) * (p * (1 + (k : ℝ) * p) ^ m) :=
            add_le_add (ih k) hsum
      _ ≤ (1 + (k : ℝ) * p) ^ m + (k : ℝ) * (p * (1 + (k : ℝ) * p) ^ m) := by
            gcongr
      _ = (1 + (k : ℝ) * p) ^ (m + 1) := by
            rw [pow_succ']
            ring

/-- Uniform-in-`n` exponential bound `centeredBallChain n⁻¹ n k ≤ exp k` for all `n > 0`. -/
lemma centeredBallChain_inv_le_exp {n : ℕ} (hn : 0 < n) (k : ℕ) :
    centeredBallChain (n : ℝ)⁻¹ n k ≤ Real.exp (k : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have h1 := centeredBallChain_le_pow (inv_nonneg.mpr hn_pos.le) n k
  have hbase : 1 + (k : ℝ) * (n : ℝ)⁻¹ ≤ Real.exp ((k : ℝ) * (n : ℝ)⁻¹) := by
    simpa only [add_comm] using Real.add_one_le_exp ((k : ℝ) * (n : ℝ)⁻¹)
  calc
    centeredBallChain (n : ℝ)⁻¹ n k
        ≤ (1 + (k : ℝ) * (n : ℝ)⁻¹) ^ n := h1
    _ ≤ (Real.exp ((k : ℝ) * (n : ℝ)⁻¹)) ^ n :=
          pow_le_pow_left₀ (by positivity) hbase n
    _ = Real.exp ((n : ℝ) * ((k : ℝ) * (n : ℝ)⁻¹)) := (Real.exp_natCast_mul _ _).symm
    _ = Real.exp (k : ℝ) := by
          congr 1
          field_simp [hn_pos.ne']

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- Moment bound for finite sums of independent mean-zero random variables via direct binomial
induction (centered analogue of `IndependentChain.independent_chain_moment`). -/
theorem independent_centered_moment_le [IsProbabilityMeasure P]
    {Y : ℕ → Ω → ℝ} {p Q : ℝ}
    (hInd : iIndepFun Y P) (hm : ∀ i, AEMeasurable (Y i) P)
    (hY0 : ∀ i, ∫ ω, Y i ω ∂P = 0)
    (hYint : ∀ i j, 1 ≤ j → Integrable (fun ω => (Y i ω) ^ j) P)
    (hp : 0 ≤ p) (hQ : 0 ≤ Q)
    (hYbd : ∀ i j, 2 ≤ j → |∫ ω, (Y i ω) ^ j ∂P| ≤ (j.factorial : ℝ) * p * Q ^ j)
    (m k : ℕ) :
    Integrable (fun ω => (∑ i ∈ Finset.range m, Y i ω) ^ k) P ∧
      |∫ ω, (∑ i ∈ Finset.range m, Y i ω) ^ k ∂P| ≤
        (k.factorial : ℝ) * Q ^ k * centeredBallChain p m k := by
  induction m generalizing k with
  | zero =>
    cases k with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty, pow_zero, Nat.factorial_zero, Nat.cast_one,
        mul_one, centeredBallChain_zero_zero, integral_const, probReal_univ, one_smul, abs_one]
      exact ⟨integrable_const 1, le_rfl⟩
    | succ k =>
      simp only [Finset.range_zero, Finset.sum_empty, zero_pow (Nat.succ_ne_zero k),
        centeredBallChain_zero_succ, mul_zero, integral_zero, abs_zero]
      exact ⟨integrable_zero _ _ _, le_rfl⟩
  | succ m ih =>
    let S : Ω → ℝ := fun ω => ∑ i ∈ Finset.range m, Y i ω
    have hS_ind : IndepFun (Y m) S P := by
      have h := (hInd.indepFun_finsetSum_of_notMem₀ hm (Finset.notMem_range_self (n := m))).symm
      have hS_eq : (∑ i ∈ Finset.range m, Y i) = S := by
        funext ω
        simp only [S, Finset.sum_apply]
      rwa [hS_eq] at h
    cases k with
    | zero =>
      simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, mul_one,
        centeredBallChain_zero_right, integral_const, probReal_univ, one_smul, abs_one]
      exact ⟨integrable_const 1, le_rfl⟩
    | succ k' =>
      cases k' with
      | zero =>
        have heq : (fun ω => (∑ i ∈ Finset.range (m + 1), Y i ω) ^ 1) =
            fun ω => S ω + Y m ω := by
          funext ω
          rw [pow_one, Finset.sum_range_succ]
        have hS1 : Integrable S P := by
          simpa only [pow_one] using (ih 1).1
        have hY1 : Integrable (Y m) P := by
          simpa only [pow_one] using hYint m 1 le_rfl
        have hS1_mean : ∫ ω, S ω ∂P = 0 := by
          have hbd := (ih 1).2
          simp only [pow_one, centeredBallChain_one_right, mul_zero] at hbd
          exact abs_eq_zero.mp (le_antisymm hbd (abs_nonneg _))
        rw [heq]
        refine ⟨hS1.add hY1, ?_⟩
        rw [integral_add hS1 hY1, hS1_mean, hY0 m, add_zero, abs_zero,
          centeredBallChain_one_right, mul_zero]
      | succ k'' =>
        let k : ℕ := k'' + 2
        have hk_ge2 : 2 ≤ k := by omega
        let B : ℕ → Ω → ℝ := fun j ω =>
          (Y m ω) ^ (j + 2) * (S ω) ^ (k - (j + 2)) * (k.choose (j + 2) : ℝ)
        let L1 : Ω → ℝ := fun ω => (Y m ω) * (S ω) ^ (k - 1) * (k : ℝ)
        have hL1_ind : IndepFun (Y m) (fun ω => (S ω) ^ (k - 1)) P :=
          hS_ind.comp measurable_id (measurable_id.pow_const (k - 1))
        have hY1 : Integrable (Y m) P := by
          simpa only [pow_one] using hYint m 1 le_rfl
        have hL1_int : Integrable L1 P :=
          (hL1_ind.integrable_mul hY1 (ih (k - 1)).1).mul_const (k : ℝ)
        have hL1_zero : ∫ ω, L1 ω ∂P = 0 := by
          dsimp only [L1]
          rw [integral_mul_const,
            hL1_ind.integral_fun_mul_eq_mul_integral hY1.aestronglyMeasurable
              (ih (k - 1)).1.aestronglyMeasurable,
            hY0 m, zero_mul, zero_mul]
        have hB_term : ∀ j ∈ Finset.range (k - 1),
            Integrable (B j) P ∧
              |∫ ω, B j ω ∂P| ≤
                (k.factorial : ℝ) * Q ^ k * (p * centeredBallChain p m (k - (j + 2))) := by
          intro j hj
          have hj_lt : j < k - 1 := Finset.mem_range.mp hj
          have hj2_le : j + 2 ≤ k := by omega
          have hBj_ind : IndepFun (fun ω => (Y m ω) ^ (j + 2))
              (fun ω => (S ω) ^ (k - (j + 2))) P :=
            hS_ind.comp (measurable_id.pow_const (j + 2))
              (measurable_id.pow_const (k - (j + 2)))
          have hu := hYint m (j + 2) (by omega)
          have hv := (ih (k - (j + 2))).1
          refine ⟨(hBj_ind.integrable_mul hu hv).mul_const _, ?_⟩
          dsimp only [B]
          have hc_abs : |(k.choose (j + 2) : ℝ)| = (k.choose (j + 2) : ℝ) :=
            abs_of_nonneg (Nat.cast_nonneg _)
          rw [integral_mul_const,
            hBj_ind.integral_fun_mul_eq_mul_integral hu.aestronglyMeasurable
              hv.aestronglyMeasurable,
            abs_mul, abs_mul, hc_abs]
          have hY_j := hYbd m (j + 2) (by omega)
          have hS_j := (ih (k - (j + 2))).2
          have hfac : (k.choose (j + 2) : ℝ) * ((j + 2).factorial : ℝ) *
              ((k - (j + 2)).factorial : ℝ) = (k.factorial : ℝ) := by
            exact_mod_cast Nat.choose_mul_factorial_mul_factorial hj2_le
          have hQpow : Q ^ (j + 2) * Q ^ (k - (j + 2)) = Q ^ k := by
            rw [← pow_add, Nat.add_sub_of_le hj2_le]
          calc
            |∫ ω, (Y m ω) ^ (j + 2) ∂P| * |∫ ω, (S ω) ^ (k - (j + 2)) ∂P| *
                (k.choose (j + 2) : ℝ)
                ≤ (((j + 2).factorial : ℝ) * p * Q ^ (j + 2)) *
                    (((k - (j + 2)).factorial : ℝ) * Q ^ (k - (j + 2)) *
                      centeredBallChain p m (k - (j + 2))) *
                    (k.choose (j + 2) : ℝ) := by
                  have h1 := mul_le_mul hY_j hS_j (abs_nonneg _) (by positivity)
                  exact mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg _)
            _ = ((k.choose (j + 2) : ℝ) * ((j + 2).factorial : ℝ) *
                    ((k - (j + 2)).factorial : ℝ)) *
                  (Q ^ (j + 2) * Q ^ (k - (j + 2))) *
                  (p * centeredBallChain p m (k - (j + 2))) := by ring
            _ = (k.factorial : ℝ) * Q ^ k * (p * centeredBallChain p m (k - (j + 2))) := by
                  rw [hfac, hQpow]
        have hexp : ∀ ω,
            (∑ i ∈ Finset.range (m + 1), Y i ω) ^ k =
              (S ω) ^ k + L1 ω + ∑ j ∈ Finset.range (k - 1), B j ω := by
          intro ω
          rw [Finset.sum_range_succ, add_comm (S ω) (Y m ω), add_pow]
          have hsplit0 :
              ∑ r ∈ Finset.range (k + 1), (Y m ω) ^ r * (S ω) ^ (k - r) * (k.choose r : ℝ) =
                (S ω) ^ k +
                  ∑ r ∈ Finset.range k,
                    (Y m ω) ^ (r + 1) * (S ω) ^ (k - (r + 1)) * (k.choose (r + 1) : ℝ) := by
            rw [Finset.sum_range_succ']
            simp only [pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one,
              mul_one, add_comm]
          have hsplit1 :
              ∑ r ∈ Finset.range k,
                  (Y m ω) ^ (r + 1) * (S ω) ^ (k - (r + 1)) * (k.choose (r + 1) : ℝ) =
                L1 ω + ∑ j ∈ Finset.range (k - 1), B j ω := by
            have hk_range : Finset.range k = Finset.range ((k - 1) + 1) := by
              congr 1
            rw [hk_range, Finset.sum_range_succ']
            simp only [zero_add, pow_one, Nat.choose_one_right, B, L1]
            exact add_comm _ _
          rw [hsplit0, hsplit1, ← add_assoc]
        have hSk_int : Integrable (fun ω => (S ω) ^ k) P := (ih k).1
        have hSL_int : Integrable (fun ω => (S ω) ^ k + L1 ω) P := hSk_int.add hL1_int
        have hB_sum_int : Integrable (fun ω => ∑ j ∈ Finset.range (k - 1), B j ω) P :=
          integrable_finsetSum (Finset.range (k - 1)) fun j hj => (hB_term j hj).1
        have hall_int : Integrable (fun ω => (∑ i ∈ Finset.range (m + 1), Y i ω) ^ k) P := by
          simp_rw [hexp]
          exact hSL_int.add hB_sum_int
        refine ⟨hall_int, ?_⟩
        change |∫ ω, (∑ i ∈ Finset.range (m + 1), Y i ω) ^ k ∂P| ≤
          (k.factorial : ℝ) * Q ^ k * centeredBallChain p (m + 1) k
        simp_rw [hexp]
        rw [integral_add hSL_int hB_sum_int,
          integral_add hSk_int hL1_int, hL1_zero, add_zero,
          integral_finsetSum _ fun j hj => (hB_term j hj).1]
        have htri :
            |(∫ ω, (S ω) ^ k ∂P) + ∑ j ∈ Finset.range (k - 1), ∫ ω, B j ω ∂P| ≤
              |∫ ω, (S ω) ^ k ∂P| +
                ∑ j ∈ Finset.range (k - 1), |∫ ω, B j ω ∂P| :=
          (abs_add_le _ _).trans (add_le_add le_rfl (Finset.abs_sum_le_sum_abs _ _))
        calc
          |(∫ ω, (S ω) ^ k ∂P) + ∑ j ∈ Finset.range (k - 1), ∫ ω, B j ω ∂P|
              ≤ |∫ ω, (S ω) ^ k ∂P| +
                  ∑ j ∈ Finset.range (k - 1), |∫ ω, B j ω ∂P| := htri
          _ ≤ (k.factorial : ℝ) * Q ^ k * centeredBallChain p m k +
                ∑ j ∈ Finset.range (k - 1),
                  (k.factorial : ℝ) * Q ^ k * (p * centeredBallChain p m (k - (j + 2))) :=
                add_le_add (ih k).2 (Finset.sum_le_sum fun j hj => (hB_term j hj).2)
          _ = (k.factorial : ℝ) * Q ^ k * centeredBallChain p (m + 1) k := by
                rw [centeredBallChain_succ, ← Finset.mul_sum, ← mul_add]

end CenteredChain

section BallHigherMoments

variable {d : ℕ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  {W : Motion d Ω} {Y : ℕ → Ω → Vec d}

/-- One-step Green-operator constant matching `lintegral_heatOp_indicator_le`. -/
def ballStepConst (d : ℕ) (C : ℝ) : ℝ :=
  1 + 2 * (C * (2 * Real.pi) ^ (-(d : ℝ) / 2)) / ((d : ℝ) - 2)

lemma ballStepConst_ge_one {d : ℕ} (hd : 3 ≤ d) {C : ℝ} (hC : 0 ≤ C) :
    1 ≤ ballStepConst d C := by
  have hd2 : (0 : ℝ) < (d : ℝ) - 2 := by
    have : (2 : ℝ) < (d : ℝ) := by exact_mod_cast (show 2 < d by omega)
    linarith
  have hterm : 0 ≤ 2 * (C * (2 * Real.pi) ^ (-(d : ℝ) / 2)) / ((d : ℝ) - 2) := by positivity
  unfold ballStepConst
  linarith

lemma ballStepConst_pos {d : ℕ} (hd : 3 ≤ d) {C : ℝ} (hC : 0 ≤ C) :
    0 < ballStepConst d C :=
  lt_of_lt_of_le zero_lt_one (ballStepConst_ge_one hd hC)

/-- Quantitative `freeChain` and `realChain` bounds for an indicator `A.indicator 1`
from a volume upper bound `volume A ≤ ENNReal.ofReal (C * r ^ d)`. -/
lemma freeChain_indicator_le (hd : 3 ≤ d) {A : Set (Vec d)} (hA : MeasurableSet A)
    {C r : ℝ} (hC : 0 ≤ C) (hr : 0 < r)
    (hvol : volume A ≤ ENNReal.ofReal (C * r ^ d)) (k : ℕ) :
    freeChain (A.indicator 1) k ≤
      volume A * (ENNReal.ofReal (ballStepConst d C * r ^ 2)) ^ k ∧
    freeChain (A.indicator 1) k ≠ ∞ ∧
    realChain (A.indicator 1) k ≤ volume.real A * (ballStepConst d C * r ^ 2) ^ k := by
  have hd2 : 2 < d := by omega
  have hstep_pos : 0 < ballStepConst d C := ballStepConst_pos hd hC
  have hv : Measurable (A.indicator (1 : Vec d → ℝ≥0∞)) := measurable_const.indicator hA
  have hgreen : ∀ x, greenOp (A.indicator 1) x ≤ ENNReal.ofReal (ballStepConst d C * r ^ 2) :=
    fun x => lintegral_heatOp_indicator_le hd2 hA hC hr hvol x
  have hfc : freeChain (A.indicator 1) k ≤
      volume A * (ENNReal.ofReal (ballStepConst d C * r ^ 2)) ^ k := by
    have h := freeChain_bound hv hgreen k
    rwa [lintegral_indicator_one hA] at h
  have hvol_ne : volume A ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hvol
  have hrhs_ne : volume A * (ENNReal.ofReal (ballStepConst d C * r ^ 2)) ^ k ≠ ∞ :=
    ENNReal.mul_ne_top hvol_ne (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
  have hfc_ne : freeChain (A.indicator 1) k ≠ ∞ := ne_top_of_le_ne_top hrhs_ne hfc
  have hrc : realChain (A.indicator 1) k ≤ volume.real A * (ballStepConst d C * r ^ 2) ^ k := by
    unfold realChain
    have htr := ENNReal.toReal_mono hrhs_ne hfc
    rw [ENNReal.toReal_mul, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal (mul_nonneg hstep_pos.le (sq_nonneg r))] at htr
    exact htr
  exact ⟨hfc, hfc_ne, hrc⟩

lemma realChain_indicator_zero {A : Set (Vec d)} (hA : MeasurableSet A) :
    realChain (A.indicator 1) 0 = volume.real A := by
  unfold realChain freeChain chainTail
  simp only [mul_one, lintegral_indicator_one hA, Measure.real]

/-- Explicit constant in the even-order `2 * m` centered moment bound for blown-up ball
occupation. Depends only on `d`, `C`, and `m`. -/
def ballHigherMomentConst (d : ℕ) (C : ℝ) (m : ℕ) : ℝ :=
  ((2 * m).factorial : ℝ) * Real.exp ((2 * m : ℕ) : ℝ) *
    (max (2 * C) 1 * ballStepConst d C) ^ (2 * m)

lemma ballHigherMomentConst_pos {d : ℕ} (hd : 3 ≤ d) {C : ℝ} (hC : 0 ≤ C) (m : ℕ) :
    0 < ballHigherMomentConst d C m := by
  unfold ballHigherMomentConst
  have hstep : 0 < ballStepConst d C := ballStepConst_pos hd hC
  have hmax : (0 : ℝ) < max (2 * C) 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hfac : (0 : ℝ) < ((2 * m).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos (2 * m)
  positivity

/-- Explicit constant in the real-order `h ≥ 1` centered moment bound for blown-up ball
occupation. Depends only on `d`, `C`, and `h`. -/
def ballRpowMomentConst (d : ℕ) (C h : ℝ) : ℝ :=
  (ballHigherMomentConst d C (Nat.ceil (h / 2))) ^
    (h / (2 * (Nat.ceil (h / 2) : ℝ)))

lemma ballRpowMomentConst_pos {d : ℕ} (hd : 3 ≤ d) {C : ℝ} (hC : 0 ≤ C) (h : ℝ) :
    0 < ballRpowMomentConst d C h :=
  Real.rpow_pos_of_pos (ballHigherMomentConst_pos hd hC _) _

/-- Even-order centered moment bound (the auxiliary estimates §3) for the blown-up ball occupation
measure on ANY Borel subset `A ⊆ openBallAt d (ballLength d n)` with
`volume A ≤ ENNReal.ofReal (C * r ^ d)` (`1 ≤ r`), with no lower bound on `volume A` and
explicit constant uniform in `n ≥ 1`, `r ≥ 1`, `A`, and `(P, W, Y)`. -/
theorem ball_blowUp_even_moment_le (hd : 3 ≤ d)
    (hS : BrownianSample P W Y (ballInitial d)) {n : ℕ} (hn : 0 < n)
    {A : Set (Vec d)} (hA : MeasurableSet A)
    (hAsub : A ⊆ openBallAt d (ballLength d n))
    {C r : ℝ} (hC : 0 ≤ C) (hr : 1 ≤ r)
    (hvol : volume A ≤ ENNReal.ofReal (C * r ^ d)) (m : ℕ) :
    Integrable (fun ω => ((blowUp (ballLength d n) (ballOccupation W Y n ω) A).toReal -
        volume.real A) ^ (2 * m)) P ∧
      ∫ ω, ((blowUp (ballLength d n) (ballOccupation W Y n ω) A).toReal -
          volume.real A) ^ (2 * m) ∂P ≤
        ballHigherMomentConst d C m * r ^ ((d + 2) * m) := by
  have : IsProbabilityMeasure P := brownianSample_isProbabilityMeasure hS
  have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one hr
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hstep_ge1 : 1 ≤ ballStepConst d C := ballStepConst_ge_one hd hC
  let V : Vec d → ℝ≥0∞ := A.indicator 1
  have hV_meas : Measurable V := measurable_const.indicator hA
  have hV_supp : ∀ x ∉ openBallAt d (ballLength d n), V x = 0 := fun x hx =>
    Set.indicator_of_notMem (fun hxA => hx (hAsub hxA)) _
  have hV_fc : ∀ k, freeChain V k ≠ ∞ := fun k =>
    (freeChain_indicator_le hd hA hC hr_pos hvol k).2.1
  let Z : ℕ → Ω → ℝ := fun i ω => (scaledPathTest W Y n V i ω).toReal
  let μ : ℝ := (n : ℝ)⁻¹ * volume.real A
  let Yc : ℕ → Ω → ℝ := fun i ω => Z i ω - μ
  have hZ_nn : ∀ i ω, 0 ≤ Z i ω := fun _ _ => ENNReal.toReal_nonneg
  have hμ_nn : 0 ≤ μ := mul_nonneg (inv_nonneg.mpr hn_pos.le) ENNReal.toReal_nonneg
  have hZ_ind : iIndepFun Z P :=
    (brownianSample_iIndepFun_singleOccupation hS).comp
      (fun _ ν => (∫⁻ y, scaleTest (ballLength d n) V y ∂ν).toReal)
      (fun _ => ENNReal.measurable_toReal.comp
        (Measure.measurable_lintegral (measurable_scaleTest hV_meas _)))
  have hY_ind : iIndepFun Yc P :=
    hZ_ind.comp (fun _ x => x - μ) (fun _ => measurable_id.sub measurable_const)
  have hZ_meas : ∀ i, AEMeasurable (Z i) P := fun i =>
    (aemeasurable_scaledPathTest hS hV_meas n i).ennreal_toReal
  have hY_meas : ∀ i, AEMeasurable (Yc i) P := fun i =>
    (hZ_meas i).sub aemeasurable_const
  have hZ_mom := scaledPathTest_moment hd hn hS hV_meas hV_supp hV_fc
  have hZ_mean : ∀ i, ∫ ω, Z i ω ∂P = μ := fun i => by
    have h0 := (hZ_mom i 0).2.2
    simp only [zero_add, pow_one, Nat.factorial_one, Nat.cast_one, one_mul] at h0
    dsimp only [V] at h0
    rw [realChain_indicator_zero hA] at h0
    exact h0
  have hY_zero : ∀ i, ∫ ω, Yc i ω ∂P = 0 := fun i => by
    have hZ1 : Integrable (Z i) P := by
      simpa only [zero_add, pow_one] using (hZ_mom i 0).2.1
    dsimp only [Yc]
    rw [integral_sub hZ1 (integrable_const μ), integral_const, probReal_univ, one_smul,
      hZ_mean i, sub_self]
  have hY_int : ∀ i j, 1 ≤ j → Integrable (fun ω => (Yc i ω) ^ j) P := by
    intro i j hj
    obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
    have hZk := (hZ_mom i k).2.1
    refine (hZk.add (integrable_const (μ ^ (k + 1)))).mono'
      ((hY_meas i).pow_const (k + 1)).aestronglyMeasurable ?_
    filter_upwards with ω
    rw [Real.norm_eq_abs, abs_pow]
    exact abs_sub_pow_le_add_pow (hZ_nn i ω) hμ_nn (k + 1)
  let Q : ℝ := max (2 * C) 1 * ballStepConst d C * r ^ (((d : ℝ) + 2) / 2)
  have hQ_nn : 0 ≤ Q := by
    have hmax : (0 : ℝ) ≤ max (2 * C) 1 := le_trans zero_le_one (le_max_right _ _)
    exact mul_nonneg (mul_nonneg hmax (ballStepConst_pos hd hC).le) (Real.rpow_nonneg hr_pos.le _)
  have hvol_real : volume.real A ≤ C * r ^ d := by
    have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hvol
    rwa [ENNReal.toReal_ofReal (by positivity)] at htr
  have hY_bd : ∀ i j, 2 ≤ j → |∫ ω, (Yc i ω) ^ j ∂P| ≤ (j.factorial : ℝ) * (n : ℝ)⁻¹ * Q ^ j := by
    intro i j hj
    obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
    have hZ1 : Integrable (Z i) P := by
      simpa only [zero_add, pow_one] using (hZ_mom i 0).2.1
    have hZk : Integrable (fun ω => (Z i ω) ^ (k + 1)) P := (hZ_mom i k).2.1
    have hjen : μ ^ (k + 1) ≤ ∫ ω, (Z i ω) ^ (k + 1) ∂P := by
      rw [← hZ_mean i]
      exact pow_integral_le_integral_pow (hZ_nn i) hZ1 (k + 1) hZk
    have habs_int :
        |∫ ω, (Yc i ω) ^ (k + 1) ∂P| ≤ 2 * ∫ ω, (Z i ω) ^ (k + 1) ∂P := by
      calc
        |∫ ω, (Yc i ω) ^ (k + 1) ∂P|
            ≤ ∫ ω, |(Yc i ω) ^ (k + 1)| ∂P := abs_integral_le_integral_abs
        _ ≤ ∫ ω, ((Z i ω) ^ (k + 1) + μ ^ (k + 1)) ∂P := by
              refine integral_mono ((hY_int i (k + 1) (by omega)).abs)
                (hZk.add (integrable_const _)) fun ω => ?_
              rw [abs_pow]
              exact abs_sub_pow_le_add_pow (hZ_nn i ω) hμ_nn (k + 1)
        _ = (∫ ω, (Z i ω) ^ (k + 1) ∂P) + μ ^ (k + 1) := by
              rw [integral_add hZk (integrable_const _), integral_const, probReal_univ, one_smul]
        _ ≤ 2 * ∫ ω, (Z i ω) ^ (k + 1) ∂P := by linarith
    have hrc := (freeChain_indicator_le hd hA hC hr_pos hvol k).2.2
    have hrc_le : realChain V k ≤ C * r ^ d * (ballStepConst d C * r ^ 2) ^ k :=
      hrc.trans (mul_le_mul_of_nonneg_right hvol_real (by positivity))
    have h2C_le : 2 * C ≤ (max (2 * C) 1) ^ (k + 1) := by
      have h1 : 1 ≤ max (2 * C) 1 := le_max_right _ _
      calc
        2 * C ≤ max (2 * C) 1 := le_max_left _ _
        _ = (max (2 * C) 1) ^ 1 := (pow_one _).symm
        _ ≤ (max (2 * C) 1) ^ (k + 1) := pow_le_pow_right₀ h1 (by omega)
    have hstep_le : (ballStepConst d C) ^ k ≤ (ballStepConst d C) ^ (k + 1) :=
      pow_le_pow_right₀ hstep_ge1 (Nat.le_succ k)
    have hr_le : r ^ d * (r ^ 2) ^ k ≤ (r ^ (((d : ℝ) + 2) / 2)) ^ (k + 1) := by
      have h1 : r ^ d * (r ^ 2) ^ k = r ^ (d + 2 * k) := by
        rw [← pow_mul, ← pow_add]
      have h2 : (r ^ (((d : ℝ) + 2) / 2)) ^ (k + 1) =
          r ^ ((((d : ℝ) + 2) / 2) * ((k + 1 : ℕ) : ℝ)) := by
        rw [← Real.rpow_natCast (r ^ (((d : ℝ) + 2) / 2)) (k + 1),
          ← Real.rpow_mul hr_pos.le]
      have hexp : ((d + 2 * k : ℕ) : ℝ) ≤ (((d : ℝ) + 2) / 2) * ((k + 1 : ℕ) : ℝ) := by
        have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
        have hd3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
        push_cast
        nlinarith
      rw [h1, h2, ← Real.rpow_natCast r (d + 2 * k)]
      exact Real.rpow_le_rpow_of_exponent_le hr hexp
    have hQpow : 2 * (C * r ^ d * (ballStepConst d C * r ^ 2) ^ k) ≤ Q ^ (k + 1) := by
      dsimp only [Q]
      rw [mul_pow, mul_pow, mul_pow]
      have hstep_nn : 0 ≤ (ballStepConst d C) ^ k := pow_nonneg (ballStepConst_pos hd hC).le k
      have hr_nn : 0 ≤ r ^ d * (r ^ 2) ^ k := by positivity
      calc
        2 * (C * r ^ d * (ballStepConst d C ^ k * (r ^ 2) ^ k))
            = (2 * C) * ballStepConst d C ^ k * (r ^ d * (r ^ 2) ^ k) := by ring
        _ ≤ (max (2 * C) 1) ^ (k + 1) * (ballStepConst d C) ^ (k + 1) *
              (r ^ (((d : ℝ) + 2) / 2)) ^ (k + 1) := by
            have h12 : (2 * C) * ballStepConst d C ^ k ≤
                (max (2 * C) 1) ^ (k + 1) * (ballStepConst d C) ^ (k + 1) :=
              mul_le_mul h2C_le hstep_le hstep_nn (by positivity)
            exact mul_le_mul h12 hr_le hr_nn (by positivity)
    calc
      |∫ ω, (Yc i ω) ^ (k + 1) ∂P|
          ≤ 2 * ∫ ω, (Z i ω) ^ (k + 1) ∂P := habs_int
      _ = 2 * (((k + 1).factorial : ℝ) * ((n : ℝ)⁻¹ * realChain V k)) := by
            rw [(hZ_mom i k).2.2]
      _ ≤ 2 * (((k + 1).factorial : ℝ) * ((n : ℝ)⁻¹ * (C * r ^ d * (ballStepConst d C * r ^ 2) ^ k))) := by
            gcongr
      _ = ((k + 1).factorial : ℝ) * (n : ℝ)⁻¹ *
            (2 * (C * r ^ d * (ballStepConst d C * r ^ 2) ^ k)) := by ring
      _ ≤ ((k + 1).factorial : ℝ) * (n : ℝ)⁻¹ * Q ^ (k + 1) := by gcongr
  have hmain := independent_centered_moment_le hY_ind hY_meas hY_zero hY_int
    (inv_nonneg.mpr hn_pos.le) hQ_nn hY_bd n (2 * m)
  have hfin_i : ∀ i, ∀ᵐ ω ∂P, scaledPathTest W Y n V i ω < ∞ := fun i =>
    ae_lt_top' (aemeasurable_scaledPathTest hS hV_meas n i)
      (by simpa only [zero_add, pow_one] using (hZ_mom i 0).1)
  have hae_eq :
      (fun ω => (∑ i ∈ Finset.range n, Yc i ω) ^ (2 * m)) =ᵐ[P]
        fun ω => ((blowUp (ballLength d n) (ballOccupation W Y n ω) A).toReal -
          volume.real A) ^ (2 * m) := by
    filter_upwards [ae_all_iff.mpr hfin_i] with ω hω
    congr 1
    dsimp only [Yc, Z, μ]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      ← mul_assoc, mul_inv_cancel₀ hn_pos.ne', one_mul]
    congr 1
    have hocc :
        (blowUp (ballLength d n) (ballOccupation W Y n ω) A).toReal =
          ∑ i ∈ Finset.range n, (scaledPathTest W Y n V i ω).toReal := by
      have hind :
          blowUp (ballLength d n) (ballOccupation W Y n ω) A =
            ∫⁻ x, V x ∂blowUp (ballLength d n) (ballOccupation W Y n ω) := by
        dsimp only [V]
        rw [lintegral_indicator_one hA]
      rw [hind, lintegral_blowUp_scaleTest hV_meas, ballOccupation,
        lintegral_finsetSum_measure]
      change (∑ i ∈ Finset.range n, scaledPathTest W Y n V i ω).toReal =
        ∑ i ∈ Finset.range n, (scaledPathTest W Y n V i ω).toReal
      exact ENNReal.toReal_sum (fun i _ => (hω i).ne)
    exact hocc.symm
  refine ⟨hmain.1.congr hae_eq, ?_⟩
  rw [← integral_congr_ae hae_eq]
  have hnn : 0 ≤ ∫ ω, (∑ i ∈ Finset.range n, Yc i ω) ^ (2 * m) ∂P :=
    integral_nonneg fun ω => by
      rw [pow_mul]
      exact pow_nonneg (sq_nonneg _) m
  have hQ2m :
      Q ^ (2 * m) = (max (2 * C) 1 * ballStepConst d C) ^ (2 * m) * r ^ ((d + 2) * m) := by
    dsimp only [Q]
    rw [mul_pow, ← Real.rpow_natCast (r ^ (((d : ℝ) + 2) / 2)) (2 * m),
      ← Real.rpow_mul hr_pos.le, ← Real.rpow_natCast r ((d + 2) * m)]
    congr 2
    push_cast
    ring
  calc
    ∫ ω, (∑ i ∈ Finset.range n, Yc i ω) ^ (2 * m) ∂P
        ≤ |∫ ω, (∑ i ∈ Finset.range n, Yc i ω) ^ (2 * m) ∂P| := le_abs_self _
    _ ≤ ((2 * m).factorial : ℝ) * Q ^ (2 * m) * centeredBallChain (n : ℝ)⁻¹ n (2 * m) := hmain.2
    _ ≤ ((2 * m).factorial : ℝ) * Q ^ (2 * m) * Real.exp ((2 * m : ℕ) : ℝ) := by
          have hexp := centeredBallChain_inv_le_exp hn (2 * m)
          exact mul_le_mul_of_nonneg_left hexp (by positivity)
    _ = ballHigherMomentConst d C m * r ^ ((d + 2) * m) := by
          rw [hQ2m]
          unfold ballHigherMomentConst
          ring

/-- Real-order `h ≥ 1` centered moment bound (the auxiliary estimates §3) for the blown-up ball
occupation measure on ANY Borel subset `A ⊆ openBallAt d (ballLength d n)` with
`volume A ≤ ENNReal.ofReal (C * r ^ d)` (`1 ≤ r`). -/
theorem ball_blowUp_rpow_moment_le (hd : 3 ≤ d)
    (hS : BrownianSample P W Y (ballInitial d)) {n : ℕ} (hn : 0 < n)
    {A : Set (Vec d)} (hA : MeasurableSet A)
    (hAsub : A ⊆ openBallAt d (ballLength d n))
    {C r h : ℝ} (hC : 0 ≤ C) (hr : 1 ≤ r) (hh : 1 ≤ h)
    (hvol : volume A ≤ ENNReal.ofReal (C * r ^ d)) :
    Integrable (fun ω => |(blowUp (ballLength d n) (ballOccupation W Y n ω) A).toReal -
        volume.real A| ^ h) P ∧
      ∫ ω, |(blowUp (ballLength d n) (ballOccupation W Y n ω) A).toReal -
          volume.real A| ^ h ∂P ≤
        ballRpowMomentConst d C h * r ^ ((((d : ℝ) + 2) / 2) * h) := by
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
  have heven := ball_blowUp_even_moment_le hd hS hn hA hAsub hC hr hvol m
  have hmeas_occ : AEMeasurable (fun ω =>
      (blowUp (ballLength d n) (ballOccupation W Y n ω) A).toReal) P := by
    simp_rw [blowUp_apply_toReal (ballLength d n) _ hA]
    have hB : MeasurableSet ((ballLength d n • ·) ⁻¹' A) :=
      hA.preimage (measurable_const_smul (ballLength d n))
    exact aemeasurable_const.mul (ENNReal.measurable_toReal.comp_aemeasurable
      ((Measure.measurable_coe hB).comp_aemeasurable
        (brownianSample_aemeasurable_ballOccupation hS n)))
  have hmeas_diff : AEStronglyMeasurable
      (fun ω => (blowUp (ballLength d n) (ballOccupation W Y n ω) A).toReal - volume.real A) P :=
    (hmeas_occ.sub aemeasurable_const).aestronglyMeasurable
  have hlyap := integral_abs_rpow_le_even_moment hmeas_diff hh_pos hm_ge1 hle_2m heven.1
  refine ⟨hlyap.1, hlyap.2.trans ?_⟩
  have hθ_nn : 0 ≤ h / (2 * (m : ℝ)) := by positivity
  have hI_nn : 0 ≤ ∫ ω, ((blowUp (ballLength d n) (ballOccupation W Y n ω) A).toReal -
      volume.real A) ^ (2 * m) ∂P :=
    integral_nonneg fun ω => by
      rw [pow_mul]
      exact pow_nonneg (sq_nonneg _) m
  have hpow := Real.rpow_le_rpow hI_nn heven.2 hθ_nn
  refine hpow.trans_eq ?_
  rw [Real.mul_rpow (ballHigherMomentConst_pos hd hC m).le (pow_nonneg hr_pos.le _),
    ← Real.rpow_natCast r ((d + 2) * m), ← Real.rpow_mul hr_pos.le]
  congr 1
  congr 1
  push_cast
  field_simp [hm_pos.ne']

/-- Specialized even-order centered moment bound on any cube `box x r ⊆ openBallAt d (ballLength d n)`
at scale `1 ≤ r`. -/
theorem ball_blowUp_box_even_moment_le (hd : 3 ≤ d)
    (hS : BrownianSample P W Y (ballInitial d)) {n : ℕ} (hn : 0 < n)
    {x : Vec d} {r : ℝ} (hr : 1 ≤ r)
    (hsub : box x r ⊆ openBallAt d (ballLength d n)) (m : ℕ) :
    Integrable (fun ω => ((blowUp (ballLength d n) (ballOccupation W Y n ω) (box x r)).toReal -
        r ^ d) ^ (2 * m)) P ∧
      ∫ ω, ((blowUp (ballLength d n) (ballOccupation W Y n ω) (box x r)).toReal -
          r ^ d) ^ (2 * m) ∂P ≤
        ballHigherMomentConst d 1 m * r ^ ((d + 2) * m) := by
  have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one hr
  have hvol : (volume : Measure (Vec d)) (box x r) ≤ ENNReal.ofReal (1 * r ^ d) := by
    rw [box_volume, one_mul, ENNReal.ofReal_pow hr_pos.le]
  have h := ball_blowUp_even_moment_le hd hS hn (box_measurable x r) hsub zero_le_one hr hvol m
  rwa [box_real_volume x hr_pos.le] at h

/-- Specialized real-order `h ≥ 1` centered moment bound on any cube
`box x r ⊆ openBallAt d (ballLength d n)` at scale `1 ≤ r`. -/
theorem ball_blowUp_box_rpow_moment_le (hd : 3 ≤ d)
    (hS : BrownianSample P W Y (ballInitial d)) {n : ℕ} (hn : 0 < n)
    {x : Vec d} {r h : ℝ} (hr : 1 ≤ r) (hh : 1 ≤ h)
    (hsub : box x r ⊆ openBallAt d (ballLength d n)) :
    Integrable (fun ω => |(blowUp (ballLength d n) (ballOccupation W Y n ω) (box x r)).toReal -
        r ^ d| ^ h) P ∧
      ∫ ω, |(blowUp (ballLength d n) (ballOccupation W Y n ω) (box x r)).toReal -
          r ^ d| ^ h ∂P ≤
        ballRpowMomentConst d 1 h * r ^ ((((d : ℝ) + 2) / 2) * h) := by
  have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one hr
  have hvol : (volume : Measure (Vec d)) (box x r) ≤ ENNReal.ofReal (1 * r ^ d) := by
    rw [box_volume, one_mul, ENNReal.ofReal_pow hr_pos.le]
  have hres := ball_blowUp_rpow_moment_le hd hS hn (box_measurable x r) hsub zero_le_one hr hh hvol
  rwa [box_real_volume x hr_pos.le] at hres

/-- Markov deviation tail bound for blown-up ball occupation on any measurable
`A ⊆ openBallAt d (ballLength d n)` with `volume A ≤ ENNReal.ofReal (C * r ^ d)` (`1 ≤ r`). -/
theorem ball_blowUp_dev_prob_le (hd : 3 ≤ d)
    (hS : BrownianSample P W Y (ballInitial d)) {n : ℕ} (hn : 0 < n)
    {A : Set (Vec d)} (hA : MeasurableSet A)
    (hAsub : A ⊆ openBallAt d (ballLength d n))
    {C r δ : ℝ} (hC : 0 ≤ C) (hr : 1 ≤ r) (hδ : 0 < δ)
    (hvol : volume A ≤ ENNReal.ofReal (C * r ^ d)) (m : ℕ) :
    (P {ω | δ ≤ |(blowUp (ballLength d n) (ballOccupation W Y n ω) A).toReal -
        volume.real A|}).toReal ≤
      ballHigherMomentConst d C m * r ^ ((d + 2) * m) / δ ^ (2 * m) := by
  have heven := ball_blowUp_even_moment_le hd hS hn hA hAsub hC hr hvol m
  exact (prob_abs_ge_le_even_moment hδ m heven.1).trans
    (div_le_div_of_nonneg_right heven.2 (pow_nonneg hδ.le (2 * m)))

/-- Polynomial-in-`r⁻¹` Markov bound on the low-mass event `ζ_L(box x r) < r^d / 2` (for every
order `m : ℕ`), directly controlling the bad event in two-scale and dyadic weighted repair. -/
theorem ball_blowUp_box_low_mass_prob_le (hd : 3 ≤ d)
    (hS : BrownianSample P W Y (ballInitial d)) {n : ℕ} (hn : 0 < n)
    {x : Vec d} {r : ℝ} (hr : 1 ≤ r)
    (hsub : box x r ⊆ openBallAt d (ballLength d n)) (m : ℕ) :
    (P {ω | (blowUp (ballLength d n) (ballOccupation W Y n ω) (box x r)).toReal < r ^ d / 2}).toReal ≤
      (2 : ℝ) ^ (2 * m) * ballHigherMomentConst d 1 m * r ^ (-(((d - 2) * m : ℕ) : ℝ)) := by
  have : IsProbabilityMeasure P := brownianSample_isProbabilityMeasure hS
  have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one hr
  have hδ : 0 < r ^ d / 2 := div_pos (pow_pos hr_pos d) two_pos
  have hvol : (volume : Measure (Vec d)) (box x r) ≤ ENNReal.ofReal (1 * r ^ d) := by
    rw [box_volume, one_mul, ENNReal.ofReal_pow hr_pos.le]
  have hsub_ev :
      {ω | (blowUp (ballLength d n) (ballOccupation W Y n ω) (box x r)).toReal < r ^ d / 2} ⊆
        {ω | r ^ d / 2 ≤ |(blowUp (ballLength d n) (ballOccupation W Y n ω) (box x r)).toReal -
          volume.real (box x r)|} := by
    intro ω hω
    change (blowUp (ballLength d n) (ballOccupation W Y n ω) (box x r)).toReal < r ^ d / 2 at hω
    change r ^ d / 2 ≤ |(blowUp (ballLength d n) (ballOccupation W Y n ω) (box x r)).toReal -
      volume.real (box x r)|
    rw [box_real_volume x hr_pos.le]
    have hle : r ^ d / 2 ≤
        -((blowUp (ballLength d n) (ballOccupation W Y n ω) (box x r)).toReal - r ^ d) := by
      linarith
    exact hle.trans (neg_le_abs _)
  have hmono :
      (P {ω | (blowUp (ballLength d n) (ballOccupation W Y n ω) (box x r)).toReal < r ^ d / 2}).toReal ≤
        (P {ω | r ^ d / 2 ≤ |(blowUp (ballLength d n) (ballOccupation W Y n ω) (box x r)).toReal -
          volume.real (box x r)|}).toReal :=
    ENNReal.toReal_mono (measure_ne_top P _) (measure_mono hsub_ev)
  have hdev := ball_blowUp_dev_prob_le hd hS hn (box_measurable x r) hsub zero_le_one hr hδ hvol m
  refine (hmono.trans hdev).trans_eq ?_
  have hexp : (((d + 2) * m : ℕ) : ℝ) - ((d * (2 * m) : ℕ) : ℝ) = -(((d - 2) * m : ℕ) : ℝ) := by
    have hd2 : 2 ≤ d := by omega
    have hsub_d : ((d - 2 : ℕ) : ℝ) = (d : ℝ) - 2 := Nat.cast_sub hd2
    push_cast
    rw [hsub_d]
    ring
  calc
    ballHigherMomentConst d 1 m * r ^ ((d + 2) * m) / (r ^ d / 2) ^ (2 * m)
        = (2 : ℝ) ^ (2 * m) * ballHigherMomentConst d 1 m *
            (r ^ (((d + 2) * m : ℕ) : ℝ) / r ^ ((d * (2 * m) : ℕ) : ℝ)) := by
          rw [div_pow, ← pow_mul, Real.rpow_natCast, Real.rpow_natCast]
          field_simp
    _ = (2 : ℝ) ^ (2 * m) * ballHigherMomentConst d 1 m * r ^ (-(((d - 2) * m : ℕ) : ℝ)) := by
          rw [← Real.rpow_sub hr_pos, hexp]

end BallHigherMoments

end

end SharpTorus
