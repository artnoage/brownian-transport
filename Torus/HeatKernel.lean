module

public import Torus.Increments
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Torus.Compat

@[expose] public section

namespace SharpTorus

open Filter MeasureTheory ProbabilityTheory OMA.S_arxiv_2307_10325
open scoped NNReal ENNReal BigOperators Topology

noncomputable section

/-! ### Section 1: Pointwise Euclidean heat kernel bounds and exact Green function -/

lemma heat_euclideanNorm_nonneg {d : ℕ} (x : Vec d) : 0 ≤ euclideanNorm x :=
  Real.sqrt_nonneg _

lemma euclideanNorm_sq {d : ℕ} (x : Vec d) :
    (euclideanNorm x) ^ 2 = ∑ j : Fin d, (x j) ^ 2 := by
  unfold euclideanNorm
  exact Real.sq_sqrt (Finset.sum_nonneg fun j _ => sq_nonneg (x j))

lemma euclideanNorm_pos_of_ne_zero {d : ℕ} {x : Vec d} (hx : x ≠ 0) :
    0 < euclideanNorm x := by
  unfold euclideanNorm
  refine Real.sqrt_pos.mpr ?_
  have hex : ∃ j : Fin d, x j ≠ 0 := by
    by_contra h
    push Not at h
    exact hx (funext h)
  rcases hex with ⟨j₀, hj₀⟩
  exact Finset.sum_pos' (fun j _ => sq_nonneg (x j)) ⟨j₀, Finset.mem_univ j₀, sq_pos_of_ne_zero hj₀⟩

lemma inv_sqrt_pow_eq_rpow {a : ℝ} (ha : 0 < a) (d : ℕ) :
    ((Real.sqrt a)⁻¹) ^ d = a ^ (-(d : ℝ) / 2) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_neg ha.le, ← Real.rpow_natCast,
    ← Real.rpow_mul ha.le]
  congr 1
  ring

/-- Explicit `rpow` form of the `d`-dimensional Euclidean heat kernel for `v ≠ 0`. -/
lemma heatKernelReal_eq_rpow_exp {d : ℕ} {v : ℝ≥0} (hv : v ≠ 0) (x : Vec d) :
    heatKernelReal d v x =
      (2 * Real.pi * (v : ℝ)) ^ (-(d : ℝ) / 2) *
        Real.exp (-(euclideanNorm x) ^ 2 / (2 * (v : ℝ))) := by
  have hvpos : (0 : ℝ) < 2 * Real.pi * (v : ℝ) := by
    have : (0 : ℝ) < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
    positivity
  rw [heatKernelReal_eq_exp v x, inv_sqrt_pow_eq_rpow hvpos d]

/-- Sharp pointwise Euclidean upper bound on the real heat kernel density. -/
theorem heatKernelReal_le {d : ℕ} {v : ℝ≥0} (hv : v ≠ 0) (x : Vec d) :
    heatKernelReal d v x ≤ (2 * Real.pi * (v : ℝ)) ^ (-(d : ℝ) / 2) := by
  rw [heatKernelReal_eq_rpow_exp hv x]
  have hvpos : (0 : ℝ) < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  have hexp : Real.exp (-(euclideanNorm x) ^ 2 / (2 * (v : ℝ))) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)
  have hfac : 0 ≤ (2 * Real.pi * (v : ℝ)) ^ (-(d : ℝ) / 2) := by positivity
  calc
    (2 * Real.pi * (v : ℝ)) ^ (-(d : ℝ) / 2) * Real.exp (-(euclideanNorm x) ^ 2 / (2 * (v : ℝ)))
        ≤ (2 * Real.pi * (v : ℝ)) ^ (-(d : ℝ) / 2) * 1 := mul_le_mul_of_nonneg_left hexp hfac
    _ = (2 * Real.pi * (v : ℝ)) ^ (-(d : ℝ) / 2) := mul_one _

/-- Sharp pointwise Euclidean upper bound on the `ℝ≥0∞`-valued heat kernel density. -/
theorem heatKernelENNReal_le {d : ℕ} {v : ℝ≥0} (hv : v ≠ 0) (x : Vec d) :
    heatKernelENNReal d v x ≤ ENNReal.ofReal ((2 * Real.pi * (v : ℝ)) ^ (-(d : ℝ) / 2)) := by
  rw [heatKernelENNReal_eq_ofReal]
  exact ENNReal.ofReal_le_ofReal (heatKernelReal_le hv x)

/-- Factored constant-times-power form of `(2 * π * t)^(-d/2)` for `t > 0`. -/
lemma two_pi_mul_rpow_neg_half (d : ℕ) {t : ℝ} (ht : 0 < t) :
    (2 * Real.pi * t) ^ (-(d : ℝ) / 2) =
      (2 * Real.pi) ^ (-(d : ℝ) / 2) * t ^ (-(d : ℝ) / 2) :=
  Real.mul_rpow (by positivity) ht.le

/-- Exact free Green function evaluation on `ℝ^d` (`d > 2`, `x ≠ 0`), matching `ballCapacity d`. -/
theorem greenFunction_eq_ballCapacity_inv {d : ℕ} (hd : 2 < d) {x : Vec d} (hx : x ≠ 0) :
    ∫ t : ℝ in Set.Ioi (0 : ℝ), heatKernelReal d t.toNNReal x =
      (ballCapacity d)⁻¹ * (euclideanNorm x) ^ (2 - (d : ℝ)) := by
  have hd_real : (2 : ℝ) < (d : ℝ) := Nat.ofNat_lt_cast.mpr hd
  have ha_pos : 0 < (d : ℝ) / 2 - 1 := by linarith
  have hnorm_pos : 0 < euclideanNorm x := euclideanNorm_pos_of_ne_zero hx
  have hr_pos : 0 < (euclideanNorm x) ^ 2 / 2 := by positivity
  have hsub := integral_comp_rpow_Ioi
    (g := fun t : ℝ => heatKernelReal d t.toNNReal x) (p := -1) (by norm_num)
  rw [← hsub]
  have hcongr : ∫ u : ℝ in Set.Ioi (0 : ℝ),
      (|(-1 : ℝ)| * u ^ ((-1 : ℝ) - 1)) • heatKernelReal d (u ^ (-1 : ℝ)).toNNReal x =
      (2 * Real.pi) ^ (-(d : ℝ) / 2) *
        ∫ u : ℝ in Set.Ioi (0 : ℝ),
          u ^ (((d : ℝ) / 2 - 1) - 1) * Real.exp (-(((euclideanNorm x) ^ 2 / 2) * u)) := by
    rw [← MeasureTheory.integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
    have hu_pos : 0 < u := hu
    have hinv_pos : 0 < u ^ (-1 : ℝ) := Real.rpow_pos_of_pos hu_pos _
    have hinv_ne : (u ^ (-1 : ℝ)).toNNReal ≠ 0 := by
      intro h0
      have : u ^ (-1 : ℝ) ≤ 0 := Real.toNNReal_eq_zero.mp h0
      linarith
    rw [smul_eq_mul, abs_neg, abs_one, one_mul, heatKernelReal_eq_rpow_exp hinv_ne x,
      Real.coe_toNNReal _ hinv_pos.le, two_pi_mul_rpow_neg_half d hinv_pos,
      ← Real.rpow_mul hu_pos.le]
    have hexp_arg : -(euclideanNorm x) ^ 2 / (2 * u ^ (-1 : ℝ)) =
        -(((euclideanNorm x) ^ 2 / 2) * u) := by
      rw [Real.rpow_neg_one]
      field_simp [hu_pos.ne']
    rw [hexp_arg]
    have hpow : u ^ ((-1 : ℝ) - 1) * u ^ ((-1 : ℝ) * (-(d : ℝ) / 2)) =
        u ^ (((d : ℝ) / 2 - 1) - 1) := by
      rw [← Real.rpow_add hu_pos]
      congr 1
      ring
    calc
      u ^ ((-1 : ℝ) - 1) *
          ((2 * Real.pi) ^ (-(d : ℝ) / 2) * u ^ ((-1 : ℝ) * (-(d : ℝ) / 2)) *
            Real.exp (-(((euclideanNorm x) ^ 2 / 2) * u)))
          = (2 * Real.pi) ^ (-(d : ℝ) / 2) *
              (u ^ ((-1 : ℝ) - 1) * u ^ ((-1 : ℝ) * (-(d : ℝ) / 2))) *
              Real.exp (-(((euclideanNorm x) ^ 2 / 2) * u)) := by ring
      _ = (2 * Real.pi) ^ (-(d : ℝ) / 2) *
            (u ^ (((d : ℝ) / 2 - 1) - 1) * Real.exp (-(((euclideanNorm x) ^ 2 / 2) * u))) := by
            rw [hpow]; ring
  rw [hcongr, Real.integral_rpow_mul_exp_neg_mul_Ioi ha_pos hr_pos]
  unfold ballCapacity
  rw [inv_div]
  have h1 : (1 / ((euclideanNorm x) ^ 2 / 2)) ^ ((d : ℝ) / 2 - 1) =
      (2 : ℝ) ^ ((d : ℝ) / 2 - 1) * (euclideanNorm x) ^ (2 - (d : ℝ)) := by
    have hdiv : 1 / ((euclideanNorm x) ^ 2 / 2) = 2 * ((euclideanNorm x) ^ 2)⁻¹ := by
      field_simp [hnorm_pos.ne']
    rw [hdiv, Real.mul_rpow (by positivity) (by positivity)]
    congr 1
    rw [← Real.rpow_natCast (euclideanNorm x) 2, ← Real.rpow_neg hnorm_pos.le,
      ← Real.rpow_mul hnorm_pos.le]
    congr 1
    norm_num
    ring
  have h2 : (2 * Real.pi) ^ (-(d : ℝ) / 2) =
      (2 : ℝ) ^ (-(d : ℝ) / 2) * Real.pi ^ (-(d : ℝ) / 2) :=
    Real.mul_rpow (by positivity) (by positivity)
  have h2_combine : (2 : ℝ) ^ (-(d : ℝ) / 2) * (2 : ℝ) ^ ((d : ℝ) / 2 - 1) = (2 : ℝ)⁻¹ := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    have hsum : -(d : ℝ) / 2 + ((d : ℝ) / 2 - 1) = -1 := by ring
    rw [hsum, Real.rpow_neg_one]
  have hpi_neg : Real.pi ^ (-(d : ℝ) / 2) = (Real.pi ^ ((d : ℝ) / 2))⁻¹ := by
    rw [show -(d : ℝ) / 2 = -((d : ℝ) / 2) by ring, Real.rpow_neg (by positivity : (0 : ℝ) ≤ Real.pi)]
  rw [h1, h2, hpi_neg]
  calc
    (2 : ℝ) ^ (-(d : ℝ) / 2) * (Real.pi ^ ((d : ℝ) / 2))⁻¹ *
        ((2 : ℝ) ^ ((d : ℝ) / 2 - 1) * (euclideanNorm x) ^ (2 - (d : ℝ)) *
          Real.Gamma ((d : ℝ) / 2 - 1))
        = ((2 : ℝ) ^ (-(d : ℝ) / 2) * (2 : ℝ) ^ ((d : ℝ) / 2 - 1)) *
            (Real.pi ^ ((d : ℝ) / 2))⁻¹ * Real.Gamma ((d : ℝ) / 2 - 1) *
            (euclideanNorm x) ^ (2 - (d : ℝ)) := by ring
    _ = (2 : ℝ)⁻¹ * (Real.pi ^ ((d : ℝ) / 2))⁻¹ * Real.Gamma ((d : ℝ) / 2 - 1) *
          (euclideanNorm x) ^ (2 - (d : ℝ)) := by rw [h2_combine]
    _ = Real.Gamma ((d : ℝ) / 2 - 1) / (2 * Real.pi ^ ((d : ℝ) / 2)) *
          (euclideanNorm x) ^ (2 - (d : ℝ)) := by ring

/-! ### Section 2: Integrated spatial `min` bounds on Borel sets and bounded functions -/

lemma heatOp_le_const {d : ℕ} (v : ℝ≥0) {F : Vec d → ℝ≥0∞} {M : ℝ≥0∞}
    (hFM : ∀ y, F y ≤ M) (x : Vec d) :
    heatOp v F x ≤ M := by
  unfold heatOp
  calc
    ∫⁻ z, F (x + z) ∂heatMeasure d v ≤ ∫⁻ _, M ∂heatMeasure d v :=
      lintegral_mono fun z => hFM (x + z)
    _ = M := by rw [lintegral_const, measure_univ, mul_one]

lemma heatOp_le_lintegral {d : ℕ} {v : ℝ≥0} (hv : v ≠ 0) {F : Vec d → ℝ≥0∞}
    (hF : Measurable F) (x : Vec d) :
    heatOp v F x ≤
      ENNReal.ofReal ((2 * Real.pi * (v : ℝ)) ^ (-(d : ℝ) / 2)) * ∫⁻ y, F y := by
  rw [heatOp_eq_lintegral_kernel hv hF x]
  calc
    ∫⁻ y, F y * heatKernelENNReal d v (y - x)
        ≤ ∫⁻ y, F y * ENNReal.ofReal ((2 * Real.pi * (v : ℝ)) ^ (-(d : ℝ) / 2)) :=
          lintegral_mono fun y => by gcongr; exact heatKernelENNReal_le hv (y - x)
    _ = (∫⁻ y, F y) * ENNReal.ofReal ((2 * Real.pi * (v : ℝ)) ^ (-(d : ℝ) / 2)) :=
          lintegral_mul_const _ hF
    _ = ENNReal.ofReal ((2 * Real.pi * (v : ℝ)) ^ (-(d : ℝ) / 2)) * ∫⁻ y, F y := mul_comm _ _

/-- Combined `L^∞` and `L^1` spatial `min` bound for the free heat semigroup. -/
theorem heatOp_le_min {d : ℕ} {v : ℝ≥0} (hv : v ≠ 0) {F : Vec d → ℝ≥0∞}
    (hF : Measurable F) {M : ℝ≥0∞} (hFM : ∀ y, F y ≤ M) (x : Vec d) :
    heatOp v F x ≤
      min M (ENNReal.ofReal ((2 * Real.pi * (v : ℝ)) ^ (-(d : ℝ) / 2)) * ∫⁻ y, F y) :=
  le_min (heatOp_le_const v hFM x) (heatOp_le_lintegral hv hF x)

/-- Integrated spatial `min` bound on an arbitrary Borel set `A` of finite (or arbitrary) volume. -/
theorem heatOp_indicator_le_min {d : ℕ} {v : ℝ≥0} (hv : v ≠ 0)
    {A : Set (Vec d)} (hA : MeasurableSet A) (x : Vec d) :
    heatOp v (A.indicator 1) x ≤
      min 1 (ENNReal.ofReal ((2 * Real.pi * (v : ℝ)) ^ (-(d : ℝ) / 2)) * volume A) := by
  have h1 : ∀ y : Vec d, A.indicator (1 : Vec d → ℝ≥0∞) y ≤ 1 := fun y => by
    by_cases hy : y ∈ A <;> simp [hy]
  have hind : Measurable (A.indicator (1 : Vec d → ℝ≥0∞)) := measurable_const.indicator hA
  have h := heatOp_le_min hv hind h1 x
  rwa [lintegral_indicator_one hA] at h

/-- Spatial `min` bound in real `ENNReal.ofReal` form when `volume A ≤ ENNReal.ofReal (C * r^d)`. -/
theorem heatOp_indicator_le_min_of_volume_le {d : ℕ} {v : ℝ≥0} (hv : v ≠ 0)
    {A : Set (Vec d)} (hA : MeasurableSet A) {C r : ℝ}
    (hvol : volume A ≤ ENNReal.ofReal (C * r ^ d)) (x : Vec d) :
    heatOp v (A.indicator 1) x ≤
      ENNReal.ofReal
        (min 1 (C * (2 * Real.pi) ^ (-(d : ℝ) / 2) * r ^ d * (v : ℝ) ^ (-(d : ℝ) / 2))) := by
  have hvpos : (0 : ℝ) < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  have hbase := heatOp_indicator_le_min hv hA x
  have hmin_eq :
      ENNReal.ofReal (min 1 (C * (2 * Real.pi) ^ (-(d : ℝ) / 2) * r ^ d * (v : ℝ) ^ (-(d : ℝ) / 2))) =
        min 1 (ENNReal.ofReal (C * (2 * Real.pi) ^ (-(d : ℝ) / 2) * r ^ d * (v : ℝ) ^ (-(d : ℝ) / 2))) := by
    rcases le_total 1 (C * (2 * Real.pi) ^ (-(d : ℝ) / 2) * r ^ d * (v : ℝ) ^ (-(d : ℝ) / 2)) with h | h
    · rw [min_eq_left h, ENNReal.ofReal_one, min_eq_left (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal h)]
    · rw [min_eq_right h, min_eq_right (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal h)]
  rw [hmin_eq]
  refine hbase.trans (min_le_min le_rfl ?_)
  calc
    ENNReal.ofReal ((2 * Real.pi * (v : ℝ)) ^ (-(d : ℝ) / 2)) * volume A
        ≤ ENNReal.ofReal ((2 * Real.pi * (v : ℝ)) ^ (-(d : ℝ) / 2)) * ENNReal.ofReal (C * r ^ d) := by
          gcongr
    _ = ENNReal.ofReal ((2 * Real.pi * (v : ℝ)) ^ (-(d : ℝ) / 2) * (C * r ^ d)) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
    _ = ENNReal.ofReal
          (C * (2 * Real.pi) ^ (-(d : ℝ) / 2) * r ^ d * (v : ℝ) ^ (-(d : ℝ) / 2)) := by
          congr 1
          rw [two_pi_mul_rpow_neg_half d hvpos]
          ring

/-! ### Section 3: `O(r^2)` time integral of the `min` bound for `d > 2` -/

lemma lintegral_Ioi_ofReal_rpow_of_lt {a c : ℝ} (ha : a < -1) (hc : 0 < c) :
    ∫⁻ t : ℝ in Set.Ioi c, ENNReal.ofReal (t ^ a) =
      ENNReal.ofReal (-c ^ (a + 1) / (a + 1)) := by
  rw [← integral_Ioi_rpow_of_lt ha hc,
    ofReal_integral_eq_lintegral_ofReal (integrableOn_Ioi_rpow_of_lt ha hc)]
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact Real.rpow_nonneg (hc.trans ht).le a

/-- `O(r^2)` `ℝ≥0∞` time integral of `min 1 (K * r^d * t^(-d/2))` on `[0, ∞)` for `d > 2`,
from the auxiliary estimates Eq. (2). -/
theorem lintegral_min_one_rpow_le {d : ℕ} (hd : 2 < d) {K r : ℝ} (hK : 0 ≤ K) (hr : 0 < r) :
    ∫⁻ t : ℝ in Set.Ici (0 : ℝ), ENNReal.ofReal (min 1 (K * r ^ d * t ^ (-(d : ℝ) / 2))) ≤
      ENNReal.ofReal ((1 + 2 * K / ((d : ℝ) - 2)) * r ^ 2) := by
  have hd_real : (2 : ℝ) < (d : ℝ) := Nat.ofNat_lt_cast.mpr hd
  have ha : -(d : ℝ) / 2 < -1 := by linarith
  have hr2 : 0 < r ^ 2 := sq_pos_of_pos hr
  have hsplit : Set.Ici (0 : ℝ) = Set.Icc (0 : ℝ) (r ^ 2) ∪ Set.Ioi (r ^ 2) := by
    ext t
    simp only [Set.mem_Ici, Set.mem_union, Set.mem_Icc, Set.mem_Ioi]
    constructor
    · intro ht
      by_cases hle : t ≤ r ^ 2
      · exact Or.inl ⟨ht, hle⟩
      · exact Or.inr (lt_of_not_ge hle)
    · rintro (⟨ht, _⟩ | ht)
      · exact ht
      · linarith
  have hdisj : Disjoint (Set.Icc (0 : ℝ) (r ^ 2)) (Set.Ioi (r ^ 2)) := by
    rw [Set.disjoint_left]
    intro t ht1 ht2
    exact not_le.mpr ht2 ht1.2
  rw [hsplit, lintegral_union measurableSet_Ioi hdisj]
  have hpart1 : ∫⁻ t : ℝ in Set.Icc (0 : ℝ) (r ^ 2),
      ENNReal.ofReal (min 1 (K * r ^ d * t ^ (-(d : ℝ) / 2))) ≤ ENNReal.ofReal (r ^ 2) := by
    calc
      ∫⁻ t : ℝ in Set.Icc (0 : ℝ) (r ^ 2),
          ENNReal.ofReal (min 1 (K * r ^ d * t ^ (-(d : ℝ) / 2)))
          ≤ ∫⁻ _ : ℝ in Set.Icc (0 : ℝ) (r ^ 2), (1 : ℝ≥0∞) := by
            refine lintegral_mono fun t => ?_
            rw [← ENNReal.ofReal_one]
            exact ENNReal.ofReal_le_ofReal (min_le_left _ _)
      _ = ENNReal.ofReal (r ^ 2) := by
            rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Icc, sub_zero, one_mul]
  have hpart2 : ∫⁻ t : ℝ in Set.Ioi (r ^ 2),
      ENNReal.ofReal (min 1 (K * r ^ d * t ^ (-(d : ℝ) / 2))) ≤
      ENNReal.ofReal ((2 * K / ((d : ℝ) - 2)) * r ^ 2) := by
    have hconst_nn : 0 ≤ K * r ^ d := by positivity
    have hrpow_meas : Measurable (fun t : ℝ => ENNReal.ofReal (t ^ (-(d : ℝ) / 2))) :=
      ENNReal.measurable_ofReal.comp (measurable_id.pow_const _)
    calc
      ∫⁻ t : ℝ in Set.Ioi (r ^ 2),
          ENNReal.ofReal (min 1 (K * r ^ d * t ^ (-(d : ℝ) / 2)))
          ≤ ∫⁻ t : ℝ in Set.Ioi (r ^ 2),
              ENNReal.ofReal (K * r ^ d) * ENNReal.ofReal (t ^ (-(d : ℝ) / 2)) := by
            refine setLIntegral_mono' measurableSet_Ioi fun t _ => ?_
            rw [← ENNReal.ofReal_mul hconst_nn]
            exact ENNReal.ofReal_le_ofReal (min_le_right _ _)
      _ = ENNReal.ofReal (K * r ^ d) *
            ∫⁻ t : ℝ in Set.Ioi (r ^ 2), ENNReal.ofReal (t ^ (-(d : ℝ) / 2)) :=
            lintegral_const_mul _ hrpow_meas
      _ = ENNReal.ofReal (K * r ^ d) *
            ENNReal.ofReal (-(r ^ 2) ^ (-(d : ℝ) / 2 + 1) / (-(d : ℝ) / 2 + 1)) := by
            rw [lintegral_Ioi_ofReal_rpow_of_lt ha hr2]
      _ = ENNReal.ofReal ((2 * K / ((d : ℝ) - 2)) * r ^ 2) := by
            rw [← ENNReal.ofReal_mul hconst_nn]
            congr 1
            have hrpow : (r ^ 2) ^ (-(d : ℝ) / 2 + 1) = r ^ (2 - (d : ℝ)) := by
              rw [← Real.rpow_natCast r 2, ← Real.rpow_mul hr.le]
              congr 1
              norm_num
              ring
            have hrmul : r ^ d * r ^ (2 - (d : ℝ)) = r ^ 2 := by
              rw [← Real.rpow_natCast r d, ← Real.rpow_add hr]
              have hexp : (d : ℝ) + (2 - (d : ℝ)) = ((2 : ℕ) : ℝ) := by norm_num
              rw [hexp, Real.rpow_natCast]
            rw [hrpow]
            have hden : (d : ℝ) - 2 ≠ 0 := by linarith
            have hden2 : -(d : ℝ) / 2 + 1 ≠ 0 := by linarith
            have hfrac : (-1 : ℝ) / (-(d : ℝ) / 2 + 1) = 2 / ((d : ℝ) - 2) := by
              rw [div_eq_div_iff hden2 hden]
              ring
            calc
              K * r ^ d * (-r ^ (2 - (d : ℝ)) / (-(d : ℝ) / 2 + 1))
                  = K * (r ^ d * r ^ (2 - (d : ℝ))) * (-1 / (-(d : ℝ) / 2 + 1)) := by ring
              _ = K * r ^ 2 * (2 / ((d : ℝ) - 2)) := by rw [hrmul, hfrac]
              _ = (2 * K / ((d : ℝ) - 2)) * r ^ 2 := by ring
  calc
    (∫⁻ t : ℝ in Set.Icc (0 : ℝ) (r ^ 2),
        ENNReal.ofReal (min 1 (K * r ^ d * t ^ (-(d : ℝ) / 2)))) +
      (∫⁻ t : ℝ in Set.Ioi (r ^ 2),
        ENNReal.ofReal (min 1 (K * r ^ d * t ^ (-(d : ℝ) / 2))))
        ≤ ENNReal.ofReal (r ^ 2) + ENNReal.ofReal ((2 * K / ((d : ℝ) - 2)) * r ^ 2) :=
          add_le_add hpart1 hpart2
    _ = ENNReal.ofReal ((1 + 2 * K / ((d : ℝ) - 2)) * r ^ 2) := by
          rw [← ENNReal.ofReal_add hr2.le (by positivity)]
          congr 1
          ring

/-- Optimal-crossover volume bound `∫_0^∞ min 1 (K * V * t^(-d/2)) dt ≤ (d / (d - 2)) * (K * V)^(2/d)`
for `d > 2`, `K > 0`, `V > 0`. -/
theorem lintegral_min_one_vol_le {d : ℕ} (hd : 2 < d) {K V : ℝ} (hK : 0 < K) (hV : 0 < V) :
    ∫⁻ t : ℝ in Set.Ici (0 : ℝ), ENNReal.ofReal (min 1 (K * V * t ^ (-(d : ℝ) / 2))) ≤
      ENNReal.ofReal (((d : ℝ) / ((d : ℝ) - 2)) * (K * V) ^ ((2 : ℝ) / (d : ℝ))) := by
  have hd_real : (2 : ℝ) < (d : ℝ) := Nat.ofNat_lt_cast.mpr hd
  have hd_pos : (0 : ℝ) < (d : ℝ) := by linarith
  have hKV_pos : 0 < K * V := mul_pos hK hV
  let r : ℝ := (K * V) ^ ((1 : ℝ) / (d : ℝ))
  have hr_pos : 0 < r := Real.rpow_pos_of_pos hKV_pos _
  have hr_pow_d : r ^ d = K * V := by
    rw [← Real.rpow_natCast r d, ← Real.rpow_mul hKV_pos.le]
    have hmul : (1 : ℝ) / (d : ℝ) * (d : ℝ) = 1 := one_div_mul_cancel hd_pos.ne'
    rw [hmul, Real.rpow_one]
  have hr_sq : r ^ 2 = (K * V) ^ ((2 : ℝ) / (d : ℝ)) := by
    rw [← Real.rpow_natCast r 2, ← Real.rpow_mul hKV_pos.le]
    congr 1
    norm_num
    ring
  have h := lintegral_min_one_rpow_le hd (K := 1) zero_le_one hr_pos
  have h1 : ∀ t : ℝ, K * V * t ^ (-(d : ℝ) / 2) = 1 * r ^ d * t ^ (-(d : ℝ) / 2) := by
    intro t
    rw [one_mul, hr_pow_d]
  simp_rw [h1]
  refine h.trans_eq ?_
  congr 1
  rw [hr_sq]
  have hden : (d : ℝ) - 2 ≠ 0 := by linarith
  field_simp [hden]
  ring

/-- Integrability and real Bochner bound for `t ↦ min 1 (K * r^d * t^(-d/2))` on `(0, ∞)`. -/
lemma integrableOn_min_one_rpow {d : ℕ} (hd : 2 < d) {K r : ℝ} (hK : 0 ≤ K) (hr : 0 < r) :
    IntegrableOn (fun t : ℝ => min 1 (K * r ^ d * t ^ (-(d : ℝ) / 2))) (Set.Ioi (0 : ℝ)) := by
  have hmeas : Measurable (fun t : ℝ => min 1 (K * r ^ d * t ^ (-(d : ℝ) / 2))) :=
    measurable_const.min (measurable_const.mul (measurable_id.pow_const _))
  refine ⟨hmeas.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal]
  · have hsub : Set.Ioi (0 : ℝ) ⊆ Set.Ici (0 : ℝ) := Set.Ioi_subset_Ici_self
    calc
      ∫⁻ t : ℝ in Set.Ioi (0 : ℝ), ENNReal.ofReal (min 1 (K * r ^ d * t ^ (-(d : ℝ) / 2)))
          ≤ ∫⁻ t : ℝ in Set.Ici (0 : ℝ), ENNReal.ofReal (min 1 (K * r ^ d * t ^ (-(d : ℝ) / 2))) :=
            lintegral_mono_set hsub
      _ ≤ ENNReal.ofReal ((1 + 2 * K / ((d : ℝ) - 2)) * r ^ 2) :=
            lintegral_min_one_rpow_le hd hK hr
      _ < ⊤ := ENNReal.ofReal_lt_top
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact le_min zero_le_one (mul_nonneg (by positivity) (Real.rpow_nonneg (le_of_lt ht) _))

theorem integral_min_one_rpow_le {d : ℕ} (hd : 2 < d) {K r : ℝ} (hK : 0 ≤ K) (hr : 0 < r) :
    ∫ t : ℝ in Set.Ioi (0 : ℝ), min 1 (K * r ^ d * t ^ (-(d : ℝ) / 2)) ≤
      (1 + 2 * K / ((d : ℝ) - 2)) * r ^ 2 := by
  have hd_real : (2 : ℝ) < (d : ℝ) := Nat.ofNat_lt_cast.mpr hd
  have hrhs_nn : 0 ≤ (1 + 2 * K / ((d : ℝ) - 2)) * r ^ 2 := by
    have : 0 < (d : ℝ) - 2 := by linarith
    positivity
  rw [← ENNReal.ofReal_le_ofReal_iff hrhs_nn,
    ofReal_integral_eq_lintegral_ofReal (integrableOn_min_one_rpow hd hK hr)]
  · calc
      ∫⁻ t : ℝ in Set.Ioi (0 : ℝ), ENNReal.ofReal (min 1 (K * r ^ d * t ^ (-(d : ℝ) / 2)))
          ≤ ∫⁻ t : ℝ in Set.Ici (0 : ℝ), ENNReal.ofReal (min 1 (K * r ^ d * t ^ (-(d : ℝ) / 2))) :=
            lintegral_mono_set Set.Ioi_subset_Ici_self
      _ ≤ ENNReal.ofReal ((1 + 2 * K / ((d : ℝ) - 2)) * r ^ 2) :=
            lintegral_min_one_rpow_le hd hK hr
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact le_min zero_le_one (mul_nonneg (by positivity) (Real.rpow_nonneg (le_of_lt ht) _))

/-- Uniform `O(r^2)` time integral of `heatOp t (A.indicator 1) x` over `t ∈ [0, ∞)` for `d > 2`. -/
theorem lintegral_heatOp_indicator_le {d : ℕ} (hd : 2 < d)
    {A : Set (Vec d)} (hA : MeasurableSet A) {C r : ℝ} (hC : 0 ≤ C) (hr : 0 < r)
    (hvol : volume A ≤ ENNReal.ofReal (C * r ^ d)) (x : Vec d) :
    ∫⁻ t : ℝ in Set.Ici (0 : ℝ), heatOp t.toNNReal (A.indicator 1) x ≤
      ENNReal.ofReal
        ((1 + 2 * (C * (2 * Real.pi) ^ (-(d : ℝ) / 2)) / ((d : ℝ) - 2)) * r ^ 2) := by
  let K : ℝ := C * (2 * Real.pi) ^ (-(d : ℝ) / 2)
  have hK : 0 ≤ K := by positivity
  have hae : ∀ᵐ t : ℝ ∂(volume.restrict (Set.Ici (0 : ℝ))),
      heatOp t.toNNReal (A.indicator 1) x ≤
        ENNReal.ofReal (min 1 (K * r ^ d * t ^ (-(d : ℝ) / 2))) := by
    have hzero : (volume.restrict (Set.Ici (0 : ℝ))) ({0} : Set ℝ) = 0 := by
      rw [Measure.restrict_apply (measurableSet_singleton 0)]
      exact measure_mono_null Set.inter_subset_left Real.volume_singleton
    filter_upwards [ae_restrict_mem measurableSet_Ici, compl_mem_ae_iff.mpr hzero] with t ht ht0
    have ht_pos : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
    have htnn : t.toNNReal ≠ 0 := by
      intro h0
      have : t ≤ 0 := Real.toNNReal_eq_zero.mp h0
      linarith
    have hbound := heatOp_indicator_le_min_of_volume_le htnn hA hvol x
    rwa [Real.coe_toNNReal t ht_pos.le] at hbound
  calc
    ∫⁻ t : ℝ in Set.Ici (0 : ℝ), heatOp t.toNNReal (A.indicator 1) x
        ≤ ∫⁻ t : ℝ in Set.Ici (0 : ℝ), ENNReal.ofReal (min 1 (K * r ^ d * t ^ (-(d : ℝ) / 2))) :=
          lintegral_mono_ae hae
    _ ≤ ENNReal.ofReal ((1 + 2 * K / ((d : ℝ) - 2)) * r ^ 2) :=
          lintegral_min_one_rpow_le hd hK hr

/-! ### Section 4: Applications to two-time and `k`-time free occupation moments -/

/-- Joint measurability of `(u, x) ↦ heatOp u.toNNReal f x` in time and space,
proved directly from the Gaussian density without invoking path versions. -/
lemma measurable_heatOp_uncurry {d : ℕ} {f : Vec d → ℝ≥0∞} (hf : Measurable f) :
    Measurable (fun q : ℝ × Vec d => heatOp q.1.toNNReal f q.2) := by
  have hker_meas : Measurable (fun p : (ℝ × Vec d) × Vec d =>
      f p.2 * heatKernelENNReal d p.1.1.toNNReal (p.2 - p.1.2)) := by
    refine (hf.comp measurable_snd).mul ?_
    unfold heatKernelENNReal
    refine Finset.measurable_prod Finset.univ fun j _ => ?_
    have harg : Measurable (fun p : (ℝ × Vec d) × Vec d =>
        ((0 : ℝ), p.1.1.toNNReal, (p.2 - p.1.2) j)) :=
      measurable_const.prodMk
        ((continuous_real_toNNReal.measurable.comp (measurable_fst.comp measurable_fst)).prodMk
          ((measurable_pi_apply j).comp (measurable_snd.sub (measurable_snd.comp measurable_fst))))
    exact measurable_uncurry_gaussianPDF.comp harg
  have hpos_meas : Measurable (fun q : ℝ × Vec d =>
      ∫⁻ y : Vec d, f y * heatKernelENNReal d q.1.toNNReal (y - q.2)) :=
    hker_meas.lintegral_prod_right'
  have hzero_meas : Measurable (fun q : ℝ × Vec d => f q.2) := hf.comp measurable_snd
  have heq : (fun q : ℝ × Vec d => heatOp q.1.toNNReal f q.2) =
      fun q => if 0 < q.1 then
        ∫⁻ y : Vec d, f y * heatKernelENNReal d q.1.toNNReal (y - q.2)
      else f q.2 := by
    funext q
    by_cases hq : 0 < q.1
    · rw [if_pos hq]
      have hne : q.1.toNNReal ≠ 0 := by
        intro h0
        have : q.1 ≤ 0 := Real.toNNReal_eq_zero.mp h0
        linarith
      exact heatOp_eq_lintegral_kernel hne hf q.2
    · rw [if_neg hq]
      have h0 : q.1.toNNReal = 0 := Real.toNNReal_eq_zero.mpr (not_lt.mp hq)
      rw [h0, heatOp_zero hf q.2]
  rw [heq]
  exact Measurable.ite (measurable_fst measurableSet_Ioi) hpos_meas hzero_meas

section FreeOccupationBounds

variable {d : ℕ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  {W : Motion d Ω} {Y : ℕ → Ω → Vec d} {μ : Measure (Vec d)}

/-- Exact two-time identity for the second moment of a single free Brownian occupation measure. -/
theorem singleOccupation_second_moment_eq (hS : BrownianSample P W Y μ) (i : ℕ)
    {f : Vec d → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ω, (∫⁻ x, f x ∂Measure.map (path W Y i ω) (volume.restrict (Set.Ici (0 : ℝ)))) ^ 2 ∂P =
      2 * ∫⁻ s : ℝ in Set.Ici (0 : ℝ),
        ∫⁻ y, heatOp s.toNNReal
          (fun x₁ => f x₁ * ∫⁻ u : ℝ in Set.Ici (0 : ℝ), heatOp u.toNNReal f x₁) y ∂μ := by
  have : IsProbabilityMeasure P := brownianSample_isProbabilityMeasure hS
  let W' := dyadicMotionVersion hS
  let Y' := dyadicInitialVersion hS
  have hae := ae_dyadicVersion_eq hS
  have hpath_meas : Measurable (fun p : ℝ × Ω => path W' Y' i p.2 p.1) :=
    measurable_path_dyadicVersion hS i
  have hf_meas : Measurable (fun p : ℝ × Ω => f (path W' Y' i p.2 p.1)) :=
    hf.comp hpath_meas
  let μ0 : Measure ℝ := volume.restrict (Set.Ici (0 : ℝ))
  have hsq : ∫⁻ ω, (∫⁻ x, f x ∂Measure.map (path W Y i ω) μ0) ^ 2 ∂P =
      ∫⁻ ω, (∫⁻ p : ℝ × ℝ, f (path W' Y' i ω p.1) * f (path W' Y' i ω p.2) ∂μ0.prod μ0) ∂P := by
    refine lintegral_congr_ae ?_
    filter_upwards [hae] with ω hω
    have hfun : path W Y i ω = path W' Y' i ω := by
      funext t j; simp [path, W', Y', hω.1, hω.2]
    have hω_meas : Measurable (path W' Y' i ω) :=
      hpath_meas.comp (measurable_id.prodMk measurable_const)
    have hfw : Measurable (fun t : ℝ => f (path W' Y' i ω t)) := hf.comp hω_meas
    rw [hfun, lintegral_map hf hω_meas, pow_two]
    exact (lintegral_prod_mul (μ := μ0) (ν := μ0) hfw.aemeasurable hfw.aemeasurable).symm
  have hjoint : Measurable (fun q : (ℝ × ℝ) × Ω =>
      f (path W' Y' i q.2 q.1.1) * f (path W' Y' i q.2 q.1.2)) :=
    (hf_meas.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).mul
      (hf_meas.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
  rw [hsq, ← lintegral_prod_symm' (μ := μ0.prod μ0) (ν := P) _ hjoint,
    lintegral_prod _ hjoint.aemeasurable]
  let G : ℝ × ℝ → ℝ≥0∞ := fun p =>
    ∫⁻ ω, f (path W Y i ω p.1) * f (path W Y i ω p.2) ∂P
  have hG_eq : ∀ p : ℝ × ℝ,
      ∫⁻ ω, f (path W' Y' i ω p.1) * f (path W' Y' i ω p.2) ∂P = G p := by
    intro p
    refine lintegral_congr_ae ?_
    filter_upwards [hae] with ω hω
    have hp1 : path W' Y' i ω p.1 = path W Y i ω p.1 := by
      funext j; simp [path, W', Y', hω.1, hω.2]
    have hp2 : path W' Y' i ω p.2 = path W Y i ω p.2 := by
      funext j; simp [path, W', Y', hω.1, hω.2]
    rw [hp1, hp2]
  simp_rw [hG_eq]
  have hG_meas : Measurable G := by
    have heqG : G = fun p => ∫⁻ ω, f (path W' Y' i ω p.1) * f (path W' Y' i ω p.2) ∂P :=
      funext fun p => (hG_eq p).symm
    rw [heqG]
    exact hjoint.lintegral_prod_right'
  let U : Set (ℝ × ℝ) := {p | p.1 ≤ p.2}
  let L : Set (ℝ × ℝ) := {p | p.2 < p.1}
  have hU_meas : MeasurableSet U := measurableSet_le measurable_fst measurable_snd
  have hL_meas : MeasurableSet L := measurableSet_lt measurable_snd measurable_fst
  have hunion : U ∪ L = Set.univ := by
    ext p
    simp only [U, L, Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact le_or_gt p.1 p.2
  have hdisj : Disjoint U L := by
    rw [Set.disjoint_left]
    intro p hp1 hp2
    exact not_lt.mpr (show p.1 ≤ p.2 from hp1) (show p.2 < p.1 from hp2)
  rw [← setLIntegral_univ, ← hunion, lintegral_union hL_meas hdisj]
  have hswap_eq : ∫⁻ p in L, G p ∂μ0.prod μ0 = ∫⁻ p in U, G p ∂μ0.prod μ0 := by
    have hdiag : (μ0.prod μ0) {p : ℝ × ℝ | p.1 = p.2} = 0 := by
      have hmeas_diag : MeasurableSet {p : ℝ × ℝ | p.1 = p.2} :=
        measurableSet_eq_fun measurable_fst measurable_snd
      rw [Measure.prod_apply hmeas_diag]
      have hzero : ∀ s : ℝ, μ0 (Prod.mk s ⁻¹' {p : ℝ × ℝ | p.1 = p.2}) = 0 := by
        intro s
        have hsing : Prod.mk s ⁻¹' {p : ℝ × ℝ | p.1 = p.2} = {s} := by
          ext t; simp [eq_comm]
        rw [hsing, Measure.restrict_apply (measurableSet_singleton s)]
        exact measure_mono_null Set.inter_subset_left Real.volume_singleton
      simp_rw [hzero, lintegral_zero]
    have hsymm : ∀ p : ℝ × ℝ, G (Prod.swap p) = G p := by
      intro p
      dsimp only [G, Prod.swap]
      refine lintegral_congr fun ω => mul_comm _ _
    have hmp_swap := Measure.measurePreserving_swap (μ := μ0) (ν := μ0)
    let U' : Set (ℝ × ℝ) := {p | p.1 < p.2}
    have hU'_meas : MeasurableSet U' := measurableSet_lt measurable_fst measurable_snd
    have h1 : ∫⁻ p in L, G p ∂μ0.prod μ0 = ∫⁻ p in U', G p ∂μ0.prod μ0 := by
      rw [← lintegral_indicator hL_meas, ← lintegral_indicator hU'_meas,
        ← hmp_swap.lintegral_comp (hG_meas.indicator hU'_meas)]
      refine lintegral_congr fun p => ?_
      by_cases hp : p.2 < p.1
      · simp [L, U', hp, hsymm p]
      · simp [L, U', hp]
    rw [h1]
    refine setLIntegral_congr ?_
    refine Filter.Eventually.mono (compl_mem_ae_iff.mpr hdiag) ?_
    intro p hp
    have hne : p.1 ≠ p.2 := hp
    exact (⟨le_of_lt, fun hle => lt_of_le_of_ne hle hne⟩ : p.1 < p.2 ↔ p.1 ≤ p.2)
  rw [hswap_eq, ← two_mul]
  congr 1
  rw [← lintegral_indicator hU_meas, lintegral_prod _ (hG_meas.indicator hU_meas).aemeasurable]
  refine setLIntegral_congr_fun measurableSet_Ici fun s hs => ?_
  have hrestrict : ∀ t : ℝ, t ∈ Set.Ici (0 : ℝ) →
      U.indicator G (s, t) =
        (Set.Ici s).indicator
          (fun t => ∫⁻ y, heatOp s.toNNReal
            (fun x₁ => f x₁ * heatOp (t.toNNReal - s.toNNReal) f x₁) y ∂μ) t := by
    intro t ht
    by_cases hst : s ≤ t
    · rw [Set.indicator_of_mem (Set.mem_Ici.mpr hst), Set.indicator_of_mem (by simpa [U] using hst)]
      have hst_nn : s.toNNReal ≤ t.toNNReal := Real.toNNReal_le_toNNReal hst
      have hform := ordered_two_time_heatOp hS i hst_nn hf hf
      simpa [G, Real.coe_toNNReal s hs, Real.coe_toNNReal t ht] using hform
    · rw [Set.indicator_of_notMem (show t ∉ Set.Ici s from by simpa [Set.mem_Ici] using hst),
        Set.indicator_of_notMem (by simpa [U] using hst)]
  have h_eq1 : ∫⁻ t : ℝ in Set.Ici (0 : ℝ), U.indicator G (s, t) =
      ∫⁻ t : ℝ in Set.Ici s,
        ∫⁻ y, heatOp s.toNNReal
          (fun x₁ => f x₁ * heatOp (t.toNNReal - s.toNNReal) f x₁) y ∂μ := by
    rw [setLIntegral_congr_fun measurableSet_Ici hrestrict, lintegral_indicator measurableSet_Ici,
      Measure.restrict_restrict measurableSet_Ici]
    have hinter : Set.Ici s ∩ Set.Ici (0 : ℝ) = Set.Ici s :=
      Set.inter_eq_left.mpr (Set.Ici_subset_Ici.mpr hs)
    rw [hinter]
  rw [h_eq1]
  have hshift_t : ∫⁻ t : ℝ in Set.Ici s,
      (∫⁻ y, heatOp s.toNNReal (fun x₁ => f x₁ * heatOp (t.toNNReal - s.toNNReal) f x₁) y ∂μ) =
      ∫⁻ u : ℝ in Set.Ici (0 : ℝ),
        ∫⁻ y, heatOp s.toNNReal (fun x₁ => f x₁ * heatOp u.toNNReal f x₁) y ∂μ := by
    have hshift := lintegral_add_left_eq_self (μ := (volume : Measure ℝ))
      (fun t => (Set.Ici s).indicator
        (fun t => ∫⁻ y, heatOp s.toNNReal
          (fun x₁ => f x₁ * heatOp (t.toNNReal - s.toNNReal) f x₁) y ∂μ) t) s
    rw [← lintegral_indicator measurableSet_Ici, ← hshift, ← lintegral_indicator measurableSet_Ici]
    refine lintegral_congr fun u => ?_
    by_cases hu : 0 ≤ u
    · have hsu : s + u ∈ Set.Ici s := by simp [Set.mem_Ici, hu]
      rw [Set.indicator_of_mem hsu, Set.indicator_of_mem (Set.mem_Ici.mpr hu)]
      have hsub : (s + u).toNNReal - s.toNNReal = u.toNNReal := by
        have hs0 : 0 ≤ s := hs
        apply NNReal.eq
        have hle : s.toNNReal ≤ (s + u).toNNReal := Real.toNNReal_le_toNNReal (by linarith)
        rw [NNReal.coe_sub hle, Real.coe_toNNReal (s + u) (by linarith),
          Real.coe_toNNReal s hs0, Real.coe_toNNReal u hu]
        ring
      rw [hsub]
    · have hsu : s + u ∉ Set.Ici s := by simp [Set.mem_Ici, hu]
      rw [Set.indicator_of_notMem hsu,
        Set.indicator_of_notMem (show u ∉ Set.Ici (0 : ℝ) from by simpa [Set.mem_Ici] using hu)]
  rw [hshift_t]
  have hinner_meas : Measurable (fun q : ℝ × (Vec d × Vec d) =>
      f (q.2.1 + q.2.2) * heatOp q.1.toNNReal f (q.2.1 + q.2.2)) := by
    have h1 : Measurable (fun q : ℝ × (Vec d × Vec d) => f (q.2.1 + q.2.2)) :=
      hf.comp ((measurable_fst.comp measurable_snd).add (measurable_snd.comp measurable_snd))
    have h2 : Measurable (fun q : ℝ × (Vec d × Vec d) =>
        heatOp q.1.toNNReal f (q.2.1 + q.2.2)) :=
      (measurable_heatOp_uncurry hf).comp
        (measurable_fst.prodMk
          ((measurable_fst.comp measurable_snd).add (measurable_snd.comp measurable_snd)))
    exact h1.mul h2
  have hprod_id : ∀ u : ℝ,
      ∫⁻ y, heatOp s.toNNReal (fun x₁ => f x₁ * heatOp u.toNNReal f x₁) y ∂μ =
        ∫⁻ p : Vec d × Vec d, f (p.1 + p.2) * heatOp u.toNNReal f (p.1 + p.2)
          ∂μ.prod (heatMeasure d s.toNNReal) := by
    intro u
    have hm_u : Measurable (fun p : Vec d × Vec d =>
        f (p.1 + p.2) * heatOp u.toNNReal f (p.1 + p.2)) :=
      hinner_meas.comp (measurable_const.prodMk measurable_id)
    rw [lintegral_prod _ hm_u.aemeasurable]
    rfl
  simp_rw [hprod_id]
  have hSfin_μ : SFinite μ := by
    have hY_prob : IsProbabilityMeasure μ := by
      rw [← (hS.2.2.2.1 0).2]
      exact SharpTorus.isProbabilityMeasure_map (hS.2.2.2.1 0).1
    infer_instance
  rw [← lintegral_prod _ hinner_meas.aemeasurable,
    lintegral_prod_symm' (μ := μ0) (ν := μ.prod (heatMeasure d s.toNNReal)) _ hinner_meas]
  dsimp only [μ0]
  have hpull_u : ∀ p : Vec d × Vec d,
      (∫⁻ u : ℝ in Set.Ici (0 : ℝ), f (p.1 + p.2) * heatOp u.toNNReal f (p.1 + p.2)) =
        f (p.1 + p.2) * ∫⁻ u : ℝ in Set.Ici (0 : ℝ), heatOp u.toNNReal f (p.1 + p.2) := fun p =>
    lintegral_const_mul _ ((measurable_heatOp_uncurry hf).comp (measurable_id.prodMk measurable_const))
  simp_rw [hpull_u]
  have houter_meas : Measurable (fun p : Vec d × Vec d =>
      f (p.1 + p.2) * ∫⁻ u : ℝ in Set.Ici (0 : ℝ), heatOp u.toNNReal f (p.1 + p.2)) := by
    have h1 : Measurable (fun p : Vec d × Vec d =>
        ∫⁻ u : ℝ in Set.Ici (0 : ℝ), f (p.1 + p.2) * heatOp u.toNNReal f (p.1 + p.2)) :=
      hinner_meas.lintegral_prod_left'
    have hfun : (fun p : Vec d × Vec d =>
        f (p.1 + p.2) * ∫⁻ u : ℝ in Set.Ici (0 : ℝ), heatOp u.toNNReal f (p.1 + p.2)) =
        fun p => ∫⁻ u : ℝ in Set.Ici (0 : ℝ), f (p.1 + p.2) * heatOp u.toNNReal f (p.1 + p.2) :=
      funext fun p => (hpull_u p).symm
    rw [hfun]
    exact h1
  rw [lintegral_prod _ houter_meas.aemeasurable]
  rfl

/-- Second-moment `O(r^2)` bound for a single free Brownian path occupation on any Borel set `A`
with `volume A ≤ ENNReal.ofReal (C * r^d)` in dimension `d > 2`. -/
theorem singleOccupation_second_moment_le {d : ℕ} (hd : 2 < d)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {W : Motion d Ω} {Y : ℕ → Ω → Vec d} {μ : Measure (Vec d)}
    (hS : BrownianSample P W Y μ) (i : ℕ)
    {A : Set (Vec d)} (hA : MeasurableSet A) {C r : ℝ} (hC : 0 ≤ C) (hr : 0 < r)
    (hvol : volume A ≤ ENNReal.ofReal (C * r ^ d)) :
    ∫⁻ ω, (Measure.map (path W Y i ω) (volume.restrict (Set.Ici (0 : ℝ))) A) ^ 2 ∂P ≤
      2 * ENNReal.ofReal
          ((1 + 2 * (C * (2 * Real.pi) ^ (-(d : ℝ) / 2)) / ((d : ℝ) - 2)) * r ^ 2) *
        ∫⁻ ω, Measure.map (path W Y i ω) (volume.restrict (Set.Ici (0 : ℝ))) A ∂P := by
  let M : ℝ≥0∞ := ENNReal.ofReal
    ((1 + 2 * (C * (2 * Real.pi) ^ (-(d : ℝ) / 2)) / ((d : ℝ) - 2)) * r ^ 2)
  have hind : Measurable (A.indicator (1 : Vec d → ℝ≥0∞)) := measurable_const.indicator hA
  have hlhs : ∀ ω, Measure.map (path W Y i ω) (volume.restrict (Set.Ici (0 : ℝ))) A =
      ∫⁻ x, A.indicator (1 : Vec d → ℝ≥0∞) x
        ∂Measure.map (path W Y i ω) (volume.restrict (Set.Ici (0 : ℝ))) := fun ω =>
    (lintegral_indicator_one hA).symm
  simp_rw [hlhs]
  rw [singleOccupation_second_moment_eq hS i hind]
  have hstep : ∀ s : ℝ, ∀ y : Vec d,
      heatOp s.toNNReal
        (fun x₁ => A.indicator (1 : Vec d → ℝ≥0∞) x₁ *
          ∫⁻ u : ℝ in Set.Ici (0 : ℝ), heatOp u.toNNReal (A.indicator 1) x₁) y ≤
        M * heatOp s.toNNReal (A.indicator 1) y := by
    intro s y
    unfold heatOp
    calc
      ∫⁻ z, A.indicator (1 : Vec d → ℝ≥0∞) (y + z) *
          (∫⁻ u : ℝ in Set.Ici (0 : ℝ), heatOp u.toNNReal (A.indicator 1) (y + z))
          ∂heatMeasure d s.toNNReal
          ≤ ∫⁻ z, M * A.indicator (1 : Vec d → ℝ≥0∞) (y + z) ∂heatMeasure d s.toNNReal := by
            refine lintegral_mono fun z => ?_
            rw [mul_comm M]
            gcongr
            exact lintegral_heatOp_indicator_le hd hA hC hr hvol (y + z)
      _ = M * ∫⁻ z, A.indicator (1 : Vec d → ℝ≥0∞) (y + z) ∂heatMeasure d s.toNNReal :=
            lintegral_const_mul _ (hind.comp (measurable_const.add measurable_id))
  have hmain : ∫⁻ s : ℝ in Set.Ici (0 : ℝ),
      (∫⁻ y, heatOp s.toNNReal
        (fun x₁ => A.indicator (1 : Vec d → ℝ≥0∞) x₁ *
          ∫⁻ u : ℝ in Set.Ici (0 : ℝ), heatOp u.toNNReal (A.indicator 1) x₁) y ∂μ) ≤
      M * ∫⁻ s : ℝ in Set.Ici (0 : ℝ), ∫⁻ y, heatOp s.toNNReal (A.indicator 1) y ∂μ := by
    calc
      ∫⁻ s : ℝ in Set.Ici (0 : ℝ),
          (∫⁻ y, heatOp s.toNNReal
            (fun x₁ => A.indicator (1 : Vec d → ℝ≥0∞) x₁ *
              ∫⁻ u : ℝ in Set.Ici (0 : ℝ), heatOp u.toNNReal (A.indicator 1) x₁) y ∂μ)
          ≤ ∫⁻ s : ℝ in Set.Ici (0 : ℝ),
              M * ∫⁻ y, heatOp s.toNNReal (A.indicator 1) y ∂μ := by
            refine lintegral_mono fun s => ?_
            calc
              ∫⁻ y, heatOp s.toNNReal _ y ∂μ
                  ≤ ∫⁻ y, M * heatOp s.toNNReal (A.indicator 1) y ∂μ :=
                    lintegral_mono fun y => hstep s y
              _ = M * ∫⁻ y, heatOp s.toNNReal (A.indicator 1) y ∂μ :=
                    lintegral_const_mul _ (measurable_heatOp s.toNNReal hind)
      _ = M * ∫⁻ s : ℝ in Set.Ici (0 : ℝ), ∫⁻ y, heatOp s.toNNReal (A.indicator 1) y ∂μ := by
            refine lintegral_const_mul' M _ ?_
            exact ENNReal.ofReal_ne_top
  have hfirst : ∫⁻ s : ℝ in Set.Ici (0 : ℝ), ∫⁻ y, heatOp s.toNNReal (A.indicator 1) y ∂μ =
      ∫⁻ ω, (∫⁻ x, A.indicator (1 : Vec d → ℝ≥0∞) x
        ∂Measure.map (path W Y i ω) (volume.restrict (Set.Ici (0 : ℝ)))) ∂P := by
    rw [brownianSample_lintegral_singleOccupation hS i hind]
    refine lintegral_congr fun s => ?_
    exact (lintegral_path_eval hS i s hind).symm
  rw [mul_assoc]
  gcongr
  exact hmain.trans_eq (congrArg (M * ·) hfirst)

end FreeOccupationBounds

end

end SharpTorus
