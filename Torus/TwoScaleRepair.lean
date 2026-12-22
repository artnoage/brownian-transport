module

public import Torus.CubeRepair
public import Torus.Compat

@[expose] public section

namespace SharpTorus

open MeasureTheory Filter OMA.S_arxiv_2307_10325
open scoped ENNReal NNReal BigOperators

noncomputable section

/-! ### Section 1: Partition of `box 0 R` into `k^d` equal subcubes and `blockAvg` -/

/-- Corner of the `i`-th subcube in the `k × ⋯ × k` grid partition of `box 0 R`. -/
def subCubeCorner {d : ℕ} (R : ℝ) (k : ℕ) (i : Fin d → Fin k) : Vec d :=
  fun j => (i j : ℝ) * (R / (k : ℝ))

/-- The `i`-th subcube of side `R / k` inside `box 0 R`. -/
def subCube {d : ℕ} (R : ℝ) (k : ℕ) (i : Fin d → Fin k) : Set (Vec d) :=
  box (subCubeCorner R k i) (R / (k : ℝ))

lemma subCube_measurable {d : ℕ} (R : ℝ) (k : ℕ) (i : Fin d → Fin k) :
    MeasurableSet (subCube R k i) :=
  box_measurable _ _

lemma subCube_subset_box {d : ℕ} {R : ℝ} {k : ℕ} (hR : 0 < R) (hk : 0 < k)
    (i : Fin d → Fin k) :
    subCube R k i ⊆ box (0 : Vec d) R := by
  intro x hx
  have hkR : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hr : 0 < R / (k : ℝ) := div_pos hR hkR
  refine mem_box.mpr fun j => ?_
  have hxj := mem_box.mp hx j
  simp only [subCubeCorner, Pi.zero_apply, zero_add] at hxj ⊢
  have hi_nn : (0 : ℝ) ≤ (i j : ℝ) := Nat.cast_nonneg _
  have hi_succ : ((i j : ℕ) + 1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (i j).isLt
  constructor
  · exact le_trans (mul_nonneg hi_nn hr.le) hxj.1
  · have hmul : ((i j : ℝ) + 1) * (R / (k : ℝ)) ≤ (k : ℝ) * (R / (k : ℝ)) :=
      mul_le_mul_of_nonneg_right (by simpa using hi_succ) hr.le
    rw [mul_div_cancel₀ R hkR.ne'] at hmul
    linarith [hxj.2, show (i j : ℝ) * (R / (k : ℝ)) + R / (k : ℝ) =
      ((i j : ℝ) + 1) * (R / (k : ℝ)) by ring]

lemma subCube_disjoint {d : ℕ} {R : ℝ} {k : ℕ} (hR : 0 < R) (hk : 0 < k) :
    Pairwise fun i₁ i₂ : Fin d → Fin k => Disjoint (subCube R k i₁) (subCube R k i₂) := by
  intro i₁ i₂ hne
  have hkR : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hr : 0 < R / (k : ℝ) := div_pos hR hkR
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  apply hne
  funext j
  apply Fin.ext
  have h1 := mem_box.mp hx₁ j
  have h2 := mem_box.mp hx₂ j
  simp only [subCubeCorner] at h1 h2
  by_contra hneq
  rcases lt_or_gt_of_ne hneq with hlt | hgt
  · have hsucc : ((i₁ j : ℕ) : ℝ) + 1 ≤ ((i₂ j : ℕ) : ℝ) := by exact_mod_cast hlt
    have hmul : (((i₁ j : ℕ) : ℝ) + 1) * (R / (k : ℝ)) ≤ ((i₂ j : ℕ) : ℝ) * (R / (k : ℝ)) :=
      mul_le_mul_of_nonneg_right hsucc hr.le
    linarith [h1.2, h2.1]
  · have hsucc : ((i₂ j : ℕ) : ℝ) + 1 ≤ ((i₁ j : ℕ) : ℝ) := by exact_mod_cast hgt
    have hmul : (((i₂ j : ℕ) : ℝ) + 1) * (R / (k : ℝ)) ≤ ((i₁ j : ℕ) : ℝ) * (R / (k : ℝ)) :=
      mul_le_mul_of_nonneg_right hsucc hr.le
    linarith [h2.2, h1.1]

lemma subCube_iUnion_eq_box {d : ℕ} {R : ℝ} {k : ℕ} (hR : 0 < R) (hk : 0 < k) :
    (⋃ i : Fin d → Fin k, subCube R k i) = box (0 : Vec d) R := by
  have hkR : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hr : 0 < R / (k : ℝ) := div_pos hR hkR
  ext x
  constructor
  · intro hx
    rcases Set.mem_iUnion.mp hx with ⟨i, hi⟩
    exact subCube_subset_box hR hk i hi
  · intro hx
    have hcoord : ∀ j : Fin d, ∃ idx : Fin k,
        (idx : ℝ) * (R / (k : ℝ)) ≤ x j ∧ x j < (idx : ℝ) * (R / (k : ℝ)) + R / (k : ℝ) := by
      intro j
      have hxj := mem_box.mp hx j
      simp only [Pi.zero_apply, zero_add] at hxj
      have hq_nn : 0 ≤ x j / (R / (k : ℝ)) := div_nonneg hxj.1 hr.le
      have hq_lt : x j / (R / (k : ℝ)) < (k : ℝ) := by
        rw [div_lt_iff₀ hr]
        have hk_eq : (k : ℝ) * (R / (k : ℝ)) = R := mul_div_cancel₀ R hkR.ne'
        linarith
      have hfl_lt : ⌊x j / (R / (k : ℝ))⌋₊ < k := (Nat.floor_lt hq_nn).mpr hq_lt
      refine ⟨⟨⌊x j / (R / (k : ℝ))⌋₊, hfl_lt⟩, ?_, ?_⟩
      · have hle : (⌊x j / (R / (k : ℝ))⌋₊ : ℝ) ≤ x j / (R / (k : ℝ)) := Nat.floor_le hq_nn
        exact (le_div_iff₀ hr).mp hle
      · have hlt : x j / (R / (k : ℝ)) < (⌊x j / (R / (k : ℝ))⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
        have hmul := (div_lt_iff₀ hr).mp hlt
        linarith
    choose i hi using hcoord
    exact Set.mem_iUnion.mpr ⟨i, mem_box.mpr hi⟩

/-- Average of `s` on the `i`-th subcube `subCube R k i`. -/
def subCubeAvg {d : ℕ} (R : ℝ) (k : ℕ) (s : Vec d → ℝ) (i : Fin d → Fin k) : ℝ :=
  (∫ x in subCube R k i, s x) / (R / (k : ℝ)) ^ d

/-- Piecewise-constant block-averaging operator `P_k s` on `box 0 R`. -/
def blockAvg {d : ℕ} (R : ℝ) (k : ℕ) (s : Vec d → ℝ) (x : Vec d) : ℝ :=
  ∑ i : Fin d → Fin k, (subCube R k i).indicator (fun _ => subCubeAvg R k s i) x

lemma measurable_blockAvg {d : ℕ} (R : ℝ) (k : ℕ) (s : Vec d → ℝ) :
    Measurable (blockAvg R k s) :=
  Finset.measurable_sum Finset.univ fun i _ =>
    measurable_const.indicator (subCube_measurable R k i)

lemma blockAvg_eq_on_subCube {d : ℕ} {R : ℝ} {k : ℕ} (hR : 0 < R) (hk : 0 < k)
    (s : Vec d → ℝ) {i : Fin d → Fin k} {x : Vec d} (hx : x ∈ subCube R k i) :
    blockAvg R k s x = subCubeAvg R k s i := by
  unfold blockAvg
  rw [Finset.sum_eq_single i]
  · rw [Set.indicator_of_mem hx]
  · intro j _ hji
    have hdisj := subCube_disjoint hR hk hji
    exact Set.indicator_of_notMem (Set.disjoint_right.mp hdisj hx) _
  · intro h; exact (h (Finset.mem_univ i)).elim

lemma volume_restrict_box_eq_sum_subCube {d : ℕ} {R : ℝ} {k : ℕ} (hR : 0 < R) (hk : 0 < k) :
    (volume : Measure (Vec d)).restrict (box (0 : Vec d) R) =
      ∑ i : Fin d → Fin k, (volume : Measure (Vec d)).restrict (subCube R k i) := by
  rw [← subCube_iUnion_eq_box hR hk,
    Measure.restrict_iUnion (subCube_disjoint hR hk) (subCube_measurable R k),
    Measure.sum_fintype]

lemma setIntegral_box_eq_sum_subCube {d : ℕ} {R : ℝ} {k : ℕ} (hR : 0 < R) (hk : 0 < k)
    {f : Vec d → ℝ} (hf : IntegrableOn f (box (0 : Vec d) R)) :
    ∫ x in box (0 : Vec d) R, f x =
      ∑ i : Fin d → Fin k, ∫ x in subCube R k i, f x := by
  have hsub : ∀ i : Fin d → Fin k, IntegrableOn f (subCube R k i) := fun i =>
    hf.mono_set (subCube_subset_box hR hk i)
  change ∫ x, f x ∂((volume : Measure (Vec d)).restrict (box (0 : Vec d) R)) = _
  rw [volume_restrict_box_eq_sum_subCube hR hk,
    integral_finsetSum_measure (fun i _ => hsub i)]

lemma boxDensity_eq_sum_subCube {d : ℕ} {R : ℝ} {k : ℕ} (hR : 0 < R) (hk : 0 < k)
    (f : Vec d → ℝ) :
    boxDensity (0 : Vec d) R f =
      ∑ i : Fin d → Fin k, boxDensity (subCubeCorner R k i) (R / (k : ℝ)) f := by
  ext s hs
  unfold boxDensity
  rw [Measure.finsetSum_apply, withDensity_apply _ hs, ← lintegral_indicator hs,
    volume_restrict_box_eq_sum_subCube hR hk, lintegral_finsetSum_measure]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [lintegral_indicator hs, withDensity_apply _ hs]
  rfl

lemma blockAvg_nonneg {d : ℕ} {R : ℝ} {k : ℕ} (hR : 0 < R) (hk : 0 < k)
    {s : Vec d → ℝ} (hs_nn : ∀ x ∈ box (0 : Vec d) R, 0 ≤ s x)
    (x : Vec d) : 0 ≤ blockAvg R k s x := by
  have hr : 0 < R / (k : ℝ) := div_pos hR (Nat.cast_pos.mpr hk)
  refine Finset.sum_nonneg fun i _ => Set.indicator_nonneg (fun _ _ => ?_) x
  exact div_nonneg (setIntegral_nonneg (subCube_measurable R k i) fun y hy =>
    hs_nn y (subCube_subset_box hR hk i hy)) (pow_nonneg hr.le d)

lemma blockAvg_integrableOn {d : ℕ} {R : ℝ} {k : ℕ} (_hR : 0 < R) (_hk : 0 < k)
    (s : Vec d → ℝ) :
    IntegrableOn (blockAvg R k s) (box (0 : Vec d) R) := by
  refine integrable_finsetSum Finset.univ fun i _ => ?_
  exact (integrableOn_const (box_volume_finite 0 R)).indicator (subCube_measurable R k i)

lemma blockAvg_integral_eq {d : ℕ} {R : ℝ} {k : ℕ} (hR : 0 < R) (hk : 0 < k)
    {s : Vec d → ℝ} (hs_int : IntegrableOn s (box (0 : Vec d) R)) :
    ∫ x in box (0 : Vec d) R, blockAvg R k s x = ∫ x in box (0 : Vec d) R, s x := by
  have hr : 0 < R / (k : ℝ) := div_pos hR (Nat.cast_pos.mpr hk)
  rw [setIntegral_box_eq_sum_subCube hR hk (blockAvg_integrableOn hR hk s),
    setIntegral_box_eq_sum_subCube hR hk hs_int]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [setIntegral_congr_fun (subCube_measurable R k i) fun x hx =>
      blockAvg_eq_on_subCube hR hk s hx,
    setIntegral_const, show subCube R k i = box (subCubeCorner R k i) (R / (k : ℝ)) from rfl,
    box_real_volume _ hr.le, smul_eq_mul, subCubeAvg, mul_div_cancel₀ _ (pow_pos hr d).ne']
  rfl

/-! ### Section 2: Box Jensen inequality and per-subcube local repair -/

/-- Box Jensen inequality: for any `r > 0`, `1 ≤ p`, and `s` integrable on `box c r` with
`|s - b|^p` integrable on `box c r`,
`r^d * |(∫_{box c r} s) / r^d - b|^p ≤ ∫_{box c r} |s - b|^p`. -/
lemma box_average_sub_rpow_le {d : ℕ} {c : Vec d} {r b p : ℝ}
    (hr : 0 < r) (hp : 1 ≤ p)
    {s : Vec d → ℝ} (hs_int : IntegrableOn s (box c r))
    (hLp : IntegrableOn (fun x => |s x - b| ^ p) (box c r)) :
    r ^ d * |(∫ x in box c r, s x) / r ^ d - b| ^ p ≤
      ∫ x in box c r, |s x - b| ^ p := by
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hrd : 0 < r ^ d := pow_pos hr d
  let ν : Measure (Vec d) := ENNReal.ofReal (r ^ d)⁻¹ • (volume : Measure (Vec d)).restrict (box c r)
  have : IsProbabilityMeasure ν := by
    refine ⟨?_⟩
    change (ENNReal.ofReal (r ^ d)⁻¹ • (volume : Measure (Vec d)).restrict (box c r)) Set.univ = 1
    rw [Measure.smul_apply, Measure.restrict_apply_univ, box_volume, ← ENNReal.ofReal_pow hr.le,
      smul_eq_mul, ← ENNReal.ofReal_mul (inv_nonneg.mpr hrd.le), inv_mul_cancel₀ hrd.ne',
      ENNReal.ofReal_one]
  have hsub_int : IntegrableOn (fun x => s x - b) (box c r) :=
    hs_int.sub (integrableOn_const (box_volume_finite c r))
  have habs_int : Integrable (fun x => |s x - b|) ν :=
    hsub_int.abs.smul_measure ENNReal.ofReal_ne_top
  have hLp_ν : Integrable (fun x => |s x - b| ^ p) ν :=
    hLp.smul_measure ENNReal.ofReal_ne_top
  have hJ := ConvexOn.map_integral_le (μ := ν) (s := Set.Ici (0 : ℝ))
    (f := fun x => |s x - b|) (g := fun t : ℝ => t ^ p)
    (convexOn_rpow hp) ((Real.continuous_rpow_const hp_pos.le).continuousOn)
    isClosed_Ici (Eventually.of_forall fun _ => Set.mem_Ici.mpr (abs_nonneg _)) habs_int hLp_ν
  have havg_eq : (∫ x in box c r, s x) / r ^ d - b = (∫ x in box c r, (s x - b)) / r ^ d := by
    rw [integral_sub hs_int (integrableOn_const (box_volume_finite c r)),
      setIntegral_const, box_real_volume c hr.le, smul_eq_mul]
    field_simp [hrd.ne']
  have habs_le : |(∫ x in box c r, s x) / r ^ d - b| ≤ ∫ x, |s x - b| ∂ν := by
    rw [havg_eq, abs_div, abs_of_pos hrd]
    have hIν : ∫ x, |s x - b| ∂ν = (r ^ d)⁻¹ * ∫ x in box c r, |s x - b| := by
      unfold ν
      rw [integral_smul_measure, ENNReal.toReal_ofReal (inv_nonneg.mpr hrd.le), smul_eq_mul]
    rw [hIν, div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left abs_integral_le_integral_abs (inv_nonneg.mpr hrd.le)
  have hLp_eq : ∫ x, |s x - b| ^ p ∂ν = (r ^ d)⁻¹ * ∫ x in box c r, |s x - b| ^ p := by
    unfold ν
    rw [integral_smul_measure, ENNReal.toReal_ofReal (inv_nonneg.mpr hrd.le), smul_eq_mul]
  have hpow := (Real.rpow_le_rpow (abs_nonneg _) habs_le hp_pos.le).trans hJ
  rw [hLp_eq] at hpow
  have hmul := mul_le_mul_of_nonneg_left hpow hrd.le
  rwa [← mul_assoc, mul_inv_cancel₀ hrd.ne', one_mul] at hmul

/-- Box deviation bound: `∫_{box c r} |s - a|^p ≤ 2^p * ∫_{box c r} |s - b|^p` where
`a = (∫_{box c r} s) / r^d`. -/
lemma box_deviation_rpow_le {d : ℕ} {c : Vec d} {r b p : ℝ}
    (hr : 0 < r) (hp : 1 ≤ p)
    {s : Vec d → ℝ} (hs_int : IntegrableOn s (box c r))
    (hLp : IntegrableOn (fun x => |s x - b| ^ p) (box c r)) :
    IntegrableOn (fun x => |s x - (∫ y in box c r, s y) / r ^ d| ^ p) (box c r) ∧
      ∫ x in box c r, |s x - (∫ y in box c r, s y) / r ^ d| ^ p ≤
        2 ^ p * ∫ x in box c r, |s x - b| ^ p := by
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
  let a : ℝ := (∫ y in box c r, s y) / r ^ d
  have hpt : ∀ x, |s x - a| ^ p ≤ 2 ^ (p - 1) * (|s x - b| ^ p + |a - b| ^ p) := by
    intro x
    have htri : |s x - a| ≤ |s x - b| + |a - b| := by
      have h := abs_sub (s x - b) (a - b)
      have heq : (s x - b) - (a - b) = s x - a := by ring
      rwa [heq] at h
    exact (Real.rpow_le_rpow (abs_nonneg _) htri hp_pos.le).trans
      (add_rpow_le_two_rpow (abs_nonneg _) (abs_nonneg _) hp)
  have hdom : IntegrableOn (fun x => 2 ^ (p - 1) * (|s x - b| ^ p + |a - b| ^ p)) (box c r) :=
    (hLp.add (integrableOn_const (box_volume_finite c r))).const_mul _
  have hmeas : AEStronglyMeasurable (fun x => |s x - a| ^ p)
      ((volume : Measure (Vec d)).restrict (box c r)) :=
    ((Real.continuous_rpow_const hp_pos.le).comp
      (continuous_abs.comp (continuous_id.sub continuous_const))).comp_aestronglyMeasurable
        hs_int.aestronglyMeasurable
  have hint : IntegrableOn (fun x => |s x - a| ^ p) (box c r) :=
    hdom.mono_nonneg hmeas (Eventually.of_forall fun _ => Real.rpow_nonneg (abs_nonneg _) p)
      (Eventually.of_forall hpt)
  refine ⟨hint, ?_⟩
  have hmono : ∫ x in box c r, |s x - a| ^ p ≤
      ∫ x in box c r, 2 ^ (p - 1) * (|s x - b| ^ p + |a - b| ^ p) :=
    integral_mono hint hdom hpt
  have hrhs : ∫ x in box c r, 2 ^ (p - 1) * (|s x - b| ^ p + |a - b| ^ p) =
      2 ^ (p - 1) * ((∫ x in box c r, |s x - b| ^ p) + r ^ d * |a - b| ^ p) := by
    rw [integral_const_mul, integral_add hLp (integrableOn_const (box_volume_finite c r)),
      setIntegral_const, box_real_volume c hr.le, smul_eq_mul]
  have hJ := box_average_sub_rpow_le hr hp hs_int hLp
  have h2pow : (2 : ℝ) ^ (p - 1) * 2 = 2 ^ p := by
    rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 2) p 1, Real.rpow_one]
    field_simp
  calc
    ∫ x in box c r, |s x - a| ^ p
        ≤ 2 ^ (p - 1) * ((∫ x in box c r, |s x - b| ^ p) + r ^ d * |a - b| ^ p) :=
          hmono.trans_eq hrhs
    _ ≤ 2 ^ (p - 1) * (2 * ∫ x in box c r, |s x - b| ^ p) := by
          gcongr; linarith
    _ = 2 ^ p * ∫ x in box c r, |s x - b| ^ p := by rw [← mul_assoc, h2pow]

/-- Explicit local constant for repairing one subcube `B_i` to its own mean when global mean
`m ≥ 1/2`. -/
def twoScaleLocalConst (d : ℕ) (p : ℝ) : ℝ :=
  max ((d : ℝ) ^ p * 2 ^ (5 * p - 3)) ((Real.sqrt d) ^ p * 4 ^ (p - 1))

lemma twoScaleLocalConst_nonneg (d : ℕ) (p : ℝ) : 0 ≤ twoScaleLocalConst d p :=
  le_trans (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg d) p)
    (Real.rpow_nonneg (by norm_num) _)) (le_max_left _ _)

/-- Per-subcube local repair estimate (covers both `a ≥ m / 2` and `a < m / 2`, including
empty blocks `a = 0`). -/
lemma transportCost_subCube_local_repair {d : ℕ} {c : Vec d} {r m p : ℝ}
    (hr : 0 < r) (hm : 1 / 2 ≤ m) (hp : 1 ≤ p)
    {s : Vec d → ℝ} (hs : Measurable s)
    (hs_nn : ∀ x ∈ box c r, 0 ≤ s x)
    (hs_int : IntegrableOn s (box c r))
    (hLp : IntegrableOn (fun x => |s x - m| ^ p) (box c r)) :
    let a : ℝ := (∫ x in box c r, s x) / r ^ d
    transportCost p euclid (boxDensity c r s) (boxDensity c r (fun _ => a)) ≤
      twoScaleLocalConst d p * r ^ p * ∫ x in box c r, |s x - m| ^ p := by
  intro a
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hrd : 0 < r ^ d := pow_pos hr d
  have ha_nn : 0 ≤ a :=
    div_nonneg (setIntegral_nonneg (box_measurable c r) hs_nn) hrd.le
  have hI_nn : 0 ≤ ∫ x in box c r, |s x - m| ^ p :=
    setIntegral_nonneg (box_measurable c r) fun _ _ => Real.rpow_nonneg (abs_nonneg _) p
  by_cases hge : m / 2 ≤ a
  · -- Good block: `a ≥ m / 2 ≥ 1 / 4`, use `uniformCost_boxDensity_repair` + Jensen.
    have ha_ge : (1 : ℝ) / 4 ≤ a := by linarith
    have ha_pos : 0 < a := by linarith
    have hmass : ∫ x in box c r, s x = a * r ^ d := by
      dsimp only [a]; exact (div_mul_cancel₀ _ hrd.ne').symm
    obtain ⟨hLp_a, hdev⟩ := box_deviation_rpow_le hr hp hs_int hLp
    have huni := uniformCost_boxDensity_repair hr ha_pos hp hs hs_nn hs_int hLp_a hmass
    have hbox_rest : (boxDensity c r s).restrict (box c r) = boxDensity c r s := by
      unfold boxDensity
      rw [restrict_withDensity (box_measurable c r), Measure.restrict_restrict_of_subset le_rfl]
    have hbox_mass : boxDensity c r s (box c r) = ENNReal.ofReal (a * r ^ d) := by
      unfold boxDensity
      rw [withDensity_apply _ (box_measurable c r), Measure.restrict_restrict_of_subset le_rfl]
      have hae : 0 ≤ᵐ[(volume : Measure (Vec d)).restrict (box c r)] s := by
        filter_upwards [ae_restrict_mem (box_measurable c r)] with x hx; exact hs_nn x hx
      rw [← ofReal_integral_eq_lintegral_ofReal hs_int hae, hmass]
    have htarget :
        (boxDensity c r s (box c r) / volume (box c r)) • volume.restrict (box c r) =
          boxDensity c r (fun _ => a) := by
      rw [hbox_mass, box_volume, ← ENNReal.ofReal_pow hr.le, ENNReal.ofReal_mul ha_nn,
        ENNReal.mul_div_cancel_right (ENNReal.ofReal_pos.mpr hrd).ne' ENNReal.ofReal_ne_top]
      unfold boxDensity
      rw [withDensity_const]
    rw [uniformCost_eq_transportCost, hbox_rest, htarget] at huni
    have ha_pow : a ^ (1 - p) ≤ 2 ^ (2 * p - 2) := by
      have h1 : a ^ (1 - p) ≤ ((1 : ℝ) / 4) ^ (1 - p) :=
        Real.rpow_le_rpow_of_nonpos (by norm_num : (0 : ℝ) < 1 / 4) ha_ge (by linarith)
      refine h1.trans_eq ?_
      have h4 : (1 : ℝ) / 4 = (2 : ℝ) ^ (-2 : ℝ) := by norm_num
      rw [h4, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      congr 1; ring
    have h2comb : (2 : ℝ) ^ (2 * p - 1) * 2 ^ (2 * p - 2) * 2 ^ p = 2 ^ (5 * p - 3) := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
        ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      congr 1; ring
    have hIa_nn : 0 ≤ ∫ x in box c r, |s x - a| ^ p :=
      setIntegral_nonneg (box_measurable c r) fun _ _ => Real.rpow_nonneg (abs_nonneg _) p
    calc
      transportCost p euclid (boxDensity c r s) (boxDensity c r (fun _ => a))
          ≤ (d : ℝ) ^ p * 2 ^ (2 * p - 1) * r ^ p * a ^ (1 - p) *
              ∫ x in box c r, |s x - a| ^ p := huni
      _ ≤ (d : ℝ) ^ p * 2 ^ (2 * p - 1) * r ^ p * 2 ^ (2 * p - 2) *
              (2 ^ p * ∫ x in box c r, |s x - m| ^ p) := by
            have h1 := mul_le_mul_of_nonneg_right ha_pow hIa_nn
            have h2 := mul_le_mul_of_nonneg_left hdev
              (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (2 * p - 2))
            have h3 := mul_le_mul_of_nonneg_left (h1.trans h2)
              (mul_nonneg (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg d) p)
                (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (2 * p - 1)))
                (Real.rpow_nonneg hr.le p))
            simpa only [mul_assoc] using h3
      _ = ((d : ℝ) ^ p * 2 ^ (5 * p - 3)) * r ^ p * ∫ x in box c r, |s x - m| ^ p := by
            rw [← h2comb]; ring
      _ ≤ twoScaleLocalConst d p * r ^ p * ∫ x in box c r, |s x - m| ^ p := by
            gcongr; exact le_max_left _ _
  · -- Bad or empty block: `a < m / 2`, use diameter bound + `a ≤ 4^(p - 1) * |a - m|^p` + Jensen.
    push Not at hge
    have hmass : ∫ x in box c r, s x = a * r ^ d := by
      dsimp only [a]; exact (div_mul_cancel₀ _ hrd.ne').symm
    have hbox_s_univ : boxDensity c r s Set.univ = ENNReal.ofReal (a * r ^ d) := by
      unfold boxDensity
      rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
      have hae : 0 ≤ᵐ[(volume : Measure (Vec d)).restrict (box c r)] s := by
        filter_upwards [ae_restrict_mem (box_measurable c r)] with x hx; exact hs_nn x hx
      rw [← ofReal_integral_eq_lintegral_ofReal hs_int hae, hmass]
    have hbox_a_univ : boxDensity c r (fun _ => a) Set.univ = ENNReal.ofReal (a * r ^ d) := by
      unfold boxDensity
      rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
        setLIntegral_const, box_volume, ← ENNReal.ofReal_pow hr.le,
        ← ENNReal.ofReal_mul ha_nn]
    have : IsFiniteMeasure (boxDensity c r s) :=
      ⟨by rw [hbox_s_univ]; exact ENNReal.ofReal_lt_top⟩
    have : IsFiniteMeasure (boxDensity c r (fun _ => a)) :=
      ⟨by rw [hbox_a_univ]; exact ENNReal.ofReal_lt_top⟩
    have hs_ae : ∀ᵐ x ∂(boxDensity c r s), x ∈ box c r := by
      rw [ae_iff]
      change boxDensity c r s (box c r)ᶜ = 0
      unfold boxDensity
      rw [withDensity_apply _ (box_measurable c r).compl,
        Measure.restrict_restrict (box_measurable c r).compl,
        Set.compl_inter_self, setLIntegral_empty]
    have ha_ae : ∀ᵐ x ∂(boxDensity c r (fun _ => a)), x ∈ box c r := by
      rw [ae_iff]
      change boxDensity c r (fun _ => a) (box c r)ᶜ = 0
      unfold boxDensity
      rw [withDensity_apply _ (box_measurable c r).compl,
        Measure.restrict_restrict (box_measurable c r).compl,
        Set.compl_inter_self, setLIntegral_empty]
    have hdiam := transportCost_le_subplan (π := (0 : Measure (Vec d × Vec d)))
      (μ := boxDensity c r s) (ν := boxDensity c r (fun _ => a))
      (S := box c r) (D := Real.sqrt d * r) (p := p) (dist := euclid)
      (hbox_s_univ.trans hbox_a_univ.symm)
      (by rw [Measure.fst_zero]; exact Measure.zero_le _)
      (by rw [Measure.snd_zero]; exact Measure.zero_le _)
      euclid_nonneg_pair hp_pos.le
      (euclid_continuous_pair.rpow_const fun _ => Or.inr hp_pos.le).measurable
      (box_measurable c r) hs_ae ha_ae
      (fun x hx y hy => box_diameter c hr.le x hx y hy)
    have htot_real : (boxDensity c r s Set.univ).toReal = a * r ^ d := by
      rw [hbox_s_univ, ENNReal.toReal_ofReal (mul_nonneg ha_nn hrd.le)]
    simp [htot_real] at hdiam
    have hma_ge : (1 : ℝ) / 4 ≤ |a - m| := by
      rw [abs_sub_comm, abs_of_pos (by linarith : 0 < m - a)]
      linarith
    have ha_le_abs : a ≤ |a - m| := by
      rw [abs_sub_comm, abs_of_pos (by linarith : 0 < m - a)]
      linarith
    have ha_le_pow : a ≤ 4 ^ (p - 1) * |a - m| ^ p := by
      have h1 : ((1 : ℝ) / 4) ^ (p - 1) ≤ |a - m| ^ (p - 1) :=
        Real.rpow_le_rpow (by norm_num) hma_ge (by linarith)
      have hmul := mul_le_mul_of_nonneg_right h1 (abs_nonneg (a - m))
      have hcomb : |a - m| ^ (p - 1) * |a - m| = |a - m| ^ p := by
        rw [← Real.rpow_add_one (by linarith : |a - m| ≠ 0) (p - 1)]
        congr 1; ring
      rw [hcomb] at hmul
      have hinv : (4 : ℝ) ^ (p - 1) * ((1 : ℝ) / 4) ^ (p - 1) = 1 := by
        rw [← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 4) (by norm_num : (0 : ℝ) ≤ 1 / 4)]
        norm_num
      have h2 := mul_le_mul_of_nonneg_left hmul (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 4) (p - 1))
      rw [← mul_assoc, hinv, one_mul] at h2
      exact ha_le_abs.trans h2
    have hJ := box_average_sub_rpow_le hr hp hs_int hLp
    have har_le : a * r ^ d ≤ 4 ^ (p - 1) * ∫ x in box c r, |s x - m| ^ p := by
      calc
        a * r ^ d ≤ (4 ^ (p - 1) * |a - m| ^ p) * r ^ d :=
          mul_le_mul_of_nonneg_right ha_le_pow hrd.le
        _ = 4 ^ (p - 1) * (r ^ d * |a - m| ^ p) := by ring
        _ ≤ 4 ^ (p - 1) * ∫ x in box c r, |s x - m| ^ p :=
          mul_le_mul_of_nonneg_left hJ (Real.rpow_nonneg (by norm_num) _)
    calc
      transportCost p euclid (boxDensity c r s) (boxDensity c r (fun _ => a))
          ≤ (Real.sqrt d * r) ^ p * (a * r ^ d) := by simpa using hdiam
      _ ≤ (Real.sqrt d * r) ^ p * (4 ^ (p - 1) * ∫ x in box c r, |s x - m| ^ p) :=
            mul_le_mul_of_nonneg_left har_le
              (Real.rpow_nonneg (mul_nonneg (Real.sqrt_nonneg d) hr.le) p)
      _ = ((Real.sqrt d) ^ p * 4 ^ (p - 1)) * r ^ p * ∫ x in box c r, |s x - m| ^ p := by
            rw [Real.mul_rpow (Real.sqrt_nonneg d) hr.le]; ring
      _ ≤ twoScaleLocalConst d p * r ^ p * ∫ x in box c r, |s x - m| ^ p := by
            gcongr; exact le_max_right _ _

/-- Explicit dimensional-power constant in Eq. (2) of the auxiliary estimates §3. -/
def twoScaleConst (d : ℕ) (p : ℝ) : ℝ :=
  2 ^ (p - 1) * max (twoScaleLocalConst d p) ((d : ℝ) ^ p * 2 ^ (3 * p - 2))

lemma twoScaleConst_nonneg (d : ℕ) (p : ℝ) : 0 ≤ twoScaleConst d p :=
  mul_nonneg (Real.rpow_nonneg (by norm_num) _)
    (le_trans (twoScaleLocalConst_nonneg d p) (le_max_left _ _))

/-- Deterministic two-scale source correction (the auxiliary estimates §3, Eq. (2)):
for every `d : ℕ`, `R > 0`, `k ≥ 1`, `1 ≤ p`, and nonnegative measurable `s` on `box 0 R`
with spatial mean `m = (∫_{box 0 R} s) / R^d ≥ 1/2`,
```
uniformCost p euclid (box 0 R) (boxDensity 0 R s) / R ^ d
  ≤ twoScaleConst d p *
      ((R / k) ^ p * ((∫ x in box 0 R, |s x - m| ^ p) / R ^ d) +
       R ^ p * ((∫ x in box 0 R, |blockAvg R k s x - m| ^ p) / R ^ d)).
``` -/
theorem uniformCost_twoScale_repair {d : ℕ} {R p : ℝ} {k : ℕ}
    (hR : 0 < R) (hk : 0 < k) (hp : 1 ≤ p)
    {s : Vec d → ℝ} (hs : Measurable s)
    (hs_nn : ∀ x ∈ box (0 : Vec d) R, 0 ≤ s x)
    (hs_int : IntegrableOn s (box (0 : Vec d) R))
    (hLp : IntegrableOn (fun x => |s x - (∫ y in box (0 : Vec d) R, s y) / R ^ d| ^ p)
      (box (0 : Vec d) R))
    (hm : 1 / 2 ≤ (∫ y in box (0 : Vec d) R, s y) / R ^ d) :
    let m : ℝ := (∫ y in box (0 : Vec d) R, s y) / R ^ d
    uniformCost p euclid (box (0 : Vec d) R) (boxDensity (0 : Vec d) R s) / R ^ d ≤
      twoScaleConst d p *
        ((R / (k : ℝ)) ^ p * ((∫ x in box (0 : Vec d) R, |s x - m| ^ p) / R ^ d) +
         R ^ p * ((∫ x in box (0 : Vec d) R, |blockAvg R k s x - m| ^ p) / R ^ d)) := by
  intro m
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hm_pos : 0 < m := by linarith
  have hRd : 0 < R ^ d := pow_pos hR d
  have hkR : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hr : 0 < R / (k : ℝ) := div_pos hR hkR
  have hrd : 0 < (R / (k : ℝ)) ^ d := pow_pos hr d
  let Pks : Vec d → ℝ := blockAvg R k s
  have hPks_meas : Measurable Pks := measurable_blockAvg R k s
  have hPks_nn : ∀ x ∈ box (0 : Vec d) R, 0 ≤ Pks x := fun x _ => blockAvg_nonneg hR hk hs_nn x
  have hPks_int : IntegrableOn Pks (box (0 : Vec d) R) := blockAvg_integrableOn hR hk s
  -- Step 1: Local repair from `boxDensity 0 R s` to `boxDensity 0 R Pks` by summing subcubes.
  have hloc : transportCost p euclid (boxDensity (0 : Vec d) R s) (boxDensity (0 : Vec d) R Pks) ≤
      twoScaleLocalConst d p * (R / (k : ℝ)) ^ p * ∫ x in box (0 : Vec d) R, |s x - m| ^ p := by
    let μi : (Fin d → Fin k) → Measure (Vec d) :=
      fun i => boxDensity (subCubeCorner R k i) (R / (k : ℝ)) s
    let νi : (Fin d → Fin k) → Measure (Vec d) :=
      fun i => boxDensity (subCubeCorner R k i) (R / (k : ℝ)) (fun _ => subCubeAvg R k s i)
    have hμ_sum : boxDensity (0 : Vec d) R s = ∑ i : Fin d → Fin k, μi i :=
      boxDensity_eq_sum_subCube hR hk s
    have hν_sum : boxDensity (0 : Vec d) R Pks = ∑ i : Fin d → Fin k, νi i := by
      rw [boxDensity_eq_sum_subCube hR hk Pks]
      refine Finset.sum_congr rfl fun i _ => ?_
      unfold boxDensity νi
      refine withDensity_congr_ae ?_
      filter_upwards [ae_restrict_mem (subCube_measurable R k i)] with x hx
      dsimp only [Pks]
      rw [blockAvg_eq_on_subCube hR hk s hx]
    have hμ_univ : ∀ i, μi i Set.univ = ENNReal.ofReal (subCubeAvg R k s i * (R / (k : ℝ)) ^ d) := by
      intro i
      unfold μi boxDensity
      rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
      have hae : 0 ≤ᵐ[(volume : Measure (Vec d)).restrict (subCube R k i)] s := by
        filter_upwards [ae_restrict_mem (subCube_measurable R k i)] with x hx
        exact hs_nn x (subCube_subset_box hR hk i hx)
      change (∫⁻ a in subCube R k i, ENNReal.ofReal (s a)) = _
      rw [← ofReal_integral_eq_lintegral_ofReal (hs_int.mono_set (subCube_subset_box hR hk i)) hae,
        subCubeAvg, div_mul_cancel₀ _ hrd.ne']
    have hν_univ : ∀ i, νi i Set.univ = ENNReal.ofReal (subCubeAvg R k s i * (R / (k : ℝ)) ^ d) := by
      intro i
      have hai_nn : 0 ≤ subCubeAvg R k s i :=
        div_nonneg (setIntegral_nonneg (subCube_measurable R k i) fun x hx =>
          hs_nn x (subCube_subset_box hR hk i hx)) hrd.le
      unfold νi boxDensity
      rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, setLIntegral_const,
        box_volume, ← ENNReal.ofReal_pow hr.le, ← ENNReal.ofReal_mul hai_nn]
    have hμ_fin : ∀ i, IsFiniteMeasure (μi i) := fun i =>
      ⟨by rw [hμ_univ i]; exact ENNReal.ofReal_lt_top⟩
    have hν_fin : ∀ i, IsFiniteMeasure (νi i) := fun i =>
      ⟨by rw [hν_univ i]; exact ENNReal.ofReal_lt_top⟩
    have hbox_sub_closed : box (0 : Vec d) R ⊆ closedCube d R := fun x hx j _ =>
      ⟨by simpa using (mem_box.mp hx j).1, by simpa using (mem_box.mp hx j).2.le⟩
    have hμK : ∀ i, ∀ᵐ x ∂(μi i), x ∈ closedCube d R := fun i => by
      have hae : ∀ᵐ x ∂(μi i), x ∈ subCube R k i := by
        rw [ae_iff]
        change μi i (subCube R k i)ᶜ = 0
        unfold μi boxDensity subCube
        rw [withDensity_apply _ (box_measurable _ _).compl,
          Measure.restrict_restrict (box_measurable _ _).compl,
          Set.compl_inter_self, setLIntegral_empty]
      filter_upwards [hae] with x hx
      exact hbox_sub_closed (subCube_subset_box hR hk i hx)
    have hνK : ∀ i, ∀ᵐ x ∂(νi i), x ∈ closedCube d R := fun i => by
      have hae : ∀ᵐ x ∂(νi i), x ∈ subCube R k i := by
        rw [ae_iff]
        change νi i (subCube R k i)ᶜ = 0
        unfold νi boxDensity subCube
        rw [withDensity_apply _ (box_measurable _ _).compl,
          Measure.restrict_restrict (box_measurable _ _).compl,
          Set.compl_inter_self, setLIntegral_empty]
      filter_upwards [hae] with x hx
      exact hbox_sub_closed (subCube_subset_box hR hk i hx)
    rw [hμ_sum, hν_sum]
    have hsum := transportCost_finset_sum_le (K := closedCube d R) (p := p)
      (μ := μi) (ν := νi) (isCompact_closedCube d R) hp_pos hμK hνK
      (fun i => (hμ_univ i).trans (hν_univ i).symm)
    refine hsum.trans ?_
    calc
      ∑ i : Fin d → Fin k, transportCost p euclid (μi i) (νi i)
          ≤ ∑ i : Fin d → Fin k,
              twoScaleLocalConst d p * (R / (k : ℝ)) ^ p *
                ∫ x in subCube R k i, |s x - m| ^ p := by
            refine Finset.sum_le_sum fun i _ => ?_
            exact transportCost_subCube_local_repair hr hm hp hs
              (fun x hx => hs_nn x (subCube_subset_box hR hk i hx))
              (hs_int.mono_set (subCube_subset_box hR hk i))
              (hLp.mono_set (subCube_subset_box hR hk i))
      _ = twoScaleLocalConst d p * (R / (k : ℝ)) ^ p *
            ∑ i : Fin d → Fin k, ∫ x in subCube R k i, |s x - m| ^ p := by
            rw [← Finset.mul_sum]
      _ = twoScaleLocalConst d p * (R / (k : ℝ)) ^ p * ∫ x in box (0 : Vec d) R, |s x - m| ^ p := by
            rw [setIntegral_box_eq_sum_subCube hR hk hLp]
  -- Step 2: Global repair from `boxDensity 0 R Pks` to `boxDensity 0 R (fun _ => m)`.
  have hPks_Lp : IntegrableOn (fun x => |Pks x - m| ^ p) (box (0 : Vec d) R) := by
    let Mmax : ℝ := ∑ i : Fin d → Fin k, |subCubeAvg R k s i - m| ^ p
    have hmeas : Measurable (fun x => |Pks x - m| ^ p) :=
      ((Real.continuous_rpow_const hp_pos.le).comp
        (continuous_abs.comp (continuous_id.sub continuous_const))).measurable.comp hPks_meas
    refine (integrableOn_const (C := Mmax) (box_volume_finite 0 R)).mono_nonneg
      hmeas.aestronglyMeasurable
      (Eventually.of_forall fun _ => Real.rpow_nonneg (abs_nonneg _) p) ?_
    filter_upwards [ae_restrict_mem (box_measurable 0 R)] with x hx
    rw [← subCube_iUnion_eq_box hR hk] at hx
    rcases Set.mem_iUnion.mp hx with ⟨i, hi⟩
    dsimp only [Pks]
    rw [blockAvg_eq_on_subCube hR hk s hi]
    exact Finset.single_le_sum (f := fun j => |subCubeAvg R k s j - m| ^ p)
      (fun _ _ => Real.rpow_nonneg (abs_nonneg _) p) (Finset.mem_univ i)
  have hPks_mass : ∫ x in box (0 : Vec d) R, Pks x = m * R ^ d := by
    rw [blockAvg_integral_eq hR hk hs_int]
    dsimp only [m]
    exact (div_mul_cancel₀ _ hRd.ne').symm
  have hglob_raw := uniformCost_boxDensity_repair hR hm_pos hp hPks_meas hPks_nn hPks_int hPks_Lp
    hPks_mass
  have hPks_rest : (boxDensity (0 : Vec d) R Pks).restrict (box (0 : Vec d) R) =
      boxDensity (0 : Vec d) R Pks := by
    unfold boxDensity
    rw [restrict_withDensity (box_measurable 0 R), Measure.restrict_restrict_of_subset le_rfl]
  have hPks_box_mass : boxDensity (0 : Vec d) R Pks (box (0 : Vec d) R) =
      ENNReal.ofReal (m * R ^ d) := by
    unfold boxDensity
    rw [withDensity_apply _ (box_measurable 0 R), Measure.restrict_restrict_of_subset le_rfl]
    have hae : 0 ≤ᵐ[(volume : Measure (Vec d)).restrict (box (0 : Vec d) R)] Pks := by
      filter_upwards [ae_restrict_mem (box_measurable 0 R)] with x hx; exact hPks_nn x hx
    rw [← ofReal_integral_eq_lintegral_ofReal hPks_int hae, hPks_mass]
  have hPks_target :
      (boxDensity (0 : Vec d) R Pks (box (0 : Vec d) R) / volume (box (0 : Vec d) R)) •
          volume.restrict (box (0 : Vec d) R) =
        boxDensity (0 : Vec d) R (fun _ => m) := by
    rw [hPks_box_mass, box_volume, ← ENNReal.ofReal_pow hR.le, ENNReal.ofReal_mul hm_pos.le,
      ENNReal.mul_div_cancel_right (ENNReal.ofReal_pos.mpr hRd).ne' ENNReal.ofReal_ne_top]
    unfold boxDensity
    rw [withDensity_const]
  rw [uniformCost_eq_transportCost, hPks_rest, hPks_target] at hglob_raw
  have hm_pow : m ^ (1 - p) ≤ 2 ^ (p - 1) := by
    have h1 : m ^ (1 - p) ≤ ((1 : ℝ) / 2) ^ (1 - p) :=
      Real.rpow_le_rpow_of_nonpos (by norm_num : (0 : ℝ) < 1 / 2) hm (by linarith)
    refine h1.trans_eq ?_
    have h2 : (1 : ℝ) / 2 = (2 : ℝ) ^ (-1 : ℝ) := by norm_num
    rw [h2, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    congr 1; ring
  have hglob : transportCost p euclid (boxDensity (0 : Vec d) R Pks)
        (boxDensity (0 : Vec d) R (fun _ => m)) ≤
      ((d : ℝ) ^ p * 2 ^ (3 * p - 2)) * R ^ p * ∫ x in box (0 : Vec d) R, |Pks x - m| ^ p := by
    have h2comb : (2 : ℝ) ^ (2 * p - 1) * 2 ^ (p - 1) = 2 ^ (3 * p - 2) := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      congr 1; ring
    have hIp_nn : 0 ≤ ∫ x in box (0 : Vec d) R, |Pks x - m| ^ p :=
      setIntegral_nonneg (box_measurable 0 R) fun _ _ => Real.rpow_nonneg (abs_nonneg _) p
    calc
      transportCost p euclid (boxDensity (0 : Vec d) R Pks) (boxDensity (0 : Vec d) R (fun _ => m))
          ≤ (d : ℝ) ^ p * 2 ^ (2 * p - 1) * R ^ p * m ^ (1 - p) *
              ∫ x in box (0 : Vec d) R, |Pks x - m| ^ p := hglob_raw
      _ ≤ (d : ℝ) ^ p * 2 ^ (2 * p - 1) * R ^ p * 2 ^ (p - 1) *
              ∫ x in box (0 : Vec d) R, |Pks x - m| ^ p := by
            have h1 := mul_le_mul_of_nonneg_right hm_pow hIp_nn
            have h2 := mul_le_mul_of_nonneg_left h1
              (mul_nonneg (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg d) p)
                (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (2 * p - 1)))
                (Real.rpow_nonneg hR.le p))
            simpa only [mul_assoc] using h2
      _ = ((d : ℝ) ^ p * 2 ^ (3 * p - 2)) * R ^ p *
            ∫ x in box (0 : Vec d) R, |Pks x - m| ^ p := by
            rw [← h2comb]; ring
  -- Step 3: Combine local and global steps via `root_transportCost_triangle`.
  have hs_rest : (boxDensity (0 : Vec d) R s).restrict (box (0 : Vec d) R) =
      boxDensity (0 : Vec d) R s := by
    unfold boxDensity
    rw [restrict_withDensity (box_measurable 0 R), Measure.restrict_restrict_of_subset le_rfl]
  have hs_mass : ∫ x in box (0 : Vec d) R, s x = m * R ^ d := by
    dsimp only [m]; exact (div_mul_cancel₀ _ hRd.ne').symm
  have hs_univ : boxDensity (0 : Vec d) R s Set.univ = ENNReal.ofReal (m * R ^ d) := by
    unfold boxDensity
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    have hae : 0 ≤ᵐ[(volume : Measure (Vec d)).restrict (box (0 : Vec d) R)] s := by
      filter_upwards [ae_restrict_mem (box_measurable 0 R)] with x hx; exact hs_nn x hx
    rw [← ofReal_integral_eq_lintegral_ofReal hs_int hae, hs_mass]
  have hPks_univ : boxDensity (0 : Vec d) R Pks Set.univ = ENNReal.ofReal (m * R ^ d) := by
    unfold boxDensity
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    have hae : 0 ≤ᵐ[(volume : Measure (Vec d)).restrict (box (0 : Vec d) R)] Pks := by
      filter_upwards [ae_restrict_mem (box_measurable 0 R)] with x hx; exact hPks_nn x hx
    rw [← ofReal_integral_eq_lintegral_ofReal hPks_int hae, hPks_mass]
  have hm_univ : boxDensity (0 : Vec d) R (fun _ => m) Set.univ = ENNReal.ofReal (m * R ^ d) := by
    unfold boxDensity
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, setLIntegral_const,
      box_volume, ← ENNReal.ofReal_pow hR.le, ← ENNReal.ofReal_mul hm_pos.le]
  have hs_target :
      (boxDensity (0 : Vec d) R s (box (0 : Vec d) R) / volume (box (0 : Vec d) R)) •
          volume.restrict (box (0 : Vec d) R) =
        boxDensity (0 : Vec d) R (fun _ => m) := by
    have hbm : boxDensity (0 : Vec d) R s (box (0 : Vec d) R) = ENNReal.ofReal (m * R ^ d) := by
      rw [← Measure.restrict_apply_univ, hs_rest, hs_univ]
    rw [hbm, box_volume, ← ENNReal.ofReal_pow hR.le, ENNReal.ofReal_mul hm_pos.le,
      ENNReal.mul_div_cancel_right (ENNReal.ofReal_pos.mpr hRd).ne' ENNReal.ofReal_ne_top]
    unfold boxDensity
    rw [withDensity_const]
  have : IsFiniteMeasure (boxDensity (0 : Vec d) R s) :=
    ⟨by rw [hs_univ]; exact ENNReal.ofReal_lt_top⟩
  have : IsFiniteMeasure (boxDensity (0 : Vec d) R Pks) :=
    ⟨by rw [hPks_univ]; exact ENNReal.ofReal_lt_top⟩
  have : IsFiniteMeasure (boxDensity (0 : Vec d) R (fun _ => m)) :=
    ⟨by rw [hm_univ]; exact ENNReal.ofReal_lt_top⟩
  have hbox_sub_closed : box (0 : Vec d) R ⊆ closedCube d R := fun x hx j _ =>
    ⟨by simpa using (mem_box.mp hx j).1, by simpa using (mem_box.mp hx j).2.le⟩
  have hae_closed : ∀ f : Vec d → ℝ, ∀ᵐ x ∂(boxDensity (0 : Vec d) R f), x ∈ closedCube d R := by
    intro f
    have hae : ∀ᵐ x ∂(boxDensity (0 : Vec d) R f), x ∈ box (0 : Vec d) R := by
      rw [ae_iff]
      change boxDensity (0 : Vec d) R f (box (0 : Vec d) R)ᶜ = 0
      unfold boxDensity
      rw [withDensity_apply _ (box_measurable 0 R).compl,
        Measure.restrict_restrict (box_measurable 0 R).compl,
        Set.compl_inter_self, setLIntegral_empty]
    filter_upwards [hae] with x hx
    exact hbox_sub_closed hx
  let N : ℝ≥0 := ⟨(boxDensity (0 : Vec d) R s).real Set.univ, ENNReal.toReal_nonneg⟩
  have htri := root_transportCost_triangle (K := closedCube d R) (p := p) (dist := euclid)
    (μ := boxDensity (0 : Vec d) R s) (η := boxDensity (0 : Vec d) R Pks)
    (ν := boxDensity (0 : Vec d) R (fun _ => m)) (N := N)
    (isCompact_closedCube d R) hp_pos euclid_continuous_pair euclid_nonneg_pair
    euclid_triangle_pair (hae_closed s) (hae_closed Pks) (hae_closed (fun _ => m))
    (hs_univ.trans hPks_univ.symm) (hPks_univ.trans hm_univ.symm) le_rfl
  have hroot_eq : ∀ x : ℝ, root p x = x ^ p⁻¹ := fun x => by simp [root, max_eq_right hp]
  let c0 : ℝ := transportCost p euclid (boxDensity (0 : Vec d) R s)
    (boxDensity (0 : Vec d) R (fun _ => m))
  let c1 : ℝ := transportCost p euclid (boxDensity (0 : Vec d) R s)
    (boxDensity (0 : Vec d) R Pks)
  let c2 : ℝ := transportCost p euclid (boxDensity (0 : Vec d) R Pks)
    (boxDensity (0 : Vec d) R (fun _ => m))
  have hc0_nn : 0 ≤ c0 := transportCost_nonneg p euclid_nonneg_pair _ _
  have hc1_nn : 0 ≤ c1 := transportCost_nonneg p euclid_nonneg_pair _ _
  have hc2_nn : 0 ≤ c2 := transportCost_nonneg p euclid_nonneg_pair _ _
  have htri' : c0 ^ p⁻¹ ≤ c1 ^ p⁻¹ + c2 ^ p⁻¹ := by
    simpa only [hroot_eq, c0, c1, c2] using htri
  have hc0_le : c0 ≤ 2 ^ (p - 1) * (c1 + c2) := by
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hc0_nn p⁻¹) htri' hp_pos.le
    rw [Real.rpow_inv_rpow hc0_nn hp_pos.ne'] at hpow
    have hconv := add_rpow_le_two_rpow (Real.rpow_nonneg hc1_nn p⁻¹) (Real.rpow_nonneg hc2_nn p⁻¹) hp
    rw [Real.rpow_inv_rpow hc1_nn hp_pos.ne', Real.rpow_inv_rpow hc2_nn hp_pos.ne'] at hconv
    exact hpow.trans hconv
  have huni_eq : uniformCost p euclid (box (0 : Vec d) R) (boxDensity (0 : Vec d) R s) = c0 := by
    rw [uniformCost_eq_transportCost, hs_rest, hs_target]
  rw [huni_eq]
  have hIs_nn : 0 ≤ ∫ x in box (0 : Vec d) R, |s x - m| ^ p :=
    setIntegral_nonneg (box_measurable 0 R) fun _ _ => Real.rpow_nonneg (abs_nonneg _) p
  have hIp_nn : 0 ≤ ∫ x in box (0 : Vec d) R, |Pks x - m| ^ p :=
    setIntegral_nonneg (box_measurable 0 R) fun _ _ => Real.rpow_nonneg (abs_nonneg _) p
  let Cmax : ℝ := max (twoScaleLocalConst d p) ((d : ℝ) ^ p * 2 ^ (3 * p - 2))
  have hc1' : c1 ≤ Cmax * ((R / (k : ℝ)) ^ p * ∫ x in box (0 : Vec d) R, |s x - m| ^ p) := by
    have h1 : twoScaleLocalConst d p ≤ Cmax := le_max_left _ _
    have h2 : twoScaleLocalConst d p * (R / (k : ℝ)) ^ p *
        ∫ x in box (0 : Vec d) R, |s x - m| ^ p ≤
        Cmax * ((R / (k : ℝ)) ^ p * ∫ x in box (0 : Vec d) R, |s x - m| ^ p) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_right h1 (mul_nonneg (Real.rpow_nonneg hr.le p) hIs_nn)
    exact hloc.trans h2
  have hc2' : c2 ≤ Cmax * (R ^ p * ∫ x in box (0 : Vec d) R, |Pks x - m| ^ p) := by
    have h1 : (d : ℝ) ^ p * 2 ^ (3 * p - 2) ≤ Cmax := le_max_right _ _
    have h2 : ((d : ℝ) ^ p * 2 ^ (3 * p - 2)) * R ^ p *
        ∫ x in box (0 : Vec d) R, |Pks x - m| ^ p ≤
        Cmax * (R ^ p * ∫ x in box (0 : Vec d) R, |Pks x - m| ^ p) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_right h1 (mul_nonneg (Real.rpow_nonneg hR.le p) hIp_nn)
    exact hglob.trans h2
  have hcomb : c0 ≤ twoScaleConst d p *
      (((R / (k : ℝ)) ^ p * ∫ x in box (0 : Vec d) R, |s x - m| ^ p) +
       (R ^ p * ∫ x in box (0 : Vec d) R, |Pks x - m| ^ p)) := by
    calc
      c0 ≤ 2 ^ (p - 1) * (c1 + c2) := hc0_le
      _ ≤ 2 ^ (p - 1) *
            (Cmax * ((R / (k : ℝ)) ^ p * ∫ x in box (0 : Vec d) R, |s x - m| ^ p) +
             Cmax * (R ^ p * ∫ x in box (0 : Vec d) R, |Pks x - m| ^ p)) :=
            mul_le_mul_of_nonneg_left (add_le_add hc1' hc2') (Real.rpow_nonneg (by norm_num) _)
      _ = twoScaleConst d p *
            (((R / (k : ℝ)) ^ p * ∫ x in box (0 : Vec d) R, |s x - m| ^ p) +
             (R ^ p * ∫ x in box (0 : Vec d) R, |Pks x - m| ^ p)) := by
            unfold twoScaleConst; dsimp only [Cmax]; ring
  rw [div_le_iff₀ hRd]
  refine hcomb.trans_eq ?_
  dsimp only [Pks]
  field_simp [hRd.ne']

end

end SharpTorus
