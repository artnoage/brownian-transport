module

public import Torus.GreenSeparation
public import Torus.WeightedDyadic
public import Torus.Collar
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import Mathlib.MeasureTheory.Measure.Regular
public import Torus.Compat

@[expose] public section

namespace SharpTorus

open Filter MeasureTheory ProbabilityTheory OMA.S_arxiv_2307_10325
open scoped ENNReal NNReal BigOperators Topology

noncomputable section

/-! ### Section 1: Sup-norm vs `euclideanNorm` elementary inequalities -/

section NormComparisons

variable {d : ℕ}

/-- `euclideanNorm` is bounded by `√d` times the sup-norm. -/
lemma euclideanNorm_le_sqrt_mul_norm (x : Vec d) :
    euclideanNorm x ≤ Real.sqrt d * ‖x‖ := by
  have hsq : ∑ j : Fin d, (x j) ^ 2 ≤ (d : ℝ) * ‖x‖ ^ 2 := by
    calc
      ∑ j : Fin d, (x j) ^ 2 ≤ ∑ _j : Fin d, ‖x‖ ^ 2 := by
        refine Finset.sum_le_sum fun j _ => ?_
        have hj : |x j| ≤ ‖x‖ := by
          rw [← Real.norm_eq_abs]
          exact norm_le_pi_norm x j
        have := sq_le_sq.mpr (hj.trans (le_abs_self ‖x‖))
        simpa [sq_abs] using this
      _ = (d : ℝ) * ‖x‖ ^ 2 := by simp
  unfold euclideanNorm
  calc
    Real.sqrt (∑ j : Fin d, (x j) ^ 2)
        ≤ Real.sqrt ((d : ℝ) * ‖x‖ ^ 2) := Real.sqrt_le_sqrt hsq
    _ = Real.sqrt d * ‖x‖ := by
        rw [Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq (norm_nonneg x)]

/-- Triangle inequality for `euclideanNorm`. -/
lemma euclideanNorm_add_le (x y : Vec d) :
    euclideanNorm (x + y) ≤ euclideanNorm x + euclideanNorm y := by
  rw [norm_identification, norm_identification, norm_identification]
  have hadd : WithLp.toLp 2 (x + y) = WithLp.toLp 2 x + WithLp.toLp 2 y := by
    ext j; rfl
  rw [hadd]
  exact norm_add_le _ _

/-- Reverse triangle inequality for `euclideanNorm`. -/
lemma abs_euclideanNorm_sub_le (x y : Vec d) :
    |euclideanNorm x - euclideanNorm y| ≤ euclideanNorm (x - y) := by
  rw [norm_identification, norm_identification, norm_identification]
  have hsub : WithLp.toLp 2 (x - y) = WithLp.toLp 2 x - WithLp.toLp 2 y := by
    ext j; rfl
  rw [hsub]
  exact abs_norm_sub_norm_le _ _

/-- Reverse triangle inequality for the sup-norm bounded by `euclideanNorm`. -/
lemma abs_norm_sub_le_euclideanNorm (x y : Vec d) :
    |‖x‖ - ‖y‖| ≤ euclideanNorm (x - y) :=
  (abs_norm_sub_norm_le x y).trans (norm_le_euclideanNorm (x - y))

/-- Scalar homogeneity of `euclideanNorm` for any real scalar. -/
lemma euclideanNorm_smul_real (c : ℝ) (x : Vec d) :
    euclideanNorm (c • x) = |c| * euclideanNorm x := by
  rw [norm_identification, norm_identification]
  have hsm : WithLp.toLp 2 (c • x) = c • WithLp.toLp 2 x := by
    ext j; rfl
  rw [hsm, norm_smul, Real.norm_eq_abs]

/-- `euclideanNorm 0 = 0`. -/
@[simp] lemma euclideanNorm_zero_vec : euclideanNorm (0 : Vec d) = 0 := by
  simp [euclideanNorm]

/-- `euclideanNorm x = 0 ↔ x = 0`. -/
lemma euclideanNorm_eq_zero_iff (x : Vec d) : euclideanNorm x = 0 ↔ x = 0 := by
  constructor
  · intro hx
    have hle : ‖x‖ ≤ 0 := hx ▸ norm_le_euclideanNorm x
    exact norm_eq_zero.mp (le_antisymm hle (norm_nonneg x))
  · rintro rfl
    exact euclideanNorm_zero_vec

/-- Strict positivity of `euclideanNorm` on nonzero vectors. -/
lemma euclideanNorm_pos_iff (x : Vec d) : 0 < euclideanNorm x ↔ x ≠ 0 := by
  constructor
  · intro h h0
    rw [h0, euclideanNorm_zero_vec] at h
    exact lt_irrefl 0 h
  · intro hx
    exact lt_of_le_of_ne (euclideanNorm_nonneg x) (Ne.symm (mt (euclideanNorm_eq_zero_iff x).mp hx))

end NormComparisons

/-! ### Section 2: Radial bijection `cubeToBall` / `ballToCube` and bi-Lipschitz bounds -/

section RadialMap

variable {d : ℕ}

/-- Radial bi-Lipschitz homeomorphism mapping the open cube `(-L, L)^d` onto `openBallAt d L`. -/
def cubeToBall (x : Vec d) : Vec d :=
  if x = 0 then 0 else (‖x‖ / euclideanNorm x) • x

/-- Inverse radial bi-Lipschitz homeomorphism mapping `openBallAt d L` onto `(-L, L)^d`. -/
def ballToCube (y : Vec d) : Vec d :=
  if y = 0 then 0 else (euclideanNorm y / ‖y‖) • y

/-- Euclidean Lipschitz constant of `cubeToBall` (universal across all dimensions). -/
def cubeToBallLip : ℝ := 3

/-- Euclidean Lipschitz constant of `ballToCube`. -/
def ballToCubeLip (d : ℕ) : ℝ := (d : ℝ) + 2 * Real.sqrt d

/-- Sup-norm Lipschitz constant of `cubeToBall`. -/
def cubeToBallNormLip (d : ℕ) : ℝ := cubeToBallLip * Real.sqrt d

/-- Sup-norm Lipschitz constant of `ballToCube`. -/
def ballToCubeNormLip (d : ℕ) : ℝ := ballToCubeLip d * Real.sqrt d

@[simp] lemma cubeToBall_zero : cubeToBall (0 : Vec d) = 0 := by
  simp [cubeToBall]

@[simp] lemma ballToCube_zero : ballToCube (0 : Vec d) = 0 := by
  simp [ballToCube]

/-- `cubeToBall` converts the sup-norm into the Euclidean norm. -/
lemma euclideanNorm_cubeToBall (x : Vec d) : euclideanNorm (cubeToBall x) = ‖x‖ := by
  by_cases hx : x = 0
  · subst hx; simp
  · unfold cubeToBall
    rw [if_neg hx, euclideanNorm_smul_real]
    have he : 0 < euclideanNorm x := (euclideanNorm_pos_iff x).mpr hx
    have hnn : 0 ≤ ‖x‖ / euclideanNorm x := div_nonneg (norm_nonneg x) he.le
    rw [abs_of_nonneg hnn, div_mul_cancel₀ _ he.ne']

/-- `ballToCube` converts the Euclidean norm into the sup-norm. -/
lemma norm_ballToCube (y : Vec d) : ‖ballToCube y‖ = euclideanNorm y := by
  by_cases hy : y = 0
  · subst hy; simp
  · unfold ballToCube
    rw [if_neg hy, norm_smul, Real.norm_eq_abs]
    have hn : 0 < ‖y‖ := norm_pos_iff.mpr hy
    have hnn : 0 ≤ euclideanNorm y / ‖y‖ := div_nonneg (euclideanNorm_nonneg y) hn.le
    rw [abs_of_nonneg hnn, div_mul_cancel₀ _ hn.ne']

lemma cubeToBall_eq_zero_iff (x : Vec d) : cubeToBall x = 0 ↔ x = 0 := by
  rw [← euclideanNorm_eq_zero_iff, euclideanNorm_cubeToBall, norm_eq_zero]

lemma ballToCube_eq_zero_iff (y : Vec d) : ballToCube y = 0 ↔ y = 0 := by
  rw [← norm_eq_zero, norm_ballToCube, euclideanNorm_eq_zero_iff]

/-- Exact left inverse: `ballToCube (cubeToBall x) = x`. -/
@[simp] lemma ballToCube_cubeToBall (x : Vec d) : ballToCube (cubeToBall x) = x := by
  by_cases hx : x = 0
  · subst hx; simp
  · have hfx : cubeToBall x ≠ 0 := mt (cubeToBall_eq_zero_iff x).mp hx
    have hn : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have he : 0 < euclideanNorm x := (euclideanNorm_pos_iff x).mpr hx
    have hnorm_fx : ‖cubeToBall x‖ = (‖x‖ / euclideanNorm x) * ‖x‖ := by
      unfold cubeToBall
      rw [if_neg hx, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (div_nonneg hn.le he.le)]
    calc
      ballToCube (cubeToBall x)
          = (euclideanNorm (cubeToBall x) / ‖cubeToBall x‖) • cubeToBall x := by
              unfold ballToCube; rw [if_neg hfx]
      _ = (‖x‖ / ((‖x‖ / euclideanNorm x) * ‖x‖)) • ((‖x‖ / euclideanNorm x) • x) := by
              rw [euclideanNorm_cubeToBall, hnorm_fx]
              unfold cubeToBall; rw [if_neg hx]
      _ = ((‖x‖ / ((‖x‖ / euclideanNorm x) * ‖x‖)) * (‖x‖ / euclideanNorm x)) • x := by
              rw [smul_smul]
      _ = (1 : ℝ) • x := by
              congr 1
              field_simp [hn.ne', he.ne']
      _ = x := one_smul ℝ x

/-- Exact right inverse: `cubeToBall (ballToCube y) = y`. -/
@[simp] lemma cubeToBall_ballToCube (y : Vec d) : cubeToBall (ballToCube y) = y := by
  by_cases hy : y = 0
  · subst hy; simp
  · have hgy : ballToCube y ≠ 0 := mt (ballToCube_eq_zero_iff y).mp hy
    have hn : 0 < ‖y‖ := norm_pos_iff.mpr hy
    have he : 0 < euclideanNorm y := (euclideanNorm_pos_iff y).mpr hy
    have he_gy : euclideanNorm (ballToCube y) = (euclideanNorm y / ‖y‖) * euclideanNorm y := by
      unfold ballToCube
      rw [if_neg hy, euclideanNorm_smul_real,
        abs_of_nonneg (div_nonneg he.le hn.le)]
    calc
      cubeToBall (ballToCube y)
          = (‖ballToCube y‖ / euclideanNorm (ballToCube y)) • ballToCube y := by
              unfold cubeToBall; rw [if_neg hgy]
      _ = (euclideanNorm y / ((euclideanNorm y / ‖y‖) * euclideanNorm y)) •
            ((euclideanNorm y / ‖y‖) • y) := by
              rw [norm_ballToCube, he_gy]
              unfold ballToCube; rw [if_neg hy]
      _ = ((euclideanNorm y / ((euclideanNorm y / ‖y‖) * euclideanNorm y)) *
            (euclideanNorm y / ‖y‖)) • y := by
              rw [smul_smul]
      _ = (1 : ℝ) • y := by
              congr 1
              field_simp [hn.ne', he.ne']
      _ = y := one_smul ℝ y

/-- Helper for `euclideanNorm_cubeToBall_sub_le` assuming `euclideanNorm y ≤ euclideanNorm x`. -/
private lemma euclideanNorm_cubeToBall_sub_le_of_le {x y : Vec d}
    (hx : x ≠ 0) (hy : y ≠ 0) (hxy : euclideanNorm y ≤ euclideanNorm x) :
    euclideanNorm (cubeToBall x - cubeToBall y) ≤ 3 * euclideanNorm (x - y) := by
  have hex : 0 < euclideanNorm x := (euclideanNorm_pos_iff x).mpr hx
  have hey : 0 < euclideanNorm y := (euclideanNorm_pos_iff y).mpr hy
  set α : ℝ := ‖x‖ / euclideanNorm x
  set β : ℝ := ‖y‖ / euclideanNorm y
  have hα_nn : 0 ≤ α := div_nonneg (norm_nonneg x) hex.le
  have hα_le1 : α ≤ 1 := (div_le_one hex).mpr (norm_le_euclideanNorm x)
  have hdecomp : cubeToBall x - cubeToBall y = α • (x - y) + (α - β) • y := by
    unfold cubeToBall
    rw [if_neg hx, if_neg hy]
    ext j
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, α, β]
    ring
  have hterm1 : euclideanNorm (α • (x - y)) ≤ euclideanNorm (x - y) := by
    rw [euclideanNorm_smul_real, abs_of_nonneg hα_nn]
    exact mul_le_of_le_one_left (euclideanNorm_nonneg _) hα_le1
  have hratio_id : (α - β) * euclideanNorm y =
      ((‖x‖ - ‖y‖) * euclideanNorm y + ‖y‖ * (euclideanNorm y - euclideanNorm x)) /
        euclideanNorm x := by
    dsimp only [α, β]
    field_simp [hex.ne', hey.ne']
    ring
  have hterm2 : euclideanNorm ((α - β) • y) ≤ 2 * euclideanNorm (x - y) := by
    rw [euclideanNorm_smul_real, ← abs_of_nonneg hey.le, ← abs_mul, hratio_id,
      abs_div, abs_of_pos hex, div_le_iff₀ hex]
    have hny_le : ‖y‖ ≤ euclideanNorm x := (norm_le_euclideanNorm y).trans hxy
    have h1 : |‖x‖ - ‖y‖| * euclideanNorm y ≤ euclideanNorm (x - y) * euclideanNorm x :=
      mul_le_mul (abs_norm_sub_le_euclideanNorm x y) hxy hey.le (euclideanNorm_nonneg _)
    have h2 : ‖y‖ * |euclideanNorm y - euclideanNorm x| ≤
        euclideanNorm x * euclideanNorm (x - y) := by
      have hab : |euclideanNorm y - euclideanNorm x| ≤ euclideanNorm (x - y) := by
        rw [abs_sub_comm]
        exact abs_euclideanNorm_sub_le x y
      exact mul_le_mul hny_le hab (abs_nonneg _) hex.le
    calc
      |(‖x‖ - ‖y‖) * euclideanNorm y + ‖y‖ * (euclideanNorm y - euclideanNorm x)|
          ≤ |(‖x‖ - ‖y‖) * euclideanNorm y| + |‖y‖ * (euclideanNorm y - euclideanNorm x)| :=
            abs_add_le _ _
      _ = |‖x‖ - ‖y‖| * euclideanNorm y + ‖y‖ * |euclideanNorm y - euclideanNorm x| := by
            rw [abs_mul, abs_mul, abs_of_pos hey, abs_of_nonneg (norm_nonneg y)]
      _ ≤ euclideanNorm (x - y) * euclideanNorm x + euclideanNorm x * euclideanNorm (x - y) :=
            add_le_add h1 h2
      _ = 2 * euclideanNorm (x - y) * euclideanNorm x := by ring
  calc
    euclideanNorm (cubeToBall x - cubeToBall y)
        = euclideanNorm (α • (x - y) + (α - β) • y) := by rw [hdecomp]
    _ ≤ euclideanNorm (α • (x - y)) + euclideanNorm ((α - β) • y) :=
          euclideanNorm_add_le _ _
    _ ≤ euclideanNorm (x - y) + 2 * euclideanNorm (x - y) := add_le_add hterm1 hterm2
    _ = 3 * euclideanNorm (x - y) := by ring

/-- `cubeToBall` is `3`-Lipschitz for the Euclidean metric in every dimension `d`. -/
theorem euclideanNorm_cubeToBall_sub_le (x y : Vec d) :
    euclideanNorm (cubeToBall x - cubeToBall y) ≤ cubeToBallLip * euclideanNorm (x - y) := by
  unfold cubeToBallLip
  by_cases hx : x = 0
  · subst hx
    rw [cubeToBall_zero, zero_sub, zero_sub, euclideanNorm_neg, euclideanNorm_neg,
      euclideanNorm_cubeToBall]
    have h1 := norm_le_euclideanNorm y
    have h2 := euclideanNorm_nonneg y
    linarith
  · by_cases hy : y = 0
    · subst hy
      rw [cubeToBall_zero, sub_zero, sub_zero, euclideanNorm_cubeToBall]
      have h1 := norm_le_euclideanNorm x
      have h2 := euclideanNorm_nonneg x
      linarith
    · rcases le_total (euclideanNorm y) (euclideanNorm x) with hxy | hyx
      · exact euclideanNorm_cubeToBall_sub_le_of_le hx hy hxy
      · have hswap := euclideanNorm_cubeToBall_sub_le_of_le hy hx hyx
        have h1 : cubeToBall x - cubeToBall y = -(cubeToBall y - cubeToBall x) := by abel
        have h2 : x - y = -(y - x) := by abel
        rw [h1, h2, euclideanNorm_neg, euclideanNorm_neg]
        exact hswap

/-- Helper for `euclideanNorm_ballToCube_sub_le` assuming `‖y‖ ≤ ‖x‖`. -/
private lemma euclideanNorm_ballToCube_sub_le_of_le {x y : Vec d}
    (hx : x ≠ 0) (hy : y ≠ 0) (hxy : ‖y‖ ≤ ‖x‖) :
    euclideanNorm (ballToCube x - ballToCube y) ≤
      ballToCubeLip d * euclideanNorm (x - y) := by
  have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hny : 0 < ‖y‖ := norm_pos_iff.mpr hy
  set γ : ℝ := euclideanNorm x / ‖x‖
  set δ : ℝ := euclideanNorm y / ‖y‖
  have hγ_nn : 0 ≤ γ := div_nonneg (euclideanNorm_nonneg x) hnx.le
  have hγ_le : γ ≤ Real.sqrt d := (div_le_iff₀ hnx).mpr (euclideanNorm_le_sqrt_mul_norm x)
  have hdecomp : ballToCube x - ballToCube y = γ • (x - y) + (γ - δ) • y := by
    unfold ballToCube
    rw [if_neg hx, if_neg hy]
    ext j
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, γ, δ]
    ring
  have hterm1 : euclideanNorm (γ • (x - y)) ≤ Real.sqrt d * euclideanNorm (x - y) := by
    rw [euclideanNorm_smul_real, abs_of_nonneg hγ_nn]
    exact mul_le_mul_of_nonneg_right hγ_le (euclideanNorm_nonneg _)
  have hratio_id : (γ - δ) * ‖y‖ =
      ((euclideanNorm x - euclideanNorm y) * ‖y‖ + euclideanNorm y * (‖y‖ - ‖x‖)) / ‖x‖ := by
    dsimp only [γ, δ]
    field_simp [hnx.ne', hny.ne']
    ring
  have hcore : |γ - δ| * ‖y‖ ≤ (1 + Real.sqrt d) * euclideanNorm (x - y) := by
    rw [← abs_of_pos hny, ← abs_mul, hratio_id, abs_div, abs_of_pos hnx, div_le_iff₀ hnx]
    have hey_le : euclideanNorm y ≤ Real.sqrt d * ‖x‖ :=
      (euclideanNorm_le_sqrt_mul_norm y).trans
        (mul_le_mul_of_nonneg_left hxy (Real.sqrt_nonneg _))
    have h1 : |euclideanNorm x - euclideanNorm y| * ‖y‖ ≤
        euclideanNorm (x - y) * ‖x‖ :=
      mul_le_mul (abs_euclideanNorm_sub_le x y) hxy hny.le (euclideanNorm_nonneg _)
    have h2 : euclideanNorm y * |‖y‖ - ‖x‖| ≤
        (Real.sqrt d * ‖x‖) * euclideanNorm (x - y) := by
      have hab : |‖y‖ - ‖x‖| ≤ euclideanNorm (x - y) := by
        rw [abs_sub_comm]
        exact abs_norm_sub_le_euclideanNorm x y
      exact mul_le_mul hey_le hab (abs_nonneg _) (by positivity)
    calc
      |(euclideanNorm x - euclideanNorm y) * ‖y‖ + euclideanNorm y * (‖y‖ - ‖x‖)|
          ≤ |(euclideanNorm x - euclideanNorm y) * ‖y‖| + |euclideanNorm y * (‖y‖ - ‖x‖)| :=
            abs_add_le _ _
      _ = |euclideanNorm x - euclideanNorm y| * ‖y‖ + euclideanNorm y * |‖y‖ - ‖x‖| := by
            rw [abs_mul, abs_mul, abs_of_pos hny, abs_of_nonneg (euclideanNorm_nonneg y)]
      _ ≤ euclideanNorm (x - y) * ‖x‖ + (Real.sqrt d * ‖x‖) * euclideanNorm (x - y) :=
            add_le_add h1 h2
      _ = (1 + Real.sqrt d) * euclideanNorm (x - y) * ‖x‖ := by ring
  have hterm2 : euclideanNorm ((γ - δ) • y) ≤
      (Real.sqrt d + (d : ℝ)) * euclideanNorm (x - y) := by
    rw [euclideanNorm_smul_real]
    calc
      |γ - δ| * euclideanNorm y
          ≤ |γ - δ| * (Real.sqrt d * ‖y‖) :=
            mul_le_mul_of_nonneg_left (euclideanNorm_le_sqrt_mul_norm y) (abs_nonneg _)
      _ = Real.sqrt d * (|γ - δ| * ‖y‖) := by ring
      _ ≤ Real.sqrt d * ((1 + Real.sqrt d) * euclideanNorm (x - y)) :=
            mul_le_mul_of_nonneg_left hcore (Real.sqrt_nonneg _)
      _ = (Real.sqrt d + Real.sqrt d * Real.sqrt d) * euclideanNorm (x - y) := by ring
      _ = (Real.sqrt d + (d : ℝ)) * euclideanNorm (x - y) := by
            rw [Real.mul_self_sqrt (Nat.cast_nonneg d)]
  unfold ballToCubeLip
  calc
    euclideanNorm (ballToCube x - ballToCube y)
        = euclideanNorm (γ • (x - y) + (γ - δ) • y) := by rw [hdecomp]
    _ ≤ euclideanNorm (γ • (x - y)) + euclideanNorm ((γ - δ) • y) :=
          euclideanNorm_add_le _ _
    _ ≤ Real.sqrt d * euclideanNorm (x - y) + (Real.sqrt d + (d : ℝ)) * euclideanNorm (x - y) :=
          add_le_add hterm1 hterm2
    _ = ((d : ℝ) + 2 * Real.sqrt d) * euclideanNorm (x - y) := by ring

/-- `ballToCube` is `(d + 2 * √d)`-Lipschitz for the Euclidean metric. -/
theorem euclideanNorm_ballToCube_sub_le (x y : Vec d) :
    euclideanNorm (ballToCube x - ballToCube y) ≤ ballToCubeLip d * euclideanNorm (x - y) := by
  by_cases hx : x = 0
  · subst hx
    rw [ballToCube_zero, zero_sub, zero_sub, euclideanNorm_neg, euclideanNorm_neg]
    by_cases hy : y = 0
    · subst hy; simp
    · unfold ballToCube ballToCubeLip
      rw [if_neg hy, euclideanNorm_smul_real]
      have hny : 0 < ‖y‖ := norm_pos_iff.mpr hy
      have hratio : euclideanNorm y / ‖y‖ ≤ Real.sqrt d :=
        (div_le_iff₀ hny).mpr (euclideanNorm_le_sqrt_mul_norm y)
      rw [abs_of_nonneg (div_nonneg (euclideanNorm_nonneg y) hny.le)]
      have hle : Real.sqrt d ≤ (d : ℝ) + 2 * Real.sqrt d := by
        have h1 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
        have h2 : 0 ≤ Real.sqrt d := Real.sqrt_nonneg d
        linarith
      exact mul_le_mul_of_nonneg_right (hratio.trans hle) (euclideanNorm_nonneg y)
  · by_cases hy : y = 0
    · subst hy
      rw [ballToCube_zero, sub_zero, sub_zero]
      unfold ballToCube ballToCubeLip
      rw [if_neg hx, euclideanNorm_smul_real]
      have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx
      have hratio : euclideanNorm x / ‖x‖ ≤ Real.sqrt d :=
        (div_le_iff₀ hnx).mpr (euclideanNorm_le_sqrt_mul_norm x)
      rw [abs_of_nonneg (div_nonneg (euclideanNorm_nonneg x) hnx.le)]
      have hle : Real.sqrt d ≤ (d : ℝ) + 2 * Real.sqrt d := by
        have h1 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
        have h2 : 0 ≤ Real.sqrt d := Real.sqrt_nonneg d
        linarith
      exact mul_le_mul_of_nonneg_right (hratio.trans hle) (euclideanNorm_nonneg x)
    · rcases le_total ‖y‖ ‖x‖ with hxy | hyx
      · exact euclideanNorm_ballToCube_sub_le_of_le hx hy hxy
      · have hswap := euclideanNorm_ballToCube_sub_le_of_le hy hx hyx
        have h1 : ballToCube x - ballToCube y = -(ballToCube y - ballToCube x) := by abel
        have h2 : x - y = -(y - x) := by abel
        rw [h1, h2, euclideanNorm_neg, euclideanNorm_neg]
        exact hswap

/-- Sup-norm Lipschitz bound for `cubeToBall`. -/
lemma norm_cubeToBall_sub_le (x y : Vec d) :
    ‖cubeToBall x - cubeToBall y‖ ≤ cubeToBallNormLip d * ‖x - y‖ := by
  unfold cubeToBallNormLip cubeToBallLip
  calc
    ‖cubeToBall x - cubeToBall y‖
        ≤ euclideanNorm (cubeToBall x - cubeToBall y) := norm_le_euclideanNorm _
    _ ≤ 3 * euclideanNorm (x - y) := euclideanNorm_cubeToBall_sub_le x y
    _ ≤ 3 * (Real.sqrt d * ‖x - y‖) :=
          mul_le_mul_of_nonneg_left (euclideanNorm_le_sqrt_mul_norm (x - y)) (by norm_num)
    _ = 3 * Real.sqrt d * ‖x - y‖ := by ring

/-- Sup-norm Lipschitz bound for `ballToCube`. -/
lemma norm_ballToCube_sub_le (x y : Vec d) :
    ‖ballToCube x - ballToCube y‖ ≤ ballToCubeNormLip d * ‖x - y‖ := by
  unfold ballToCubeNormLip
  have hlip_nn : 0 ≤ ballToCubeLip d := by
    unfold ballToCubeLip; positivity
  calc
    ‖ballToCube x - ballToCube y‖
        ≤ euclideanNorm (ballToCube x - ballToCube y) := norm_le_euclideanNorm _
    _ ≤ ballToCubeLip d * euclideanNorm (x - y) := euclideanNorm_ballToCube_sub_le x y
    _ ≤ ballToCubeLip d * (Real.sqrt d * ‖x - y‖) :=
          mul_le_mul_of_nonneg_left (euclideanNorm_le_sqrt_mul_norm (x - y)) hlip_nn
    _ = ballToCubeLip d * Real.sqrt d * ‖x - y‖ := by ring

/-- Continuity of `cubeToBall`. -/
lemma continuous_cubeToBall : Continuous (cubeToBall (d := d)) := by
  have hK_nn : 0 ≤ cubeToBallNormLip d := by
    unfold cubeToBallNormLip cubeToBallLip; positivity
  have hlip : LipschitzWith (⟨cubeToBallNormLip d, hK_nn⟩ : ℝ≥0) (cubeToBall (d := d)) :=
    LipschitzWith.of_dist_le_mul fun x y => by
      change ‖cubeToBall x - cubeToBall y‖ ≤ cubeToBallNormLip d * ‖x - y‖
      exact norm_cubeToBall_sub_le x y
  exact hlip.continuous

/-- Continuity of `ballToCube`. -/
lemma continuous_ballToCube : Continuous (ballToCube (d := d)) := by
  have hK_nn : 0 ≤ ballToCubeNormLip d := by
    unfold ballToCubeNormLip ballToCubeLip; positivity
  have hlip : LipschitzWith (⟨ballToCubeNormLip d, hK_nn⟩ : ℝ≥0) (ballToCube (d := d)) :=
    LipschitzWith.of_dist_le_mul fun x y => by
      change ‖ballToCube x - ballToCube y‖ ≤ ballToCubeNormLip d * ‖x - y‖
      exact norm_ballToCube_sub_le x y
  exact hlip.continuous

/-- Measurable equivalence induced by `cubeToBall` and `ballToCube`. -/
def cubeBallEquiv (d : ℕ) : Vec d ≃ᵐ Vec d where
  toFun := cubeToBall
  invFun := ballToCube
  left_inv := ballToCube_cubeToBall
  right_inv := cubeToBall_ballToCube
  measurable_toFun := continuous_cubeToBall.measurable
  measurable_invFun := continuous_ballToCube.measurable

/-- Open centered cube `(-L, L)^d`. -/
def openCube (d : ℕ) (L : ℝ) : Set (Vec d) :=
  {x : Vec d | ‖x‖ < L}

/-- Half-open centered cube `[-L, L)^d = box (-L) (2 * L)`. -/
def cubeBox (d : ℕ) (L : ℝ) : Set (Vec d) :=
  box (fun _ : Fin d => -L) (2 * L)

lemma measurableSet_openCube (d : ℕ) (L : ℝ) : MeasurableSet (openCube d L) :=
  (isOpen_lt continuous_norm continuous_const).measurableSet

lemma measurableSet_cubeBox (d : ℕ) (L : ℝ) : MeasurableSet (cubeBox d L) :=
  box_measurable _ _

lemma cubeToBall_mem_openBallAt_iff (x : Vec d) (L : ℝ) :
    cubeToBall x ∈ openBallAt d L ↔ x ∈ openCube d L := by
  change euclideanNorm (cubeToBall x) < L ↔ ‖x‖ < L
  rw [euclideanNorm_cubeToBall]

lemma ballToCube_mem_openCube_iff (y : Vec d) (L : ℝ) :
    ballToCube y ∈ openCube d L ↔ y ∈ openBallAt d L := by
  change ‖ballToCube y‖ < L ↔ euclideanNorm y < L
  rw [norm_ballToCube]

lemma openCube_eq_pi_Ioo {L : ℝ} (hL : 0 < L) :
    openCube d L = Set.pi Set.univ (fun _ : Fin d => Set.Ioo (-L) L) := by
  ext x
  simp only [openCube, Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, forall_true_left,
    Set.mem_Ioo, pi_norm_lt_iff hL, Real.norm_eq_abs, abs_lt]

lemma openCube_subset_cubeBox {L : ℝ} (hL : 0 < L) :
    openCube d L ⊆ cubeBox d L := by
  intro x hx
  rw [openCube_eq_pi_Ioo hL] at hx
  refine mem_box.mpr fun j => ?_
  have hj := hx j (Set.mem_univ j)
  exact ⟨hj.1.le, by linarith [hj.2]⟩

lemma volume_openCube {L : ℝ} (hL : 0 < L) :
    volume (openCube d L) = (ENNReal.ofReal (2 * L)) ^ d := by
  rw [openCube_eq_pi_Ioo hL, Real.volume_pi_Ioo]
  have hsub : L - -L = 2 * L := by ring
  simp [hsub]

lemma volume_cubeBox (L : ℝ) :
    volume (cubeBox d L) = (ENNReal.ofReal (2 * L)) ^ d :=
  box_volume _ _

lemma volume_cubeBox_diff_openCube {L : ℝ} (hL : 0 < L) :
    volume (cubeBox d L \ openCube d L) = 0 := by
  have hfin : volume (openCube d L) ≠ ∞ := by
    rw [volume_openCube hL]
    finiteness
  rw [measure_sdiff (openCube_subset_cubeBox hL) (measurableSet_openCube d L).nullMeasurableSet hfin,
    volume_cubeBox, volume_openCube hL, tsub_self]

lemma openCube_ae_eq_cubeBox {L : ℝ} (hL : 0 < L) :
    (openCube d L : Set (Vec d)) =ᵐ[volume] cubeBox d L := by
  rw [ae_eq_set]
  refine ⟨?_, volume_cubeBox_diff_openCube hL⟩
  rw [Set.sdiff_eq_empty.mpr (openCube_subset_cubeBox hL), measure_empty]

lemma restrict_openCube_eq_restrict_cubeBox {L : ℝ} (hL : 0 < L) :
    (volume : Measure (Vec d)).restrict (openCube d L) =
      (volume : Measure (Vec d)).restrict (cubeBox d L) :=
  Measure.restrict_congr_set (openCube_ae_eq_cubeBox hL)

/-- Exact image identity for pulling back a subset of `cubeBox d L` into `openBallAt d L`. -/
lemma ballToCube_preimage_inter_openBallAt (S : Set (Vec d)) (L : ℝ) :
    ballToCube ⁻¹' S ∩ openBallAt d L = cubeToBall '' (S ∩ openCube d L) := by
  ext y
  constructor
  · rintro ⟨hyS, hyB⟩
    refine ⟨ballToCube y, ⟨hyS, (ballToCube_mem_openCube_iff y L).mpr hyB⟩,
      cubeToBall_ballToCube y⟩
  · rintro ⟨x, ⟨hxS, hxC⟩, rfl⟩
    exact ⟨by simpa using hxS, (cubeToBall_mem_openBallAt_iff x L).mpr hxC⟩

lemma ballToCube_image_preimage_inter_openBallAt (S : Set (Vec d)) (L : ℝ) :
    ballToCube '' (ballToCube ⁻¹' S ∩ openBallAt d L) = S ∩ openCube d L := by
  rw [ballToCube_preimage_inter_openBallAt]
  ext x
  constructor
  · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩
    simpa using hz
  · intro hx
    exact ⟨cubeToBall x, ⟨x, hx, rfl⟩, ballToCube_cubeToBall x⟩

end RadialMap

/-! ### Section 3: Elementary dyadic-open-cover Lipschitz volume bound -/

section LipschitzVolume

variable {d : ℕ}

/-- Dyadic grid cube of level `k` and integer index `z : Fin d → ℤ`. -/
private def dyadBox (k : ℕ) (z : Fin d → ℤ) : Set (Vec d) :=
  box (fun j => (z j : ℝ) / (2 : ℝ) ^ k) (1 / (2 : ℝ) ^ k)

private lemma mem_dyadBox_iff {k : ℕ} {z : Fin d → ℤ} {x : Vec d} :
    x ∈ dyadBox k z ↔ ∀ j, z j = ⌊x j * (2 : ℝ) ^ k⌋ := by
  have h2 : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  simp only [dyadBox, mem_box]
  refine forall_congr' fun j => ?_
  rw [eq_comm, Int.floor_eq_iff, div_le_iff₀ h2, ← add_div, lt_div_iff₀ h2]

/-- Two dyadic cubes of levels `k ≤ m` that intersect are nested: the finer lies inside the
coarser. -/
private lemma dyadBox_subset_of_inter {k m : ℕ} (hkm : k ≤ m)
    {z w : Fin d → ℤ} {x : Vec d}
    (hxw : x ∈ dyadBox m w) (hxz : x ∈ dyadBox k z) :
    dyadBox m w ⊆ dyadBox k z := by
  set t : ℕ := m - k
  have hm_eq : m = k + t := (Nat.add_sub_of_le hkm).symm
  have h2k : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have h2m : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  have h2t : (0 : ℝ) < (2 : ℝ) ^ t := by positivity
  have hpow : (2 : ℝ) ^ m = (2 : ℝ) ^ k * (2 : ℝ) ^ t := by
    rw [hm_eq, pow_add]
  have hbounds : ∀ j, z j * (2 : ℤ) ^ t ≤ w j ∧ w j + 1 ≤ (z j + 1) * (2 : ℤ) ^ t := by
    intro j
    have h1 := mem_box.mp hxw j
    have h2 := mem_box.mp hxz j
    have h1l : (w j : ℝ) ≤ x j * (2 : ℝ) ^ m := (div_le_iff₀ h2m).mp h1.1
    have h1u : x j * (2 : ℝ) ^ m < (w j : ℝ) + 1 := by
      have := h1.2
      rwa [← add_div, lt_div_iff₀ h2m] at this
    have h2l : (z j : ℝ) ≤ x j * (2 : ℝ) ^ k := (div_le_iff₀ h2k).mp h2.1
    have h2u : x j * (2 : ℝ) ^ k < (z j : ℝ) + 1 := by
      have := h2.2
      rwa [← add_div, lt_div_iff₀ h2k] at this
    have hlowR : ((z j * (2 : ℤ) ^ t : ℤ) : ℝ) < ((w j + 1 : ℤ) : ℝ) := by
      push_cast
      calc
        (z j : ℝ) * (2 : ℝ) ^ t ≤ (x j * (2 : ℝ) ^ k) * (2 : ℝ) ^ t :=
          mul_le_mul_of_nonneg_right h2l h2t.le
        _ = x j * (2 : ℝ) ^ m := by rw [hpow]; ring
        _ < (w j : ℝ) + 1 := h1u
    have hhiR : ((w j : ℤ) : ℝ) < (((z j + 1) * (2 : ℤ) ^ t : ℤ) : ℝ) := by
      push_cast
      calc
        (w j : ℝ) ≤ x j * (2 : ℝ) ^ m := h1l
        _ = (x j * (2 : ℝ) ^ k) * (2 : ℝ) ^ t := by rw [hpow]; ring
        _ < ((z j : ℝ) + 1) * (2 : ℝ) ^ t := mul_lt_mul_of_pos_right h2u h2t
    have hlowZ : z j * (2 : ℤ) ^ t < w j + 1 := by exact_mod_cast hlowR
    have hhiZ : w j < (z j + 1) * (2 : ℤ) ^ t := by exact_mod_cast hhiR
    exact ⟨by omega, by omega⟩
  intro y hy
  refine mem_box.mpr fun j => ?_
  have hyj := mem_box.mp hy j
  have ⟨hzl, hzu⟩ := hbounds j
  have hzlR : (z j : ℝ) * (2 : ℝ) ^ t ≤ (w j : ℝ) := by exact_mod_cast hzl
  have hzuR : (w j : ℝ) + 1 ≤ ((z j : ℝ) + 1) * (2 : ℝ) ^ t := by exact_mod_cast hzu
  constructor
  · calc
      (z j : ℝ) / (2 : ℝ) ^ k
          = ((z j : ℝ) * (2 : ℝ) ^ t) / (2 : ℝ) ^ m := by
              rw [hpow]; field_simp [h2k.ne', h2t.ne']
      _ ≤ (w j : ℝ) / (2 : ℝ) ^ m := div_le_div_of_nonneg_right hzlR h2m.le
      _ ≤ y j := hyj.1
  · calc
      y j < (w j : ℝ) / (2 : ℝ) ^ m + 1 / (2 : ℝ) ^ m := hyj.2
      _ = ((w j : ℝ) + 1) / (2 : ℝ) ^ m := by rw [add_div]
      _ ≤ (((z j : ℝ) + 1) * (2 : ℝ) ^ t) / (2 : ℝ) ^ m :=
            div_le_div_of_nonneg_right hzuR h2m.le
      _ = (z j : ℝ) / (2 : ℝ) ^ k + 1 / (2 : ℝ) ^ k := by
            rw [hpow]; field_simp [h2k.ne', h2t.ne']

/-- Image volume bound on a single half-open box under a sup-norm `K`-Lipschitz map. -/
private lemma volume_image_box_le_of_norm_lipschitz {H : Vec d → Vec d} {K : ℝ}
    (hK : 0 ≤ K) (hLip : ∀ x y, ‖H x - H y‖ ≤ K * ‖x - y‖) (c : Vec d) {r : ℝ} (hr : 0 ≤ r) :
    volume (H '' box c r) ≤ ENNReal.ofReal ((2 * K) ^ d) * volume (box c r) := by
  set B : Set (Vec d) := Set.pi Set.univ (fun j => Set.Icc (H c j - K * r) (H c j + K * r))
  have hsub : H '' box c r ⊆ B := by
    rintro _ ⟨x, hx, rfl⟩ j _
    have hxc : ‖x - c‖ ≤ r := by
      refine (pi_norm_le_iff_of_nonneg hr).mpr fun i => ?_
      have hi := mem_box.mp hx i
      rw [Real.norm_eq_abs, Pi.sub_apply, abs_le]
      exact ⟨by linarith [hi.1], by linarith [hi.2]⟩
    have hHx : ‖H x - H c‖ ≤ K * r :=
      (hLip x c).trans (mul_le_mul_of_nonneg_left hxc hK)
    have hcoord : |H x j - H c j| ≤ K * r := by
      have := norm_le_pi_norm (H x - H c) j
      simpa [Real.norm_eq_abs, Pi.sub_apply] using this.trans hHx
    rw [abs_le] at hcoord
    exact ⟨by linarith, by linarith⟩
  have hvolB : volume B = ENNReal.ofReal ((2 * K) ^ d) * volume (box c r) := by
    change (Measure.pi fun _ : Fin d => (volume : Measure ℝ))
      (Set.pi Set.univ (fun j => Set.Icc (H c j - K * r) (H c j + K * r))) = _
    rw [Measure.pi_pi, box_volume]
    have hlen : ∀ j : Fin d, volume (Set.Icc (H c j - K * r) (H c j + K * r)) =
        ENNReal.ofReal (2 * K * r) := fun j => by
      rw [Real.volume_Icc]
      congr 1
      ring
    simp_rw [hlen]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ENNReal.ofReal_mul (by positivity), mul_pow, ENNReal.ofReal_pow (by positivity)]
  exact (measure_mono hsub).trans_eq hvolB

/-- Maximal dyadic cube predicate inside an open set `U`. -/
private def IsMaxDyad (U : Set (Vec d)) (k : ℕ) (z : Fin d → ℤ) : Prop :=
  dyadBox k z ⊆ U ∧ ∀ m < k, ∀ w : Fin d → ℤ, dyadBox k z ⊆ dyadBox m w → ¬ dyadBox m w ⊆ U

/-- Image volume bound on an open set `U` via its maximal dyadic cube decomposition. -/
private lemma volume_image_isOpen_le_of_norm_lipschitz {H : Vec d → Vec d} {K : ℝ}
    (hK : 0 ≤ K) (hLip : ∀ x y, ‖H x - H y‖ ≤ K * ‖x - y‖) {U : Set (Vec d)} (hU : IsOpen U) :
    volume (H '' U) ≤ ENNReal.ofReal ((2 * K) ^ d) * volume U := by
  classical
  let G : Set (ℕ × (Fin d → ℤ)) := {p | IsMaxDyad U p.1 p.2}
  have hU_eq : U = ⋃ p : G, dyadBox p.1.1 p.1.2 := by
    ext x
    constructor
    · intro hxU
      rcases Metric.isOpen_iff.mp hU x hxU with ⟨ε, hε, hball⟩
      have hex : ∃ k : ℕ, ∃ z : Fin d → ℤ, x ∈ dyadBox k z ∧ dyadBox k z ⊆ U := by
        obtain ⟨k, hk⟩ := exists_nat_gt (1 / ε)
        have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
        have hinv_lt : 1 / (2 : ℝ) ^ k < ε := by
          have hk_lt_pow : (k : ℝ) < (2 : ℝ) ^ k := by
            exact_mod_cast Nat.lt_two_pow_self (n := k)
          have h1 : 1 / ε < (2 : ℝ) ^ k := hk.trans hk_lt_pow
          rw [div_lt_iff₀ h2k_pos]
          have := (div_lt_iff₀ hε).mp h1
          linarith
        let z : Fin d → ℤ := fun j => ⌊x j * (2 : ℝ) ^ k⌋
        refine ⟨k, z, mem_dyadBox_iff.mpr fun _ => rfl, fun y hy => hball ?_⟩
        rw [Metric.mem_ball, dist_eq_norm]
        refine (pi_norm_lt_iff hε).mpr fun j => ?_
        have hxj := mem_box.mp (mem_dyadBox_iff.mpr fun _ => rfl : x ∈ dyadBox k z) j
        have hyj := mem_box.mp hy j
        rw [Real.norm_eq_abs, Pi.sub_apply, abs_lt]
        exact ⟨by linarith, by linarith⟩
      let k₀ : ℕ := Nat.find hex
      rcases Nat.find_spec hex with ⟨z₀, hx₀, hsub₀⟩
      have hmax : IsMaxDyad U k₀ z₀ := by
        refine ⟨hsub₀, fun m hm w hdw hwu => ?_⟩
        exact Nat.find_min hex hm ⟨w, hdw hx₀, hwu⟩
      exact Set.mem_iUnion.mpr ⟨⟨(k₀, z₀), hmax⟩, hx₀⟩
    · intro hx
      rcases Set.mem_iUnion.mp hx with ⟨⟨⟨k, z⟩, hmax⟩, hxz⟩
      exact hmax.1 hxz
  have hdisj : Pairwise (fun p q : G => Disjoint (dyadBox p.1.1 p.1.2) (dyadBox q.1.1 q.1.2)) := by
    intro p q hpq
    rw [Set.disjoint_left]
    intro x hxp hxq
    rcases lt_trichotomy p.1.1 q.1.1 with hlt | heq | hgt
    · have hsub := dyadBox_subset_of_inter hlt.le hxq hxp
      exact q.2.2 p.1.1 hlt p.1.2 hsub p.2.1
    · have hz : p.1.2 = q.1.2 := by
        funext j
        have hpj := mem_dyadBox_iff.mp hxp j
        have hqj := mem_dyadBox_iff.mp hxq j
        rw [hpj, heq, ← hqj]
      apply hpq
      ext
      · exact heq
      · exact congrFun hz _
    · have hsub := dyadBox_subset_of_inter hgt.le hxp hxq
      exact p.2.2 q.1.1 hgt q.1.2 hsub q.2.1
  have hvolU : volume U = ∑' p : G, volume (dyadBox p.1.1 p.1.2) := by
    conv_lhs => rw [hU_eq]
    exact measure_iUnion hdisj fun p => box_measurable _ _
  have himg_eq : H '' U = ⋃ p : G, H '' dyadBox p.1.1 p.1.2 := by
    conv_lhs => rw [hU_eq]
    exact Set.image_iUnion
  calc
    volume (H '' U)
        = volume (⋃ p : G, H '' dyadBox p.1.1 p.1.2) := by rw [himg_eq]
    _ ≤ ∑' p : G, volume (H '' dyadBox p.1.1 p.1.2) := measure_iUnion_le _
    _ ≤ ∑' p : G, ENNReal.ofReal ((2 * K) ^ d) * volume (dyadBox p.1.1 p.1.2) := by
          refine ENNReal.tsum_le_tsum fun p => ?_
          exact volume_image_box_le_of_norm_lipschitz hK hLip _ (by positivity)
    _ = ENNReal.ofReal ((2 * K) ^ d) * ∑' p : G, volume (dyadBox p.1.1 p.1.2) := by
          rw [ENNReal.tsum_mul_left]
    _ = ENNReal.ofReal ((2 * K) ^ d) * volume U := by rw [hvolU]

/-- Elementary Lipschitz volume bound on `Vec d`: any sup-norm `K`-Lipschitz map (`0 < K`)
scales Lebesgue outer measure by at most `(2 * K) ^ d` on arbitrary sets `S`. -/
theorem volume_image_le_of_norm_lipschitz {H : Vec d → Vec d} {K : ℝ}
    (hK : 0 < K) (hLip : ∀ x y, ‖H x - H y‖ ≤ K * ‖x - y‖) (S : Set (Vec d)) :
    volume (H '' S) ≤ ENNReal.ofReal ((2 * K) ^ d) * volume S := by
  set C : ℝ≥0∞ := ENNReal.ofReal ((2 * K) ^ d)
  have hC_pos : 0 < C := ENNReal.ofReal_pos.mpr (by positivity)
  have hC_ne_top : C ≠ ∞ := ENNReal.ofReal_ne_top
  by_cases htop : volume S = ∞
  · rw [htop, ENNReal.mul_top hC_pos.ne']
    exact le_top
  · refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
    set δ : ℝ≥0∞ := (ε : ℝ≥0∞) / C
    have hδ_pos : 0 < δ := ENNReal.div_pos (ENNReal.coe_pos.mpr hε).ne' hC_ne_top
    have hlt : volume (toMeasurable volume S) < volume S + δ := by
      rw [measure_toMeasurable]
      exact ENNReal.lt_add_right htop hδ_pos.ne'
    obtain ⟨U, hSU, hU_open, hU_lt⟩ :=
      Measure.OuterRegular.outerRegular (measurableSet_toMeasurable volume S)
        (volume S + δ) hlt
    have hS_sub_U : S ⊆ U := (subset_toMeasurable volume S).trans hSU
    calc
      volume (H '' S)
          ≤ volume (H '' U) := measure_mono (Set.image_mono hS_sub_U)
      _ ≤ C * volume U := volume_image_isOpen_le_of_norm_lipschitz hK.le hLip hU_open
      _ ≤ C * (volume S + δ) := mul_le_mul_right hU_lt.le C
      _ = C * volume S + C * δ := mul_add C (volume S) δ
      _ = C * volume S + (ε : ℝ≥0∞) := by
            rw [ENNReal.mul_div_cancel hC_pos.ne' hC_ne_top]

end LipschitzVolume

/-! ### Section 4: Radon-Nikodym pullback density `ballJac` and transport-cost transfer -/

section PullbackMeasure

variable {d : ℕ}

/-- Explicit positive lower bound for the pullback Jacobian density of `cubeToBall`. -/
def ballJacLow (d : ℕ) : ℝ := ((2 * ballToCubeNormLip d) ^ d)⁻¹

/-- Explicit upper bound for the pullback Jacobian density of `cubeToBall`. -/
def ballJacHigh (d : ℕ) : ℝ := (2 * cubeToBallNormLip d) ^ d

lemma cubeToBallNormLip_pos (hd : 0 < d) : 0 < cubeToBallNormLip d := by
  unfold cubeToBallNormLip cubeToBallLip
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  positivity

lemma ballToCubeNormLip_pos (hd : 0 < d) : 0 < ballToCubeNormLip d := by
  unfold ballToCubeNormLip ballToCubeLip
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  positivity

lemma ballJacLow_pos (hd : 0 < d) : 0 < ballJacLow d := by
  unfold ballJacLow
  have := ballToCubeNormLip_pos hd
  positivity

lemma ballJacHigh_pos (hd : 0 < d) : 0 < ballJacHigh d := by
  unfold ballJacHigh
  have := cubeToBallNormLip_pos hd
  positivity

lemma ballJacLow_le_ballJacHigh (hd : 0 < d) : ballJacLow d ≤ ballJacHigh d := by
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hsqrt1 : (1 : ℝ) ≤ Real.sqrt d := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt hd1
  have h1 : (1 : ℝ) ≤ 2 * cubeToBallNormLip d := by
    unfold cubeToBallNormLip cubeToBallLip
    linarith
  have h2 : (1 : ℝ) ≤ 2 * ballToCubeNormLip d := by
    unfold ballToCubeNormLip ballToCubeLip
    nlinarith
  have hlow_le1 : ballJacLow d ≤ 1 := by
    unfold ballJacLow
    exact inv_le_one_of_one_le₀ (one_le_pow₀ h2)
  have h1_le_high : 1 ≤ ballJacHigh d := by
    unfold ballJacHigh
    exact one_le_pow₀ h1
  exact hlow_le1.trans h1_le_high

/-- Pullback of Lebesgue measure on `openBallAt d L` to `cubeBox d L` along `ballToCube`. -/
def ballVolumePullback (d : ℕ) (L : ℝ) : Measure (Vec d) :=
  Measure.map ballToCube ((volume : Measure (Vec d)).restrict (openBallAt d L))

/-- `ballVolumePullback d L` is a finite measure whenever `0 < L`. -/
lemma isFiniteMeasure_ballVolumePullback {L : ℝ} (hL : 0 < L) :
    IsFiniteMeasure (ballVolumePullback d L) := by
  refine ⟨?_⟩
  unfold ballVolumePullback
  rw [Measure.map_apply continuous_ballToCube.measurable MeasurableSet.univ,
    Set.preimage_univ, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
  exact lt_top_iff_ne_top.mpr (volume_openBallAt_ne_top_of_pos d hL)

/-- `volume.restrict (cubeBox d L)` is a finite measure. -/
lemma isFiniteMeasure_restrict_cubeBox (L : ℝ) :
    IsFiniteMeasure ((volume : Measure (Vec d)).restrict (cubeBox d L)) := by
  refine ⟨?_⟩
  rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
  exact lt_top_iff_ne_top.mpr (box_volume_finite _ _)

/-- Upper bound: `ballVolumePullback d L S ≤ ballJacHigh d * volume.restrict (cubeBox d L) S`. -/
lemma ballVolumePullback_le (hd : 0 < d) {L : ℝ} (hL : 0 < L)
    {S : Set (Vec d)} (hS : MeasurableSet S) :
    ballVolumePullback d L S ≤
      ENNReal.ofReal (ballJacHigh d) * (volume.restrict (cubeBox d L)) S := by
  unfold ballVolumePullback
  rw [Measure.map_apply continuous_ballToCube.measurable hS,
    Measure.restrict_apply (continuous_ballToCube.measurable hS),
    ballToCube_preimage_inter_openBallAt]
  calc
    volume (cubeToBall '' (S ∩ openCube d L))
        ≤ ENNReal.ofReal (ballJacHigh d) * volume (S ∩ openCube d L) :=
          volume_image_le_of_norm_lipschitz (cubeToBallNormLip_pos hd)
            norm_cubeToBall_sub_le (S ∩ openCube d L)
    _ = ENNReal.ofReal (ballJacHigh d) * (volume.restrict (openCube d L)) S := by
          rw [Measure.restrict_apply hS]
    _ = ENNReal.ofReal (ballJacHigh d) * (volume.restrict (cubeBox d L)) S := by
          rw [restrict_openCube_eq_restrict_cubeBox hL]

/-- Lower bound: `ballJacLow d * volume.restrict (cubeBox d L) S ≤ ballVolumePullback d L S`. -/
lemma ballVolumePullback_ge (hd : 0 < d) {L : ℝ} (hL : 0 < L)
    {S : Set (Vec d)} (hS : MeasurableSet S) :
    ENNReal.ofReal (ballJacLow d) * (volume.restrict (cubeBox d L)) S ≤
      ballVolumePullback d L S := by
  set M : ℝ := (2 * ballToCubeNormLip d) ^ d
  have hM_pos : 0 < M := by
    have := ballToCubeNormLip_pos hd
    positivity
  have hup : (volume.restrict (cubeBox d L)) S ≤ ENNReal.ofReal M * ballVolumePullback d L S := by
    rw [← restrict_openCube_eq_restrict_cubeBox hL, Measure.restrict_apply hS,
      ← ballToCube_image_preimage_inter_openBallAt S L]
    calc
      volume (ballToCube '' (ballToCube ⁻¹' S ∩ openBallAt d L))
          ≤ ENNReal.ofReal M * volume (ballToCube ⁻¹' S ∩ openBallAt d L) :=
            volume_image_le_of_norm_lipschitz (ballToCubeNormLip_pos hd)
              norm_ballToCube_sub_le _
      _ = ENNReal.ofReal M * ballVolumePullback d L S := by
            unfold ballVolumePullback
            rw [Measure.map_apply continuous_ballToCube.measurable hS,
              Measure.restrict_apply (continuous_ballToCube.measurable hS)]
  have hmul : ENNReal.ofReal (ballJacLow d) * (volume.restrict (cubeBox d L)) S ≤
      ENNReal.ofReal (ballJacLow d) * (ENNReal.ofReal M * ballVolumePullback d L S) :=
    mul_le_mul_right hup (ENNReal.ofReal (ballJacLow d))
  have hcancel : ENNReal.ofReal (ballJacLow d) * ENNReal.ofReal M = 1 := by
    rw [← ENNReal.ofReal_mul (ballJacLow_pos hd).le]
    unfold ballJacLow
    rw [inv_mul_cancel₀ hM_pos.ne', ENNReal.ofReal_one]
  calc
    ENNReal.ofReal (ballJacLow d) * (volume.restrict (cubeBox d L)) S
        ≤ ENNReal.ofReal (ballJacLow d) * (ENNReal.ofReal M * ballVolumePullback d L S) := hmul
    _ = (ENNReal.ofReal (ballJacLow d) * ENNReal.ofReal M) * ballVolumePullback d L S := by
          rw [mul_assoc]
    _ = ballVolumePullback d L S := by rw [hcancel, one_mul]

/-- Absolute continuity of `ballVolumePullback d L` with respect to `volume.restrict (cubeBox d L)`. -/
lemma ballVolumePullback_absolutelyContinuous (hd : 0 < d) {L : ℝ} (hL : 0 < L) :
    ballVolumePullback d L ≪ (volume : Measure (Vec d)).restrict (cubeBox d L) := by
  refine Measure.AbsolutelyContinuous.mk fun S hS hzero => ?_
  have hle := ballVolumePullback_le hd hL hS
  rw [hzero, mul_zero] at hle
  exact le_antisymm hle bot_le

/-- Clamped pointwise-bounded Radon-Nikodym density of `ballVolumePullback d L` on `cubeBox d L`. -/
def ballJac (d : ℕ) (L : ℝ) (x : Vec d) : ℝ :=
  max (ballJacLow d)
    (min (ballJacHigh d)
      ((ballVolumePullback d L).rnDeriv ((volume : Measure (Vec d)).restrict (cubeBox d L)) x).toReal)

lemma measurable_ballJac (d : ℕ) (L : ℝ) : Measurable (ballJac d L) := by
  unfold ballJac
  exact measurable_const.max
    (measurable_const.min (Measure.measurable_rnDeriv _ _).ennreal_toReal)

lemma ballJacLow_le_ballJac (d : ℕ) (L : ℝ) (x : Vec d) :
    ballJacLow d ≤ ballJac d L x :=
  le_max_left _ _

lemma ballJac_le_ballJacHigh (hd : 0 < d) (L : ℝ) (x : Vec d) :
    ballJac d L x ≤ ballJacHigh d :=
  max_le (ballJacLow_le_ballJacHigh hd) (min_le_left _ _)

lemma ballJac_nonneg (hd : 0 < d) (L : ℝ) (x : Vec d) :
    0 ≤ ballJac d L x :=
  (ballJacLow_pos hd).le.trans (ballJacLow_le_ballJac d L x)

/-- The Radon-Nikodym derivative of `ballVolumePullback d L` lies a.e. in
`[ballJacLow d, ballJacHigh d]`. -/
private lemma rnDeriv_ballVolumePullback_ae_bounds (hd : 0 < d) {L : ℝ} (hL : 0 < L) :
    ∀ᵐ x ∂((volume : Measure (Vec d)).restrict (cubeBox d L)),
      ENNReal.ofReal (ballJacLow d) ≤
        (ballVolumePullback d L).rnDeriv ((volume : Measure (Vec d)).restrict (cubeBox d L)) x ∧
      (ballVolumePullback d L).rnDeriv ((volume : Measure (Vec d)).restrict (cubeBox d L)) x ≤
        ENNReal.ofReal (ballJacHigh d) := by
  let ν : Measure (Vec d) := (volume : Measure (Vec d)).restrict (cubeBox d L)
  let μ : Measure (Vec d) := ballVolumePullback d L
  have : IsFiniteMeasure ν := isFiniteMeasure_restrict_cubeBox L
  have : IsFiniteMeasure μ := isFiniteMeasure_ballVolumePullback hL
  let f : Vec d → ℝ≥0∞ := μ.rnDeriv ν
  have hf_meas : Measurable f := Measure.measurable_rnDeriv μ ν
  have hwd : ν.withDensity f = μ :=
    Measure.withDensity_rnDeriv_eq μ ν (ballVolumePullback_absolutelyContinuous hd hL)
  have hlow_ae : ∀ᵐ x ∂ν, ENNReal.ofReal (ballJacLow d) ≤ f x := by
    rw [ae_iff]
    set Bad : Set (Vec d) := {x | ¬ ENNReal.ofReal (ballJacLow d) ≤ f x}
    have hsub : Bad ⊆ ⋃ n : ℕ, {x | f x ≤ ENNReal.ofReal (ballJacLow d - 1 / ((n : ℝ) + 1))} := by
      intro x hx
      have hlt : f x < ENNReal.ofReal (ballJacLow d) := lt_of_not_ge hx
      have hne_top : f x ≠ ∞ := ne_top_of_lt hlt
      have hreal : (f x).toReal < ballJacLow d := by
        have := ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top hlt
        rwa [ENNReal.toReal_ofReal (ballJacLow_pos hd).le] at this
      obtain ⟨n, hn⟩ := exists_nat_gt (1 / (ballJacLow d - (f x).toReal))
      refine Set.mem_iUnion.mpr ⟨n, ?_⟩
      have hdiff_pos : 0 < ballJacLow d - (f x).toReal := sub_pos.mpr hreal
      have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hinv : 1 / ((n : ℝ) + 1) < ballJacLow d - (f x).toReal := by
        rw [div_lt_iff₀ hn1_pos]
        have h1 : 1 < (n : ℝ) * (ballJacLow d - (f x).toReal) := (div_lt_iff₀ hdiff_pos).mp hn
        nlinarith
      have hleR : (f x).toReal ≤ ballJacLow d - 1 / ((n : ℝ) + 1) := by linarith
      calc
        f x = ENNReal.ofReal (f x).toReal := (ENNReal.ofReal_toReal hne_top).symm
        _ ≤ ENNReal.ofReal (ballJacLow d - 1 / ((n : ℝ) + 1)) := ENNReal.ofReal_le_ofReal hleR
    refine measure_mono_null hsub (measure_iUnion_null fun n => ?_)
    set S : Set (Vec d) := {x | f x ≤ ENNReal.ofReal (ballJacLow d - 1 / ((n : ℝ) + 1))}
    have hS : MeasurableSet S := measurableSet_le hf_meas measurable_const
    have h1 : ENNReal.ofReal (ballJacLow d) * ν S ≤ μ S := ballVolumePullback_ge hd hL hS
    have h2 : μ S ≤ ENNReal.ofReal (ballJacLow d - 1 / ((n : ℝ) + 1)) * ν S := by
      rw [← hwd, withDensity_apply _ hS]
      calc
        ∫⁻ x in S, f x ∂ν
            ≤ ∫⁻ _ in S, ENNReal.ofReal (ballJacLow d - 1 / ((n : ℝ) + 1)) ∂ν :=
              setLIntegral_mono' hS fun x hx => hx
        _ = ENNReal.ofReal (ballJacLow d - 1 / ((n : ℝ) + 1)) * ν S := by
              rw [setLIntegral_const]
    have hcmp := h1.trans h2
    by_contra hne0
    have hfin : ν S ≠ ∞ := measure_ne_top ν S
    have hvpos : 0 < (ν S).toReal := ENNReal.toReal_pos hne0 hfin
    have hcmpR := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin) hcmp
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (ballJacLow_pos hd).le]
      at hcmpR
    have hsub_lt : ENNReal.toReal (ENNReal.ofReal (ballJacLow d - 1 / ((n : ℝ) + 1))) <
        ballJacLow d := by
      have hpos_low : 0 < ballJacLow d := ballJacLow_pos hd
      have hinv_pos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      by_cases hnn : 0 ≤ ballJacLow d - 1 / ((n : ℝ) + 1)
      · rw [ENNReal.toReal_ofReal hnn]; linarith
      · rw [ENNReal.ofReal_of_nonpos (le_of_not_ge hnn), ENNReal.toReal_zero]; exact hpos_low
    nlinarith
  have hhi_ae : ∀ᵐ x ∂ν, f x ≤ ENNReal.ofReal (ballJacHigh d) := by
    rw [ae_iff]
    set Bad : Set (Vec d) := {x | ¬ f x ≤ ENNReal.ofReal (ballJacHigh d)}
    have hsub : Bad ⊆
        ⋃ n : ℕ, {x | ENNReal.ofReal (ballJacHigh d + 1 / ((n : ℝ) + 1)) ≤ f x} := by
      intro x hx
      have hgt : ENNReal.ofReal (ballJacHigh d) < f x := lt_of_not_ge hx
      by_cases hfx_top : f x = ∞
      · refine Set.mem_iUnion.mpr ⟨0, ?_⟩
        simp [hfx_top]
      · have hreal : ballJacHigh d < (f x).toReal := by
          have := ENNReal.toReal_strict_mono hfx_top hgt
          rwa [ENNReal.toReal_ofReal (ballJacHigh_pos hd).le] at this
        obtain ⟨n, hn⟩ := exists_nat_gt (1 / ((f x).toReal - ballJacHigh d))
        refine Set.mem_iUnion.mpr ⟨n, ?_⟩
        have hdiff_pos : 0 < (f x).toReal - ballJacHigh d := sub_pos.mpr hreal
        have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        have hinv : 1 / ((n : ℝ) + 1) < (f x).toReal - ballJacHigh d := by
          rw [div_lt_iff₀ hn1_pos]
          have h1 : 1 < (n : ℝ) * ((f x).toReal - ballJacHigh d) := (div_lt_iff₀ hdiff_pos).mp hn
          nlinarith
        have hleR : ballJacHigh d + 1 / ((n : ℝ) + 1) ≤ (f x).toReal := by linarith
        calc
          ENNReal.ofReal (ballJacHigh d + 1 / ((n : ℝ) + 1))
              ≤ ENNReal.ofReal (f x).toReal := ENNReal.ofReal_le_ofReal hleR
          _ = f x := ENNReal.ofReal_toReal hfx_top
    refine measure_mono_null hsub (measure_iUnion_null fun n => ?_)
    set S : Set (Vec d) := {x | ENNReal.ofReal (ballJacHigh d + 1 / ((n : ℝ) + 1)) ≤ f x}
    have hS : MeasurableSet S := measurableSet_le measurable_const hf_meas
    have h1 : ENNReal.ofReal (ballJacHigh d + 1 / ((n : ℝ) + 1)) * ν S ≤ μ S := by
      rw [← hwd, withDensity_apply _ hS]
      calc
        ENNReal.ofReal (ballJacHigh d + 1 / ((n : ℝ) + 1)) * ν S
            = ∫⁻ _ in S, ENNReal.ofReal (ballJacHigh d + 1 / ((n : ℝ) + 1)) ∂ν := by
                rw [setLIntegral_const]
        _ ≤ ∫⁻ x in S, f x ∂ν := setLIntegral_mono' hS fun x hx => hx
    have h2 : μ S ≤ ENNReal.ofReal (ballJacHigh d) * ν S := ballVolumePullback_le hd hL hS
    have hcmp := h1.trans h2
    by_contra hne0
    have hfin : ν S ≠ ∞ := measure_ne_top ν S
    have hvpos : 0 < (ν S).toReal := ENNReal.toReal_pos hne0 hfin
    have hcmpR := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin) hcmp
    have hhi_nn : 0 ≤ ballJacHigh d + 1 / ((n : ℝ) + 1) := by
      have := ballJacHigh_pos hd
      positivity
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hhi_nn,
      ENNReal.toReal_ofReal (ballJacHigh_pos hd).le] at hcmpR
    have hinv_pos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    nlinarith
  exact hlow_ae.and hhi_ae

/-- Exact representation of `ballVolumePullback d L` as a density on `cubeBox d L`. -/
theorem ballVolumePullback_eq_withDensity (hd : 0 < d) {L : ℝ} (hL : 0 < L) :
    ballVolumePullback d L =
      ((volume : Measure (Vec d)).restrict (cubeBox d L)).withDensity
        (fun x => ENNReal.ofReal (ballJac d L x)) := by
  let ν : Measure (Vec d) := (volume : Measure (Vec d)).restrict (cubeBox d L)
  have : IsFiniteMeasure ν := isFiniteMeasure_restrict_cubeBox L
  have : IsFiniteMeasure (ballVolumePullback d L) := isFiniteMeasure_ballVolumePullback hL
  have hwd := Measure.withDensity_rnDeriv_eq (ballVolumePullback d L) ν
    (ballVolumePullback_absolutelyContinuous hd hL)
  rw [← hwd]
  refine withDensity_congr_ae ?_
  filter_upwards [rnDeriv_ballVolumePullback_ae_bounds hd hL] with x ⟨hlo, hhi⟩
  have hne_top : (ballVolumePullback d L).rnDeriv ν x ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hhi
  have hloR : ballJacLow d ≤ ((ballVolumePullback d L).rnDeriv ν x).toReal := by
    have := ENNReal.toReal_mono hne_top hlo
    rwa [ENNReal.toReal_ofReal (ballJacLow_pos hd).le] at this
  have hhiR : ((ballVolumePullback d L).rnDeriv ν x).toReal ≤ ballJacHigh d := by
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hhi
    rwa [ENNReal.toReal_ofReal (ballJacHigh_pos hd).le] at this
  unfold ballJac
  rw [min_eq_right hhiR, max_eq_right hloR, ENNReal.ofReal_toReal hne_top]

/-- Exact pullback identity for any weighted Lebesgue measure on `openBallAt d L`. -/
theorem map_ballToCube_withDensity_eq (hd : 0 < d) {L : ℝ} (hL : 0 < L)
    {w : Vec d → ℝ} (hw_meas : Measurable w) (hw_nn : ∀ x, 0 ≤ w x) :
    Measure.map ballToCube
        (((volume : Measure (Vec d)).restrict (openBallAt d L)).withDensity
          (fun y => ENNReal.ofReal (w y))) =
      ((volume : Measure (Vec d)).restrict (cubeBox d L)).withDensity
        (fun x => ENNReal.ofReal (w (cubeToBall x) * ballJac d L x)) := by
  ext S hS
  rw [Measure.map_apply continuous_ballToCube.measurable hS,
    withDensity_apply _ (continuous_ballToCube.measurable hS),
    withDensity_apply _ hS]
  have hwc : Measurable (fun x : Vec d => ENNReal.ofReal (w (cubeToBall x))) :=
    (hw_meas.comp continuous_cubeToBall.measurable).ennreal_ofReal
  have h1 :
      ∫⁻ y in ballToCube ⁻¹' S, ENNReal.ofReal (w y) ∂(volume.restrict (openBallAt d L)) =
        ∫⁻ x in S, ENNReal.ofReal (w (cubeToBall x)) ∂(ballVolumePullback d L) := by
    unfold ballVolumePullback
    rw [setLIntegral_map hS hwc continuous_ballToCube.measurable]
    refine setLIntegral_congr_fun (continuous_ballToCube.measurable hS) fun y _ => ?_
    rw [cubeToBall_ballToCube]
  rw [h1, ballVolumePullback_eq_withDensity hd hL,
    setLIntegral_withDensity_eq_setLIntegral_mul _
      (measurable_ballJac d L).ennreal_ofReal hwc hS]
  refine setLIntegral_congr_fun hS fun x _ => ?_
  rw [Pi.mul_apply, mul_comm, ← ENNReal.ofReal_mul (hw_nn (cubeToBall x))]

/-- Change-of-variables Bochner integral identity for nonnegative measurable functions on
`openBallAt d L`. -/
theorem setIntegral_cubeBox_ballJac_eq (hd : 0 < d) {L : ℝ} (hL : 0 < L)
    {f : Vec d → ℝ} (hf_meas : Measurable f) (hf_nn : ∀ x, 0 ≤ f x) :
    ∫ x in cubeBox d L, f (cubeToBall x) * ballJac d L x =
      ∫ y in openBallAt d L, f y := by
  have h1 : ∀ᵐ x ∂((volume : Measure (Vec d)).restrict (cubeBox d L)),
      0 ≤ f (cubeToBall x) * ballJac d L x :=
    ae_of_all _ fun x => mul_nonneg (hf_nn _) (ballJac_nonneg hd L x)
  have h2 : ∀ᵐ y ∂((volume : Measure (Vec d)).restrict (openBallAt d L)), 0 ≤ f y :=
    ae_of_all _ hf_nn
  rw [integral_eq_lintegral_of_nonneg_ae h1
        ((hf_meas.comp continuous_cubeToBall.measurable).mul (measurable_ballJac d L)).aestronglyMeasurable,
      integral_eq_lintegral_of_nonneg_ae h2 hf_meas.aestronglyMeasurable]
  congr 1
  have hmeas := congrArg (fun m : Measure (Vec d) => m Set.univ)
    (map_ballToCube_withDensity_eq hd hL hf_meas hf_nn)
  rw [Measure.map_apply continuous_ballToCube.measurable MeasurableSet.univ,
    Set.preimage_univ, withDensity_apply _ MeasurableSet.univ,
    withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, Measure.restrict_univ] at hmeas
  exact hmeas.symm

/-- Subset change-of-variables Bochner integral identity for nonnegative measurable functions. -/
theorem setIntegral_subset_cubeBox_ballJac_eq (hd : 0 < d) {L : ℝ} (hL : 0 < L)
    {S : Set (Vec d)} (hS : MeasurableSet S) (hS_sub : S ⊆ cubeBox d L)
    {f : Vec d → ℝ} (hf_meas : Measurable f) (hf_nn : ∀ x, 0 ≤ f x) :
    ∫ x in S, f (cubeToBall x) * ballJac d L x =
      ∫ y in ballToCube ⁻¹' S ∩ openBallAt d L, f y := by
  have h1 : ∀ᵐ x ∂((volume : Measure (Vec d)).restrict S),
      0 ≤ f (cubeToBall x) * ballJac d L x :=
    ae_of_all _ fun x => mul_nonneg (hf_nn _) (ballJac_nonneg hd L x)
  have h2 : ∀ᵐ y ∂((volume : Measure (Vec d)).restrict (ballToCube ⁻¹' S ∩ openBallAt d L)),
      0 ≤ f y :=
    ae_of_all _ hf_nn
  rw [integral_eq_lintegral_of_nonneg_ae h1
        ((hf_meas.comp continuous_cubeToBall.measurable).mul (measurable_ballJac d L)).aestronglyMeasurable,
      integral_eq_lintegral_of_nonneg_ae h2 hf_meas.aestronglyMeasurable]
  congr 1
  have hmeas := congrArg (fun m : Measure (Vec d) => m S)
    (map_ballToCube_withDensity_eq hd hL hf_meas hf_nn)
  rw [Measure.map_apply continuous_ballToCube.measurable hS,
    withDensity_apply _ (continuous_ballToCube.measurable hS),
    withDensity_apply _ hS,
    Measure.restrict_restrict (continuous_ballToCube.measurable hS),
    Measure.restrict_restrict hS,
    Set.inter_eq_left.mpr hS_sub] at hmeas
  exact hmeas.symm

/-- Unconditional transport-cost transfer under `cubeToBall`: pushing any two measures forward
by `cubeToBall` increases Euclidean `L^p` transport cost by at most `3 ^ p`. -/
theorem transportCost_map_cubeToBall_le {p : ℝ} (hp : 0 ≤ p)
    (μ ν : Measure (Vec d)) :
    transportCost p euclid (Measure.map cubeToBall μ) (Measure.map cubeToBall ν) ≤
      3 ^ p * transportCost p euclid μ ν := by
  set F2 : Vec d × Vec d → Vec d × Vec d := Prod.map cubeToBall cubeToBall
  set G2 : Vec d × Vec d → Vec d × Vec d := Prod.map ballToCube ballToCube
  have hF2_meas : Measurable F2 :=
    (continuous_cubeToBall.prodMap continuous_cubeToBall).measurable
  have hG2_meas : Measurable G2 :=
    (continuous_ballToCube.prodMap continuous_ballToCube).measurable
  set S : Set ℝ :=
    {r | ∃ π : Measure (Vec d × Vec d),
      Measure.map Prod.fst π = μ ∧ Measure.map Prod.snd π = ν ∧
        r = ∫ z, euclid z.1 z.2 ^ p ∂π}
  set T : Set ℝ :=
    {r | ∃ π : Measure (Vec d × Vec d),
      Measure.map Prod.fst π = Measure.map cubeToBall μ ∧
      Measure.map Prod.snd π = Measure.map cubeToBall ν ∧
        r = ∫ z, euclid z.1 z.2 ^ p ∂π}
  change sInf T ≤ 3 ^ p * sInf S
  have h3p_pos : 0 < (3 : ℝ) ^ p := Real.rpow_pos_of_pos (by norm_num) p
  by_cases hSne : S.Nonempty
  · have hT_bdd : BddBelow T := by
      refine ⟨0, ?_⟩
      rintro r ⟨π, _, _, rfl⟩
      exact integral_nonneg fun z => Real.rpow_nonneg (euclideanNorm_nonneg _) p
    have hle_all : ∀ r ∈ S, sInf T ≤ 3 ^ p * r := by
      rintro r ⟨π, hfst, hsnd, rfl⟩
      set π' : Measure (Vec d × Vec d) := Measure.map F2 π
      have hfst' : Measure.map Prod.fst π' = Measure.map cubeToBall μ := by
        dsimp only [π', F2]
        rw [Measure.map_map measurable_fst hF2_meas,
          show Prod.fst ∘ Prod.map cubeToBall cubeToBall = cubeToBall ∘ Prod.fst from rfl,
          ← Measure.map_map continuous_cubeToBall.measurable measurable_fst, hfst]
      have hsnd' : Measure.map Prod.snd π' = Measure.map cubeToBall ν := by
        dsimp only [π', F2]
        rw [Measure.map_map measurable_snd hF2_meas,
          show Prod.snd ∘ Prod.map cubeToBall cubeToBall = cubeToBall ∘ Prod.snd from rfl,
          ← Measure.map_map continuous_cubeToBall.measurable measurable_snd, hsnd]
      have hmemT : (∫ z, euclid z.1 z.2 ^ p ∂π') ∈ T := ⟨π', hfst', hsnd', rfl⟩
      have hcost_meas : Measurable (fun z : Vec d × Vec d => euclid z.1 z.2 ^ p) :=
        euclid_pow_measurable hp
      have hint_le : ∫ z, euclid z.1 z.2 ^ p ∂π' ≤ 3 ^ p * ∫ z, euclid z.1 z.2 ^ p ∂π := by
        by_cases hint : Integrable (fun z : Vec d × Vec d => euclid z.1 z.2 ^ p) π
        · have hpt : ∀ z : Vec d × Vec d,
              euclid (cubeToBall z.1) (cubeToBall z.2) ^ p ≤ 3 ^ p * euclid z.1 z.2 ^ p := by
            intro z
            calc
              euclid (cubeToBall z.1) (cubeToBall z.2) ^ p
                  ≤ (3 * euclid z.1 z.2) ^ p :=
                    Real.rpow_le_rpow (euclideanNorm_nonneg _)
                      (euclideanNorm_cubeToBall_sub_le z.1 z.2) hp
              _ = 3 ^ p * euclid z.1 z.2 ^ p :=
                    Real.mul_rpow (by norm_num) (euclideanNorm_nonneg _)
          have hint_comp : Integrable (fun z : Vec d × Vec d =>
              euclid (cubeToBall z.1) (cubeToBall z.2) ^ p) π := by
            refine (hint.const_mul ((3 : ℝ) ^ p)).mono'
              (hcost_meas.comp hF2_meas).aestronglyMeasurable (ae_of_all _ fun z => ?_)
            have hnn : 0 ≤ euclid (cubeToBall z.1) (cubeToBall z.2) := euclideanNorm_nonneg _
            rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hnn p)]
            exact hpt z
          have hint' : Integrable (fun z : Vec d × Vec d => euclid z.1 z.2 ^ p) π' :=
            (integrable_map_measure hcost_meas.aestronglyMeasurable hF2_meas.aemeasurable).mpr
              hint_comp
          rw [integral_map hF2_meas.aemeasurable hcost_meas.aestronglyMeasurable]
          calc
            ∫ z, euclid (cubeToBall z.1) (cubeToBall z.2) ^ p ∂π
                ≤ ∫ z, 3 ^ p * euclid z.1 z.2 ^ p ∂π :=
                  integral_mono hint_comp (hint.const_mul _) hpt
            _ = 3 ^ p * ∫ z, euclid z.1 z.2 ^ p ∂π := integral_const_mul _ _
        · have hnot' : ¬ Integrable (fun z : Vec d × Vec d => euclid z.1 z.2 ^ p) π' := by
            intro hint'
            have hint_comp : Integrable (fun z : Vec d × Vec d =>
                euclid (cubeToBall z.1) (cubeToBall z.2) ^ p) π :=
              (integrable_map_measure hcost_meas.aestronglyMeasurable hF2_meas.aemeasurable).mp
                hint'
            have hK_nn : 0 ≤ ballToCubeLip d := by unfold ballToCubeLip; positivity
            have hpt_rev : ∀ z : Vec d × Vec d,
                euclid z.1 z.2 ^ p ≤
                  ballToCubeLip d ^ p * euclid (cubeToBall z.1) (cubeToBall z.2) ^ p := by
              intro z
              have hrev := euclideanNorm_ballToCube_sub_le (cubeToBall z.1) (cubeToBall z.2)
              rw [ballToCube_cubeToBall, ballToCube_cubeToBall] at hrev
              calc
                euclid z.1 z.2 ^ p
                    ≤ (ballToCubeLip d * euclid (cubeToBall z.1) (cubeToBall z.2)) ^ p :=
                      Real.rpow_le_rpow (euclideanNorm_nonneg _) hrev hp
                _ = ballToCubeLip d ^ p * euclid (cubeToBall z.1) (cubeToBall z.2) ^ p :=
                      Real.mul_rpow hK_nn (euclideanNorm_nonneg _)
            apply hint
            refine (hint_comp.const_mul (ballToCubeLip d ^ p)).mono'
              hcost_meas.aestronglyMeasurable (ae_of_all _ fun z => ?_)
            have hnn : 0 ≤ euclid z.1 z.2 := euclideanNorm_nonneg _
            rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hnn p)]
            exact hpt_rev z
          rw [integral_undef hint, integral_undef hnot', mul_zero]
      exact (csInf_le hT_bdd hmemT).trans hint_le
    have hdiv : sInf T / 3 ^ p ≤ sInf S := by
      refine le_csInf hSne fun r hr => ?_
      exact (div_le_iff₀ h3p_pos).mpr (by simpa [mul_comm] using hle_all r hr)
    exact (div_le_iff₀ h3p_pos).mp hdiv |> fun h => by simpa [mul_comm] using h
  · have hT_empty : T = ∅ := by
      by_contra hTne
      rcases Set.nonempty_iff_ne_empty.mpr hTne with ⟨r', π', hfst', hsnd', _⟩
      set π : Measure (Vec d × Vec d) := Measure.map G2 π'
      have hfst : Measure.map Prod.fst π = μ := by
        dsimp only [π, G2]
        rw [Measure.map_map measurable_fst hG2_meas,
          show Prod.fst ∘ Prod.map ballToCube ballToCube = ballToCube ∘ Prod.fst from rfl,
          ← Measure.map_map continuous_ballToCube.measurable measurable_fst, hfst',
          Measure.map_map continuous_ballToCube.measurable continuous_cubeToBall.measurable,
          show ballToCube ∘ cubeToBall = id from funext ballToCube_cubeToBall,
          Measure.map_id]
      have hsnd : Measure.map Prod.snd π = ν := by
        dsimp only [π, G2]
        rw [Measure.map_map measurable_snd hG2_meas,
          show Prod.snd ∘ Prod.map ballToCube ballToCube = ballToCube ∘ Prod.snd from rfl,
          ← Measure.map_map continuous_ballToCube.measurable measurable_snd, hsnd',
          Measure.map_map continuous_ballToCube.measurable continuous_cubeToBall.measurable,
          show ballToCube ∘ cubeToBall = id from funext ballToCube_cubeToBall,
          Measure.map_id]
      exact hSne ⟨∫ z, euclid z.1 z.2 ^ p ∂π, π, hfst, hsnd, rfl⟩
    have hS_empty : S = ∅ := Set.not_nonempty_iff_eq_empty.mp hSne
    rw [hT_empty, hS_empty, Real.sInf_empty, mul_zero]

/-- Weighted-cost transfer from `openBallAt d L` to `cubeBox d L` via `ballToCube` and `ballJac`. -/
theorem weightedCost_openBall_le_cubeBox (hd : 0 < d) {p L : ℝ}
    (hp : 0 ≤ p) (hL : 0 < L) {w : Vec d → ℝ}
    (hw_meas : Measurable w) (hw_nn : ∀ x, 0 ≤ w x) (μ : Measure (Vec d)) :
    weightedCost p euclid (openBallAt d L) w μ ≤
      3 ^ p * weightedCost p euclid (cubeBox d L)
        (fun x => w (cubeToBall x) * ballJac d L x)
        (Measure.map ballToCube (μ.restrict (openBallAt d L))) := by
  set μC : Measure (Vec d) := Measure.map ballToCube (μ.restrict (openBallAt d L))
  set wC : Vec d → ℝ := fun x => w (cubeToBall x) * ballJac d L x
  have hμC_restrict : μC.restrict (cubeBox d L) = μC := by
    ext S hS
    rw [Measure.restrict_apply hS]
    dsimp only [μC]
    rw [Measure.map_apply continuous_ballToCube.measurable (hS.inter (measurableSet_cubeBox d L)),
      Measure.map_apply continuous_ballToCube.measurable hS,
      Measure.restrict_apply (continuous_ballToCube.measurable (hS.inter (measurableSet_cubeBox d L))),
      Measure.restrict_apply (continuous_ballToCube.measurable hS)]
    congr 1
    ext y
    simp only [Set.mem_inter_iff, Set.mem_preimage]
    constructor
    · rintro ⟨⟨hyS, _⟩, hyB⟩
      exact ⟨hyS, hyB⟩
    · rintro ⟨hyS, hyB⟩
      exact ⟨⟨hyS, openCube_subset_cubeBox hL ((ballToCube_mem_openCube_iff y L).mpr hyB)⟩, hyB⟩
  have hμC_mass : μC (cubeBox d L) = μ (openBallAt d L) := by
    have := congrArg (fun m : Measure (Vec d) => m Set.univ) hμC_restrict
    rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter] at this
    rw [this]
    dsimp only [μC]
    rw [Measure.map_apply continuous_ballToCube.measurable MeasurableSet.univ,
      Set.preimage_univ, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
  have hsrc : Measure.map cubeToBall (μC.restrict (cubeBox d L)) =
      μ.restrict (openBallAt d L) := by
    rw [hμC_restrict]
    dsimp only [μC]
    rw [Measure.map_map continuous_cubeToBall.measurable continuous_ballToCube.measurable,
      show cubeToBall ∘ ballToCube = id from funext cubeToBall_ballToCube,
      Measure.map_id]
  have hwd_pull := map_ballToCube_withDensity_eq hd hL hw_meas hw_nn
  have hwd_mass :
      ((volume : Measure (Vec d)).restrict (cubeBox d L)).withDensity
          (fun x => ENNReal.ofReal (wC x)) Set.univ =
        ((volume : Measure (Vec d)).restrict (openBallAt d L)).withDensity
          (fun y => ENNReal.ofReal (w y)) Set.univ := by
    rw [← hwd_pull, Measure.map_apply continuous_ballToCube.measurable MeasurableSet.univ,
      Set.preimage_univ]
  have htgt : Measure.map cubeToBall (weightedTarget (cubeBox d L) wC μC) =
      weightedTarget (openBallAt d L) w μ := by
    unfold weightedTarget
    rw [Measure.map_smul _ continuous_cubeToBall.measurable.aemeasurable, hμC_mass, hwd_mass, ← hwd_pull,
      Measure.map_map continuous_cubeToBall.measurable continuous_ballToCube.measurable,
      show cubeToBall ∘ ballToCube = id from funext cubeToBall_ballToCube,
      Measure.map_id]
  unfold weightedCost
  rw [← hsrc, ← htgt]
  exact transportCost_map_cubeToBall_le hp _ _

/-- Density-transport transfer from `openBallAt d L` to `boxDensity` on `cubeBox d L`. -/
theorem transportCost_openBall_withDensity_le_cubeBox (hd : 0 < d) {p L : ℝ}
    (hp : 0 ≤ p) (hL : 0 < L) {u v : Vec d → ℝ}
    (hu_meas : Measurable u) (hu_nn : ∀ x, 0 ≤ u x)
    (hv_meas : Measurable v) (hv_nn : ∀ x, 0 ≤ v x) :
    transportCost p euclid
        (((volume : Measure (Vec d)).restrict (openBallAt d L)).withDensity
          (fun y => ENNReal.ofReal (u y)))
        (((volume : Measure (Vec d)).restrict (openBallAt d L)).withDensity
          (fun y => ENNReal.ofReal (v y))) ≤
      3 ^ p * transportCost p euclid
        (boxDensity (fun _ : Fin d => -L) (2 * L) (fun x => u (cubeToBall x) * ballJac d L x))
        (boxDensity (fun _ : Fin d => -L) (2 * L) (fun x => v (cubeToBall x) * ballJac d L x)) := by
  have hu_eq :
      Measure.map cubeToBall
          (boxDensity (fun _ : Fin d => -L) (2 * L) (fun x => u (cubeToBall x) * ballJac d L x)) =
        ((volume : Measure (Vec d)).restrict (openBallAt d L)).withDensity
          (fun y => ENNReal.ofReal (u y)) := by
    unfold boxDensity
    change Measure.map cubeToBall
        (((volume : Measure (Vec d)).restrict (cubeBox d L)).withDensity
          (fun x => ENNReal.ofReal (u (cubeToBall x) * ballJac d L x))) = _
    rw [← map_ballToCube_withDensity_eq hd hL hu_meas hu_nn,
      Measure.map_map continuous_cubeToBall.measurable continuous_ballToCube.measurable,
      show cubeToBall ∘ ballToCube = id from funext cubeToBall_ballToCube,
      Measure.map_id]
  have hv_eq :
      Measure.map cubeToBall
          (boxDensity (fun _ : Fin d => -L) (2 * L) (fun x => v (cubeToBall x) * ballJac d L x)) =
        ((volume : Measure (Vec d)).restrict (openBallAt d L)).withDensity
          (fun y => ENNReal.ofReal (v y)) := by
    unfold boxDensity
    change Measure.map cubeToBall
        (((volume : Measure (Vec d)).restrict (cubeBox d L)).withDensity
          (fun x => ENNReal.ofReal (v (cubeToBall x) * ballJac d L x))) = _
    rw [← map_ballToCube_withDensity_eq hd hL hv_meas hv_nn,
      Measure.map_map continuous_cubeToBall.measurable continuous_ballToCube.measurable,
      show cubeToBall ∘ ballToCube = id from funext cubeToBall_ballToCube,
      Measure.map_id]
  rw [← hu_eq, ← hv_eq]
  exact transportCost_map_cubeToBall_le hp _ _

end PullbackMeasure

end

end SharpTorus
