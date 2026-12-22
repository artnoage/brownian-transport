module

public import Torus.Transport
public import Torus.Compat

@[expose] public section

/-!
# Continuity of finite mesh transport costs

Routes ranked before formalizing the finite mesh cost:

1. **Matrix linear-program cost + explicit row/column trimming (adopted).**
   For fixed points `u i` and exponents `p > 0`, the finite coupling cost is
   the infimum of `∑ i, ∑ j, α i j * dist(u i, u j)^p` over nonnegative
   matrices with prescribed row and column sums.  Scaling excess rows and
   columns gives an explicit feasibility correction and the Lipschitz bound
   in the two marginals; composing with `x ↦ |x|` and `(∑ |x|) q` gives
   continuity and the linear upper bound.
2. **Atomic `transportCost` equivalence.**  Reusing the base transport API is
   validated here by proving `matrixCost = transportCost` between the two
   atomic marginals (for injective mesh points), extracting the finite
   matrix from an arbitrary coupling via finite-support Dirac decomposition.
3. **Dual linear-program value.**  The dual is a supremum of affine functions
   over a fixed polyhedron; strong finite-dimensional duality is not needed
   for the continuity estimate and would be a larger setup.
-/

namespace SharpTorus
open MeasureTheory Filter Topology OMA.S_arxiv_2307_10325
open scoped ENNReal NNReal Topology BoundedContinuousFunction
noncomputable section

variable {d : ℕ} {ι : Type} [Fintype ι]

/-- Cost matrix of powers of the Euclidean distance between fixed points. -/
def meshKernel (u : ι → Vec d) (p : ℝ) (i j : ι) : ℝ :=
  euclideanNorm (u i - u j) ^ p

omit [Fintype ι] in
lemma meshKernel_nonneg (u : ι → Vec d) (p : ℝ) (i j : ι) :
    0 ≤ meshKernel u p i j :=
  Real.rpow_nonneg (euclideanNorm_nonneg (u i - u j)) p

/-- Feasibility of a finite coupling matrix with row sums `a` and column sums `b`. -/
def MatrixFeasible (a b : ι → ℝ) (α : ι → ι → ℝ) : Prop :=
  (∀ i j, 0 ≤ α i j) ∧ (∀ i, ∑ j, α i j = a i) ∧ (∀ j, ∑ i, α i j = b j)

/-- The finite linear-program coupling cost. -/
def matrixCost (c : ι → ι → ℝ) (a b : ι → ℝ) : ℝ :=
  sInf {t | ∃ α : ι → ι → ℝ, MatrixFeasible a b α ∧
    t = ∑ i, ∑ j, α i j * c i j}

/-- Explicit product coupling, with zero convention when the total mass is zero. -/
def prodMatrix (a b : ι → ℝ) (i j : ι) : ℝ :=
  if ∑ k, a k = 0 then 0 else a i * b j / (∑ k, a k)

lemma sum_eq_zero_of_nonneg {a : ι → ℝ} (ha : ∀ i, 0 ≤ a i)
    (h0 : ∑ i, a i = 0) (i : ι) : a i = 0 := by
  have hle : a i ≤ ∑ k, a k :=
    Finset.single_le_sum (fun k _ => ha k) (Finset.mem_univ i)
  have hle' : a i ≤ 0 := by simpa [h0] using hle
  exact le_antisymm hle' (ha i)

lemma prodMatrix_feasible {a b : ι → ℝ} (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j)
    (hsum : ∑ i, a i = ∑ j, b j) :
    MatrixFeasible a b (prodMatrix a b) := by
  let T : ℝ := ∑ k, a k
  have hTnn : 0 ≤ T := Finset.sum_nonneg fun k _ => ha k
  refine ⟨?_, ?_, ?_⟩
  · intro i j
    dsimp [prodMatrix, T]
    by_cases h0 : ∑ k, a k = 0
    · simp [h0]
    · rw [if_neg h0]
      have hpos : 0 < ∑ k, a k := lt_of_le_of_ne hTnn (Ne.symm h0)
      exact div_nonneg (mul_nonneg (ha i) (hb j)) hpos.le
  · intro i
    dsimp [prodMatrix, T]
    by_cases h0 : ∑ k, a k = 0
    · simp [h0, sum_eq_zero_of_nonneg ha h0 i]
    · simp_rw [if_neg h0]
      rw [← Finset.sum_div, ← Finset.mul_sum, ← hsum]
      field_simp [h0]
  · intro j
    dsimp [prodMatrix, T]
    by_cases h0 : ∑ k, a k = 0
    · have hb0 : ∑ k, b k = 0 := by simpa [hsum] using h0
      simp [h0, sum_eq_zero_of_nonneg hb hb0 j]
    · simp_rw [if_neg h0]
      rw [← Finset.sum_div, ← Finset.sum_mul]
      field_simp [h0]

lemma matrixCost_bddBelow (c : ι → ι → ℝ) (hc : ∀ i j, 0 ≤ c i j)
    (a b : ι → ℝ) : BddBelow {t | ∃ α : ι → ι → ℝ, MatrixFeasible a b α ∧
      t = ∑ i, ∑ j, α i j * c i j} := by
  refine ⟨0, ?_⟩
  rintro t ⟨α, hα, rfl⟩
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
    mul_nonneg (hα.1 i j) (hc i j)

lemma matrixCost_nonneg (c : ι → ι → ℝ) (hc : ∀ i j, 0 ≤ c i j)
    (a b : ι → ℝ) : 0 ≤ matrixCost c a b := by
  unfold matrixCost
  apply Real.sInf_nonneg
  rintro t ⟨α, hα, rfl⟩
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
    mul_nonneg (hα.1 i j) (hc i j)

lemma matrixCost_le_of_feasible (c : ι → ι → ℝ) (hc : ∀ i j, 0 ≤ c i j)
    {a b : ι → ℝ} {α : ι → ι → ℝ} (hα : MatrixFeasible a b α) :
    matrixCost c a b ≤ ∑ i, ∑ j, α i j * c i j := by
  unfold matrixCost
  refine csInf_le (matrixCost_bddBelow c hc a b) ?_
  exact ⟨α, hα, rfl⟩

lemma matrixCost_le_mul_total (c : ι → ι → ℝ)
    (hc0 : ∀ i j, 0 ≤ c i j) {C : ℝ} (hcC : ∀ i j, c i j ≤ C)
    {a b : ι → ℝ} (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j)
    (hsum : ∑ i, a i = ∑ j, b j) :
    matrixCost c a b ≤ C * ∑ i, a i := by
  have hfeas := prodMatrix_feasible ha hb hsum
  refine (matrixCost_le_of_feasible c hc0 hfeas).trans ?_
  have hrow := hfeas.2.1
  have hsum_prod : ∑ i, ∑ j, prodMatrix a b i j = ∑ i, a i :=
    Finset.sum_congr rfl fun i _ => hrow i
  calc
    ∑ i, ∑ j, prodMatrix a b i j * c i j
        ≤ ∑ i, ∑ j, prodMatrix a b i j * C := by
          refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
          exact mul_le_mul_of_nonneg_left (hcC i j) (hfeas.1 i j)
    _ = C * ∑ i, ∑ j, prodMatrix a b i j := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          ring
    _ = C * ∑ i, a i := by rw [hsum_prod]

lemma min_one_div_mul {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    min 1 (y / x) * x = min x y := by
  rcases eq_or_lt_of_le hx with rfl | hxpos
  · simp [min_eq_left hy]
  · rcases le_total y x with hyx | hxy
    · have hdiv : y / x ≤ 1 := (div_le_one hxpos).mpr hyx
      rw [min_eq_right hdiv, div_mul_cancel₀ y hxpos.ne', min_eq_right hyx]
    · have hdiv : 1 ≤ y / x := (one_le_div hxpos).mpr hxy
      rw [min_eq_left hdiv, one_mul, min_eq_left hxy]

lemma sub_min_le_abs_add {x y r : ℝ} (hr : 0 ≤ r) :
    y - min (x - r) y ≤ |y - x| + r := by
  by_cases h : y ≤ x - r
  · rw [min_eq_right h, sub_self]
    exact add_nonneg (abs_nonneg _) hr
  · have hle : x - r ≤ y := le_of_not_ge h
    rw [min_eq_left hle]
    have hdiff : y - (x - r) = (y - x) + r := by ring
    rw [hdiff]
    linarith [le_abs_self (y - x)]

lemma matrixCost_le_add_of_feasible
    {c : ι → ι → ℝ} (hc0 : ∀ i j, 0 ≤ c i j)
    {C : ℝ} (hC : 0 ≤ C) (hcC : ∀ i j, c i j ≤ C)
    {a b a' b' : ι → ℝ}
    (ha : ∀ i, 0 ≤ a i) (_hb : ∀ j, 0 ≤ b j)
    (ha' : ∀ i, 0 ≤ a' i) (hb' : ∀ j, 0 ≤ b' j)
    (hsum : ∑ i, a i = ∑ j, b j) (hsum' : ∑ i, a' i = ∑ j, b' j)
    {α : ι → ι → ℝ} (hα : MatrixFeasible a b α) :
    matrixCost c a' b' ≤ (∑ i, ∑ j, α i j * c i j) +
      C * (∑ i, |a i - a' i| + ∑ j, |b j - b' j|) := by
  let Ea : ℝ := ∑ i, |a i - a' i|
  let Eb : ℝ := ∑ j, |b j - b' j|
  let s : ι → ℝ := fun i => min 1 (a' i / a i)
  let β : ι → ι → ℝ := fun i j => α i j * s i
  have hs0 : ∀ i, 0 ≤ s i := fun i =>
    le_min zero_le_one (div_nonneg (ha' i) (ha i))
  have hs1 : ∀ i, s i ≤ 1 := fun i => min_le_left _ _
  have hβ0 : ∀ i j, 0 ≤ β i j := fun i j =>
    mul_nonneg (hα.1 i j) (hs0 i)
  have hβrow : ∀ i, ∑ j, β i j = min (a i) (a' i) := by
    intro i
    have hsumβ : ∑ j, β i j = (∑ j, α i j) * s i := by
      dsimp [β]
      rw [← Finset.sum_mul]
    rw [hsumβ, hα.2.1 i]
    dsimp [s]
    rw [mul_comm]
    exact min_one_div_mul (ha i) (ha' i)
  have hβ_le_α : ∀ i j, β i j ≤ α i j := by
    intro i j
    dsimp [β]
    exact mul_le_of_le_one_right (hα.1 i j) (hs1 i)
  let colβ : ι → ℝ := fun j => ∑ i, β i j
  have hcolβ0 : ∀ j, 0 ≤ colβ j := fun j =>
    Finset.sum_nonneg fun i _ => hβ0 i j
  have hcolβ_le_b : ∀ j, colβ j ≤ b j := by
    intro j
    dsimp [colβ]
    calc
      ∑ i, β i j ≤ ∑ i, α i j :=
        Finset.sum_le_sum fun i _ => hβ_le_α i j
      _ = b j := hα.2.2 j
  let t : ι → ℝ := fun j => min 1 (b' j / colβ j)
  have ht0 : ∀ j, 0 ≤ t j := fun j =>
    le_min zero_le_one (div_nonneg (hb' j) (hcolβ0 j))
  have ht1 : ∀ j, t j ≤ 1 := fun j => min_le_left _ _
  let γ : ι → ι → ℝ := fun i j => β i j * t j
  have hγ0 : ∀ i j, 0 ≤ γ i j := fun i j =>
    mul_nonneg (hβ0 i j) (ht0 j)
  have hγ_col : ∀ j, ∑ i, γ i j = min (colβ j) (b' j) := by
    intro j
    have hsumγ : ∑ i, γ i j = colβ j * t j := by
      dsimp [γ, colβ]
      rw [← Finset.sum_mul]
    rw [hsumγ]
    dsimp [t]
    rw [mul_comm]
    exact min_one_div_mul (hcolβ0 j) (hb' j)
  have hγ_le_β : ∀ i j, γ i j ≤ β i j := by
    intro i j
    dsimp [γ]
    exact mul_le_of_le_one_right (hβ0 i j) (ht1 j)
  have hγ_row_le_a' : ∀ i, ∑ j, γ i j ≤ a' i := by
    intro i
    calc
      ∑ j, γ i j ≤ ∑ j, β i j :=
        Finset.sum_le_sum fun j _ => hγ_le_β i j
      _ = min (a i) (a' i) := hβrow i
      _ ≤ a' i := min_le_right _ _
  let ra : ι → ℝ := fun i => a' i - ∑ j, γ i j
  let rb : ι → ℝ := fun j => b' j - ∑ i, γ i j
  have hra0 : ∀ i, 0 ≤ ra i := fun i => sub_nonneg.mpr (hγ_row_le_a' i)
  have hrb0 : ∀ j, 0 ≤ rb j := fun j => by
    dsimp [rb]
    rw [hγ_col j]
    exact sub_nonneg.mpr (min_le_right _ _)
  have hsum_ra : ∑ i, ra i = (∑ i, a' i) - ∑ i, ∑ j, γ i j := by
    dsimp [ra]
    rw [Finset.sum_sub_distrib]
  have hsum_rb : ∑ j, rb j = (∑ j, b' j) - ∑ j, ∑ i, γ i j := by
    dsimp [rb]
    rw [Finset.sum_sub_distrib]
  have hγ_comm : ∑ i, ∑ j, γ i j = ∑ j, ∑ i, γ i j :=
    Finset.sum_comm
  have hD_eq : ∑ i, ra i = ∑ j, rb j := by
    rw [hsum_ra, hsum_rb, hsum', hγ_comm]
  let D : ℝ := ∑ i, ra i
  have hD_nonneg : 0 ≤ D := by
    dsimp [D]
    exact Finset.sum_nonneg fun i _ => hra0 i
  let res : ι → ι → ℝ := prodMatrix ra rb
  have hres : MatrixFeasible ra rb res :=
    prodMatrix_feasible hra0 hrb0 hD_eq
  let α' : ι → ι → ℝ := fun i j => γ i j + res i j
  have hα' : MatrixFeasible a' b' α' := by
    refine ⟨?_, ?_, ?_⟩
    · intro i j
      exact add_nonneg (hγ0 i j) (hres.1 i j)
    · intro i
      dsimp [α']
      rw [Finset.sum_add_distrib, hres.2.1 i]
      dsimp [ra]
      ring
    · intro j
      dsimp [α']
      rw [Finset.sum_add_distrib, hres.2.2 j]
      dsimp [rb]
      ring
  have hcost_γ_le_α : ∑ i, ∑ j, γ i j * c i j ≤
      ∑ i, ∑ j, α i j * c i j := by
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    have hγ_le_α : γ i j ≤ α i j := (hγ_le_β i j).trans (hβ_le_α i j)
    exact mul_le_mul_of_nonneg_right hγ_le_α (hc0 i j)
  have hcost_res_le : ∑ i, ∑ j, res i j * c i j ≤ C * D := by
    have hsum_res : ∑ i, ∑ j, res i j = D := by
      calc
        ∑ i, ∑ j, res i j = ∑ i, ra i :=
          Finset.sum_congr rfl fun i _ => hres.2.1 i
        _ = D := rfl
    calc
      ∑ i, ∑ j, res i j * c i j
          ≤ ∑ i, ∑ j, res i j * C := by
            refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
            exact mul_le_mul_of_nonneg_left (hcC i j) (hres.1 i j)
      _ = C * ∑ i, ∑ j, res i j := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            ring
      _ = C * D := by rw [hsum_res]
  have hcost_α' : ∑ i, ∑ j, α' i j * c i j =
      (∑ i, ∑ j, γ i j * c i j) + ∑ i, ∑ j, res i j * c i j := by
    dsimp [α']
    simp only [add_mul]
    calc
      ∑ i, ∑ j, (γ i j * c i j + res i j * c i j)
          = ∑ i, (∑ j, γ i j * c i j + ∑ j, res i j * c i j) := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.sum_add_distrib]
      _ = (∑ i, ∑ j, γ i j * c i j) + ∑ i, ∑ j, res i j * c i j := by
              rw [Finset.sum_add_distrib]
  have hR_le_Ea : ∑ i, (a i - min (a i) (a' i)) ≤ Ea := by
    dsimp [Ea]
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases h : a i ≤ a' i
    · rw [min_eq_left h, sub_self]
      exact abs_nonneg _
    · have hle : a' i ≤ a i := le_of_not_ge h
      rw [min_eq_right hle]
      exact le_abs_self _
  have hred_eq : ∑ j, (b j - colβ j) = ∑ i, (a i - min (a i) (a' i)) := by
    have hsumβcol : ∑ j, colβ j = ∑ i, ∑ j, β i j := by
      dsimp [colβ]
      exact Finset.sum_comm
    have hsumβrow : ∑ i, ∑ j, β i j = ∑ i, min (a i) (a' i) :=
      Finset.sum_congr rfl fun i _ => hβrow i
    calc
      ∑ j, (b j - colβ j) = ∑ j, b j - ∑ j, colβ j := by
        rw [Finset.sum_sub_distrib]
      _ = ∑ i, a i - ∑ i, min (a i) (a' i) := by
        rw [hsumβcol, hsumβrow, ← hsum]
      _ = ∑ i, (a i - min (a i) (a' i)) := by
        rw [Finset.sum_sub_distrib]
  have hD_le_E : D ≤ Ea + Eb := by
    have hD_sum : D = ∑ j, rb j := by
      dsimp [D]
      exact hD_eq
    rw [hD_sum]
    have hterm : ∀ j, rb j ≤ |b j - b' j| + (b j - colβ j) := by
      intro j
      dsimp [rb]
      rw [hγ_col j]
      have hcol_eq : colβ j = b j - (b j - colβ j) := by ring
      have hmin : min (colβ j) (b' j) = min (b j - (b j - colβ j)) (b' j) := by
        conv_lhs => rw [hcol_eq]
      rw [hmin]
      simpa [abs_sub_comm] using
        (sub_min_le_abs_add (x := b j) (y := b' j) (r := b j - colβ j)
          (sub_nonneg.mpr (hcolβ_le_b j)))
    calc
      ∑ j, rb j ≤ ∑ j, (|b j - b' j| + (b j - colβ j)) :=
        Finset.sum_le_sum fun j _ => hterm j
      _ = (∑ j, |b j - b' j|) + ∑ j, (b j - colβ j) := by
        rw [Finset.sum_add_distrib]
      _ = (∑ j, |b j - b' j|) + ∑ i, (a i - min (a i) (a' i)) := by rw [hred_eq]
      _ ≤ (∑ j, |b j - b' j|) + Ea := add_le_add le_rfl hR_le_Ea
      _ = Eb + Ea := rfl
      _ = Ea + Eb := by ring
  have hcost_α'_le : ∑ i, ∑ j, α' i j * c i j ≤
      (∑ i, ∑ j, α i j * c i j) + C * (Ea + Eb) := by
    rw [hcost_α']
    have h1 : (∑ i, ∑ j, γ i j * c i j) ≤ ∑ i, ∑ j, α i j * c i j :=
      hcost_γ_le_α
    have h2 : ∑ i, ∑ j, res i j * c i j ≤ C * (Ea + Eb) :=
      hcost_res_le.trans (mul_le_mul_of_nonneg_left hD_le_E hC)
    linarith
  exact (matrixCost_le_of_feasible c hc0 hα').trans hcost_α'_le

theorem matrixCost_le_add
    {c : ι → ι → ℝ} (hc0 : ∀ i j, 0 ≤ c i j)
    {C : ℝ} (hC : 0 ≤ C) (hcC : ∀ i j, c i j ≤ C)
    {a b a' b' : ι → ℝ}
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j)
    (ha' : ∀ i, 0 ≤ a' i) (hb' : ∀ j, 0 ≤ b' j)
    (hsum : ∑ i, a i = ∑ j, b j) (hsum' : ∑ i, a' i = ∑ j, b' j) :
    matrixCost c a' b' ≤ matrixCost c a b +
      C * (∑ i, |a i - a' i| + ∑ j, |b j - b' j|) := by
  let E : ℝ := ∑ i, |a i - a' i| + ∑ j, |b j - b' j|
  have hne : {t | ∃ α : ι → ι → ℝ, MatrixFeasible a b α ∧
      t = ∑ i, ∑ j, α i j * c i j}.Nonempty := by
    refine ⟨_, prodMatrix a b, prodMatrix_feasible ha hb hsum, rfl⟩
  have hle : matrixCost c a' b' - C * E ≤ matrixCost c a b := by
    have hmain : matrixCost c a' b' - C * E ≤
        sInf {t | ∃ α : ι → ι → ℝ, MatrixFeasible a b α ∧
          t = ∑ i, ∑ j, α i j * c i j} := by
      refine le_csInf hne ?_
      rintro t ⟨α, hα, rfl⟩
      have h := matrixCost_le_add_of_feasible hc0 hC hcC ha hb ha' hb' hsum hsum' hα
      dsimp [E]
      linarith
    simpa [matrixCost] using hmain
  linarith

theorem matrixCost_lipschitz
    {c : ι → ι → ℝ} (hc0 : ∀ i j, 0 ≤ c i j)
    {C : ℝ} (hC : 0 ≤ C) (hcC : ∀ i j, c i j ≤ C)
    {a b a' b' : ι → ℝ}
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j)
    (ha' : ∀ i, 0 ≤ a' i) (hb' : ∀ j, 0 ≤ b' j)
    (hsum : ∑ i, a i = ∑ j, b j) (hsum' : ∑ i, a' i = ∑ j, b' j) :
    |matrixCost c a b - matrixCost c a' b'| ≤
      C * (∑ i, |a i - a' i| + ∑ j, |b j - b' j|) := by
  have h1 := matrixCost_le_add hc0 hC hcC ha hb ha' hb' hsum hsum'
  have h2raw := matrixCost_le_add hc0 hC hcC ha' hb' ha hb hsum' hsum
  have h2 : matrixCost c a b ≤ matrixCost c a' b' +
      C * (∑ i, |a i - a' i| + ∑ j, |b j - b' j|) := by
    simpa [abs_sub_comm] using h2raw
  rw [abs_le]
  constructor <;> linarith

/-- Mass vector obtained from a real vector by taking coordinatewise absolute values. -/
def massVec (x : ι → ℝ) : ι → ℝ := fun i => |x i|

/-- Deterministic second marginal weights proportional to fixed normalized weights `q`. -/
def targetVec (q x : ι → ℝ) : ι → ℝ :=
  fun j => (∑ i, |x i|) * q j

/-- Finite mesh coupling cost between the two marginals. -/
def meshCost (p : ℝ) (u : ι → Vec d) (q : ι → ℝ) (x : ι → ℝ) : ℝ :=
  matrixCost (meshKernel u p) (massVec x) (targetVec q x)

/-- A uniform positive upper bound for all entries of the mesh kernel. -/
def meshBound (u : ι → Vec d) (p : ℝ) : ℝ :=
  (∑ i, ∑ j, meshKernel u p i j) + 1

lemma meshBound_pos (u : ι → Vec d) (p : ℝ) : 0 < meshBound u p := by
  dsimp [meshBound]
  have hnn : 0 ≤ ∑ i, ∑ j, meshKernel u p i j :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => meshKernel_nonneg u p i j
  linarith

lemma meshKernel_le_meshBound (u : ι → Vec d) (p : ℝ) (i j : ι) :
    meshKernel u p i j ≤ meshBound u p := by
  dsimp [meshBound]
  have hrow : meshKernel u p i j ≤ ∑ j' : ι, meshKernel u p i j' :=
    Finset.single_le_sum (fun j' _ => meshKernel_nonneg u p i j') (Finset.mem_univ j)
  have hsum : (∑ j' : ι, meshKernel u p i j') ≤
      ∑ i' : ι, ∑ j' : ι, meshKernel u p i' j' :=
    Finset.single_le_sum (fun i' _ => Finset.sum_nonneg fun j' _ => meshKernel_nonneg u p i' j')
      (Finset.mem_univ i)
  linarith

omit [Fintype ι] in
lemma massVec_nonneg (x : ι → ℝ) (i : ι) : 0 ≤ massVec x i := abs_nonneg (x i)

lemma targetVec_nonneg {q : ι → ℝ} (hq : ∀ j, 0 ≤ q j) (x : ι → ℝ) (j : ι) :
    0 ≤ targetVec q x j := by
  dsimp [targetVec]
  exact mul_nonneg (Finset.sum_nonneg fun i _ => abs_nonneg (x i)) (hq j)

lemma mass_target_total {q : ι → ℝ} (hqsum : ∑ j, q j = 1) (x : ι → ℝ) :
    ∑ i, massVec x i = ∑ j, targetVec q x j := by
  dsimp [massVec, targetVec]
  rw [← Finset.mul_sum, hqsum, mul_one]

lemma meshCost_nonneg (p : ℝ) (u : ι → Vec d) (q : ι → ℝ) (x : ι → ℝ) :
    0 ≤ meshCost p u q x :=
  matrixCost_nonneg (meshKernel u p) (meshKernel_nonneg u p) (massVec x) (targetVec q x)

lemma meshCost_linear_le (p : ℝ) (u : ι → Vec d) {q : ι → ℝ}
    (hq : ∀ j, 0 ≤ q j) (hqsum : ∑ j, q j = 1) (x : ι → ℝ) :
    meshCost p u q x ≤ meshBound u p * (1 + ∑ i, |x i|) := by
  have htot : ∑ i, massVec x i = ∑ j, targetVec q x j :=
    mass_target_total hqsum x
  have hunb := matrixCost_le_mul_total (meshKernel u p) (meshKernel_nonneg u p)
    (C := meshBound u p) (meshKernel_le_meshBound u p)
    (massVec_nonneg x) (targetVec_nonneg hq x) htot
  have hBnn : 0 ≤ meshBound u p := (meshBound_pos u p).le
  have hsum_nn : 0 ≤ ∑ i, |x i| :=
    Finset.sum_nonneg fun i _ => abs_nonneg (x i)
  calc
    meshCost p u q x ≤ meshBound u p * ∑ i, massVec x i := hunb
    _ = meshBound u p * ∑ i, |x i| := rfl
    _ ≤ meshBound u p * (1 + ∑ i, |x i|) := by
          exact mul_le_mul_of_nonneg_left (by linarith) hBnn

lemma meshCost_distance_le (p : ℝ) (u : ι → Vec d) {q : ι → ℝ}
    (hq : ∀ j, 0 ≤ q j) (hqsum : ∑ j, q j = 1) (x y : ι → ℝ) :
    |meshCost p u q x - meshCost p u q y| ≤
      2 * meshBound u p * ∑ i, |x i - y i| := by
  have hBpos := meshBound_pos u p
  have hBnn : 0 ≤ meshBound u p := hBpos.le
  have hx_tot : ∑ i, massVec x i = ∑ j, targetVec q x j :=
    mass_target_total hqsum x
  have hy_tot : ∑ i, massVec y i = ∑ j, targetVec q y j :=
    mass_target_total hqsum y
  have hlip := matrixCost_lipschitz (c := meshKernel u p) (hc0 := meshKernel_nonneg u p)
    (C := meshBound u p) hBnn (meshKernel_le_meshBound u p)
    (massVec_nonneg x) (targetVec_nonneg hq x)
    (massVec_nonneg y) (targetVec_nonneg hq y) hx_tot hy_tot
  have hsource : ∑ i, |massVec x i - massVec y i| ≤ ∑ i, |x i - y i| := by
    refine Finset.sum_le_sum fun i _ => ?_
    dsimp [massVec]
    exact abs_abs_sub_abs_le_abs_sub (x i) (y i)
  have hMdiff : |(∑ i, |x i|) - (∑ i, |y i|)| ≤ ∑ i, |x i - y i| := by
    have h1 : |(∑ i, |x i|) - (∑ i, |y i|)| ≤
        ∑ i, |(|x i| - |y i|)| := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.abs_sum_le_sum_abs _ _
    have h2 : ∑ i, |(|x i| - |y i|)| ≤ ∑ i, |x i - y i| :=
      Finset.sum_le_sum fun i _ => abs_abs_sub_abs_le_abs_sub (x i) (y i)
    exact h1.trans h2
  have htarget_term : ∀ j, |targetVec q x j - targetVec q y j| =
      |(∑ i, |x i|) - (∑ i, |y i|)| * q j := by
    intro j
    dsimp [targetVec]
    rw [← sub_mul, abs_mul, abs_of_nonneg (hq j)]
  have htarget : ∑ j, |targetVec q x j - targetVec q y j| ≤
      ∑ i, |x i - y i| := by
    calc
      ∑ j, |targetVec q x j - targetVec q y j|
          = |(∑ i, |x i|) - (∑ i, |y i|)| * (∑ j, q j) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [htarget_term j]
      _ = |(∑ i, |x i|) - (∑ i, |y i|)| := by rw [hqsum, mul_one]
      _ ≤ ∑ i, |x i - y i| := hMdiff
  have hE : (∑ i, |massVec x i - massVec y i|) +
      ∑ j, |targetVec q x j - targetVec q y j| ≤
      2 * ∑ i, |x i - y i| := by
    linarith
  have hnonneg : 0 ≤ (∑ i, |massVec x i - massVec y i|) +
      ∑ j, |targetVec q x j - targetVec q y j| := by
    exact add_nonneg (Finset.sum_nonneg fun i _ => abs_nonneg _)
      (Finset.sum_nonneg fun j _ => abs_nonneg _)
  calc
    |meshCost p u q x - meshCost p u q y|
        ≤ meshBound u p *
            ((∑ i, |massVec x i - massVec y i|) +
              ∑ j, |targetVec q x j - targetVec q y j|) := hlip
    _ ≤ meshBound u p * (2 * ∑ i, |x i - y i|) :=
          mul_le_mul_of_nonneg_left hE hBnn
    _ = 2 * meshBound u p * ∑ i, |x i - y i| := by ring

lemma continuous_meshCost (p : ℝ) (u : ι → Vec d) {q : ι → ℝ}
    (hq : ∀ j, 0 ≤ q j) (hqsum : ∑ j, q j = 1) :
    Continuous (fun x : ι → ℝ => meshCost p u q x) := by
  rw [continuous_iff_continuousAt]
  intro y
  rw [Metric.continuousAt_iff]
  intro ε hε
  let C2 : ℝ := 2 * meshBound u p
  have hC2pos : 0 < C2 := by
    dsimp [C2]
    exact mul_pos (by norm_num) (meshBound_pos u p)
  have hsum_cont : Continuous (fun x : ι → ℝ => ∑ i, |x i - y i|) := by
    refine continuous_finsetSum _ fun i _ => ?_
    exact ((continuous_apply i).sub continuous_const).abs
  have hsum_tend : Tendsto (fun x : ι → ℝ => ∑ i, |x i - y i|) (𝓝 y) (𝓝 0) := by
    simpa using hsum_cont.tendsto y
  obtain ⟨δ, hδpos, hδ⟩ :=
    Metric.tendsto_nhds_nhds.mp hsum_tend (ε / C2) (div_pos hε hC2pos)
  refine ⟨δ, hδpos, fun x hx => ?_⟩
  have hsum_nn : 0 ≤ ∑ i, |x i - y i| :=
    Finset.sum_nonneg fun i _ => abs_nonneg (x i - y i)
  have hsum_lt : ∑ i, |x i - y i| < ε / C2 := by
    have h := hδ hx
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg hsum_nn] at h
  have hlip := meshCost_distance_le p u hq hqsum x y
  have hcalc : |meshCost p u q x - meshCost p u q y| ≤
      C2 * ∑ i, |x i - y i| := by
    simpa [C2, mul_assoc] using hlip
  have hmul : C2 * (∑ i, |x i - y i|) < C2 * (ε / C2) :=
    mul_lt_mul_of_pos_left hsum_lt hC2pos
  have hlt : |meshCost p u q x - meshCost p u q y| < ε := by
    calc
      |meshCost p u q x - meshCost p u q y|
          ≤ C2 * ∑ i, |x i - y i| := hcalc
      _ < C2 * (ε / C2) := hmul
      _ = ε := by field_simp [hC2pos.ne']
  rwa [Real.dist_eq]


/-- Atomic measure associated with a finite mass vector on points `u`. -/
def atomicMeasure (u : ι → Vec d) (a : ι → ℝ) : Measure (Vec d) :=
  ∑ i, ENNReal.ofReal (a i) • Measure.dirac (u i)

/-- Coupling measure determined by a finite matrix. -/
def matrixCouplingMeasure (u : ι → Vec d) (α : ι → ι → ℝ) :
    Measure (Vec d × Vec d) :=
  ∑ i, ∑ j, ENNReal.ofReal (α i j) • Measure.dirac (u i, u j)

lemma fst_finset_measure_sum {κ : Type} [Fintype κ]
    (π : κ → Measure (Vec d × Vec d)) :
    (∑ i, π i).fst = ∑ i, (π i).fst := by
  rw [Measure.fst, Measure.map_finset_sum' measurable_fst.aemeasurable]
  rfl

lemma snd_finset_measure_sum {κ : Type} [Fintype κ]
    (π : κ → Measure (Vec d × Vec d)) :
    (∑ i, π i).snd = ∑ i, (π i).snd := by
  rw [Measure.snd, Measure.map_finset_sum' measurable_snd.aemeasurable]
  rfl

lemma fst_smul_dirac_pair (c : ℝ≥0∞) (x y : Vec d) :
    (c • Measure.dirac (x, y)).fst = c • Measure.dirac x := by
  rw [Measure.fst, Measure.map_smul _ measurable_fst.aemeasurable, Measure.map_dirac]

lemma snd_smul_dirac_pair (c : ℝ≥0∞) (x y : Vec d) :
    (c • Measure.dirac (x, y)).snd = c • Measure.dirac y := by
  rw [Measure.snd, Measure.map_smul _ measurable_snd.aemeasurable, Measure.map_dirac]

lemma fst_matrixCouplingMeasure (u : ι → Vec d) (α : ι → ι → ℝ) :
    (matrixCouplingMeasure u α).fst =
      ∑ i, (∑ j, ENNReal.ofReal (α i j)) • Measure.dirac (u i) := by
  dsimp [matrixCouplingMeasure]
  rw [fst_finset_measure_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [fst_finset_measure_sum]
  simp only [fst_smul_dirac_pair]
  rw [Finset.sum_smul]

lemma snd_matrixCouplingMeasure (u : ι → Vec d) (α : ι → ι → ℝ) :
    (matrixCouplingMeasure u α).snd =
      ∑ j, (∑ i, ENNReal.ofReal (α i j)) • Measure.dirac (u j) := by
  dsimp [matrixCouplingMeasure]
  rw [snd_finset_measure_sum]
  simp_rw [snd_finset_measure_sum]
  simp only [snd_smul_dirac_pair]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_smul]

lemma matrixCouplingMeasure_fst_eq (u : ι → Vec d) {a b : ι → ℝ}
    {α : ι → ι → ℝ} (hα : MatrixFeasible a b α) :
    (matrixCouplingMeasure u α).fst = atomicMeasure u a := by
  rw [fst_matrixCouplingMeasure]
  dsimp [atomicMeasure]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ => hα.1 i j), hα.2.1 i]

lemma matrixCouplingMeasure_snd_eq (u : ι → Vec d) {a b : ι → ℝ}
    {α : ι → ι → ℝ} (hα : MatrixFeasible a b α) :
    (matrixCouplingMeasure u α).snd = atomicMeasure u b := by
  rw [snd_matrixCouplingMeasure]
  dsimp [atomicMeasure]
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => hα.1 i j), hα.2.2 j]

lemma integral_meshKernel_matrixCoupling (u : ι → Vec d) (p : ℝ) (α : ι → ι → ℝ)
    (hα : ∀ i j, 0 ≤ α i j) :
    ∫ z : Vec d × Vec d, euclideanNorm (z.1 - z.2) ^ p
        ∂(matrixCouplingMeasure u α) =
      ∑ i, ∑ j, α i j * meshKernel u p i j := by
  dsimp [matrixCouplingMeasure, meshKernel]
  have hint_each : ∀ i j : ι, Integrable
      (fun z : Vec d × Vec d => euclideanNorm (z.1 - z.2) ^ p)
      (ENNReal.ofReal (α i j) • Measure.dirac (u i, u j)) := by
    intro i j
    exact (integrable_dirac (a := (u i, u j))
      (f := fun z : Vec d × Vec d => euclideanNorm (z.1 - z.2) ^ p) (by simp))
      |>.smul_measure ENNReal.ofReal_ne_top
  have hinner : ∀ i, (∫ z : Vec d × Vec d, euclideanNorm (z.1 - z.2) ^ p
      ∂(∑ j, ENNReal.ofReal (α i j) • Measure.dirac (u i, u j))) =
      ∑ j, α i j * meshKernel u p i j := by
    intro i
    rw [integral_finsetSum_measure (fun j _ => hint_each i j)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_smul_measure, integral_dirac]
    simp [meshKernel, ENNReal.toReal_ofReal (hα i j)]
  rw [integral_finsetSum_measure (fun i _ => by
    exact integrable_finsetSum_measure.2 (fun j _ => hint_each i j))]
  exact Finset.sum_congr rfl fun i _ => hinner i


lemma measure_eq_finsetSum_dirac {α : Type} [MeasurableSpace α]
    [MeasurableSingletonClass α] {μ : Measure α} {T : Finset α}
    (hT : μ ((T : Set α)ᶜ) = 0) :
    μ = ∑ x ∈ T, μ {x} • Measure.dirac x := by
  classical
  ext s hs
  rw [Measure.finsetSum_apply]
  simp_rw [Measure.smul_apply, smul_eq_mul]
  have hRHS : (∑ x ∈ T, μ {x} * Measure.dirac x s) =
      ∑ x ∈ T, (if x ∈ s then μ {x} else 0) := by
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [Measure.dirac_apply]
    by_cases hxs : x ∈ s <;> simp [hxs]
  rw [hRHS]
  have hTmeas : MeasurableSet (T : Set α) := T.finite_toSet.measurableSet
  have hdisj : Disjoint (s ∩ (T : Set α)) (s \ (T : Set α)) := by
    rw [Set.disjoint_left]
    intro x hx1 hx2
    exact hx2.2 hx1.2
  have hunion : s = (s ∩ (T : Set α)) ∪ (s \ (T : Set α)) := by
    ext x
    by_cases hx : x ∈ (T : Set α) <;> simp
  have hdiff0 : μ (s \ (T : Set α)) = 0 := by
    apply measure_mono_null _ hT
    intro x hx
    exact hx.2
  have hdisj2 : Disjoint (s ∩ (T : Set α)) (s \ (T : Set α)) := hdisj
  have hmeasure : μ s = μ (s ∩ (T : Set α)) := by
    calc
      μ s = μ ((s ∩ (T : Set α)) ∪ (s \ (T : Set α))) := congrArg μ hunion
      _ = μ (s ∩ (T : Set α)) + μ (s \ (T : Set α)) :=
            measure_union hdisj2 ((hs.diff hTmeas))
      _ = μ (s ∩ (T : Set α)) := by rw [hdiff0, add_zero]
  rw [hmeasure]
  have hunion2 : s ∩ (T : Set α) = ⋃ x ∈ T, ({x} : Set α) ∩ s := by
    ext y
    simp only [Set.mem_inter_iff, Finset.mem_coe, Set.mem_iUnion, Set.mem_singleton_iff,
      Set.mem_inter_iff]
    constructor
    · rintro ⟨hys, hyT⟩
      exact ⟨y, hyT, rfl, hys⟩
    · rintro ⟨x, hxT, rfl, hys⟩
      exact ⟨hys, hxT⟩
  rw [hunion2, measure_biUnion_finset]
  · refine Finset.sum_congr rfl fun x hx => ?_
    by_cases hxs : x ∈ s
    · have hset : ({x} : Set α) ∩ s = {x} := by
        ext y; simp [hxs]
      rw [hset]
      simp [hxs]
    · have hset : ({x} : Set α) ∩ s = ∅ := by
        ext y; simp [hxs]
      rw [hset]
      simp [hxs]
  · intro x hx y hy hxy
    change Disjoint (({x} : Set α) ∩ s) (({y} : Set α) ∩ s)
    rw [Set.disjoint_left]
    intro z hz1 hz2
    simp only [Set.mem_inter_iff, Set.mem_singleton_iff] at hz1 hz2
    exact hxy (hz1.1.symm.trans hz2.1)
  · intro x hx
    exact (measurableSet_singleton x).inter hs


def pointPair (u : ι → Vec d) : ι × ι → Vec d × Vec d :=
  fun ij => (u ij.1, u ij.2)

lemma atomicMeasure_compl_range (u : ι → Vec d) (a : ι → ℝ) :
    atomicMeasure u a (Set.range u)ᶜ = 0 := by
  dsimp [atomicMeasure]
  rw [Measure.finsetSum_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [Measure.smul_apply, Measure.dirac_apply]
  simp

lemma atomicMeasure_singleton {u : ι → Vec d} (hu : Function.Injective u)
    {a : ι → ℝ} (i : ι) :
    atomicMeasure u a {u i} = ENNReal.ofReal (a i) := by
  dsimp [atomicMeasure]
  rw [Measure.finsetSum_apply]
  rw [Finset.sum_eq_single i]
  · simp [Measure.smul_apply]
  · intro k _ hki
    rw [Measure.smul_apply, Measure.dirac_apply]
    have hne : u k ≠ u i := hu.ne hki
    simp [hne]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

omit [Fintype ι] in
lemma pointPair_injective {u : ι → Vec d} (hu : Function.Injective u) :
    Function.Injective (pointPair u) := by
  intro x y h
  apply Prod.ext
  · exact hu (congrArg Prod.fst h)
  · exact hu (congrArg Prod.snd h)

lemma coupling_decomp {u : ι → Vec d} (hu : Function.Injective u)
    {π : Measure (Vec d × Vec d)} {a b : ι → ℝ}
    (hfst : π.fst = atomicMeasure u a) (hsnd : π.snd = atomicMeasure u b) :
    π = ∑ i, ∑ j, π {(u i, u j)} • Measure.dirac (u i, u j) := by
  classical
  let T : Finset (Vec d × Vec d) :=
    Finset.univ.image (pointPair u)
  have hTset : (T : Set (Vec d × Vec d)) =
      Set.range u ×ˢ Set.range u := by
    ext z
    constructor
    · intro hz
      simp only [T, Finset.mem_coe, Finset.mem_image, Finset.mem_univ, true_and,
        pointPair] at hz
      rcases hz with ⟨ij, rfl⟩
      exact ⟨⟨ij.1, rfl⟩, ⟨ij.2, rfl⟩⟩
    · intro hz
      simp only [T, Finset.mem_coe, Finset.mem_image, Finset.mem_univ, true_and,
        pointPair, Set.mem_prod, Set.mem_range] at hz ⊢
      rcases hz with ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
      refine ⟨(i, j), ?_⟩
      rw [hi, hj]
  have hfst_meas : MeasurableSet (Set.range u) := by
    exact (Set.finite_range u).measurableSet
  have hzero1 : π ((Set.range u ×ˢ (Set.univ : Set (Vec d)))ᶜ) = 0 := by
    have hpre : (Set.range u ×ˢ (Set.univ : Set (Vec d)))ᶜ =
        Prod.fst ⁻¹' (Set.range u)ᶜ := by
      ext z; simp
    rw [hpre, ← Measure.map_apply measurable_fst hfst_meas.compl]
    change (π.fst) (Set.range u)ᶜ = 0
    rw [hfst]
    exact atomicMeasure_compl_range u a
  have hzero2 : π (((Set.univ : Set (Vec d)) ×ˢ Set.range u)ᶜ) = 0 := by
    have hpre : ((Set.univ : Set (Vec d)) ×ˢ Set.range u)ᶜ =
        Prod.snd ⁻¹' (Set.range u)ᶜ := by
      ext z; simp
    rw [hpre, ← Measure.map_apply measurable_snd hfst_meas.compl]
    change (π.snd) (Set.range u)ᶜ = 0
    rw [hsnd]
    exact atomicMeasure_compl_range u b
  have hzero_union : π ((Set.range u ×ˢ (Set.univ : Set (Vec d)))ᶜ ∪
      ((Set.univ : Set (Vec d)) ×ˢ Set.range u)ᶜ) = 0 := by
    have hle := measure_union_le
      (μ := π)
      ((Set.range u ×ˢ (Set.univ : Set (Vec d)))ᶜ)
      (((Set.univ : Set (Vec d)) ×ˢ Set.range u)ᶜ)
    have hsum : π (Set.range u ×ˢ (Set.univ : Set (Vec d)))ᶜ +
        π ((Set.univ : Set (Vec d)) ×ˢ Set.range u)ᶜ = 0 := by
      rw [hzero1, hzero2, add_zero]
    exact le_antisymm (hle.trans hsum.le) (by simp)
  have hT : π ((T : Set (Vec d × Vec d))ᶜ) = 0 := by
    apply measure_mono_null _ hzero_union
    intro z hz
    by_cases h1 : z.1 ∈ Set.range u
    · by_cases h2 : z.2 ∈ Set.range u
      · exfalso
        apply hz
        rw [hTset]
        exact ⟨h1, h2⟩
      · right
        intro hmem
        exact h2 hmem.2
    · left
      intro hmem
      exact h1 hmem.1
  have hdecomp := measure_eq_finsetSum_dirac hT
  conv_lhs => rw [hdecomp]
  dsimp [T]
  rw [Finset.sum_image]
  · rw [Fintype.sum_prod_type]
    rfl
  · intro x _ y _ h
    exact pointPair_injective hu h


lemma atomicMeasure_univ (u : ι → Vec d) {a : ι → ℝ} (ha : ∀ i, 0 ≤ a i) :
    atomicMeasure u a Set.univ = ENNReal.ofReal (∑ i, a i) := by
  dsimp [atomicMeasure]
  rw [Measure.finsetSum_apply]
  have hterm : ∀ i : ι,
      (ENNReal.ofReal (a i) • Measure.dirac (u i)) Set.univ =
        ENNReal.ofReal (a i) := by
    intro i
    simp [Measure.smul_apply]
  rw [Finset.sum_congr rfl fun i _ => hterm i]
  exact (ENNReal.ofReal_sum_of_nonneg (fun i _ => ha i)).symm

lemma coupling_section_row {u : ι → Vec d} (hu : Function.Injective u)
    {π : Measure (Vec d × Vec d)} {a b : ι → ℝ}
    (hfst : π.fst = atomicMeasure u a) (hsnd : π.snd = atomicMeasure u b)
    (i : ι) :
    π ({u i} ×ˢ (Set.univ : Set (Vec d))) = ∑ j, π {(u i, u j)} := by
  classical
  have hd := coupling_decomp hu hfst hsnd
  conv_lhs => rw [hd]
  rw [Measure.finsetSum_apply]
  simp_rw [Measure.finsetSum_apply]
  simp [Measure.smul_apply, Measure.dirac_apply, smul_eq_mul,
    Set.indicator_apply, hu.eq_iff, Finset.sum_ite_eq']

lemma coupling_section_col {u : ι → Vec d} (hu : Function.Injective u)
    {π : Measure (Vec d × Vec d)} {a b : ι → ℝ}
    (hfst : π.fst = atomicMeasure u a) (hsnd : π.snd = atomicMeasure u b)
    (j : ι) :
    π ((Set.univ : Set (Vec d)) ×ˢ {u j}) = ∑ i, π {(u i, u j)} := by
  classical
  have hd := coupling_decomp hu hfst hsnd
  conv_lhs => rw [hd]
  rw [Measure.finsetSum_apply]
  simp_rw [Measure.finsetSum_apply]
  simp [Measure.smul_apply, Measure.dirac_apply, smul_eq_mul,
    Set.indicator_apply, hu.eq_iff]


lemma coupling_pi_univ_ne_top {u : ι → Vec d} {π : Measure (Vec d × Vec d)}
    {a : ι → ℝ} (hfst : π.fst = atomicMeasure u a) (ha : ∀ i, 0 ≤ a i) :
    π Set.univ ≠ ∞ := by
  have h1 : π Set.univ = π.fst Set.univ := (Measure.fst_univ (ρ := π)).symm
  rw [h1, hfst, atomicMeasure_univ u ha]
  exact ENNReal.ofReal_ne_top

lemma coupling_atom_ne_top {u : ι → Vec d} {π : Measure (Vec d × Vec d)}
    {a : ι → ℝ} (hfst : π.fst = atomicMeasure u a) (ha : ∀ i, 0 ≤ a i) (i j : ι) :
    π {(u i, u j)} ≠ ∞ := by
  have hfin := coupling_pi_univ_ne_top hfst ha
  have hle : π {(u i, u j)} ≤ π Set.univ :=
    measure_mono (Set.subset_univ _)
  exact (lt_of_le_of_lt hle (lt_top_iff_ne_top.mpr hfin)).ne

lemma coupling_row_sum {u : ι → Vec d} (hu : Function.Injective u)
    {π : Measure (Vec d × Vec d)} {a b : ι → ℝ}
    (hfst : π.fst = atomicMeasure u a) (hsnd : π.snd = atomicMeasure u b)
    (ha : ∀ i, 0 ≤ a i) (i : ι) :
    ∑ j, (π {(u i, u j)}).toReal = a i := by
  have hne : ∀ j : ι, π {(u i, u j)} ≠ ∞ :=
    fun j => coupling_atom_ne_top hfst ha i j
  calc
    ∑ j, (π {(u i, u j)}).toReal
        = (∑ j, π {(u i, u j)}).toReal := by
            rw [ENNReal.toReal_sum (fun j _ => hne j)]
    _ = (π ({u i} ×ˢ (Set.univ : Set (Vec d)))).toReal := by
            rw [coupling_section_row hu hfst hsnd i]
    _ = (π.fst {u i}).toReal := by
            have hpre : ({u i} ×ˢ (Set.univ : Set (Vec d))) =
                Prod.fst ⁻¹' ({u i} : Set (Vec d)) := by
              ext z; simp
            rw [hpre, ← Measure.fst_apply (ρ := π)
              (s := ({u i} : Set (Vec d))) (measurableSet_singleton _)]
    _ = (atomicMeasure u a {u i}).toReal := by rw [hfst]
    _ = (ENNReal.ofReal (a i)).toReal := by rw [atomicMeasure_singleton hu i]
    _ = a i := ENNReal.toReal_ofReal (ha i)

lemma coupling_col_sum {u : ι → Vec d} (hu : Function.Injective u)
    {π : Measure (Vec d × Vec d)} {a b : ι → ℝ}
    (hfst : π.fst = atomicMeasure u a) (hsnd : π.snd = atomicMeasure u b)
    (hb : ∀ j, 0 ≤ b j) (j : ι) :
    ∑ i, (π {(u i, u j)}).toReal = b j := by
  have hne : ∀ i : ι, π {(u i, u j)} ≠ ∞ := by
    intro i
    have hfin : π Set.univ ≠ ∞ := by
      have h1 : π Set.univ = π.snd Set.univ := (Measure.snd_univ (ρ := π)).symm
      rw [h1, hsnd, atomicMeasure_univ u hb]
      exact ENNReal.ofReal_ne_top
    exact (lt_of_le_of_lt (measure_mono (Set.subset_univ _))
      (lt_top_iff_ne_top.mpr hfin)).ne
  calc
    ∑ i, (π {(u i, u j)}).toReal
        = (∑ i, π {(u i, u j)}).toReal := by
            rw [ENNReal.toReal_sum (fun i _ => hne i)]
    _ = (π ((Set.univ : Set (Vec d)) ×ˢ {u j})).toReal := by
            rw [coupling_section_col hu hfst hsnd j]
    _ = (π.snd {u j}).toReal := by
            have hpre : ((Set.univ : Set (Vec d)) ×ˢ {u j}) =
                Prod.snd ⁻¹' ({u j} : Set (Vec d)) := by
              ext z; simp
            rw [hpre, ← Measure.snd_apply (ρ := π)
              (s := ({u j} : Set (Vec d))) (measurableSet_singleton _)]
    _ = (atomicMeasure u b {u j}).toReal := by rw [hsnd]
    _ = (ENNReal.ofReal (b j)).toReal := by rw [atomicMeasure_singleton hu j]
    _ = b j := ENNReal.toReal_ofReal (hb j)

lemma integral_coupling_extract {u : ι → Vec d} (hu : Function.Injective u)
    {π : Measure (Vec d × Vec d)} {a b : ι → ℝ}
    (hfst : π.fst = atomicMeasure u a) (hsnd : π.snd = atomicMeasure u b)
    (ha : ∀ i, 0 ≤ a i) (p : ℝ) :
    ∫ z : Vec d × Vec d, euclideanNorm (z.1 - z.2) ^ p ∂π =
      ∑ i, ∑ j, (π {(u i, u j)}).toReal * meshKernel u p i j := by
  have hd := coupling_decomp hu hfst hsnd
  conv_lhs => rw [hd]
  have hne : ∀ i j : ι, π {(u i, u j)} ≠ ∞ :=
    fun i j => coupling_atom_ne_top hfst ha i j
  have hint : ∀ i j : ι,
      Integrable (fun z : Vec d × Vec d => euclideanNorm (z.1 - z.2) ^ p)
        (π {(u i, u j)} • Measure.dirac (u i, u j)) := by
    intro i j
    exact (integrable_dirac (a := (u i, u j))
      (f := fun z : Vec d × Vec d => euclideanNorm (z.1 - z.2) ^ p) (by simp))
      |>.smul_measure (hne i j)
  rw [integral_finsetSum_measure (fun i _ => by
    exact integrable_finsetSum_measure.2 (fun j _ => hint i j))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum_measure (fun j _ => hint i j)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_smul_measure, integral_dirac]
  simp [meshKernel]

/-- Atomic-measure transport cost corresponding to the finite matrix cost. -/
def atomicMeshCost (p : ℝ) (u : ι → Vec d) (a b : ι → ℝ) : ℝ :=
  transportCost p (fun y z : Vec d => euclideanNorm (y - z))
    (atomicMeasure u a) (atomicMeasure u b)

lemma atomicMeshCost_le_matrixCost {u : ι → Vec d} (p : ℝ) {a b : ι → ℝ}
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j)
    (hsum : ∑ i, a i = ∑ j, b j) :
    atomicMeshCost p u a b ≤ matrixCost (meshKernel u p) a b := by
  unfold atomicMeshCost matrixCost
  have hne : {t | ∃ α : ι → ι → ℝ, MatrixFeasible a b α ∧
      t = ∑ i, ∑ j, α i j * meshKernel u p i j}.Nonempty := by
    refine ⟨_, prodMatrix a b, prodMatrix_feasible ha hb hsum, rfl⟩
  refine le_csInf hne ?_
  rintro t ⟨α, hα, rfl⟩
  rw [← integral_meshKernel_matrixCoupling u p α hα.1]
  exact transportCost_le_of_coupling p (fun y z => euclideanNorm_nonneg (y - z))
    (matrixCouplingMeasure_fst_eq u hα) (matrixCouplingMeasure_snd_eq u hα)

lemma matrixCost_le_atomicMeshCost {u : ι → Vec d} (hu : Function.Injective u)
    (p : ℝ) {a b : ι → ℝ}
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j)
    (hsum : ∑ i, a i = ∑ j, b j) :
    matrixCost (meshKernel u p) a b ≤ atomicMeshCost p u a b := by
  unfold atomicMeshCost matrixCost
  have hne : {r | ∃ π : Measure (Vec d × Vec d),
      Measure.map Prod.fst π = atomicMeasure u a ∧
      Measure.map Prod.snd π = atomicMeasure u b ∧
      r = ∫ z : Vec d × Vec d, euclideanNorm (z.1 - z.2) ^ p ∂π}.Nonempty := by
    let α0 := prodMatrix a b
    have hα0 : MatrixFeasible a b α0 := prodMatrix_feasible ha hb hsum
    refine ⟨_, matrixCouplingMeasure u α0, ?_, ?_, rfl⟩
    · exact matrixCouplingMeasure_fst_eq u hα0
    · exact matrixCouplingMeasure_snd_eq u hα0
  refine le_csInf hne ?_
  rintro t ⟨π, hfst, hsnd, rfl⟩
  have hfst' : π.fst = atomicMeasure u a := hfst
  have hsnd' : π.snd = atomicMeasure u b := hsnd
  let α : ι → ι → ℝ := fun i j => (π {(u i, u j)}).toReal
  have hα : MatrixFeasible a b α := by
    refine ⟨?_, ?_, ?_⟩
    · intro i j
      exact ENNReal.toReal_nonneg
    · intro i
      exact coupling_row_sum hu hfst' hsnd' ha i
    · intro j
      exact coupling_col_sum hu hfst' hsnd' hb j
  have hle := matrixCost_le_of_feasible (meshKernel u p) (meshKernel_nonneg u p) hα
  have hsum_int : ∫ z : Vec d × Vec d, euclideanNorm (z.1 - z.2) ^ p ∂π =
      ∑ i, ∑ j, (π {(u i, u j)}).toReal * meshKernel u p i j := by
    simpa using integral_coupling_extract hu hfst' hsnd' ha p
  rw [hsum_int]
  simpa [matrixCost, α] using hle

theorem matrixCost_eq_atomicMeshCost {u : ι → Vec d} (hu : Function.Injective u)
    (p : ℝ) {a b : ι → ℝ}
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j)
    (hsum : ∑ i, a i = ∑ j, b j) :
    matrixCost (meshKernel u p) a b = atomicMeshCost p u a b :=
  le_antisymm (matrixCost_le_atomicMeshCost hu p ha hb hsum)
    (atomicMeshCost_le_matrixCost p ha hb hsum)

theorem meshCost_eq_atomicMeshCost {u : ι → Vec d} (hu : Function.Injective u)
    (p : ℝ) {q : ι → ℝ} (hq : ∀ j, 0 ≤ q j) (hqsum : ∑ j, q j = 1)
    (x : ι → ℝ) :
    meshCost p u q x = atomicMeshCost p u (massVec x) (targetVec q x) := by
  unfold meshCost
  exact matrixCost_eq_atomicMeshCost hu p (massVec_nonneg x) (targetVec_nonneg hq x)
    (mass_target_total hqsum x)

end
end SharpTorus
