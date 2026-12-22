module

public import Torus.Problem
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecificLimits.Basic
public import Torus.Compat

@[expose] public section

/-! Scale identities for the two occupation models and their common summability threshold. -/

namespace SharpTorus
open Filter OMA.S_arxiv_2307_10325
open scoped Topology

/-- The parameter range from the original statement. -/
def Allowed (d : ℕ) (p : ℝ) : Prop :=
  (((d = 3 ∨ d = 4) ∧ p < ((d : ℝ) - 2) / 2) ∨ 5 ≤ d)

theorem Allowed.dim {d : ℕ} {p : ℝ} (hd : Allowed d p) : 3 ≤ d := by
  rcases hd with ⟨h | h, _⟩ | h <;> omega

theorem allowed_iff_gap {d : ℕ} {p : ℝ} (hp : 0 < p) :
    Allowed d p ↔ min p 1 < ((d : ℝ) - 2) / 2 := by
  rw [min_lt_iff]
  constructor
  · rintro (⟨_, h⟩ | h)
    · exact Or.inl h
    · right
      have hd : (5 : ℝ) ≤ d := by exact_mod_cast h
      linarith
  · intro h
    by_cases h5 : 5 ≤ d
    · exact Or.inr h5
    have hu : (d : ℝ) ≤ 4 := by exact_mod_cast (show d ≤ 4 by omega)
    have hlt : p < ((d : ℝ) - 2) / 2 := h.resolve_right (by linarith)
    have hl : 2 < (d : ℝ) := by linarith
    have hl' : 2 < d := by exact_mod_cast hl
    exact Or.inl ⟨by omega, hlt⟩

theorem capacity_pos {d : ℕ} (hd : 3 ≤ d) : 0 < ballCapacity d := by
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  unfold ballCapacity
  exact div_pos (mul_pos (by norm_num) (Real.rpow_pos_of_pos Real.pi_pos _))
    (Real.Gamma_pos_of_pos (by linarith))

/-- The length rescaling multiplies mass by the square of the side and distance by the side.
This identity also holds for a zero or negative normalization exponent. -/
theorem rescaled_cost {d : ℕ} {x : ℝ} (hd : 3 ≤ d) (hx : 0 < x) (p cost : ℝ) :
    let L := x ^ (1 / ((d : ℝ) - 2))
    L ^ (p + 2) * cost / L ^ d = cost / x ^ exponent d p := by
  dsimp only
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hne : (d : ℝ) - 2 ≠ 0 := by linarith
  have he : 1 / ((d : ℝ) - 2) * (p + 2 - (d : ℝ)) = -exponent d p := by
    unfold exponent
    field_simp
    ring
  have hl := Real.rpow_pos_of_pos hx (1 / ((d : ℝ) - 2))
  rw [mul_comm _ cost, mul_div_assoc, ← Real.rpow_natCast, ← Real.rpow_sub hl,
    ← Real.rpow_mul hx.le, he, Real.rpow_neg hx.le, div_eq_mul_inv]

theorem time_eq_volume {d : ℕ} {T : ℝ} (hd : 3 ≤ d) (ht : 0 < T) :
    let L := T ^ (1 / ((d : ℝ) - 2))
    L ^ 2 * T = L ^ d := by
  dsimp only
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hne : (d : ℝ) - 2 ≠ 0 := by linarith
  have he : 1 / ((d : ℝ) - 2) * 2 + 1 = 1 / ((d : ℝ) - 2) * (d : ℝ) := by
    field_simp
    ring
  rw [← Real.rpow_two, ← Real.rpow_natCast, ← Real.rpow_mul ht.le, ← Real.rpow_mul ht.le,
    ← he, Real.rpow_add ht, Real.rpow_one]

/-- Summability of all the expected root costs above one dyadic scale. -/
theorem dyadic_summable {d : ℕ} {p : ℝ} (hp : 0 < p) (hd : Allowed d p) :
    Summable fun j : ℕ ↦ ((2 : ℝ) ^ j) ^ (min p 1 - ((d : ℝ) - 2) / 2) := by
  have hn := sub_neg.mpr ((allowed_iff_gap hp).mp hd)
  have h := summable_geometric_of_lt_one (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _)
    (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1 : ℝ) < 2) hn)
  refine h.congr fun j ↦ ?_
  rw [← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2), mul_comm (j : ℝ),
    Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2)]

theorem cost_error_vanishes {d : ℕ} {p : ℝ} (hp : 0 < p) (hd : Allowed d p) :
    Tendsto (fun r : ℝ ↦ r ^ (min p 1 - ((d : ℝ) - 2) / 2)) atTop (𝓝 0) := by
  simpa only [neg_sub] using tendsto_rpow_neg_atTop
    (sub_pos.mpr ((allowed_iff_gap hp).mp hd))

end SharpTorus
