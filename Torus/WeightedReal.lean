module

public import Torus.WeightedEven
public import Torus.BallHigherMoments
public import Torus.Compat

@[expose] public section

/-! Estimates for all positive real powers of the centered mass of a
weighted window, and for its ratio to the deterministic mass. -/

namespace SharpTorus
open Finset MeasureTheory ProbabilityTheory Filter OMA.S_arxiv_2307_10325
open scoped ENNReal NNReal Topology
noncomputable section

variable {d : ℕ} {R : ProbabilityMeasure (CellSpace d)} {s p : ℝ} {V : Vec d → ℝ≥0∞}

def fieldRealConst (d : ℕ) (p : ℝ) :=
  let m := ⌈p/2⌉₊
  fieldMomentConst d m ^ (p / (2 * (m : ℝ)))

theorem fieldMomentConst_pos (d m : ℕ) : 0 < fieldMomentConst d m := by
  have hh := fieldGreenConst_pos d
  unfold fieldMomentConst
  positivity

theorem fieldRealConst_pos (d : ℕ) (p : ℝ) : 0 < fieldRealConst d p :=
  Real.rpow_pos_of_pos (fieldMomentConst_pos _ _) _

theorem FieldEven.real_moment (h : FieldEven R s V) (u : CommonField R)
    (hd : 3 ≤ d) (hs : 1 ≤ s) (hm : Measurable V) (hp : 0 < p) :
    Integrable (fun z ↦ |siteTest (fieldMeasure d z) V - siteTest volume V| ^ p) (fieldProb R) ∧
      (∫ z, |siteTest (fieldMeasure d z) V - siteTest volume V| ^ p ∂fieldProb R) ≤
        fieldRealConst d p * s^((((d : ℝ)+2)/2)*p) := by
  let m := ⌈p/2⌉₊
  have hm' : 1 ≤ m := Nat.ceil_pos.mpr (by linarith)
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hp' : p ≤ 2*(m : ℝ) := by
    have hc : p/2 ≤ (m : ℝ) := Nat.le_ceil _
    linarith
  have ht : AEMeasurable (fieldMeasure d) (fieldProb R) := (u.assembled_intensity hd).1
  have he : AEMeasurable (fun z ↦ siteTest (fieldMeasure d z) V) (fieldProb R) :=
    ((Measure.measurable_lintegral hm).comp_aemeasurable ht).ennreal_toReal
  obtain ⟨hi,hb⟩ := integral_abs_rpow_le_even_moment
    (he.sub aemeasurable_const).aestronglyMeasurable hp hm' hp' (h m).1
  refine ⟨hi,hb.trans ?_⟩
  have hn : 0 ≤ ∫ z, (siteTest (fieldMeasure d z) V - siteTest volume V) ^ (2*m) ∂fieldProb R :=
    integral_nonneg fun _ ↦ by rw [pow_mul]; exact pow_nonneg (sq_nonneg _) _
  have hs' := zero_le_one.trans hs
  refine (Real.rpow_le_rpow hn (h m).2 (by positivity : 0 ≤ p/(2*(m : ℝ)))).trans_eq ?_
  rw [Real.mul_rpow (fieldMomentConst_pos _ _).le (pow_nonneg hs' _),
    ← Real.rpow_natCast s ((d+2)*m),← Real.rpow_mul hs']
  change fieldRealConst d p * _ = _
  congr 2
  push_cast
  field_simp

def fieldRatioConst (d : ℕ) (p : ℝ) := fieldRealConst d p * (2 : ℝ)^p

theorem fieldRatioConst_pos (d : ℕ) (p : ℝ) : 0 < fieldRatioConst d p :=
  mul_pos (fieldRealConst_pos _ _) (by positivity)

theorem FieldEven.ratio_moment (h : FieldEven R s V) (u : CommonField R)
    (hd : 3 ≤ d) (hs : 1 ≤ s) (hm : Measurable V) (hp : 0 < p)
    (hl : s^d/2 ≤ siteTest volume V) :
    Integrable (fun z ↦ |siteTest (fieldMeasure d z) V / siteTest volume V - 1| ^ p) (fieldProb R) ∧
      (∫ z, |siteTest (fieldMeasure d z) V / siteTest volume V - 1| ^ p ∂fieldProb R) ≤
        fieldRatioConst d p * s^(-(((d : ℝ)-2)/2)*p) := by
  let M := siteTest volume V
  have hs' := zero_lt_one.trans_le hs
  have hM : 0 < M := lt_of_lt_of_le (by positivity) hl
  have he (z) : |siteTest (fieldMeasure d z) V / siteTest volume V - 1| ^ p =
      |siteTest (fieldMeasure d z) V - siteTest volume V| ^ p / M^p := by
    rw [div_sub_one (show siteTest volume V ≠ 0 from hM.ne'),abs_div,abs_of_pos hM,
      Real.div_rpow (abs_nonneg _) hM.le]
  simp_rw [he]
  obtain ⟨hi,hb⟩ := h.real_moment u hd hs hm hp
  refine ⟨hi.div_const _,?_⟩
  rw [integral_div]
  have hc := fieldRealConst_pos d p
  refine (div_le_div₀ (by positivity) hb (by positivity)
    (Real.rpow_le_rpow (by positivity) hl hp.le)).trans_eq ?_
  rw [Real.div_rpow (by positivity) (by positivity),← Real.rpow_natCast s d,
    ← Real.rpow_mul hs'.le,div_div_eq_mul_div, mul_right_comm, mul_div_assoc,← Real.rpow_sub hs']
  unfold fieldRatioConst
  congr 2
  ring

end
end SharpTorus
