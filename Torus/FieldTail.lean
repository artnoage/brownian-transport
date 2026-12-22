module

public import Torus.FieldConcentration
public import Torus.Compat

@[expose] public section

/-! Any fixed polynomial loss is harmless on cubes whose mass falls
below half their volume. -/

namespace SharpTorus
open Finset MeasureTheory ProbabilityTheory Filter OMA.S_arxiv_2307_10325
open scoped ENNReal Topology
noncomputable section

variable {d : ℕ} {R : ProbabilityMeasure (CellSpace d)} {r : ℝ}

def CellModel.lowProbability (M : CellModel d) (r : ℝ) :=
  (M.P.prod (phase d)).real {w | M.massAt r w < r^d/2}

def fieldTailConst (d k : ℕ) :=
  (2 : ℝ)^(2*k) * (((2*k).factorial : ℝ) * (4 * fieldGreenConst d)^(2*k))

theorem CommonField.low_probability (u : CommonField R) (hd : 3 ≤ d) (hr : 1 ≤ r) (k : ℕ) :
    u.model.lowProbability r ≤ fieldTailConst d k * r^(-(((d-2)*k : ℕ) : ℝ)) := by
  let μ := u.model.P.prod (phase d)
  let f := fun w ↦ (u.model.massAt r w - r^d)^(2*k)
  have hr' := zero_lt_one.trans_le hr
  have hp : 0 < (r^d/2)^(2*k) := by positivity
  obtain ⟨hi,hb⟩ := u.mass_even hd hr k
  have hn : 0 ≤ᵐ[μ] f := ae_of_all _ fun w ↦ by
    change 0 ≤ (u.model.massAt r w - r^d)^(2*k)
    rw [pow_mul]
    exact pow_nonneg (sq_nonneg _) _
  have hs : {w | u.model.massAt r w < r^d/2} ⊆ {w | (r^d/2)^(2*k) ≤ f w} := by
    intro w hw
    change u.model.massAt r w < r^d/2 at hw
    change (r^d/2)^(2*k) ≤ (u.model.massAt r w - r^d)^(2*k)
    have h : r^d/2 ≤ |u.model.massAt r w - r^d| :=
      (show r^d/2 ≤ -(u.model.massAt r w - r^d) by linarith).trans (neg_le_abs _)
    have ha := pow_le_pow_left₀ (by positivity) h (2*k)
    rwa [pow_mul (|_|),sq_abs,← pow_mul] at ha
  have hm := mul_meas_ge_le_integral_of_nonneg hn hi ((r^d/2)^(2*k))
  have hl := (mul_le_mul_of_nonneg_left (measureReal_mono (μ := μ) hs) hp.le).trans (hm.trans hb)
  refine ((le_div_iff₀' hp).mpr hl).trans_eq ?_
  have hex : (((d+2)*k : ℕ) : ℝ) - ((d*(2*k) : ℕ) : ℝ) = -(((d-2)*k : ℕ) : ℝ) := by
    rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,Nat.cast_sub (by omega : 2 ≤ d)]
    push_cast
    ring
  unfold fieldTailConst
  rw [← hex,Real.rpow_sub hr',Real.rpow_natCast,Real.rpow_natCast,div_pow,← pow_mul]
  field_simp

theorem CommonField.low_probability_vanishes (u : CommonField R) (hd : 3 ≤ d) (p : ℝ) :
    Tendsto (fun r : ℝ ↦ r^p * u.model.lowProbability r) atTop (𝓝 0) := by
  obtain ⟨k,hk⟩ := exists_nat_gt p
  let a := (((d-2)*k : ℕ) : ℝ)
  have ha : p < a := hk.trans_le (by unfold a; exact_mod_cast Nat.le_mul_of_pos_left k (by omega : 0 < d-2))
  have hlim := (tendsto_rpow_neg_atTop (sub_pos.mpr ha)).const_mul (fieldTailConst d k)
  rw [mul_zero] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    exact mul_nonneg (Real.rpow_nonneg hx _) measureReal_nonneg
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    have hx' := zero_lt_one.trans_le hx
    refine (mul_le_mul_of_nonneg_left (u.low_probability hd hx k)
      (Real.rpow_nonneg hx'.le p)).trans_eq ?_
    rw [mul_left_comm,← Real.rpow_add hx',neg_sub,sub_eq_add_neg]

end
end SharpTorus
