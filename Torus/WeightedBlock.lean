module

public import Torus.WeightedRatio
public import Torus.Compat

@[expose] public section

/-! The weighted matching estimate on every contained cube of side at
least one, with a constant independent of the lower density bound. -/

namespace SharpTorus
open Finset MeasureTheory ProbabilityTheory Filter OMA.S_arxiv_2307_10325
open scoped ENNReal NNReal Topology
noncomputable section

variable {d : ℕ} {R : ProbabilityMeasure (CellSpace d)} {r s p t : ℝ} {v : Vec d}
  {w : Vec d → ℝ}

theorem prob_below_half {X : Type} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {f : X → ℝ} (hp : 0 < p) (hi : Integrable (fun z ↦ |f z - 1| ^ p) μ) :
    (μ {z | f z < 1/2}).toReal ≤ (2 : ℝ)^p * (∫ z, |f z - 1| ^ p ∂μ) := by
  have hn : 0 ≤ᵐ[μ] (fun z ↦ |f z - 1| ^ p) :=
    ae_of_all _ fun z ↦ Real.rpow_nonneg (abs_nonneg _) _
  have ht := mul_meas_ge_le_integral_of_nonneg hn hi ((1/2 : ℝ)^p)
  have he : {z | f z < 1/2} ⊆ {z | (1/2 : ℝ)^p ≤ |f z - 1| ^ p} := by
    intro z hz
    change f z < 1/2 at hz
    exact Real.rpow_le_rpow (by norm_num)
      ((show 1/2 ≤ -(f z-1) by linarith).trans (neg_le_abs _)) hp.le
  have hb := (mul_le_mul_of_nonneg_left (measureReal_mono (μ := μ) he)
    (by positivity : 0 ≤ (1/2 : ℝ)^p)).trans ht
  rw [one_div,Real.inv_rpow (by norm_num)] at hb
  rw [one_div]
  exact (inv_mul_le_iff₀ (by positivity : 0 < (2 : ℝ)^p)).mp hb

def fieldRatioTail (d : ℕ) (p : ℝ) := (2 : ℝ)^p * fieldRatioConst d p

theorem CommonField.weighted_dyadic (u : CommonField R) (hd : 3 ≤ d) (hp : 0 < p)
    (hr : 0 < r) (hs : 1 ≤ s) (hS : box v s ⊆ box 0 r) (hc : Continuous w)
    (ht : 0 < t) (hl : ∀ x ∈ box v s, t ≤ w x) (hu : ∀ x ∈ box v s, w x ≤ 2*t)
    {N : ℕ} (hN : 1 ≤ s / (2^N : ℕ)) :
    DyadicRatioBound (fieldProb R) (weightedField w) w p v s N
      (fieldRatioConst d p) (fieldRatioTail d p) := by
  have hs' := zero_lt_one.trans_le hs
  have hsub (j : ℕ) (i : Fin d → Fin (2^(N-j))) :=
    boxSub_subset (c := v) hs' (by positivity : 0 < 2^(N-j)) i
  have he (j : ℕ) : 1 ≤ s / (2^(N-j) : ℕ) := by
    refine hN.trans (div_le_div_of_nonneg_left hs'.le (by positivity) ?_)
    exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.sub_le N j)
  have h (j : ℕ) (i : Fin d → Fin (2^(N-j))) :=
    u.weighted_ratio hd hp hr (he j) ((hsub j i).trans hS) hc ht
      (fun x hx ↦ hl x (hsub j i hx)) (fun x hx ↦ hu x (hsub j i hx))
  refine ⟨(measurable_weightedField hc.measurable).aemeasurable,weightedField_finite u hd hu,
    fun j _ i ↦ (h j i).1,fun j _ i ↦ (h j i).2,?_⟩
  intro j _ i
  rw [fieldRatioTail,mul_assoc]
  exact (prob_below_half hp (h j i).1).trans
    (mul_le_mul_of_nonneg_left (h j i).2 (by positivity))

def fieldBlockConst (d : ℕ) (p : ℝ) :=
  weightedBlockConst d p 2 (fieldRatioConst d p) (fieldRatioTail d p)

theorem CommonField.weighted_block (u : CommonField R) (hd : 5 ≤ d) (hp : 1 ≤ p)
    (hr : 0 < r) (hs : 1 ≤ s) (hS : box v s ⊆ box 0 r) (hc : Continuous w)
    (ht : 0 < t) (hl : ∀ x ∈ box v s, t ≤ w x) (hu : ∀ x ∈ box v s, w x ≤ 2*t) :
    (∫ z, weightedCost p euclid (box v s) w (weightedField w z) ∂fieldProb R) ≤
      fieldBlockConst d p * weightMass w (box v s) := by
  obtain ⟨N,h1,h2⟩ := exists_dyadic_scale zero_lt_one hs
  have hN : 1 ≤ s / (2^N : ℕ) := by simpa using h1
  have hN' : s / (2^N : ℕ) ≤ 2 := by simpa using h2
  have he := u.weighted_dyadic (by omega) (zero_lt_one.trans_le hp) hr hs hS hc ht hl hu hN
  have hB := fieldRatioConst_pos d p
  exact weighted_block_estimate hd hp ht (by norm_num : (1 : ℝ) ≤ 2)
    hB.le (mul_nonneg (by positivity) hB.le) hN hN' hc.measurable hl hu he

end
end SharpTorus
