module

public import Torus.Comparison
public import Torus.Compat

@[expose] public section

/-! Finite rational side lengths suffice to control a continuum of
scales by one-sided enlargement. The dyadic starting point moves slightly
to keep the rational grid inside the required interval. -/

namespace SharpTorus
open MeasureTheory Filter OMA.S_arxiv_2307_10325
open scoped Topology
noncomputable section

variable {d : ℕ} {p M ε : ℝ}

/-- Select a finite collection of rational lower approximants. The upper
end is clamped before rounding down. No regularity of a price is used. -/
theorem rational_grid (hM : 0 < M) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (m : ℝ) (F : Finset ℚ), M ≤ m ∧ m ≤ 2*M ∧
      (∀ q ∈ F, M ≤ (q : ℝ) ∧ (q : ℝ) ≤ 2*M) ∧
      ∀ s : ℝ, m ≤ s → s ≤ 2*m → ∃ q ∈ F, (q : ℝ) ≤ s ∧ s - (q : ℝ) < δ := by
  classical
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (show 0 < min M (δ/4) by positivity)
  let a := 1 / ((n : ℝ) + 1)
  have ha : 0 < a := by unfold a; positivity
  have haM : a < M := (lt_min_iff.mp hn).1
  have haδ : a < δ/4 := (lt_min_iff.mp hn).2
  let k := ⌊2*M / a⌋₊
  let q : ℕ → ℚ := fun j ↦ j * (1 / ((n : ℚ)+1))
  let F := (Finset.range (k+1)).image q
  refine ⟨M+a, F.filter (fun t ↦ M ≤ (t : ℝ) ∧ (t : ℝ) ≤ 2*M),
    by linarith, by linarith, fun t ht ↦ (Finset.mem_filter.mp ht).2, ?_⟩
  intro s hs hs'
  let u := min s (2*M)
  have hu : M+a ≤ u := le_min hs (by linarith)
  have hu' : u ≤ 2*M := min_le_right _ _
  have hus : u ≤ s := min_le_left _ _
  have hsδ : s-2*a ≤ u := le_min (by linarith) (by linarith)
  let j := ⌊u/a⌋₊
  have hj : j ≤ k := Nat.floor_mono (div_le_div_of_nonneg_right hu' ha.le)
  have hq : (q j : ℝ) = tick a u := by
    simp [q, j, tick, a]
  obtain ⟨_, ht, ht'⟩ := tick_properties ha (show 0 ≤ u by linarith)
  refine ⟨q j, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr
    ⟨j, Finset.mem_range.mpr (Nat.lt_succ_of_le hj), rfl⟩, ?_⟩, ?_⟩
  · rw [hq]
    exact ⟨by linarith, ht.trans hu'⟩
  · rw [hq]
    exact ⟨ht.trans hus, by linarith⟩

/-- Uniformly small shell cost, measured relative to the larger box. -/
theorem shell_grid (d : ℕ) (hp : 0 < p) (hM : 0 < M) (hε : 0 < ε) :
    ∃ (m : ℝ) (F : Finset ℚ), M ≤ m ∧ m ≤ 2*M ∧
      (∀ q ∈ F, M ≤ (q : ℝ) ∧ (q : ℝ) ≤ 2*M) ∧
      ∀ s : ℝ, m ≤ s → s ≤ 2*m → ∃ q ∈ F, (q : ℝ) ≤ s ∧
        5 * (Real.sqrt d * s) ^ p * (s ^ d - (q : ℝ) ^ d) ≤ ε * s ^ d := by
  let K := 5 * (Real.sqrt d * (4*M)) ^ p + 1
  have hK : 0 < K := by unfold K; positivity
  have hu := isCompact_Icc.uniformContinuousOn_of_continuous
    (s := Set.Icc M (4*M)) (continuous_id.pow d).continuousOn
  obtain ⟨δ, hδ, hδ'⟩ := Metric.uniformContinuousOn_iff.mp hu
    (ε * M ^ d / K) (by positivity)
  obtain ⟨m, F, hm, hm', hF, hs⟩ := rational_grid hM hδ
  refine ⟨m, F, hm, hm', hF, ?_⟩
  intro s h1 h2
  obtain ⟨q, hq, hqs, hδs⟩ := hs s h1 h2
  obtain ⟨h3, h4⟩ := hF q hq
  have hsM : M ≤ s := hm.trans h1
  have hs4 : s ≤ 4*M := by linarith
  have h0 := hM.trans_le hsM
  have hd := hδ' s ⟨hsM,hs4⟩ q ⟨h3, by linarith⟩
    (by rwa [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hqs)])
  have hsub : 0 ≤ s ^ d - (q : ℝ) ^ d :=
    sub_nonneg.mpr (pow_le_pow_left₀ (hM.le.trans h3) hqs d)
  change dist (s ^ d) ((q : ℝ) ^ d) < _ at hd
  rw [Real.dist_eq, abs_of_nonneg hsub, lt_div_iff₀ hK, mul_comm _ K] at hd
  have hK' : 5 * (Real.sqrt d * s) ^ p ≤ K := by
    refine le_trans ?_ (le_add_of_nonneg_right zero_le_one)
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity)
      (mul_le_mul_of_nonneg_left hs4 (Real.sqrt_nonneg _)) hp.le) (by norm_num)
  exact ⟨q, hq, hqs, (mul_le_mul_of_nonneg_right hK' hsub).trans
    (hd.le.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hM.le hsM d) hε.le))⟩

end
end SharpTorus
