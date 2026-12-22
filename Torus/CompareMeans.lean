module

public import Torus.Conclusion
public import Torus.Compat

@[expose] public section

namespace SharpTorus

open Filter
open scoped Topology

noncomputable section

/-- Elementary subadditivity of `x ↦ x ^ α` for `0 < α ≤ 1` on `[0, ∞)`. -/
lemma rpow_add_le_add_rpow_of_le_one {a b α : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hα0 : 0 < α) (hα1 : α ≤ 1) :
    (a + b) ^ α ≤ a ^ α + b ^ α := by
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · simp [Real.zero_rpow hα0.ne']
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · simp [Real.zero_rpow hα0.ne']
  have hs_pos : 0 < a + b := add_pos ha_pos hb_pos
  have ha_div : a / (a + b) ≤ 1 := (div_le_one hs_pos).mpr (by linarith)
  have hb_div : b / (a + b) ≤ 1 := (div_le_one hs_pos).mpr (by linarith)
  have ha_pow : a / (a + b) ≤ (a / (a + b)) ^ α := by
    conv_lhs => rw [← Real.rpow_one (a / (a + b))]
    exact Real.rpow_le_rpow_of_exponent_ge (div_pos ha_pos hs_pos) ha_div hα1
  have hb_pow : b / (a + b) ≤ (b / (a + b)) ^ α := by
    conv_lhs => rw [← Real.rpow_one (b / (a + b))]
    exact Real.rpow_le_rpow_of_exponent_ge (div_pos hb_pos hs_pos) hb_div hα1
  have hsum : (1 : ℝ) ≤ (a / (a + b)) ^ α + (b / (a + b)) ^ α := by
    have h1 : a / (a + b) + b / (a + b) = 1 := by
      rw [← add_div, div_self hs_pos.ne']
    linarith
  rw [Real.div_rpow ha hs_pos.le, Real.div_rpow hb hs_pos.le, ← add_div] at hsum
  have hs_pow_pos : 0 < (a + b) ^ α := Real.rpow_pos_of_pos hs_pos α
  rwa [one_le_div hs_pow_pos] at hsum

/-- On any dyadic interval `[M, 2 * M]` (`M > 0`), there is a scale `r ∈ [M, 2 * M]` whose value
`G r` comes within `ε` of the capped supremum `sup_{s ∈ [M, 2M]} min (G s) K`. -/
lemma near_max_scale (G : ℝ → ℝ) {M ε : ℝ} (hM : 0 < M) (hε : 0 < ε) (K : ℝ) :
    ∃ r : ℝ, M ≤ r ∧ r ≤ 2 * M ∧ ∀ s : ℝ, M ≤ s → s ≤ 2 * M → min (G s) K ≤ G r + ε := by
  let S : Set ℝ := (fun s : ℝ => min (G s) K) '' Set.Icc M (2 * M)
  have hS_ne : S.Nonempty := ⟨min (G M) K, M, ⟨le_rfl, by linarith⟩, rfl⟩
  have hS_bdd : BddAbove S := by
    refine ⟨K, ?_⟩
    rintro _ ⟨s, _, rfl⟩
    exact min_le_right (G s) K
  obtain ⟨y, hyS, hy_gt⟩ := exists_lt_of_lt_csSup hS_ne (by linarith : sSup S - ε < sSup S)
  rcases hyS with ⟨r, hr, rfl⟩
  refine ⟨r, hr.1, hr.2, fun s hs1 hs2 => ?_⟩
  have hs_le : min (G s) K ≤ sSup S := le_csSup hS_bdd ⟨s, ⟨hs1, hs2⟩, rfl⟩
  have hr_le : min (G r) K ≤ G r := min_le_left (G r) K
  linarith

/-- Passage from finite local mean estimates (after aggregating errors and absorbing the
summable tail) directly to `TowerUpper d p G atTop (root p ∘ f)` with `N = 0` and `A = 0`. -/
theorem tower_of_local_means {ι : Type} [Preorder ι] {d : ℕ} {p : ℝ} {G : ℝ → ℝ} {f : ι → ℝ}
    (hg : ∀ R, 0 ≤ G R) (hf : ∀ᶠ i in atTop, 0 ≤ f i) (hb : ∃ K, ∀ᶠ i in atTop, f i ≤ K)
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ M : ℝ in atTop, ∀ᶠ i in atTop,
      ∃ r : ℝ, M ≤ r ∧ r ≤ 2 * M ∧ f i ≤ G r ^ max 1 p + ε) :
    TowerUpper d p G atTop (root p ∘ f) := by
  rcases hb with ⟨K, hK⟩
  let q : ℝ := max 1 p
  have hq1 : 1 ≤ q := le_max_left 1 p
  have hq_pos : 0 < q := lt_of_lt_of_le zero_lt_one hq1
  have hq_inv_pos : 0 < q⁻¹ := inv_pos.mpr hq_pos
  have hq_inv_le_one : q⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hq1
  intro ε hε
  refine ⟨0, le_rfl, ?_⟩
  let δ : ℝ := ε ^ q
  have hδ_pos : 0 < δ := Real.rpow_pos_of_pos hε q
  filter_upwards [h δ hδ_pos] with M hM
  let K' : ℝ := max K 0
  refine ⟨root p K', ?_⟩
  filter_upwards [hf, hK, hM] with i hfi hfiK hMi
  rcases hMi with ⟨r, hr1, hr2, hfir⟩
  refine ⟨r, 0, fun _ => root p (f i), hr1, hr2, ?_, ?_, fun j hj => (Nat.not_lt_zero j hj).elim, ?_⟩
  · unfold root
    exact Real.rpow_le_rpow hfi (hfiK.trans (le_max_left K 0)) hq_inv_pos.le
  · have hGr_nn : 0 ≤ G r ^ q := Real.rpow_nonneg (hg r) q
    have hGr_inv : (G r ^ q) ^ q⁻¹ = G r := by
      rw [← Real.rpow_mul (hg r), mul_inv_cancel₀ hq_pos.ne', Real.rpow_one]
    have hδ_inv : δ ^ q⁻¹ = ε := by
      dsimp only [δ]
      rw [← Real.rpow_mul hε.le, mul_inv_cancel₀ hq_pos.ne', Real.rpow_one]
    calc
      root p (f i) = (f i) ^ q⁻¹ := rfl
      _ ≤ (G r ^ q + δ) ^ q⁻¹ := Real.rpow_le_rpow hfi hfir hq_inv_pos.le
      _ ≤ (G r ^ q) ^ q⁻¹ + δ ^ q⁻¹ :=
            rpow_add_le_add_rpow_of_le_one hGr_nn hδ_pos.le hq_inv_pos hq_inv_le_one
      _ = G r + ε := by rw [hGr_inv, hδ_inv]
  · change root p (f i) ≤ root p (f i) + ε
    linarith

end

end SharpTorus
