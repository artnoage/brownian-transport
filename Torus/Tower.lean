module

public import Torus.Closure
public import Torus.Compat

@[expose] public section

/-! Aggregate finite, potentially nonuniform-depth merging estimates.
Also deduce boundedness of the cube profile from a single coarse extraction. -/

namespace SharpTorus
open Filter MeasureTheory
open scoped Topology
noncomputable section

variable {ι : Type*} {l : Filter ι} {d : ℕ} {p b : ℝ} {G : ℝ → ℝ} {f : ι → ℝ}

def gap (d : ℕ) (p : ℝ) := min p 1 - ((d : ℝ) - 2) / 2

def scaleSum (d : ℕ) (p : ℝ) := ∑' j : ℕ, ((2 : ℝ) ^ j) ^ gap d p

/-- The initial bound D may depend on the bottom scale M. Only the coefficient of
the correction is uniform in M. The order of the quantifiers matters here. -/
def TowerUpper (d : ℕ) (p : ℝ) (G : ℝ → ℝ) (l : Filter ι) (f : ι → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ M : ℝ in atTop,
    ∃ D : ℝ, ∀ᶠ x in l, ∃ (r : ℝ) (N : ℕ) (C : ℕ → ℝ),
      M ≤ r ∧ r ≤ 2*M ∧ C 0 ≤ D ∧ C 0 ≤ G r + ε ∧
      (∀ j, j < N → C (j+1) ≤ C j + A * (2^j * M) ^ gap d p) ∧ f x ≤ C N + ε

theorem tower_sum (hp : 0 < p) (hd : Allowed d p) {A M : ℝ} (hA : 0 ≤ A) (hM : 0 < M)
    {N : ℕ} {C : ℕ → ℝ} (h : ∀ j, j < N → C (j+1) ≤ C j + A * (2^j * M) ^ gap d p) :
    C N ≤ C 0 + (A * scaleSum d p) * M ^ gap d p := by
  let g (j : ℕ) := ((2 : ℝ) ^ j) ^ gap d p
  have ha (n : ℕ) (hn : n ≤ N) :
      C n ≤ C 0 + A * (∑ j ∈ Finset.range n, g j) * M ^ gap d p := by
    induction n with
    | zero => simp
    | succ n ih =>
      have h' := (h n hn).trans (add_le_add_left (ih (Nat.le_of_succ_le hn)) _)
      rw [Finset.sum_range_succ]
      rw [Real.mul_rpow (by positivity : 0 ≤ (2 : ℝ)^n) hM.le] at h'
      unfold g
      exact h'.trans_eq (by ring)
  have hs : (∑ j ∈ Finset.range N, g j) ≤ scaleSum d p :=
    (dyadic_summable hp hd).sum_le_tsum _ (fun j _ ↦ Real.rpow_nonneg (by positivity) _)
  exact (ha N le_rfl).trans (by gcongr)

theorem TowerUpper.merge (h : TowerUpper d p G l f) (hp : 0 < p) (hd : Allowed d p) :
    MergeBound d p G l f := by
  intro ε hε
  obtain ⟨A, hA, ht⟩ := h (ε/2) (half_pos hε)
  refine ⟨A * scaleSum d p, ?_⟩
  filter_upwards [ht, eventually_gt_atTop (0 : ℝ)] with M hD hM
  obtain ⟨D, hD⟩ := hD
  filter_upwards [hD] with x hx
  obtain ⟨r, N, C, hr, _, _, h0, hj, he⟩ := hx
  refine ⟨r, hr, ?_⟩
  change f x ≤ G r + ε + A * scaleSum d p * M ^ gap d p
  linarith [tower_sum hp hd hA hM hj]

theorem TowerUpper.coarse (h : TowerUpper d p G l f) (hp : 0 < p) (hd : Allowed d p) :
    ∃ D : ℝ, ∀ᶠ x in l, f x ≤ D := by
  obtain ⟨A, hA, ht⟩ := h 1 zero_lt_one
  obtain ⟨M, ⟨D, hD⟩, hM⟩ := (ht.and (eventually_gt_atTop (0 : ℝ))).exists
  refine ⟨D + A * scaleSum d p * M ^ gap d p + 1, ?_⟩
  filter_upwards [hD] with x hx
  obtain ⟨_, _, _, _, _, h0, _, hj, he⟩ := hx
  linarith [tower_sum hp hd hA hM hj]

theorem LimitingPlan.bounded (h : LimitingPlan d p G b) (hp : 0 < p) (hd : Allowed d p) :
    IsBoundedUnder (· ≤ ·) atTop G := by
  obtain ⟨E, _, P, π, ρ, _, _, hπ, hm, hs, _, hi, hg, _, hsm⟩ := h
  let e := ∫ z, OMA.S_arxiv_2307_10325.euclideanNorm z ^ p ∂ρ
  rcases lt_or_ge p 1 with hp1 | hp1
  · obtain ⟨η, A, _, hη, hr⟩ := hm.cube_lower hπ (le_trans (by decide : 1 ≤ 3) hd.dim)
      hp hp1 hi hs
    have hc := (cell_crossing_integral_tendsto hp hp1
      (measurable_id.abs : Measurable fun z : ℝ ↦ |z|) abs_nonneg hη).const_mul A
    refine ⟨e + 1, eventually_map.mpr ?_⟩
    filter_upwards [hr, eventually_gt_atTop (0 : ℝ),
      hc.eventually (gt_mem_nhds (by simp : A * 0 < 1))] with R hR hr' hh
    rw [hg _ hr']
    simp only [root, max_eq_left hp1.le, inv_one, Real.rpow_one]
    exact hR.trans (add_le_add_right (le_of_lt hh) _)
  · obtain ⟨A, hA⟩ := hsm hp1 1 zero_lt_one
    obtain ⟨k, h, hh, he⟩ := hA.exists
    refine ⟨root p e + 1 + A / k + 1, eventually_map.mpr ?_⟩
    filter_upwards [he, hh.eventually (gt_mem_nhds zero_lt_one)] with R hR hR'
    exact hR.trans (add_le_add_right (le_of_lt hR') _)

theorem bounded_of_tower [l.NeBot] (hp : 0 < p) (hd : Allowed d p)
    (hu : TowerUpper d p G l f) (he : CompactnessInput d p G l f) :
    IsBoundedUnder (· ≤ ·) atTop G := by
  obtain ⟨D, hD⟩ := hu.coarse hp hd
  exact (he D (fun _ ha ↦ (hD.mono fun _ hx ↦ hx.trans_lt ha).frequently)).bounded hp hd

end
end SharpTorus
