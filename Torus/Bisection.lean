module

public import Torus.Cube
public import Torus.Compat

@[expose] public section

namespace SharpTorus

open MeasureTheory OMA.S_arxiv_2307_10325
open scoped ENNReal BigOperators

noncomputable section

/-- Corner of the `σ`-th child cube (`σ : Fin d → Bool`) in the dyadic bisection of `box x (2 * r)`. -/
def bisectCorner {d : ℕ} (x : Vec d) (r : ℝ) (σ : Fin d → Bool) : Vec d :=
  fun j => if σ j then x j + r else x j

/-- Exact disjoint partition of `box x (2 * r)` into its `2 ^ d` half-open dyadic children. -/
lemma bisect_box_partition {d : ℕ} (x : Vec d) {r : ℝ} (hr : 0 < r) :
    (Pairwise fun σ₁ σ₂ : Fin d → Bool =>
        Disjoint (box (bisectCorner x r σ₁) r) (box (bisectCorner x r σ₂) r)) ∧
      box x (2 * r) = ⋃ σ : Fin d → Bool, box (bisectCorner x r σ) r := by
  constructor
  · intro σ₁ σ₂ hne
    rw [Set.disjoint_left]
    intro y hy₁ hy₂
    have hex : ∃ j : Fin d, σ₁ j ≠ σ₂ j := by
      by_contra hall
      push Not at hall
      exact hne (funext hall)
    rcases hex with ⟨j, hj⟩
    have h1 := mem_box.mp hy₁ j
    have h2 := mem_box.mp hy₂ j
    dsimp only [bisectCorner] at h1 h2
    cases hσ₁ : σ₁ j <;> cases hσ₂ : σ₂ j
    · exact hj (hσ₁.trans hσ₂.symm)
    · rw [hσ₁] at h1; rw [hσ₂] at h2; simp only [Bool.false_eq_true, ↓reduceIte] at h1 h2; linarith
    · rw [hσ₁] at h1; rw [hσ₂] at h2; simp only [Bool.false_eq_true, ↓reduceIte] at h1 h2; linarith
    · exact hj (hσ₁.trans hσ₂.symm)
  · ext y
    simp only [mem_box, Set.mem_iUnion]
    constructor
    · intro hy
      refine ⟨fun j => decide (x j + r ≤ y j), fun j => ?_⟩
      dsimp only [bisectCorner]
      by_cases hle : x j + r ≤ y j
      · rw [if_pos (decide_eq_true hle)]
        exact ⟨hle, by linarith [(hy j).2]⟩
      · rw [if_neg (by simpa [decide_eq_true_eq] using hle)]
        exact ⟨(hy j).1, lt_of_not_ge hle⟩
    · rintro ⟨σ, hσ⟩ j
      have hj := hσ j
      dsimp only [bisectCorner] at hj
      cases h : σ j
      · rw [h] at hj; simp only [Bool.false_eq_true, ↓reduceIte] at hj
        exact ⟨hj.1, by linarith⟩
      · rw [h] at hj; simp only [↓reduceIte] at hj
        exact ⟨by linarith, by linarith⟩

/-- Any nonempty intersection of an open set `U` with a half-open box `box a r` contains a
positive-side sub-box `box y δ`. -/
lemma open_inter_box_contains_box {d : ℕ} {U : Set (Vec d)} (hu : IsOpen U)
    (a : Vec d) {r : ℝ} (hne : (U ∩ box a r).Nonempty) :
    ∃ (y : Vec d) (δ : ℝ), 0 < δ ∧ box y δ ⊆ U ∩ box a r := by
  rcases hne with ⟨y, hyU, hyB⟩
  rcases Metric.isOpen_iff.mp hu y hyU with ⟨ε, hε, hball⟩
  let S : Finset ℝ := insert ε (Finset.univ.image fun j : Fin d => a j + r - y j)
  have hS_ne : S.Nonempty := Finset.insert_nonempty _ _
  let δ : ℝ := S.min' hS_ne
  have hδ_pos : 0 < δ := by
    have hmem : δ ∈ S := Finset.min'_mem S hS_ne
    simp only [S, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at hmem
    rcases hmem with h1 | ⟨j, hj⟩
    · rw [h1]; exact hε
    · rw [← hj]; linarith [(mem_box.mp hyB j).2]
  have hδ_le_ε : δ ≤ ε := Finset.min'_le S ε (Finset.mem_insert_self _ _)
  have hδ_le_j : ∀ j : Fin d, δ ≤ a j + r - y j := fun j =>
    Finset.min'_le S (a j + r - y j)
      (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ j)))
  refine ⟨y, δ, hδ_pos, ?_⟩
  intro z hz
  have hz_coord := mem_box.mp hz
  constructor
  · apply hball
    rw [Metric.mem_ball, dist_pi_lt_iff hε]
    intro j
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hz_coord j).1)]
    linarith [(hz_coord j).2]
  · refine mem_box.mpr fun j => ?_
    have hyj := mem_box.mp hyB j
    have hzj := hz_coord j
    have hdj := hδ_le_j j
    exact ⟨le_trans hyj.1 hzj.1, by linarith⟩

/-- Any nonempty intersection of an open set `U` with a half-open box `box a r` has nonzero
Lebesgue measure. -/
lemma open_inter_box_volume_ne_zero {d : ℕ} {U : Set (Vec d)} (hu : IsOpen U)
    (a : Vec d) {r : ℝ} (hne : (U ∩ box a r).Nonempty) :
    volume (U ∩ box a r) ≠ 0 := by
  rcases open_inter_box_contains_box hu a hne with ⟨y, δ, hδ_pos, hsub⟩
  have hne0 : volume (box y δ) ≠ 0 := by
    rw [box_volume]
    exact pow_ne_zero d (ENNReal.ofReal_pos.mpr hδ_pos).ne'
  intro h0
  exact hne0 (measure_mono_null hsub h0)

/-- Dyadic bisection of `U ∩ box x (2 * r)` for an open set `U ⊆ Vec d` and `r > 0`:
returns at most `2 ^ d` pairwise disjoint child intersections `U ∩ box (a i) r`, each of
strictly positive volume, covering `U ∩ box x (2 * r)`. -/
theorem bisect_open_box {d : ℕ} {U : Set (Vec d)} (hu : IsOpen U) (x : Vec d) {r : ℝ} (hr : 0 < r) :
    ∃ (ι : Type) (_f : Fintype ι) (a : ι → Vec d),
      Fintype.card ι ≤ 2 ^ d ∧
      (∀ i, volume (U ∩ box (a i) r) ≠ 0) ∧
      (Pairwise fun i j ↦ Disjoint (U ∩ box (a i) r) (U ∩ box (a j) r)) ∧
      U ∩ box x (2 * r) = ⋃ i, U ∩ box (a i) r := by
  classical
  let ι : Type := {σ : Fin d → Bool // (U ∩ box (bisectCorner x r σ) r).Nonempty}
  let a : ι → Vec d := fun i => bisectCorner x r i.1
  have hpart := bisect_box_partition x hr
  refine ⟨ι, inferInstance, a, ?_, ?_, ?_, ?_⟩
  · calc
      Fintype.card ι ≤ Fintype.card (Fin d → Bool) := Fintype.card_subtype_le _
      _ = 2 ^ d := by simp
  · intro i
    exact open_inter_box_volume_ne_zero hu (a i) i.2
  · intro i j hij
    have hne : i.1 ≠ j.1 := Subtype.coe_ne_coe.mpr hij
    exact (hpart.1 hne).mono Set.inter_subset_right Set.inter_subset_right
  · ext y
    simp only [Set.mem_inter_iff, Set.mem_iUnion]
    constructor
    · rintro ⟨hyU, hyB⟩
      rw [hpart.2, Set.mem_iUnion] at hyB
      rcases hyB with ⟨σ, hσ⟩
      exact ⟨⟨σ, ⟨y, hyU, hσ⟩⟩, hyU, hσ⟩
    · rintro ⟨i, hyU, hyi⟩
      refine ⟨hyU, ?_⟩
      rw [hpart.2, Set.mem_iUnion]
      exact ⟨i.1, hyi⟩

end

end SharpTorus
