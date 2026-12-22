module

public import Torus.RationalGrid
public import Torus.Compat

@[expose] public section

/-! Local hypotheses on a countable set of side lengths. Each test is for
one fixed side, with its own threshold in the sample size. -/

namespace SharpTorus
open MeasureTheory Filter OMA.S_arxiv_2307_10325
open scoped Topology
noncomputable section

variable {ι : Type} {l : Filter ι} {d : ℕ} {p M ε : ℝ} {Ω : Type}
  [MeasurableSpace Ω] {P : Measure Ω}
  {μ : ι → Ω → Measure (Vec d)} {D : ι → Set (Vec d)}
  {ρ : ι → Vec d → Vec d → ℝ} {G : ℝ → ℝ}

def RationalBoxes (P : Measure Ω) (μ : ι → Ω → Measure (Vec d)) (D : ι → Set (Vec d))
    (p : ℝ) (ρ : ι → Vec d → Vec d → ℝ) (G : ℝ → ℝ) (l : Filter ι) : Prop :=
  ∀ q : ℚ, 0 < (q : ℝ) → ∀ ε : ℝ, 0 < ε → ∀ᶠ i in l,
    ∀ y, box y (q : ℝ) ⊆ D i →
      expectedCost P (μ i) p (ρ i) (box y (q : ℝ)) ≤ (G q + ε) * (q : ℝ)^d

/-- A single finite maximum works at every sufficiently large sample size.
The price need not be bounded, continuous or measurable as a function of size. -/
theorem RationalBoxes.finite_max (h : RationalBoxes P μ D p ρ G l)
    (hp : 0 < p) (hM : 0 < M) (hε : 0 < ε) (hg : ∀ s, 0 ≤ G s)
    (hshell : ∀ᶠ i in l, ∀ {r s : ℝ} {y : Vec d}, 0 < r → r ≤ s → box y s ⊆ D i →
      expectedCost P (μ i) p (ρ i) (box y s) ≤ expectedCost P (μ i) p (ρ i) (box y r) +
        5 * (Real.sqrt d * s) ^ p * (s ^ d - r ^ d)) :
    ∃ (m : ℝ) (q : ℚ), M ≤ m ∧ m ≤ 2*M ∧ M ≤ (q : ℝ) ∧ (q : ℝ) ≤ 2*M ∧
      ∀ᶠ i in l, Interior P (μ i) (D i) p (ρ i) (fun _ ↦ G q) m ε := by
  obtain ⟨m, F, hm, hm', hF, hs⟩ := shell_grid d hp hM (half_pos hε)
  obtain ⟨q₀, hq₀, _⟩ := hs m le_rfl (by linarith)
  obtain ⟨q, hq, hmax⟩ := F.exists_max_image (fun t : ℚ ↦ G t) ⟨q₀, hq₀⟩
  have hall : ∀ᶠ i in l, ∀ t ∈ F, ∀ y, box y (t : ℝ) ⊆ D i →
      expectedCost P (μ i) p (ρ i) (box y (t : ℝ)) ≤ (G t + ε/2) * (t : ℝ)^d :=
    (eventually_all_finset F).mpr fun t ht ↦ h t (hM.trans_le (hF t ht).1) _ (half_pos hε)
  refine ⟨m, q, hm, hm', (hF q hq).1, (hF q hq).2, ?_⟩
  filter_upwards [hall, hshell] with i hi hi'
  intro s h1 h2 y hy
  obtain ⟨t, ht, hts, hδ⟩ := hs s h1 h2
  have ht0 := hM.trans_le (hF t ht).1
  have hsub : box y (t : ℝ) ⊆ box y s := by
    intro x hx
    refine mem_box.mpr fun j ↦ ?_
    have hj := mem_box.mp hx j
    exact ⟨hj.1, hj.2.trans_le (add_le_add_right hts _)⟩
  have htest := hi t ht y (hsub.trans hy)
  have hc : (G t + ε/2) * (t : ℝ)^d ≤ (G q + ε/2) * s^d :=
    mul_le_mul (add_le_add_left (hmax t ht) _) (pow_le_pow_left₀ ht0.le hts _)
      (pow_nonneg ht0.le _) (add_nonneg (hg q) (half_pos hε).le)
  exact (hi' ht0 hts hy).trans ((add_le_add (htest.trans hc) hδ).trans_eq (by ring))

end
end SharpTorus
