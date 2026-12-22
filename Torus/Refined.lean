module

public import Torus.PieceCost
public import Torus.Allowance
public import Torus.Compat

@[expose] public section

/-! Local-to-global estimate at arbitrary bottom scale. The starting scale is
chosen before the domain. The final conclusion pays for the boundary once. -/

namespace SharpTorus
open MeasureTheory Filter OMA.S_arxiv_2307_10325
open scoped ENNReal Topology

variable {d : ℕ} {v p C ε : ℝ}

theorem refined_comparison (hp : 0 < p) (hgap : p < ((d : ℝ) - 2) / 2)
    (hv : 0 ≤ v) (C : ℝ) (hε : 0 < ε) :
    ∀ᶠ M : ℝ in atTop, ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
      {μ : Ω → Measure (Vec d)} {D B U : Set (Vec d)} {x : Vec d} {R : ℝ}
      {dist : Vec d → Vec d → ℝ} {G : ℝ → ℝ},
      PartitionLaw P μ D v → (∀ a b, 0 ≤ dist a b) → (∀ a b, dist a b ≤ euclideanNorm (a-b)) →
      Continuous (fun z : Vec d × Vec d ↦ dist z.1 z.2) →
      IsOpen U → U ∩ box x R = D → M ≤ R → 0 < volume.real D → R ^ d ≤ C * volume.real D →
      (∀ s, 0 ≤ G s) → Interior P μ D p dist G M ε → MeasurableSet B →
      (∀ s, M ≤ s → s ≤ 2*M → ∀ y, U ∩ box y s ⊆ D → ¬ box y s ⊆ D → U ∩ box y s ⊆ B) →
      blockBound d p M * volume.real (D ∩ B) ≤ ε * volume.real D →
      ∃ r : ℝ, M ≤ r ∧ r ≤ 2*M ∧ expectedCost P μ p dist D / volume.real D ≤ G r + 4*ε := by
  obtain ⟨K,hK,hstep⟩ := dyadic_shift_price hp hgap hv
  have ht : Tendsto (fun M : ℝ ↦ M ^ (p - ((d : ℝ) - 2) / 2)) atTop (𝓝 0) := by
    simpa only [neg_sub] using tendsto_rpow_neg_atTop (sub_pos.mpr hgap)
  have he : Tendsto (fun M : ℝ ↦ K * M ^ (p - ((d : ℝ) - 2) / 2) * C) atTop (𝓝 0) := by
    simpa using (ht.const_mul K).mul_const C
  filter_upwards [eventually_gt_atTop (0 : ℝ), he.eventually (gt_mem_nhds hε)] with M hM hsmall
  intro Ω _ P μ D B U x R dist G h hn he' hc hu hx hR hpos hbox hg hi hB hstrip hsmall'
  have hdu : D ⊆ U := by rw [← hx]; exact Set.inter_subset_left
  obtain ⟨F,hF,hrec⟩ := hstep M hM
  obtain ⟨r,hr,hr',hh⟩ := h.pieces hp hM hn he' hc hu hdu hg hε hi hstrip
  let b := fun S : Set (Vec d) ↦ (G r + 2*ε) * volume.real S + blockBound d p M * volume.real (S ∩ B)
  have hb : AdditiveOnPieces b := allowance_additive _ _ B hB
  have h0 : volume D ≠ 0 := by
    intro hz
    rw [measureReal_def, hz, ENNReal.toReal_zero] at hpos
    exact lt_irrefl _ hpos
  have H := h.scales (b := b) (x := x) hp hv hn he' hc hu hb hM (fun s hs ↦ (hF s hs).1) hrec
    (fun s hs hs' y hy hy' ↦ (hh s hs hs' y hy hy').trans (le_add_of_nonneg_right (hF s hs).1))
    hR hx.subset (by rwa [hx])
  rw [hx] at H
  have hf : F R ≤ ε * volume.real D := by
    refine (hF R hR).2.trans ?_
    refine le_trans (mul_le_mul_of_nonneg_left hbox (by positivity)) ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_of_lt hsmall) hpos.le
  refine ⟨r,hr,hr',(div_le_iff₀ hpos).mpr (H.trans ?_)⟩
  unfold b
  linarith

end SharpTorus
