module

public import Torus.Bounds
public import Torus.CompareMeans
public import Torus.ShiftPrice
public import Torus.Compat

@[expose] public section

/-! A uniform interior bound at a fixed range of scales suffices for the
bottom level. Partial boxes only use their actual volume and a diameter bound. -/

namespace SharpTorus
open MeasureTheory Filter OMA.S_arxiv_2307_10325
open scoped ENNReal
noncomputable section

variable {d : ℕ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  {μ : Ω → Measure (Vec d)} {D B U S : Set (Vec d)} {v p r R M ε : ℝ} {x : Vec d}
  {dist : Vec d → Vec d → ℝ} {G : ℝ → ℝ}

def Interior (P : Measure Ω) (μ : Ω → Measure (Vec d)) (D : Set (Vec d))
    (p : ℝ) (dist : Vec d → Vec d → ℝ) (G : ℝ → ℝ) (M ε : ℝ) : Prop :=
  ∀ r, M ≤ r → r ≤ 2*M → ∀ y, box y r ⊆ D →
    expectedCost P μ p dist (box y r) ≤ (G r + ε) * r ^ d

def blockBound (d : ℕ) (p M : ℝ) := (Real.sqrt d * (2*M)) ^ p

theorem PartitionLaw.diameter (h : PartitionLaw P μ D v) (hp : 0 < p) (hr : 0 < r)
    (hn : ∀ a b, 0 ≤ dist a b) (he : ∀ a b, dist a b ≤ euclideanNorm (a-b))
    (hc : Continuous (fun z : Vec d × Vec d ↦ dist z.1 z.2)) (hr' : r ≤ 2*M)
    (hs : MeasurableSet S) (hu : S ⊆ D) (hv : volume S ≠ 0) (hb : S ⊆ box x r) :
    expectedCost P μ p dist S ≤ blockBound d p M * volume.real S := by
  have ht := measure_ne_top_of_subset hb (box_volume_finite x r)
  obtain ⟨hf,hi,hm⟩ := h.mass hs hu ht
  have hD : 0 ≤ Real.sqrt d * (2*M) := mul_nonneg (Real.sqrt_nonneg _) (hr.le.trans hr')
  refine le_trans (integral_mono_ae (h.cost hs hu hv hb hp hn hc)
    (hi.const_mul (blockBound d p M)) ?_) ?_
  · filter_upwards [hf] with ω hw
    exact uniformCost_local_diameter hw hs hv ht hn hp (hc.measurable.pow_const p)
      hD (fun a ha b hb' ↦ (he a b).trans ((box_diameter x hr.le a (hb ha) b (hb hb')).trans
        (mul_le_mul_of_nonneg_left hr' (Real.sqrt_nonneg _))))
  · rw [integral_const_mul, hm]

theorem PartitionLaw.pieces (h : PartitionLaw P μ D v) (hp : 0 < p) (hM : 0 < M)
    (hn : ∀ a b, 0 ≤ dist a b) (he : ∀ a b, dist a b ≤ euclideanNorm (a-b))
    (hc : Continuous (fun z : Vec d × Vec d ↦ dist z.1 z.2))
    (hu : IsOpen U) (hdu : D ⊆ U) (hg : ∀ s, 0 ≤ G s) (hε : 0 < ε)
    (hi : Interior P μ D p dist G M ε)
    (hB : ∀ s, M ≤ s → s ≤ 2*M → ∀ y, U ∩ box y s ⊆ D → ¬ box y s ⊆ D → U ∩ box y s ⊆ B) :
    ∃ r : ℝ, M ≤ r ∧ r ≤ 2*M ∧ ∀ s, M ≤ s → s ≤ 2*M →
      ∀ y, U ∩ box y s ⊆ D → volume (U ∩ box y s) ≠ 0 →
      expectedCost P μ p dist (U ∩ box y s) ≤ (G r + 2*ε) * volume.real (U ∩ box y s) +
        blockBound d p M * volume.real ((U ∩ box y s) ∩ B) := by
  obtain ⟨t,ht,ht',hmax⟩ := near_max_scale G hM hε (blockBound d p M)
  refine ⟨t,ht,ht',?_⟩
  intro s h1 h2 y hy hy'
  have hs := hM.trans_le h1
  have hδ := h.diameter hp hs hn he hc h2 (hu.measurableSet.inter (box_measurable y s))
    hy hy' Set.inter_subset_right
  by_cases hfull : box y s ⊆ D
  · have hi' := hi s h1 h2 y hfull
    have hu' := Set.inter_eq_self_of_subset_right (hfull.trans hdu)
    rw [hu', box_real_volume _ hs.le] at hδ ⊢
    have hb : 0 ≤ blockBound d p M := by unfold blockBound; positivity
    refine le_trans ?_ (le_add_of_nonneg_right (mul_nonneg hb measureReal_nonneg))
    rcases le_total (G s) (blockBound d p M) with hsmall | hlarge
    · have hq := hmax s h1 h2
      rw [min_eq_left hsmall] at hq
      exact hi'.trans (mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hs.le _))
    · have hq := hmax s h1 h2
      rw [min_eq_right hlarge] at hq
      exact hδ.trans (mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hs.le _))
  · rw [Set.inter_eq_self_of_subset_left (hB s h1 h2 y hy hfull)]
    exact hδ.trans (le_add_of_nonneg_left
      (mul_nonneg (add_nonneg (hg t) (by positivity)) measureReal_nonneg))

end
end SharpTorus
