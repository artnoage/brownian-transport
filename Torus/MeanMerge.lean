module

public import Torus.PartitionLaw
public import Torus.LocalMerge
public import Torus.Compat

@[expose] public section

/-! Merging arbitrary pieces in expectation, with the geometric bound
for the cost of the coarsest transport step. -/

namespace SharpTorus
open MeasureTheory Filter OMA.S_arxiv_2307_10325
open scoped ENNReal
noncomputable section

variable {d : ℕ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  {μ : Ω → Measure (Vec d)} {D S : Set (Vec d)} {v p r R : ℝ} {x : Vec d}
  {dist : Vec d → Vec d → ℝ}

def expectedCost (P : Measure Ω) (μ : Ω → Measure (Vec d)) (p : ℝ)
    (dist : Vec d → Vec d → ℝ) (S : Set (Vec d)) :=
  ∫ ω, uniformCost p dist S (μ ω) ∂P

theorem PartitionLaw.small (h : PartitionLaw P μ D v) (hp : 0 < p) (hR : 0 < R)
    (hn : ∀ a b, 0 ≤ dist a b) (he : ∀ a b, dist a b ≤ euclideanNorm (a-b))
    (hc : Continuous (fun z : Vec d × Vec d ↦ dist z.1 z.2))
    (hs : MeasurableSet S) (hu : S ⊆ D) (hv : volume S ≠ 0) (hb : S ⊆ box x R) :
    expectedCost P μ p dist S ≤ (Real.sqrt d * R) ^ p * R ^ d := by
  have ht := measure_ne_top_of_subset hb (box_volume_finite x R)
  obtain ⟨hf,hi,hm⟩ := h.mass hs hu ht
  have hD : 0 ≤ Real.sqrt d * R := by positivity
  have hvol : volume.real S ≤ R ^ d :=
    (measureReal_mono hb (box_volume_finite x R)).trans_eq (box_real_volume x hR.le)
  refine le_trans (integral_mono_ae (h.cost hs hu hv hb hp hn hc)
    (hi.const_mul ((Real.sqrt d * R)^p)) ?_) ?_
  · filter_upwards [hf] with ω hw
    exact uniformCost_local_diameter hw hs hv ht hn hp (hc.measurable.pow_const p)
      hD (fun a ha b hb' ↦ (he a b).trans (box_diameter x hR.le a (hb ha) b (hb hb')))
  · rw [integral_const_mul, hm]
    exact mul_le_mul_of_nonneg_left hvol (Real.rpow_nonneg hD _)

theorem PartitionLaw.merge (h : PartitionLaw P μ D v) (hp : 0 < p) (hr : 0 < r)
    (hn : ∀ a b, 0 ≤ dist a b) (he : ∀ a b, dist a b ≤ euclideanNorm (a-b))
    (hc : Continuous (fun z : Vec d × Vec d ↦ dist z.1 z.2))
    (hs : MeasurableSet S) (hu : S ⊆ D) (hv : volume S ≠ 0) (hb : S ⊆ box x (2*r))
    {ι : Type} [Fintype ι] {A : ι → Set (Vec d)} (ha : ∀ i, MeasurableSet (A i))
    (hd : Pairwise fun i j ↦ Disjoint (A i) (A j)) (hcvr : S = ⋃ i, A i)
    (ha0 : ∀ i, volume (A i) ≠ 0) (hav : ∀ i, volume (A i) ≤ ENNReal.ofReal (r ^ d)) :
    expectedCost P μ p dist S ≤ (∑ i, expectedCost P μ p dist (A i)) +
      (Real.sqrt d * (2*r)) ^ p * (2 * Real.sqrt (v * (Fintype.card ι : ℝ) * volume.real S) * r) := by
  let L := Real.sqrt d * (2*r)
  have hL : 0 ≤ L := by unfold L; positivity
  have ht := measure_ne_top_of_subset hb (box_volume_finite _ _)
  have hf := (h.mass hs hu ht).1
  have has (i) : A i ⊆ S := by rw [hcvr]; exact Set.subset_iUnion _ _
  have hi (i) := h.cost (ha i) ((has i).trans hu) (ha0 i) ((has i).trans hb) hp hn hc
  obtain ⟨hδ,hδ'⟩ := h.split ha hd hcvr hu hr hav
  have hi' := (integrable_finsetSum Finset.univ fun i _ ↦ hi i).add (hδ.const_mul (L ^ p))
  refine le_trans (integral_mono_ae (h.cost hs hu hv hb hp hn hc) hi' ?_) ?_
  · filter_upwards [hf] with ω hw
    exact uniformCost_merge_local hw hs ha hd hcvr hv ht ha0
      (fun i ↦ measure_ne_top_of_subset (has i) ht) hn hp (hc.measurable.pow_const p) hL
      (fun a ha' b hb' ↦ (he a b).trans (box_diameter x (by positivity) a (hb ha') b (hb hb')))
  · simp only [Pi.add_apply]
    rw [integral_add (integrable_finsetSum Finset.univ fun i _ ↦ hi i) (hδ.const_mul (L ^ p)),
      integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦ hi i]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hδ' (Real.rpow_nonneg hL _))

end
end SharpTorus
