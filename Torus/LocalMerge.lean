module

public import Torus.Merge
public import Torus.Compat

@[expose] public section

/-! Local finite-restriction versions of one-level merging and the diameter
bound.

Routes ranked:
1. **Reduce to `Torus.Merge` via `μ.restrict S` (used).**  Only `μ S ≠ ∞`
   is assumed, so `μ.restrict S` is finite and `uniformCost` on `S` and its
   children is unchanged when `μ` is replaced by `μ.restrict S` (using the
   partition cover `A i ⊆ S`).  Apply `uniformCost_merge_le` to
   `μ.restrict S`.
2. **Repeat the merged-coupling construction directly with local finite
   instances.**  Same proof, more duplicated measure bookkeeping.
3. **Compact/diameter-only bound.**  Gives the second theorem
   `uniformCost_local_diameter` via `transportCost_le_subplan` with the zero
   subplan, charging the whole mass at `D^p`.

These deterministic lemmas only require local finiteness `μ S ≠ ∞`, so they
apply to arbitrary finite restrictions, including boundary pieces. -/

namespace SharpTorus
open MeasureTheory OMA.S_arxiv_2307_10325
open scoped ENNReal NNReal BigOperators

noncomputable section

variable {d : ℕ} {p : ℝ} {dist : Vec d → Vec d → ℝ} {μ : Measure (Vec d)}

/-- `uniformCost_merge_le` with only local finiteness `μ S ≠ ∞` instead of
a global `[IsFiniteMeasure μ]` instance. -/
theorem uniformCost_merge_local {ι : Type*} [Fintype ι]
    {S : Set (Vec d)} {A : ι → Set (Vec d)}
    (hfin : μ S ≠ ∞)
    (hS : MeasurableSet S) (hA : ∀ i, MeasurableSet (A i))
    (hdisj : Pairwise fun i j => Disjoint (A i) (A j))
    (hcover : S = ⋃ i, A i)
    (hvolS0 : volume S ≠ 0) (hvolStop : volume S ≠ ∞)
    (hvolA0 : ∀ i, volume (A i) ≠ 0) (hvolAtop : ∀ i, volume (A i) ≠ ∞)
    (hn : ∀ x y, 0 ≤ dist x y) (hp : 0 < p)
    (hcmeas : Measurable (fun z : Vec d × Vec d ↦ dist z.1 z.2 ^ p))
    {D : ℝ} (hD : 0 ≤ D)
    (hb : ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ D) :
    uniformCost p dist S μ ≤
      (∑ i, uniformCost p dist (A i) μ) +
        D ^ p * ∑ i,
          |(μ (A i)).toReal - (μ S / volume S * volume (A i)).toReal| := by
  let ν : Measure (Vec d) := μ.restrict S
  let : IsFiniteMeasure ν :=
    ⟨by dsimp [ν]; rw [Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.mpr hfin⟩
  have hAiS : ∀ i, A i ⊆ S := fun i => by
    rw [hcover]
    exact Set.subset_iUnion A i
  have hμS : (μ.restrict S) S = μ S := by simp
  have hμAi : ∀ i, (μ.restrict S) (A i) = μ (A i) := by
    intro i
    rw [Measure.restrict_apply (hA i), (Set.inter_eq_left).mpr (hAiS i)]
  have hmerge := uniformCost_merge_le (μ := ν) (p := p) (dist := dist)
    (S := S) (A := A) hS hA hdisj hcover hvolS0 hvolStop hvolA0 hvolAtop
    hn hp hcmeas hD hb
  have hcostS : uniformCost p dist S (μ.restrict S) =
      uniformCost p dist S μ := by
    unfold uniformCost
    rw [Measure.restrict_restrict_of_subset (μ := μ) (s := S) (t := S) le_rfl, hμS]
  have hcostAi : ∀ i, uniformCost p dist (A i) (μ.restrict S) =
      uniformCost p dist (A i) μ := by
    intro i
    unfold uniformCost
    rw [show (μ.restrict S).restrict (A i) = μ.restrict (A i) from
          Measure.restrict_restrict_of_subset (μ := μ) (hAiS i),
      hμAi i]
  have hdev : ∑ i, |((μ.restrict S) (A i)).toReal -
        ((μ.restrict S) S / volume S * volume (A i)).toReal| =
      ∑ i, |(μ (A i)).toReal - (μ S / volume S * volume (A i)).toReal| := by
    apply Finset.sum_congr rfl
    intro i _
    rw [hμAi i, hμS]
  calc
    uniformCost p dist S μ
      = uniformCost p dist S (μ.restrict S) := hcostS.symm
    _ ≤ (∑ i, uniformCost p dist (A i) (μ.restrict S)) +
        D ^ p * ∑ i,
          |((μ.restrict S) (A i)).toReal -
            ((μ.restrict S) S / volume S * volume (A i)).toReal| := hmerge
    _ = (∑ i, uniformCost p dist (A i) μ) +
        D ^ p * ∑ i,
          |(μ (A i)).toReal - (μ S / volume S * volume (A i)).toReal| := by
      rw [Finset.sum_congr rfl (fun i _ => hcostAi i), hdev]

/-- Diameter bound for `uniformCost` with only local finiteness. -/
theorem uniformCost_local_diameter {d : ℕ} {S : Set (Vec d)}
    {μ : Measure (Vec d)} {dist : Vec d → Vec d → ℝ} {D p : ℝ}
    (hfin : μ S ≠ ∞) (hS : MeasurableSet S)
    (hv : volume S ≠ 0) (ht : volume S ≠ ∞)
    (hn : ∀ x y, 0 ≤ dist x y) (hp : 0 < p)
    (hc : Measurable (fun z : Vec d × Vec d ↦ dist z.1 z.2 ^ p))
    (hD : 0 ≤ D)
    (hb : ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ D) :
    uniformCost p dist S μ ≤ D ^ p * (μ S).toReal := by
  have _ : 0 ≤ D ^ p := Real.rpow_nonneg hD p
  let m : ℝ≥0∞ := μ S / volume S
  let ν : Measure (Vec d) := m • volume.restrict S
  let : IsFiniteMeasure (μ.restrict S) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.mpr hfin⟩
  let : IsFiniteMeasure ν := by
    have hrest : IsFiniteMeasure (volume.restrict S) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.mpr ht⟩
    have hm : m ≠ ∞ := ENNReal.div_ne_top hfin hv
    exact Measure.smul_finite (volume.restrict S) hm
  have hmass : (μ.restrict S) Set.univ = ν Set.univ := by
    rw [show (μ.restrict S) Set.univ = μ S by simp]
    rw [show ν Set.univ = (μ S / volume S) * volume S by
      simp [ν, m, Measure.smul_apply]]
    exact (ENNReal.div_mul_cancel hv ht).symm
  have hνS : ∀ᵐ y ∂ν, y ∈ S := by
    dsimp [ν]
    exact Measure.ae_smul_measure (ae_restrict_mem hS) _
  have H := transportCost_le_subplan (π := (0 : Measure (Vec d × Vec d)))
    (μ := μ.restrict S) (ν := ν)
    (dist := dist) (p := p) (D := D) hmass
    (by simp; exact bot_le) (by simp; exact bot_le)
    hn hp.le hc hS (ae_restrict_mem hS) hνS hb
  simpa [uniformCost, m, ν] using H

end
end SharpTorus
