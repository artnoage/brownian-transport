module

public import Torus.ScaleBound
public import Torus.Compat

@[expose] public section

/-! Additive cost allowance for interior volume and a boundary set.

Routes ranked:
1. **Direct measure additivity (used).**  Use `measureReal_iUnion_fintype`
   on the disjoint children `A i` and on the disjoint measurable pieces
   `A i ∩ B`, then distribute the finite sum and pull out the scalar
   coefficients `a`, `c`.
2. **Convert to `ENNReal` measure additivity and apply `toReal` afterwards.**
   Equivalent but needs extra finiteness conversions for the real-valued
   expression.
3. **Prove additivity from a general `Measure.real` decomposition lemma and
   linearity of the integral against counting measure.**  More abstraction
   than needed here.

This supplies the additive allowance `a * volume.real S + c * volume.real (S ∩ B)`
for interior and boundary charges. -/

namespace SharpTorus
open MeasureTheory OMA.S_arxiv_2307_10325
open scoped ENNReal

noncomputable section

variable {d : ℕ}

theorem allowance_additive (a c : ℝ) (B : Set (Vec d)) (hB : MeasurableSet B) :
    AdditiveOnPieces (fun S : Set (Vec d) ↦
      a * volume.real S + c * volume.real (S ∩ B)) := by
  intro ι _ S A hA hdisj hcover hvolS
  change ∑ i, (a * volume.real (A i) + c * volume.real (A i ∩ B)) =
    a * volume.real S + c * volume.real (S ∩ B)
  have hAS : ∀ i, A i ⊆ S := fun i => by
    rw [hcover]
    exact Set.subset_iUnion A i
  have hvolAi : ∀ i, volume (A i) ≠ ∞ := fun i =>
    measure_ne_top_of_subset (hAS i) hvolS
  have hcoverB : S ∩ B = ⋃ i, (A i ∩ B) := by
    rw [hcover, Set.iUnion_inter]
  have hdisjB : Pairwise fun i j => Disjoint (A i ∩ B) (A j ∩ B) := by
    intro i j hij
    exact (hdisj hij).mono Set.inter_subset_left Set.inter_subset_left
  have hAB : ∀ i, MeasurableSet (A i ∩ B) := fun i => (hA i).inter hB
  have hvolABi : ∀ i, volume (A i ∩ B) ≠ ∞ := fun i =>
    measure_ne_top_of_subset (fun _ hx => hx.1) (hvolAi i)
  have hmeas_real : volume.real S = ∑ i, volume.real (A i) := by
    rw [hcover]
    exact measureReal_iUnion_fintype hdisj hA hvolAi
  have hmeas_realB : volume.real (S ∩ B) = ∑ i, volume.real (A i ∩ B) := by
    rw [hcoverB]
    exact measureReal_iUnion_fintype hdisjB hAB hvolABi
  rw [hmeas_real, hmeas_realB, Finset.sum_add_distrib]
  rw [← Finset.mul_sum, ← Finset.mul_sum]

end
end SharpTorus
