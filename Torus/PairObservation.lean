module

public import Torus.PairCode
public import Torus.UniqueField
public import Torus.Compat

@[expose] public section

/-! Expectations of products of two translated finite observations. -/

namespace SharpTorus
open MeasureTheory ProbabilityTheory Filter OMA.S_arxiv_2307_10325
open scoped ENNReal Topology BoundedContinuousFunction
noncomputable section

variable {d m n : ℕ} {a : Fin m → CellAddress d} {a' : Fin n → CellAddress d}
  {b : Grid d} {r : ℝ} {R : ProbabilityMeasure (CellSpace d)}
  {H H' : CellSpace d →ᵇ ℝ}
  {G : (Fin m → ℝ) →ᵇ ℝ} {G' : (Fin n → ℝ) →ᵇ ℝ}
  {Q : ProbabilityMeasure (Fin m → ℝ)} {S : ProbabilityMeasure (Fin n → ℝ)}

def pairRead (f : (Fin m → ℝ) →ᵇ ℝ) (g : (Fin n → ℝ) →ᵇ ℝ) :
    (Fin (m+n) → ℝ) →ᵇ ℝ :=
  (f.compContinuous ⟨fun v ↦ v ∘ Fin.castAdd n,
    continuous_pi fun _ ↦ continuous_apply _⟩) *
  (g.compContinuous ⟨fun v ↦ v ∘ Fin.natAdd m,
    continuous_pi fun _ ↦ continuous_apply _⟩)

theorem pairRead_append (f : (Fin m → ℝ) →ᵇ ℝ) (g : (Fin n → ℝ) →ᵇ ℝ)
    (x : (Fin m → ℝ) × (Fin n → ℝ)) :
    pairRead f g (appendVectors x) = f x.1 * g x.2 := by
  change f (appendVectors x ∘ Fin.castAdd n) * g (appendVectors x ∘ Fin.natAdd m) = _
  congr 2 <;> funext i <;> simp [appendVectors]

theorem pairRead_integral (f : (Fin m → ℝ) →ᵇ ℝ) (g : (Fin n → ℝ) →ᵇ ℝ)
    (Q : ProbabilityMeasure (Fin m → ℝ)) (S : ProbabilityMeasure (Fin n → ℝ)) :
    (∫ x, pairRead f g x ∂(appendLaw Q S : Measure (Fin (m+n) → ℝ))) =
      (∫ x, f x ∂(Q : Measure (Fin m → ℝ))) * ∫ y, g y ∂(S : Measure (Fin n → ℝ)) := by
  let μ := (Q : Measure (Fin m → ℝ)).prod (S : Measure (Fin n → ℝ))
  have ht := (continuous_appendVectors (m := m) (n := n)).measurable.aemeasurable (μ := μ)
  change (∫ x, pairRead f g x ∂μ.map appendVectors) = _
  rw [integral_map ht (pairRead f g).continuous.aestronglyMeasurable]
  simp_rw [pairRead_append]
  exact integral_prod_mul _ _

theorem CommonField.code_integral (u : CommonField R) (hd : 3 ≤ d) (hf : CodeFits a b r)
    (hr : 0 < r) (hg : ∀ e, (∀ c, cellEntry c e ≠ ∞) → H e = G (cellVector a e))
    (hQ : IsWindowLimit (codeTest b ∘ a) Q) :
    (∫ e, H e ∂(R : Measure (CellSpace d))) = ∫ v, G v ∂(Q : Measure (Fin m → ℝ)) := by
  let h := canonical_brownianSample d (phase d)
  exact hf.expectation hd hr h hg hQ (N := id) tendsto_id (u.torus h)

theorem CommonField.pair_integral (u : CommonField R) (hd : 3 ≤ d) (j : Grid d)
    (hf : CodeFits (joinCells a a' j) b r) (hr : 0 < r)
    (hg : ∀ e, (∀ c, cellEntry c e ≠ ∞) → H e = G (cellVector a e))
    (hg' : ∀ e, (∀ c, cellEntry c e ≠ ∞) → H' e = G' (cellVector a' e))
    {L : ProbabilityMeasure (Fin (m+n) → ℝ)}
    (hL : IsWindowLimit (codeTest b ∘ joinCells a a' j) L) :
    (∫ e, H e * H' (cellShift j e) ∂(R : Measure (CellSpace d))) =
      ∫ v, pairRead G G' v ∂(L : Measure (Fin (m+n) → ℝ)) := by
  let J := H * H'.compContinuous ⟨_,continuous_cellShift j⟩
  refine u.code_integral (H := J) hd hf hr ?_ hL
  intro e he
  change H e * H' (cellShift j e) = _
  rw [hg e he,hg' _ (finite_shift_entries he j),cellVector_joinCells,pairRead_append]

end
end SharpTorus
