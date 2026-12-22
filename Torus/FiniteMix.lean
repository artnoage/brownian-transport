module

public import Torus.PairObservation
public import Torus.Compat

@[expose] public section

/-! From separated Green chains to mixing for finite continuous observations. -/

namespace SharpTorus
open MeasureTheory ProbabilityTheory Filter OMA.S_arxiv_2307_10325
open scoped ENNReal Topology BoundedContinuousFunction
noncomputable section

variable {d m n : ℕ} {a : Fin m → CellAddress d} {a' : Fin n → CellAddress d}
  {b : Grid d} {r : ℝ} {R : ProbabilityMeasure (CellSpace d)}
  {H H' : CellSpace d →ᵇ ℝ}
  {G : (Fin m → ℝ) →ᵇ ℝ} {G' : (Fin n → ℝ) →ᵇ ℝ}

def GreenSplit (d : ℕ) : Prop :=
  ∀ (r : ℝ), 0 < r → ∀ (V W : Vec d → ℝ≥0∞) (b b' : ℝ≥0∞),
    Measurable V → Measurable W → b ≠ ∞ → b' ≠ ∞ →
    (∀ x, V x ≤ b * (box (0 : Vec d) r).indicator 1 x) →
    (∀ x, W x ≤ b' * (box (0 : Vec d) r).indicator 1 x) →
    ∀ k, Tendsto (fun z : Vec d ↦ realChain (fun x ↦ V x + W (-z+x)) k)
      (cocompact (Vec d)) (𝓝 (realChain V k + realChain W k))

theorem CodeFits.sum_bound (h : CodeFits a b r) (c : Fin m → ℕ) :
    ∃ B : ℝ≥0∞, B ≠ ∞ ∧ ∀ x, testSum (codeTest b ∘ a) c x ≤
      B * (box (0 : Vec d) r).indicator 1 x := by
  refine ⟨∑ i, (c i : ℝ≥0∞)*1, ENNReal.sum_ne_top.mpr (fun i _ ↦ by simp),fun x ↦ ?_⟩
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ ↦ by
    rw [mul_assoc]
    exact mul_le_mul_right (h.bound i x) _

theorem GreenSplit.joint (hs : GreenSplit d) (hf : CodeFits a b r) (hf' : CodeFits a' b r)
    (hr : 0 < r) (j l : ℕ → Grid d) (hj : Tendsto (embedCell ∘ j) atTop (cocompact (Vec d)))
    (c : Fin (m+n) → ℕ) (k : ℕ) :
    Tendsto (fun t ↦ realChain (testSum (codeTest (l t) ∘ joinCells a a' (j t)) c) k) atTop
      (𝓝 (pairChains (codeTest b ∘ a) (codeTest b ∘ a') c k)) := by
  obtain ⟨B,hB,hV⟩ := hf.sum_bound (c ∘ Fin.castAdd n)
  obtain ⟨B',hB',hW⟩ := hf'.sum_bound (c ∘ Fin.natAdd m)
  simp_rw [fun t ↦ realChain_joinCells a a' b (l t) (j t) c k]
  exact (hs r hr _ _ B B' (hf.tests.sum _).1 (hf'.tests.sum _).1 hB hB' hV hW k).comp hj

theorem CommonField.finite_mix (u : CommonField R) (hd : 3 ≤ d) (hs : GreenSplit d)
    (hg : ∀ e, (∀ c, cellEntry c e ≠ ∞) → H e = G (cellVector a e))
    (hg' : ∀ e, (∀ c, cellEntry c e ≠ ∞) → H' e = G' (cellVector a' e))
    (j : ℕ → Grid d) (hj : Tendsto (embedCell ∘ j) atTop (cocompact (Vec d))) :
    Tendsto (fun t ↦ ∫ e, H e * H' (cellShift (j t) e) ∂(R : Measure (CellSpace d))) atTop
      (𝓝 ((∫ e, H e ∂(R : Measure (CellSpace d))) * ∫ e, H' e ∂(R : Measure (CellSpace d)))) := by
  obtain ⟨b,r,hr,hf,hf'⟩ := joinCells_fits a a'
  obtain ⟨Q,hQ,_⟩ := hf.law hd hr
  obtain ⟨S,hS,_⟩ := hf'.law hd hr
  choose l w hw hfit using fun t ↦ exists_codeFits (joinCells a a' (j t))
  choose L hL using fun t ↦ ((hfit t).law hd (hw t)).exists
  have ht := tendsto_append_law hd hf.tests hf'.tests hQ hS
    (joint := fun t ↦ codeTest (l t) ∘ joinCells a a' (j t)) hL (hs.joint hf hf' hr j l hj)
  have he := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp ht (pairRead G G')
  rw [pairRead_integral] at he
  rw [u.code_integral hd hf hr hg hQ,u.code_integral hd hf' hr hg' hS]
  exact he.congr (fun t ↦ (u.pair_integral hd (j t) (hfit t) (hw t)
    hg hg' (hL t)).symm)

end
end SharpTorus
