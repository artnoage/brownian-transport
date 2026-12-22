module

public import Torus.ProductMoments
public import Torus.Compat

@[expose] public section

/-! Additivity of the Green coefficients implies asymptotic independence
for two finite lists of observations. -/

namespace SharpTorus
open MeasureTheory ProbabilityTheory Filter OMA.S_arxiv_2307_10325
open scoped ENNReal Topology
noncomputable section

variable {d m n : ℕ} {F : Fin m → Vec d → ℝ≥0∞} {G : Fin n → Vec d → ℝ≥0∞}
  {Q : ProbabilityMeasure (Fin m → ℝ)} {S : ProbabilityMeasure (Fin n → ℝ)}

theorem appendLaw_nonneg (hQ : IsWindowLimit F Q) (hS : IsWindowLimit G S) :
    ∀ᵐ x ∂(appendLaw Q S : Measure (Fin (m+n) → ℝ)), ∀ i, 0 ≤ x i := by
  have he : MeasurableSet {x : Fin (m+n) → ℝ | ∀ i, 0 ≤ x i} := by
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i ↦ measurableSet_le measurable_const (measurable_pi_apply i)
  let μ := (Q : Measure (Fin m → ℝ)).prod (S : Measure (Fin n → ℝ))
  have ht := (continuous_appendVectors (m := m) (n := n)).measurable.aemeasurable (μ := μ)
  apply (ae_map_iff ht he).mpr
  have hf : ∀ᵐ x ∂μ, ∀ i, 0 ≤ x.1 i := Measure.quasiMeasurePreserving_fst.ae hQ.1
  have hg : ∀ᵐ x ∂μ, ∀ i, 0 ≤ x.2 i := Measure.quasiMeasurePreserving_snd.ae hS.1
  filter_upwards [hf,hg] with x hx hy i
  refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i
  · simpa only [appendVectors,Fin.append_left] using hx j
  · simpa only [appendVectors,Fin.append_right] using hy j

theorem tendsto_append_law (hd : 3 ≤ d) (hF : WindowTests F) (hG : WindowTests G)
    (hQ : IsWindowLimit F Q) (hS : IsWindowLimit G S)
    {joint : ℕ → Fin (m+n) → Vec d → ℝ≥0∞}
    {laws : ℕ → ProbabilityMeasure (Fin (m+n) → ℝ)}
    (hjoint : ∀ t, IsWindowLimit (joint t) (laws t))
    (hsep : ∀ c i, Tendsto (fun t ↦ realChain (testSum (joint t) c) i) atTop
      (𝓝 (pairChains F G c i))) :
    Tendsto laws atTop (𝓝 (appendLaw Q S)) := by
  refine tendsto_of_factorial_moments_to laws _ (fun t ↦ (hjoint t).1)
    (appendLaw_nonneg hQ hS) (fun c ↦ chainMoment (pairChains F G c))
    (fun c ↦ (hF.sum (c ∘ Fin.castAdd n)).pair_factorial (hG.sum (c ∘ Fin.natAdd m)) hd)
    (appendLaw_moment hQ hS) ?_
  intro c k
  refine ⟨fun t ↦ ((hjoint t).2 c k).1, ?_⟩
  simp_rw [fun t ↦ ((hjoint t).2 c k).2,windowMoment]
  exact tendsto_chainMoment (F := fun t ↦ realChain (testSum (joint t) c))
    (J := pairChains F G c) (hsep c) k

end
end SharpTorus
