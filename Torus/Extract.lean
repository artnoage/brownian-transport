module

public import Torus.Lattice
public import Torus.Compat

@[expose] public section

/-! Compactness and disintegration of marked transport plans in one theorem. -/

namespace SharpTorus
open MeasureTheory MeasurableSpace ProbabilityTheory Filter OMA.S_arxiv_2307_10325
open scoped ENNReal Topology

variable {E K : Type*} {d : ℕ} [MeasurableSpace E] [MeasurableSpace K]

def RowBalance (P : Measure E) (τ : Grid d → E → E) (u : Measure K) (ν : Kernel E K)
    (κ : Kernel E (K × Grid d × K)) : Prop :=
  ∀ᵐ e ∂P, ∀ j : Grid d, (κ (τ j e)).fst = u ∧
    Measure.sum (fun z ↦ edgeSlice κ.snd z (τ (-z) (τ j e))) = ν (τ j e)

variable [MetricSpace E] [CompleteSpace E] [SecondCountableTopology E] [BorelSpace E]
  [MetricSpace K] [CompactSpace K] [BorelSpace K] [Nonempty K]
  {τ : Grid d → E → E} {a : K → Vec d} {p b : ℝ} {B : ℕ → ℝ}

/-- The two projected laws are the only convergence hypotheses. No tightness or
convergence of the joint laws or their unbounded costs is assumed. -/
theorem extract_rows
    (P : Measure E) [IsProbabilityMeasure P] (u : Measure K) [IsProbabilityMeasure u]
    (ν : Kernel E K) [IsSFiniteKernel ν] (hfin : ∀ᵐ e ∂P, IsFiniteMeasure (ν e))
    (hτ : ∀ z, MeasurePreserving (τ z) P P) (hcont : ∀ z, Continuous (τ z))
    (hinv : ∀ z e, τ z (τ (-z) e) = e)
    (ha : Continuous a) (hcell : ∀ k j, a k j ∈ Set.Icc (0 : ℝ) 1) (hp : 0 < p)
    (θ : ℕ → ProbabilityMeasure (E × K × Grid d × K))
    (σ δ : ProbabilityMeasure (E × K))
    (hσ : (σ : Measure (E × K)) = P.prod u) (hδ : (δ : Measure (E × K)) = P ⊗ₘ ν)
    (hs : Tendsto (fun i ↦ (θ i).map origin) atTop (𝓝 σ))
    (hd : Tendsto (fun i ↦ (θ i).map (arrival τ))
      atTop (𝓝 δ))
    (hb : 0 ≤ b) (hB : Tendsto B atTop (𝓝 b))
    (hi : ∀ i, Integrable (edgeCost a p) (θ i : Measure (E × K × Grid d × K)))
    (hcost : ∀ i, (∫ x, edgeCost a p x ∂(θ i : Measure (E × K × Grid d × K))) ≤ B i) :
    ∃ κ : Kernel E (K × Grid d × K), IsMarkovKernel κ ∧ RowBalance P τ u ν κ ∧
      Integrable (edgeCost a p) (P ⊗ₘ κ) ∧ (∫ x, edgeCost a p x ∂(P ⊗ₘ κ)) ≤ b := by
  have ho : Continuous (origin (E := E) (K := K) (I := Grid d)) :=
    continuous_fst.prodMk continuous_snd.fst
  have hc := continuous_edgeCost (E := E) ha hp
  have ht := tight_of_cost θ ho hs hc (edgeCost_nonneg a p)
    (confined_edgeCost hcell hp) hB hi hcost
  obtain ⟨μ, hμ, hμ', hmi, hmb⟩ :=
    weak_limit_with_marginals θ ht ho (continuous_arrival hcont) σ δ hs hd hc
      (edgeCost_nonneg a p) hb hB hi hcost
  obtain ⟨κ, hκ, he, hr⟩ :=
    conditional_rows hτ hinv u ν hfin μ (hμ.trans hσ) (hμ'.trans hδ)
  exact ⟨κ, hκ, hr, he.symm ▸ hmi, he.symm ▸ hmb⟩

end SharpTorus
