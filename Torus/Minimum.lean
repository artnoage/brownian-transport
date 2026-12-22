module

public import Torus.Cost
public import Torus.Selector
public import Torus.Compat

@[expose] public section

/-! The infimum in the public definition is attained for continuous cost and equal
finite masses carried by the same compact set. -/

namespace SharpTorus
open MeasureTheory OMA.S_arxiv_2307_10325
open scoped ENNReal NNReal Topology
noncomputable section

variable {d : ℕ} {K : Set (Vec d)} {p : ℝ} {dist : Vec d → Vec d → ℝ}
  {μ ν : Measure (Vec d)} [IsFiniteMeasure μ] [IsFiniteMeasure ν] {N : ℝ≥0}

def planCap (K : Set (Vec d)) (N : ℝ≥0) : Set (FiniteMeasure (Vec d × Vec d)) :=
  {π | π.mass ≤ N ∧ π (K ×ˢ K)ᶜ = 0}

omit [IsFiniteMeasure ν] in
theorem finite_plan_of_marginals (hK : IsCompact K)
    (hμ : ∀ᵐ x ∂μ, x ∈ K) (hν : ∀ᵐ x ∂ν, x ∈ K) (hN : μ.real Set.univ ≤ N)
    {π : Measure (Vec d × Vec d)} (hs : π.fst = μ) (hd : π.snd = ν) :
    ∃ ξ ∈ planCap K N, (ξ : Measure (Vec d × Vec d)) = π := by
  have hu : π Set.univ = μ Set.univ := by rw [← hs, Measure.fst_apply .univ]; rfl
  have hx : ∀ᵐ x ∂π, x.1 ∈ K := (ae_map_iff measurable_fst.aemeasurable hK.measurableSet).mp
    (ae_mono hs.le hμ)
  have hy : ∀ᵐ x ∂π, x.2 ∈ K := (ae_map_iff measurable_snd.aemeasurable hK.measurableSet).mp
    (ae_mono hd.le hν)
  let ξ : FiniteMeasure (Vec d × Vec d) := ⟨π, ⟨hu.trans_lt (measure_lt_top _ _)⟩⟩
  refine ⟨ξ, ⟨?_, (ξ.null_iff_toMeasure_null _).mpr (ae_iff.mp (hx.and hy))⟩, rfl⟩
  change (π Set.univ).toNNReal ≤ N
  rw [hu]
  exact NNReal.coe_le_coe.mp hN

def objective (dist : Vec d → Vec d → ℝ) (p : ℝ) (π : FiniteMeasure (Vec d × Vec d)) :=
  ∫ z, dist z.1 z.2 ^ p ∂(π : Measure (Vec d × Vec d))

theorem objective_continuous (hK : IsCompact K) (hp : 0 < p)
    (hc : Continuous (fun z : Vec d × Vec d ↦ dist z.1 z.2)) (hn : ∀ x y, 0 ≤ dist x y) :
    ContinuousOn (objective dist p) (planCap K N) := by
  obtain ⟨f, he⟩ := bounded_cost_representative hK
    (c := fun z ↦ dist z.1 z.2 ^ p) (hc.rpow_const (fun _ ↦ Or.inr hp.le))
    (fun z ↦ Real.rpow_nonneg (hn z.1 z.2) _)
  exact (FiniteMeasure.continuous_integral_boundedContinuousFunction f).continuousOn.congr
    (fun π h ↦ he π h.2)

theorem minimum_transportCost (hK : IsCompact K) (hp : 0 < p)
    (hc : Continuous (fun z : Vec d × Vec d ↦ dist z.1 z.2)) (hn : ∀ x y, 0 ≤ dist x y)
    (hμ : ∀ᵐ x ∂μ, x ∈ K) (hν : ∀ᵐ x ∂ν, x ∈ K)
    (he : μ Set.univ = ν Set.univ) (hN : μ.real Set.univ ≤ N) :
    ∃ π ∈ planCap K N, (π : Measure (Vec d × Vec d)).fst = μ ∧
      (π : Measure (Vec d × Vec d)).snd = ν ∧ objective dist p π = transportCost p dist μ ν := by
  have hcompact : IsCompact (planCap K N) :=
    isCompact_setOfPred_finiteMeasure_le_of_isCompact N (hK.prod hK)
  let C := planCap K N ∩ endpointCodes ⁻¹' {(testCode μ, testCode ν)}
  have hC : IsCompact C := hcompact.inter_right (isClosed_singleton.preimage continuous_endpointCodes)
  have hmem {π : Measure (Vec d × Vec d)} (h₁ : π.fst = μ) (h₂ : π.snd = ν) :
      ∃ ξ ∈ C, (ξ : Measure (Vec d × Vec d)) = π := by
    obtain ⟨ξ, hm, rfl⟩ := finite_plan_of_marginals hK hμ hν hN h₁ h₂
    exact ⟨ξ, ⟨hm, Prod.ext (congrArg testCode h₁) (congrArg testCode h₂)⟩, rfl⟩
  obtain ⟨ρ, hs, hd⟩ := finite_prod_coupling_marginals μ ν he
  obtain ⟨ξ, hm, _⟩ := hmem hs hd
  obtain ⟨π, hπ, hmin⟩ := hC.exists_isMinOn ⟨ξ, hm⟩
    ((objective_continuous hK hp hc hn).mono Set.inter_subset_left)
  have heq : endpointCodes π = (testCode μ, testCode ν) := hπ.2
  have hfst : (π : Measure (Vec d × Vec d)).fst = μ :=
    testCode_injective (congrArg Prod.fst heq)
  have hsnd : (π : Measure (Vec d × Vec d)).snd = ν :=
    testCode_injective (congrArg Prod.snd heq)
  refine ⟨π, hπ.1, hfst, hsnd, le_antisymm ?_
    (transportCost_le_of_coupling p hn hfst hsnd)⟩
  unfold transportCost
  refine le_csInf ⟨_, ρ, hs, hd, rfl⟩ ?_
  rintro _ ⟨σ, h₁, h₂, rfl⟩
  obtain ⟨ψ, hψ, rfl⟩ := hmem h₁ h₂
  exact hmin hψ

end
end SharpTorus
