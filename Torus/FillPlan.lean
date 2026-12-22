module

public import Torus.InteriorWeight
public import Torus.Compat

@[expose] public section

/-! Add an optimal residual transport to a given subplan and charge only the
mass of the final deficit at the diameter rate. -/

namespace SharpTorus
open MeasureTheory ProbabilityTheory Filter OMA.S_arxiv_2307_10325
open scoped ENNReal NNReal Topology
noncomputable section

variable {d : ℕ} {r p : ℝ} {π : Measure (Vec d × Vec d)}
  {μ ν ξ ζ α β : Measure (Vec d)}

theorem component_le {X : Type*} [MeasurableSpace X] {m a b t : Measure X}
    (h : m + a + b = t) : m + b ≤ t ∧ b ≤ t ∧ a ≤ t := by
  rw [← h]
  refine ⟨?_,?_,?_⟩ <;> intro S <;> simp only [Measure.add_apply]
  · exact add_le_add_left le_self_add _
  · exact le_add_self
  · exact le_add_self.trans le_self_add

theorem fill_plan [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hr : 0 < r) (hp : 0 < p)
    (hμ : ∀ᵐ x ∂μ, x ∈ box 0 r) (hν : ∀ᵐ x ∂ν, x ∈ box 0 r)
    (hl : π.fst + ξ + α = μ) (hr' : π.snd + ζ + β = ν)
    (hξ : ξ Set.univ = ζ Set.univ) (hα : α Set.univ = β Set.univ)
    (hi : Integrable (fun z ↦ euclid z.1 z.2 ^ p) π) :
    μ Set.univ = ν Set.univ ∧
    transportCost p euclid μ ν ≤ (∫ z, euclid z.1 z.2 ^ p ∂π) +
      transportCost p euclid α β + (Real.sqrt d * r)^p * ξ.real Set.univ := by
  have he : μ Set.univ = ν Set.univ := by
    rw [← hl,← hr']
    simp only [Measure.add_apply,Measure.fst_univ,Measure.snd_univ,hξ,hα]
  refine ⟨he,?_⟩
  obtain ⟨hl',ha,_⟩ := component_le hl
  obtain ⟨hr'',hb,_⟩ := component_le hr'
  have : IsFiniteMeasure α := ⟨(ha _).trans_lt (measure_lt_top _ _)⟩
  have : IsFiniteMeasure β := ⟨(hb _).trans_lt (measure_lt_top _ _)⟩
  have : IsFiniteMeasure π := ⟨by
    rw [← Measure.fst_univ]
    exact (le_self_add.trans (hl' _)).trans_lt (measure_lt_top _ _)⟩
  have hK := isCompact_closedBox (0 : Vec d) r
  let N : ℝ≥0 := ⟨α.real Set.univ,ENNReal.toReal_nonneg⟩
  obtain ⟨σ,hσ,hf,hs,ho⟩ := minimum_transportCost (N := N) (μ := α) (ν := β)
    hK hp euclid_continuous_pair euclid_nonneg_pair
    ((hμ.filter_mono (ae_mono ha)).mono fun _ hx ↦ box_subset_closedBox _ _ hx)
    ((hν.filter_mono (ae_mono hb)).mono fun _ hx ↦ box_subset_closedBox _ _ hx) hα le_rfl
  let τ : Measure (Vec d × Vec d) := σ
  have ht : ∀ᵐ z ∂τ, z ∈ closedBox 0 r ×ˢ closedBox 0 r :=
    ae_iff.mpr ((σ.null_iff_toMeasure_null _).mp hσ.2)
  have ht' : Integrable (fun z ↦ euclid z.1 z.2 ^ p) τ :=
    integrable_euclid_pow_of_compact_support hK hp.le ht
  have ht'' : (∫ z, euclid z.1 z.2 ^ p ∂τ) = transportCost p euclid α β := by
    simpa [objective,τ] using ho
  have hf' : τ.fst = α := hf
  have hs' : τ.snd = β := hs
  have h1 : (π + τ).fst ≤ μ := by rw [Measure.fst_add,hf']; exact hl'
  have h2 : (π + τ).snd ≤ ν := by rw [Measure.snd_add,hs']; exact hr''
  have hs1 : μ Set.univ - (π + τ) Set.univ = ξ Set.univ := by
    have hu : μ = ξ + (π + τ).fst := by rw [Measure.fst_add,hf',← hl]; ac_rfl
    rw [hu,Measure.add_apply,Measure.fst_univ,ENNReal.add_sub_cancel_right
      (measure_ne_top _ _)]
  refine (transportCost_le_subplan he h1 h2 euclid_nonneg_pair hp.le
    (euclid_pow_measurable hp.le) (box_measurable 0 r) hμ hν (box_diameter _ hr.le)).trans_eq ?_
  rw [integral_add_measure hi ht',ht'',hs1]
  rfl

end
end SharpTorus
