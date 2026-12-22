module

public import Torus.Intensity
public import Torus.Compat

@[expose] public section

/-! No subsequential compactness assumption in the finite models. It is enough
to check the two marked endpoint laws and an upper bound on the edge cost.
The multiplicative error accommodates a mesh size tending to one. -/

namespace SharpTorus
open MeasureTheory ProbabilityTheory Filter OMA.S_arxiv_2307_10325
open scoped ENNReal Topology

variable {ι : Type*} {d : ℕ} {M : CellModel d} {p : ℝ} {f g : ι → ℝ} {l : Filter ι}

def EdgeEstimates (M : CellModel d) (p : ℝ) (l : Filter ι) (f : ι → ℝ) : Prop :=
  ∃ (θ : ι → ProbabilityMeasure (M.E × M.K × Grid d × M.K))
    (σ δ : ProbabilityMeasure (M.E × M.K)) (α ε : ι → ℝ),
    (σ : Measure (M.E × M.K)) = M.P.prod M.u ∧
    (δ : Measure (M.E × M.K)) = M.P ⊗ₘ M.ν ∧
    Tendsto (fun i ↦ (θ i).map origin) l (𝓝 σ) ∧
    Tendsto (fun i ↦ (θ i).map (arrival M.τ))
      l (𝓝 δ) ∧ Tendsto α l (𝓝 1) ∧ Tendsto ε l (𝓝 0) ∧
    ∀ᶠ i in l, 0 ≤ α i ∧ Integrable (edgeCost M.a p) (θ i : Measure (M.E × M.K × Grid d × M.K)) ∧
      (∫ x, edgeCost M.a p x ∂(θ i : Measure (M.E × M.K × Grid d × M.K))) ≤ α i * f i + ε i

structure WindowEstimates (M : CellModel d) (p : ℝ) (l : Filter ι) (f : ι → ℝ) : Prop where
  levels : TowerUpper d p (M.profile p) l (root p ∘ f)
  edges : EdgeEstimates M p l f

theorem WindowEstimates.congr (h : WindowEstimates M p l f) (he : f =ᶠ[l] g) :
    WindowEstimates M p l g := by
  obtain ⟨hl, θ, σ, δ, α, ε, hσ, hδ, hs, hd, ha, he', hθ⟩ := h
  refine ⟨?_, θ, σ, δ, α, ε, hσ, hδ, hs, hd, ha, he', ?_⟩
  · intro r hr
    obtain ⟨A, hA, ht⟩ := hl r hr
    refine ⟨A, hA, ?_⟩
    filter_upwards [ht] with x hx
    obtain ⟨D, hD⟩ := hx
    refine ⟨D, ?_⟩
    filter_upwards [hD, he] with i hi hi'
    simpa only [Function.comp_apply, hi'] using hi
  · filter_upwards [hθ, he] with i hi hi'
    rwa [← hi']

variable [Preorder ι] [IsCountablyGenerated (atTop : Filter ι)] [NeBot (atTop : Filter ι)]

theorem WindowEstimates.finite_model (h : WindowEstimates M p atTop f)
    (hf : ∀ᶠ i in atTop, 0 ≤ f i) : FiniteModel M p atTop f := by
  obtain ⟨hl, θ, σ, δ, α, ε, hσ, hδ, hs, hd, ha, he, hθ⟩ := h
  refine ⟨hl, ?_⟩
  intro b hb
  have hb' : 0 ≤ b := by
    by_contra! hneg
    obtain ⟨i, hi, hfi⟩ := ((hb 0 hneg).and_eventually hf).exists
    exact hi.not_ge (Real.rpow_nonneg hfi _)
  let r (n : ℕ) := b + 1 / ((n : ℝ) + 1)
  have hr (n) : b < r n := lt_add_of_pos_right _ (by positivity)
  have ht : Tendsto r atTop (𝓝 b) := by
    simpa only [add_zero] using tendsto_one_div_add_atTop_nhds_zero_nat.const_add b
  obtain ⟨x, hx⟩ := exists_seq_tendsto (atTop : Filter ι)
  have H (n : ℕ) : ∃ i, root p (f i) < r n ∧ x n ≤ i ∧ 0 ≤ f i ∧
      0 ≤ α i ∧ Integrable (edgeCost M.a p) (θ i : Measure (M.E × M.K × Grid d × M.K)) ∧
      (∫ y, edgeCost M.a p y ∂(θ i : Measure (M.E × M.K × Grid d × M.K))) ≤ α i * f i + ε i :=
    ((hb (r n) (hr n)).and_eventually ((eventually_ge_atTop (x n)).and (hf.and hθ))).exists
  choose i hi using H
  have hlim : Tendsto i atTop atTop := tendsto_atTop_mono (fun n ↦ (hi n).2.1) hx
  let B (n : ℕ) := α (i n) * r n ^ max 1 p + ε (i n)
  have hq : 0 < max 1 p := lt_max_of_lt_left zero_lt_one
  have hB : Tendsto B atTop (𝓝 (b ^ max 1 p)) := by
    simpa only [one_mul, add_zero, Function.comp_def] using
      ((ha.comp hlim).mul (ht.rpow_const (p := max 1 p) (.inr hq.le))).add (he.comp hlim)
  refine ⟨hb', θ ∘ i, σ, δ, B, hσ, hδ, hs.comp hlim, hd.comp hlim, hB, ?_, ?_⟩
  · exact fun n ↦ (hi n).2.2.2.2.1
  · intro n
    obtain ⟨hroot, _, hn, hα, _, hcost⟩ := hi n
    exact hcost.trans (add_le_add_left (mul_le_mul_of_nonneg_left
      ((Real.rpow_inv_le_iff_of_pos hn (hb'.trans (hr n).le) hq).mp hroot.le) hα) _)

end SharpTorus
