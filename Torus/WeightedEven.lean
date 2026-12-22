module

public import Torus.WeightConvergence
public import Torus.Compat

@[expose] public section

/-! Passing a uniform centered moment estimate through the mesh limit.
Only bounded weights continuous before restriction to the box are used. -/

namespace SharpTorus
open Finset MeasureTheory ProbabilityTheory Filter OMA.S_arxiv_2307_10325
open scoped ENNReal NNReal Topology
noncomputable section

theorem integral_even_of_ae_tendsto {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f : ℕ → X → ℝ} {g : X → ℝ} {C : ℝ} (k : ℕ)
    (hi : ∀ n, Integrable (fun x ↦ f n x ^ (2*k)) μ ∧ (∫ x, f n x ^ (2*k) ∂μ) ≤ C)
    (ht : ∀ᵐ x ∂μ, Tendsto (fun n ↦ f n x) atTop (𝓝 (g x))) :
    Integrable (fun x ↦ g x ^ (2*k)) μ ∧ (∫ x, g x ^ (2*k) ∂μ) ≤ C := by
  let F (n : ℕ) (x : X) := ENNReal.ofReal (f n x ^ (2*k))
  have hg (a : X → ℝ) : 0 ≤ᵐ[μ] (fun x ↦ a x ^ (2*k)) := ae_of_all _ fun x ↦ by
    change 0 ≤ a x ^ (2*k)
    rw [pow_mul]
    exact pow_nonneg (sq_nonneg _) _
  have hm (n : ℕ) : AEMeasurable (F n) μ := (hi n).1.aemeasurable.ennreal_ofReal
  have he : (fun x ↦ liminf (fun n ↦ F n x) atTop) =ᵐ[μ]
      fun x ↦ ENNReal.ofReal (g x ^ (2*k)) := by
    filter_upwards [ht] with x hx
    exact (ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hx.pow (2*k))).liminf_eq
  have hb : (∫⁻ x, ENNReal.ofReal (g x ^ (2*k)) ∂μ) ≤ ENNReal.ofReal C := by
    rw [← lintegral_congr_ae he]
    refine (lintegral_liminf_le' hm).trans (liminf_le_of_le (by isBoundedDefault) ?_)
    intro b h
    obtain ⟨n,hn⟩ := h.exists
    refine hn.trans ?_
    unfold F
    rw [← ofReal_integral_eq_lintegral_ofReal (hi n).1 (hg _)]
    exact ENNReal.ofReal_le_ofReal (hi n).2
  have hi' : Integrable (fun x ↦ g x ^ (2*k)) μ := by
    refine ⟨(aemeasurable_of_tendsto_metrizable_ae' (fun n ↦ (hi n).1.aemeasurable)
      (ht.mono fun _ hx ↦ hx.pow (2*k))).aestronglyMeasurable,?_⟩
    exact (hasFiniteIntegral_iff_ofReal (hg _)).mpr (hb.trans_lt ENNReal.ofReal_lt_top)
  rw [← ofReal_integral_eq_lintegral_ofReal hi' (hg _)] at hb
  have hc : 0 ≤ C := (integral_nonneg_of_ae (hg _)).trans (hi 0).2
  exact ⟨hi',(ENNReal.ofReal_le_ofReal_iff hc).mp hb⟩

variable {d : ℕ} {R : ProbabilityMeasure (CellSpace d)} {r s : ℝ} {v : Vec d}
  {w : Vec d → ℝ}

theorem tendsto_siteTest (D : ∀ n : ℕ, BoxMesh d r (meshSize n))
    (hS : box v s ⊆ box 0 r) (hc : Continuous w)
    (hw : ∀ x ∈ box v s, w x ∈ Set.Icc (0 : ℝ) 1) {μ : Measure (Vec d)}
    (hf : μ (box v s) ≠ ∞) (hz : μ (frontier (box v s)) = 0) :
    Tendsto (fun n ↦ siteTest μ (roundedWeight (D n) (box v s) w n)) atTop
      (𝓝 (siteTest μ (boxWeight (box v s) w))) := by
  have hb : ∀ x, boxWeight (box v s) w x ≤ (box v s).indicator 1 x := by
    intro x
    by_cases h : x ∈ box v s
    · rw [boxWeight,Set.indicator_of_mem h,Set.indicator_of_mem h,Pi.one_apply]
      exact ENNReal.ofReal_le_one.mpr (hw x h).2
    · simp [boxWeight,h]
  have hi : (∫⁻ x, (box v s).indicator 1 x ∂μ) ≠ ∞ := by
    rw [lintegral_indicator_one (box_measurable _ _)]
    exact hf
  have hout : ∀ᵐ x ∂μ, x ∉ frontier (box v s) := by
    rw [ae_iff]
    simpa using hz
  have ht := tendsto_lintegral_of_dominated_convergence ((box v s).indicator (1 : Vec d → ℝ≥0∞))
    (F := fun n ↦ roundedWeight (D n) (box v s) w n) (f := boxWeight (box v s) w)
    (fun n ↦ measurable_meshWeight _ _ _) (fun n ↦ ae_of_all _ (roundedWeight_le _ n hw))
    hi (hout.mono fun _ hx ↦ tendsto_roundedWeight D hS hc hw hx)
  exact (ENNReal.tendsto_toReal (ne_top_of_le_ne_top hi (lintegral_mono hb))).comp ht

theorem CommonField.weighted_even (u : CommonField R) (hd : 3 ≤ d) (hr : 0 < r)
    (hs : 1 ≤ s) (hS : box v s ⊆ box 0 r) (hc : Continuous w)
    (hw : ∀ x ∈ box v s, w x ∈ Set.Icc (0 : ℝ) 1) :
    FieldEven R s (boxWeight (box v s) w) := by
  choose D hD using fun n ↦ exists_box_mesh_boxes d hr (meshSize_pos n)
  have he (n : ℕ) : FieldEven R s (roundedWeight (D n) (box v s) w n) :=
    u.mesh_even hd hr _ (hD n) _ _ hs (roundedWeight_le _ n hw)
  have ht := tendsto_siteTest D hS hc hw (box_volume_finite _ _) (box_frontier_zero v s)
  have hz : ∀ᵐ z ∂fieldProb R, fieldMeasure d z (frontier (box v s)) = 0 := by
    have hm := measurable_assembled_apply (isClosed_frontier (s := box v s)).measurableSet
    exact (lintegral_eq_zero_iff hm).mp
      (((u.assembled_intensity hd).2 _ isClosed_frontier.measurableSet).trans (box_frontier_zero v s))
  intro k
  refine integral_even_of_ae_tendsto k (f := fun n z ↦ siteTest (fieldMeasure d z)
    (roundedWeight (D n) (box v s) w n) - siteTest volume (roundedWeight (D n) (box v s) w n))
    (fun n ↦ he n k) ?_
  filter_upwards [hz,u.finite_on_box hd v s] with z h1 h2
  exact (tendsto_siteTest D hS hc hw h2 h1).sub ht

end
end SharpTorus
