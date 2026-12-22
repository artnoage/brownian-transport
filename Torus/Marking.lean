module

public import Torus.Views
public import Torus.Conclusion
public import Torus.Compat

@[expose] public section

/-! Record the environment seen at each endpoint of an optimal plan. The
density on its volume marginal is random, including on the event of zero mass. -/

namespace SharpTorus
open MeasureTheory Filter OMA.S_arxiv_2307_10325
open scoped ENNReal
noncomputable section

variable {d : ℕ} {M : CellModel d} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  {μ : Ω → Measure (Vec d)} {S K : Set (Vec d)} {dist : Vec d → Vec d → ℝ}
  {p V r : ℝ} {f : Ω × Vec d → M.E × M.K}

def seenUniform (P : Measure Ω) (μ : Ω → Measure (Vec d)) (S : Set (Vec d))
    {U : Type} [MeasurableSpace U] (f : Ω × Vec d → U) (V : ℝ) :=
  edgeAverage P (fun ω ↦ (μ ω S / volume S) • volume.restrict S) f V

def seenTarget (P : Measure Ω) (μ : Ω → Measure (Vec d)) (S : Set (Vec d))
    {U : Type} [MeasurableSpace U] (f : Ω × Vec d → U) (V : ℝ) :=
  edgeAverage P (fun ω ↦ (μ ω).restrict S) f V

def Recorded (M : CellModel d) (p : ℝ) (σ δ : Measure (M.E × M.K)) (B : ℝ) : Prop :=
  ∃ θ : ProbabilityMeasure (M.E × M.K × Grid d × M.K),
    (θ : Measure (M.E × M.K × Grid d × M.K)).map origin = σ ∧ (θ : Measure (M.E × M.K × Grid d × M.K)).map (arrival M.τ) = δ ∧
    Integrable (edgeCost M.a p) (θ : Measure (M.E × M.K × Grid d × M.K)) ∧
    (∫ x, edgeCost M.a p x ∂(θ : Measure (M.E × M.K × Grid d × M.K))) ≤ B

theorem record_optimizer (hp : 0 < p) (hr : 0 < r)
    (hK : IsCompact K) (hs : MeasurableSet S) (hsub : S ⊆ K)
    (hc : Continuous (fun z : Vec d × Vec d ↦ dist z.1 z.2)) (hn : ∀ x y, 0 ≤ dist x y)
    (ho : OptimalSample p dist S μ P) (hfin : ∀ᵐ ω ∂P, μ ω S ≠ ∞)
    (hi : Integrable (fun ω ↦ uniformCost p dist S (μ ω)) P)
    (hv : 0 < V) (hV : (∫⁻ ω, μ ω S ∂P) = ENNReal.ofReal V)
    (hf : Measurable f) {tag : Ω × Vec d × Vec d → M.E × M.K × Grid d × M.K}
    (ht : Measurable tag)
    (hspec : ∀ ω x, x ∈ S → ∀ y, y ∈ S →
      origin (tag (ω,x,y)) = f (ω,y) ∧ arrival M.τ (tag (ω,x,y)) = f (ω,x) ∧
      edgeCost M.a p (tag (ω,x,y)) = r ^ p * dist x y ^ p) :
    Recorded M p (seenUniform P μ S f V) (seenTarget P μ S f V)
      (r ^ p * (∫ ω, uniformCost p dist S (μ ω) ∂P) / V) := by
  obtain ⟨π, hm, hπ⟩ := ho
  have he : ∀ᵐ ω ∂P, π ω Set.univ = μ ω S := by
    filter_upwards [hπ] with ω hw
    rw [← Measure.fst_univ, hw.1, Measure.restrict_apply_univ]
  have hπfin : ∀ᵐ ω ∂P, IsFiniteMeasure (π ω) := by
    filter_upwards [he, hfin] with ω hw hh using ⟨hw.trans_lt hh.lt_top⟩
  have hmem : ∀ᵐ ω ∂P, ∀ᵐ u ∂π ω, u.1 ∈ S ∧ u.2 ∈ S := by
    filter_upwards [hπ] with ω hw
    have hx : ∀ᵐ u ∂π ω, u.1 ∈ S :=
      (ae_map_iff measurable_fst.aemeasurable hs).mp (ae_mono hw.1.le (ae_restrict_mem hs))
    have hy : ∀ᵐ u ∂π ω, u.2 ∈ S :=
      (ae_map_iff measurable_snd.aemeasurable hs).mp (ae_mono hw.2.1.le
        (Measure.ae_smul_measure (ae_restrict_mem hs) _))
    exact hx.and hy
  refine ⟨⟨edgeAverage P π tag V, edgeAverage_probability hm hπfin ht hv
    ((lintegral_congr_ae he).trans hV)⟩, ?_, ?_, ?_⟩
  · exact edgeAverage_marginal hm hπfin ht measurable_snd hf measurable_origin
      (hπ.mono fun _ hw ↦ hw.2.1) (hmem.mono fun ω hw ↦ hw.mono fun _ h ↦
        (hspec ω _ h.1 _ h.2).1)
  · exact edgeAverage_marginal hm hπfin ht measurable_fst hf
      (continuous_arrival M.cont).measurable (hπ.mono fun _ hw ↦ hw.1)
      (hmem.mono fun ω hw ↦ hw.mono fun _ h ↦ (hspec ω _ h.1 _ h.2).2.1)
  obtain ⟨D,hD⟩ := (hK.prod hK).bddAbove_image hc.continuousOn
  have H := edgeAverage_integral hm hπfin ht hv
    (continuous_edgeCost M.locate hp).measurable (edgeCost_nonneg M.a p)
    (hi.const_mul (r ^ p)) (fun ω ↦ mul_nonneg (Real.rpow_nonneg hr.le p)
      (uniformCost_nonneg p hn S (μ ω)))
  have he' : ∀ᵐ ω ∂P, (∫⁻ x, ENNReal.ofReal (edgeCost M.a p (tag (ω,x))) ∂π ω) =
      ENNReal.ofReal (r ^ p * uniformCost p dist S (μ ω)) := by
    filter_upwards [hπfin, hmem, hπ] with ω hw hs' hπ'
    have hb : ∀ᵐ u ∂π ω, dist u.1 u.2 ≤ D :=
      hs'.mono fun u hu ↦ hD ⟨u, ⟨hsub hu.1, hsub hu.2⟩, rfl⟩
    have hi' := subplan_cost_integrable hn hp.le (hc.measurable.pow_const p) hb
    rw [← hπ'.2.2, ← integral_const_mul, ofReal_integral_eq_lintegral_ofReal
      (hi'.const_mul (r ^ p)) (.of_forall fun x ↦ mul_nonneg (Real.rpow_nonneg hr.le _)
        (Real.rpow_nonneg (hn _ _) _))]
    exact lintegral_congr_ae (hs'.mono fun _ h ↦ congrArg ENNReal.ofReal
      (hspec ω _ h.1 _ h.2).2.2)
  obtain ⟨hi', heq⟩ := H he'
  rw [integral_const_mul] at heq
  exact ⟨hi', heq.le⟩

end
end SharpTorus
