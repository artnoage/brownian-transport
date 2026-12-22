module

public import Torus.IndependentChain
public import Torus.OccupationPower
public import Torus.Compat

@[expose] public section

/-! Exact moments for the ball in the original BrownianSample formulation.
The positive integer n fixes both the number of paths and the scaling. -/

namespace SharpTorus
open MeasureTheory ProbabilityTheory Filter OMA.S_arxiv_2307_10325
open scoped ENNReal NNReal Topology
noncomputable section

variable {d n : ℕ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  {W : Motion d Ω} {Y : ℕ → Ω → Vec d} {V : Vec d → ℝ≥0∞}

def scaledPathTest (W : Motion d Ω) (Y : ℕ → Ω → Vec d) (n : ℕ)
    (V : Vec d → ℝ≥0∞) (i : ℕ) (ω : Ω) : ℝ≥0∞ :=
  ∫⁻ y, scaleTest (ballLength d n) V y ∂Measure.map (path W Y i ω) (volume.restrict (Set.Ici (0 : ℝ)))

def scaledBallTest (W : Motion d Ω) (Y : ℕ → Ω → Vec d) (n : ℕ)
    (V : Vec d → ℝ≥0∞) (ω : Ω) : ℝ :=
  (∫⁻ x, V x ∂blowUp (ballLength d n) (ballOccupation W Y n ω)).toReal

theorem aemeasurable_scaledPathTest (hS : BrownianSample P W Y (ballInitial d))
    (hv : Measurable V) (n i : ℕ) :
    AEMeasurable (scaledPathTest W Y n V i) P :=
  (Measure.measurable_lintegral (measurable_scaleTest hv _)).comp_aemeasurable
    (brownianSample_aemeasurable_singleOccupation hS i)

theorem scaledPathTest_moment (hd : 3 ≤ d) (hn : 0 < n)
    (hS : BrownianSample P W Y (ballInitial d)) (hv : Measurable V)
    (hs : ∀ x ∉ openBallAt d (ballLength d n), V x = 0)
    (hf : ∀ k, freeChain V k ≠ ∞) (i k : ℕ) :
    (∫⁻ ω, (scaledPathTest W Y n V i ω)^(k+1) ∂P) ≠ ∞ ∧
    Integrable (fun ω ↦ (scaledPathTest W Y n V i ω).toReal ^ (k+1)) P ∧
      (∫ ω, (scaledPathTest W Y n V i ω).toReal ^ (k+1) ∂P) =
        ((k+1).factorial : ℝ) * ((n : ℝ)⁻¹ * realChain V k) := by
  have he : (∫⁻ ω, (scaledPathTest W Y n V i ω)^(k+1) ∂P) =
      ((k+1).factorial : ℝ≥0∞) * ((n : ℝ≥0∞)⁻¹ * freeChain V k) := by
    unfold scaledPathTest
    rw [singleOccupation_moment hS i (measurable_scaleTest hv _), scaled_chain_entrance hd hn hv hs]
  have hfin : (∫⁻ ω, (scaledPathTest W Y n V i ω)^(k+1) ∂P) ≠ ∞ := by
    rw [he]
    exact ENNReal.mul_ne_top (by simp) (ENNReal.mul_ne_top
      (ENNReal.inv_ne_top.mpr (by exact_mod_cast hn.ne')) (hf k))
  have hm := (aemeasurable_scaledPathTest hS hv n i).pow_const (k+1)
  refine ⟨hfin, ?_, ?_⟩
  · simpa only [ENNReal.toReal_pow] using integrable_toReal_of_lintegral_ne_top hm hfin
  · simp_rw [← ENNReal.toReal_pow]
    rw [integral_toReal hm (ae_lt_top' hm hfin), he]
    simp only [realChain, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast]

theorem scaledBallTest_moment (hd : 3 ≤ d) (hn : 0 < n)
    (hS : BrownianSample P W Y (ballInitial d)) (hv : Measurable V)
    (hs : ∀ x ∉ openBallAt d (ballLength d n), V x = 0)
    (hf : ∀ k, freeChain V k ≠ ∞) (k : ℕ) :
    Integrable (fun ω ↦ scaledBallTest W Y n V ω ^ k) P ∧
      (∫ ω, scaledBallTest W Y n V ω ^ k ∂P) =
        (k.factorial : ℝ) * finiteChain (realChain V) (n : ℝ)⁻¹ n k := by
  have : IsProbabilityMeasure P := brownianSample_isProbabilityMeasure hS
  let X (i : ℕ) (ω : Ω) := (scaledPathTest W Y n V i ω).toReal
  have hi : iIndepFun X P :=
    (brownianSample_iIndepFun_singleOccupation hS).comp
      (fun _ ν ↦ (∫⁻ y, scaleTest (ballLength d n) V y ∂ν).toReal)
      (fun _ ↦ ENNReal.measurable_toReal.comp
        (Measure.measurable_lintegral (measurable_scaleTest hv _)))
  have hm : ∀ i, AEMeasurable (X i) P := fun i ↦
    (aemeasurable_scaledPathTest hS hv n i).ennreal_toReal
  have hh := scaledPathTest_moment hd hn hS hv hs hf
  have H := independent_chain_moment hi hm (fun i j ↦ (hh i j).2) n k
  have hf' (i : ℕ) : ∀ᵐ ω ∂P, scaledPathTest W Y n V i ω < ∞ := by
    refine ae_lt_top' (aemeasurable_scaledPathTest hS hv n i) ?_
    simpa only [zero_add, pow_one] using (hh i 0).1
  have he : (fun ω ↦ ((∑ i ∈ Finset.range n, X i) ω)^k) =ᵐ[P]
      (fun ω ↦ scaledBallTest W Y n V ω ^ k) := by
    filter_upwards [ae_all_iff.mpr hf'] with ω hω
    unfold scaledPathTest at hω
    rw [scaledBallTest, lintegral_blowUp_scaleTest hv, ballOccupation,
      lintegral_finsetSum_measure, ENNReal.toReal_sum (fun i _ ↦ (hω i).ne), Finset.sum_apply]
    rfl
  exact ⟨H.1.congr he, (integral_congr_ae he.symm).trans H.2⟩

theorem scaledBallTest_tendsto (hd : 3 ≤ d) (hS : BrownianSample P W Y (ballInitial d))
    (hv : Measurable V) (hf : ∀ j, freeChain V j ≠ ∞)
    (a : ℕ → Vec d) (hs : ∀ᶠ n in atTop, ∀ x ∉ openBallAt d (ballLength d n), V (a n + x) = 0)
    (k : ℕ) :
    Tendsto (fun n ↦ ∫ ω, scaledBallTest W Y n (fun x ↦ V (a n + x)) ω ^ k ∂P)
      atTop (𝓝 (chainMoment (realChain V) k)) := by
  apply (tendsto_finiteChain (realChain V) k).congr'
  filter_upwards [hs, eventually_gt_atTop 0] with n hn hn'
  have hv' : Measurable (fun x ↦ V (a n + x)) := hv.comp (measurable_const.add measurable_id)
  have hh (j : ℕ) : freeChain (fun x ↦ V (a n + x)) j ≠ ∞ := by
    rw [freeChain_translate]
    exact hf j
  have he : realChain (fun x ↦ V (a n + x)) = realChain V := by
    funext j
    rw [realChain,realChain,freeChain_translate]
  rw [(scaledBallTest_moment hd hn' hS hv' hn hh k).2, he]

end
end SharpTorus
