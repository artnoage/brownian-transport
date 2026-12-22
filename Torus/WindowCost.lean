module

public import Torus.BallWindowLaw
public import Torus.MeshTransport
public import Torus.Compat

@[expose] public section

/-! Expectations of continuous observables of at most linear growth. -/

namespace SharpTorus
open MeasureTheory ProbabilityTheory Filter OMA.S_arxiv_2307_10325
open scoped ENNReal NNReal Topology
noncomputable section

variable {d n m : ℕ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  {W : Motion d Ω} {Y : ℕ → Ω → Vec d}
  {F : Fin m → Vec d → ℝ≥0∞} {a : Vec d} {Q : ProbabilityMeasure (Fin m → ℝ)}

theorem ball_absMass_sq (hd : 3 ≤ d) (hn : 0 < n)
    (hS : BrownianSample P W Y (ballInitial d)) (h : WindowTests F)
    (hs : TestsInside F n a) :
    Integrable (fun ω ↦ absMass (ballVector W Y F n a ω) ^ 2) P ∧
    (∫ ω, absMass (ballVector W Y F n a ω) ^ 2 ∂P) =
      (Nat.factorial 2 : ℝ) * finiteChain (realChain (testSum F 1)) (n : ℝ)⁻¹ n 2 := by
  have he (ω : Ω) : absMass (ballVector W Y F n a ω) =
      natLinComb 1 (ballVector W Y F n a ω) := by
    simp only [absMass, natLinComb, Pi.one_apply, Nat.cast_one, one_mul]
    exact Finset.sum_congr rfl fun i _ ↦ abs_of_nonneg ENNReal.toReal_nonneg
  simp_rw [he]
  have hv := (h.sum 1).translated a
  obtain ⟨hi,hval⟩ := scaledBallTest_moment hd hn hS hv.1 (hs.sum 1) (hv.finite hd) 2
  have ha := ballVector_projection hd hn hS h hs 1
  have heq : (fun ω ↦ natLinComb 1 (ballVector W Y F n a ω) ^ 2) =ᵐ[P]
      (fun ω ↦ scaledBallTest W Y n (fun x ↦ testSum F 1 (a+x)) ω ^ 2) := by
    filter_upwards [ha] with ω hw
    exact congrArg (· ^ 2) hw
  have ht : realChain (fun x ↦ testSum F 1 (a+x)) = realChain (testSum F 1) := by
    funext j
    rw [realChain, realChain, freeChain_translate]
  rw [ht] at hval
  exact ⟨hi.congr heq.symm,(integral_congr_ae heq).trans hval⟩

theorem ball_window_cost (hd : 3 ≤ d)
    (hS : BrownianSample P W Y (ballInitial d)) (h : WindowTests F)
    {N : ℕ → ℕ} (ht : Tendsto N atTop atTop) (hn : ∀ t, 0 < N t)
    {u : ℕ → Vec d} (hs : ∀ t, TestsInside F (N t) (u t))
    (hQ : IsWindowLimit F Q) {G : (Fin m → ℝ) → ℝ} (hg : Continuous G)
    {C : ℝ} (hc : 0 < C) (hb : ∀ x, |G x| ≤ C * (1 + absMass x)) :
    Tendsto (fun t ↦ ∫ ω, G (ballVector W Y F (N t) (u t) ω) ∂P)
      atTop (𝓝 (∫ x, G x ∂(Q : Measure (Fin m → ℝ)))) := by
  have : IsProbabilityMeasure P := brownianSample_isProbabilityMeasure hS
  obtain ⟨R,hR,hl⟩ := ball_window_law hd hS h ht hn hs
  rw [hR.unique hQ hd h] at hl
  have hm (t : ℕ) := aemeasurable_ballVector hS h (N t) (u t)
  let X (t : ℕ) := (hm t).mk (ballVector W Y F (N t) (u t))
  have hx (t : ℕ) : ballVector W Y F (N t) (u t) =ᵐ[P] X t := (hm t).ae_eq_mk
  have hmap (t : ℕ) : (ballWindowLaw hS h (N t) (u t) : Measure (Fin m → ℝ)) = P.map (X t) :=
    Measure.map_congr (hx t)
  obtain ⟨K,hK⟩ := ((tendsto_finiteChain (realChain (testSum F 1)) 2).comp ht).bddAbove_range
  have h2 (t : ℕ) : Integrable (fun ω ↦ absMass (X t ω) ^ 2) P ∧
      (∫ ω, absMass (X t ω) ^ 2 ∂P) ≤ max K 0 := by
    have he : (fun ω ↦ absMass (ballVector W Y F (N t) (u t) ω) ^ 2) =ᵐ[P]
        fun ω ↦ absMass (X t ω) ^ 2 := by
      filter_upwards [hx t] with ω hw
      rw [hw]
    obtain ⟨hi,hval⟩ := ball_absMass_sq hd (hn t) hS h (hs t)
    refine ⟨hi.congr he, ?_⟩
    rw [← integral_congr_ae he, hval]
    exact le_trans (hK (Set.mem_range_self t)) (le_max_left _ _)
  have hc' := tendsto_integral_of_weak_mass (fun t ↦ (hm t).measurable_mk) hmap hl
    (le_max_right K 0) h2 hg hc hb
  apply hc'.congr' (Eventually.of_forall fun t ↦ integral_congr_ae ?_)
  filter_upwards [hx t] with ω hw
  exact congrArg G hw.symm

end
end SharpTorus
