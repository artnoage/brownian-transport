module

public import Torus.WindowTests
public import Torus.Compat

@[expose] public section

/-! A joint limiting law for finite lists of admissible tests on the
scaled ball. Uniqueness concerns the moment problem itself, so the limit
is independent of the sample, subsequence, and admissible translations. -/

namespace SharpTorus
open MeasureTheory ProbabilityTheory Filter OMA.S_arxiv_2307_10325
open scoped ENNReal NNReal Topology
noncomputable section

variable {d n m : ℕ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  {W : Motion d Ω} {Y : ℕ → Ω → Vec d}
  {F : Fin m → Vec d → ℝ≥0∞} {a : Vec d}

def windowMoment (F : Fin m → Vec d → ℝ≥0∞) (c : Fin m → ℕ) :=
  chainMoment (realChain (testSum F c))

def IsWindowLimit (F : Fin m → Vec d → ℝ≥0∞) (Q : ProbabilityMeasure (Fin m → ℝ)) : Prop :=
  (∀ᵐ x ∂(Q : Measure (Fin m → ℝ)), ∀ i, 0 ≤ x i) ∧
    ∀ c k, Integrable (fun x ↦ natLinComb c x ^ k) (Q : Measure (Fin m → ℝ)) ∧
      (∫ x, natLinComb c x ^ k ∂(Q : Measure (Fin m → ℝ))) = windowMoment F c k

theorem IsWindowLimit.unique {Q R : ProbabilityMeasure (Fin m → ℝ)}
    (hQ : IsWindowLimit F Q) (hR : IsWindowLimit F R) (hd : 3 ≤ d) (h : WindowTests F) : Q = R := by
  apply ProbabilityMeasure.toMeasure_injective
  refine measure_eq_of_factorial_moments hQ.1 hR.1 fun c ↦ ?_
  obtain ⟨C,hC,hb⟩ := (h.sum c).factorial hd
  refine ⟨C,hC,fun k ↦ ⟨(hQ.2 c k).1,(hR.2 c k).1,
    (hQ.2 c k).2.trans (hR.2 c k).2.symm, ?_⟩⟩
  rw [(hQ.2 c k).2]
  exact hb k

def ballWindowLaw (hS : BrownianSample P W Y (ballInitial d))
    (h : WindowTests F) (n : ℕ) (a : Vec d) : ProbabilityMeasure (Fin m → ℝ) :=
  have : IsProbabilityMeasure P := brownianSample_isProbabilityMeasure hS
  ⟨P.map (ballVector W Y F n a), SharpTorus.isProbabilityMeasure_map (aemeasurable_ballVector hS h n a)⟩

theorem ballWindowLaw_nonneg (hS : BrownianSample P W Y (ballInitial d))
    (h : WindowTests F) (n : ℕ) (a : Vec d) :
    ∀ᵐ x ∂(ballWindowLaw hS h n a : Measure (Fin m → ℝ)), ∀ i, 0 ≤ x i := by
  have he : MeasurableSet {x : Fin m → ℝ | ∀ i, 0 ≤ x i} := by
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i ↦ measurableSet_le measurable_const (measurable_pi_apply i)
  apply (ae_map_iff (aemeasurable_ballVector hS h n a) he).mpr
  exact ae_of_all _ fun ω _ ↦ ENNReal.toReal_nonneg

theorem ballWindowLaw_moment (hd : 3 ≤ d) (hn : 0 < n)
    (hS : BrownianSample P W Y (ballInitial d)) (h : WindowTests F)
    (hs : TestsInside F n a) (c : Fin m → ℕ) (k : ℕ) :
    Integrable (fun x ↦ natLinComb c x ^ k) (ballWindowLaw hS h n a : Measure (Fin m → ℝ)) ∧
    (∫ x, natLinComb c x ^ k ∂(ballWindowLaw hS h n a : Measure (Fin m → ℝ))) =
      (k.factorial : ℝ) * finiteChain (realChain (testSum F c)) (n : ℝ)⁻¹ n k := by
  have hm := aemeasurable_ballVector hS h n a
  have hg := ((continuous_natLinComb c).pow k).aestronglyMeasurable
    (μ := P.map (ballVector W Y F n a))
  have he : ((fun x ↦ natLinComb c x ^ k) ∘ ballVector W Y F n a) =ᵐ[P]
      (fun ω ↦ scaledBallTest W Y n (fun x ↦ testSum F c (a+x)) ω ^ k) := by
    filter_upwards [ballVector_projection hd hn hS h hs c] with ω hw
    exact congrArg (· ^ k) hw
  have hv := (h.sum c).translated a
  obtain ⟨hi,hval⟩ := scaledBallTest_moment hd hn hS hv.1 (hs.sum c) (hv.finite hd) k
  refine ⟨(integrable_map_measure hg hm).mpr (hi.congr he.symm), ?_⟩
  have ht : realChain (fun x ↦ testSum F c (a+x)) = realChain (testSum F c) := by
    funext j
    rw [realChain, realChain, freeChain_translate]
  rw [ht] at hval
  exact (integral_map hm hg).trans ((integral_congr_ae he).trans hval)

theorem ball_window_law (hd : 3 ≤ d)
    (hS : BrownianSample P W Y (ballInitial d)) (h : WindowTests F)
    {N : ℕ → ℕ} (ht : Tendsto N atTop atTop) (hn : ∀ t, 0 < N t)
    {u : ℕ → Vec d} (hs : ∀ t, TestsInside F (N t) (u t)) :
    ∃ Q : ProbabilityMeasure (Fin m → ℝ), IsWindowLimit F Q ∧
      Tendsto (fun t ↦ ballWindowLaw hS h (N t) (u t)) atTop (𝓝 Q) := by
  have hh (c : Fin m → ℕ) (k : ℕ) (t : ℕ) :=
    ballWindowLaw_moment hd (hn t) hS h (hs t) c k
  obtain ⟨Q,⟨hQ,h0,hM⟩,_⟩ := tendsto_of_factorial_moments
    (fun t ↦ ballWindowLaw hS h (N t) (u t)) (fun t ↦ ballWindowLaw_nonneg hS h _ _)
    (windowMoment F) (fun c ↦ (h.sum c).factorial hd)
    (fun c k ↦ ⟨fun t ↦ (hh c k t).1,
      ((tendsto_finiteChain (realChain (testSum F c)) k).comp ht).congr'
        (Eventually.of_forall fun t ↦ (hh c k t).2.symm)⟩)
  exact ⟨Q,⟨h0,hM⟩,hQ⟩

end
end SharpTorus
