module

public import Torus.CommonIntensity
public import Torus.Compat

@[expose] public section

/-! A common positive limit at fixed parameters. The two samples in this
formulation may live on different probability spaces. -/

namespace SharpTorus
open MeasureTheory ProbabilityTheory Filter OMA.S_arxiv_2307_10325 OMA.R_arxiv_2307_10325_R1
open scoped ENNReal Topology
noncomputable section

variable {d : ℕ} {p : ℝ} {Ω Ξ : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ]
  {P : Measure Ω} {W : Motion d Ω} {Y : ℕ → Ω → Vec d}
  {U : Measure Ξ} {V : Motion d Ξ} {X : ℕ → Ξ → Vec d}
  {R : ProbabilityMeasure (CellSpace d)}

def CommonLimitAt (d : ℕ) (p : ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧
    (∀ {A : Type} [MeasurableSpace A] {L : Measure A} {B : Motion d A} {Z : ℕ → A → Vec d},
      BrownianSample L B Z (ballInitial d) → Tendsto (ballSeq p L B Z) atTop (𝓝 c)) ∧
    (∀ {A : Type} [MeasurableSpace A] {L : Measure A} {B : Motion d A} {Z : ℕ → A → Vec d},
      BrownianSample L B Z (phase d) → Tendsto (torusSeq p L B Z) atTop (𝓝 c))

theorem common_limit_of_one_pair (hd : 3 ≤ d) (hp : 0 < p)
    (hs : BrownianSample P W Y (ballInitial d)) (ht : BrownianSample U V X (phase d))
    {c : ℝ} (hc : 0 < c) (hb : Tendsto (ballSeq p P W Y) atTop (𝓝 c))
    (hq : Tendsto (torusSeq p U V X) atTop (𝓝 c)) : CommonLimitAt d p := by
  refine ⟨c,hc,?_,?_⟩
  · intro A _ L B Z h
    rw [ball_cost_sequence_unique hp hd h hs]
    exact hb
  · intro A _ L B Z h
    rw [torus_cost_sequence_unique hp h ht]
    exact hq

theorem CommonField.limit_of_transport_estimates (u : CommonField R)
    (hd : Allowed d p) (hp : 0 < p)
    (hs : BrownianSample P W Y (ballInitial d)) (ht : BrownianSample U V X (phase d))
    (hb : BallObservations u.model P W Y) (hc : u.model.Correction p)
    (hB : TowerUpper d p (u.model.profile p) atTop (root p ∘ ballPerVolume p P W Y))
    (hT : TowerUpper d p (u.model.profile p) atTop (root p ∘ torusPerVolume p U V X)) :
    CommonLimitAt d p := by
  have := brownianSample_isProbabilityMeasure ht
  have B := finite_ball_of_windows hd hs (M := u.model) ⟨hB,hb.edges hd.dim hp hs⟩
  have T := finite_torus_of_windows hd ht (M := u.model)
    ⟨hT,(u.torus_observations hd.dim ht).edges hd.dim hp ht⟩
  exact common_limit_of_one_pair hd.dim hp hs ht (Real.rpow_pos_of_pos (B.bounds hp hd hc).pos _)
    (B.converges hp hd hc (.of_forall (ballSeq_nonneg hd P W Y)))
    (T.converges hp hd hc ((eventually_ge_atTop (0 : ℝ)).mono (torusSeq_nonneg p U V X)))

theorem CommonLimitAt.upper (hc : CommonLimitAt d p)
    (hs : BrownianSample P W Y (ballInitial d)) (ht : BrownianSample U V X (phase d))
    {a b : ℝ} (hab : a < b) (ha : ∀ᶠ n in atTop, ballSeq p P W Y n < a) :
    ∀ᶠ T in atTop, torusSeq p U V X T < b := by
  obtain ⟨c,_,hb,hq⟩ := hc
  have hh : c ≤ a := le_of_tendsto (hb hs) (ha.mono fun _ h ↦ h.le)
  exact (hq ht).eventually (gt_mem_nhds (hh.trans_lt hab))

theorem CommonLimitAt.lower (hc : CommonLimitAt d p)
    (hs : BrownianSample P W Y (ballInitial d)) (ht : BrownianSample U V X (phase d))
    {a b : ℝ} (hab : a < b) (hb : ∀ᶠ n in atTop, b < ballSeq p P W Y n) :
    ∀ᶠ T in atTop, a < torusSeq p U V X T := by
  obtain ⟨c,_,hu,hq⟩ := hc
  have hh : b ≤ c := ge_of_tendsto (hu hs) (hb.mono fun _ h ↦ h.le)
  exact (hq ht).eventually (lt_mem_nhds (hab.trans_le hh))

theorem goal_and_r1_of_common_limits (h : ∀ d p, 0 < p → Allowed d p → CommonLimitAt d p) :
    Goal ∧ H1 ∧ H2 ∧ H3 := by
  refine ⟨?_,?_,?_,?_⟩
  · intro d p hp hd
    obtain ⟨c,hc,hb,hq⟩ := h d p hp hd
    exact ⟨c,hc,fun _ _ _ _ _ _ _ _ hs ht ↦ ⟨hb hs,hq ht⟩⟩
  · intro d p hp hd
    obtain ⟨c,hc,hb,_⟩ := h d p hp hd
    exact ⟨c,hc,fun _ _ _ _ _ _ hs ↦ hb hs⟩
  · intro d p hp hd A _ L _ B B' Z Z' hs ht a b hab ha
    exact (h d p hp hd).upper hs ht hab ha
  · intro d p hp hd A _ L _ B B' Z Z' hs ht a b hab hb
    exact (h d p hp hd).lower hs ht hab hb

end
end SharpTorus
