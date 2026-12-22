module

public import Torus.LimitAt
public import Torus.TorusRealWindow
public import Torus.Compat

@[expose] public section

/-! The limiting profile is the actual common fixed-side price, for
arbitrary positive powers, real side lengths and real torus horizons. -/

namespace SharpTorus
open MeasureTheory ProbabilityTheory Filter OMA.S_arxiv_2307_10325
open scoped ENNReal Topology
noncomputable section

variable {d : ℕ} {p r ε : ℝ} {Ω Ξ : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ]
  {P : Measure Ω} {W : Motion d Ω} {Y : ℕ → Ω → Vec d}
  {U : Measure Ξ} {V : Motion d Ξ} {X : ℕ → Ξ → Vec d}
  {R : ProbabilityMeasure (CellSpace d)}

theorem CommonField.price (u : CommonField R) (hd : 3 ≤ d) (hp : 0 < p) (hr : 0 < r) :
    ballBoxValue d p r = u.model.profile p r ^ max 1 p * r^d := by
  obtain ⟨_,ht⟩ := u.quarter_transport hd
  rw [ht.box_price_any hd hp hr (fun _ hδ ↦ u.mesh_moments hd hr hδ),
    CellModel.profile,if_pos hr,root]
  have hn : 0 ≤ (∫ w, uniformCost p euclid (box 0 r)
      (assembled u.model.a u.model.τ u.model.ν w) ∂u.model.P.prod (phase d)) / r^d :=
    div_nonneg (integral_nonneg fun _ ↦ uniformCost_nonneg p euclid_nonneg _ _) (by positivity)
  have he : 0 < max 1 p := lt_max_of_lt_left zero_lt_one
  rw [Real.rpow_inv_rpow hn he.ne',div_mul_cancel₀ _ (by positivity)]
  rfl

theorem CommonField.local_limits (u : CommonField R) (hd : 3 ≤ d) (hp : 0 < p) (hr : 0 < r)
    (hs : BrownianSample P W Y (ballInitial d)) (ht : BrownianSample U V X (phase d))
    (hε : 0 < ε) :
    (∀ᶠ n in atTop, ∀ a, box a r ⊆ openBallAt d (ballLength d n) →
      |expectedCost P (fun ω ↦ blowUp (ballLength d n) (ballOccupation W Y n ω))
        p euclid (box a r) - u.model.profile p r ^ max 1 p * r^d| < ε) ∧
    (∀ᶠ T in atTop, ∀ b, box b r ⊆ box 0 (lengthAt d T) →
      |expectedCost U (fun ω ↦ blowUp (lengthAt d T) (torusOccupation V X T ω))
        p (flatAt (lengthAt d T)) (box b r) - u.model.profile p r ^ max 1 p * r^d| < ε) := by
  rw [← u.price hd hp hr]
  exact ⟨uniform_ball_box_limit_any hd hr hp hs hε,uniform_torus_box_limit_real hd hr hp ht hε⟩

theorem CommonField.ball_levels (u : CommonField R) (hd : Allowed d p) (hp : 0 < p)
    (hg : p < ((d : ℝ)-2)/2) (hs : BrownianSample P W Y (ballInitial d)) :
    TowerUpper d p (u.model.profile p) atTop (root p ∘ ballPerVolume p P W Y) := by
  obtain ⟨_,ht⟩ := u.quarter_transport hd.dim
  exact (ht.ball_rational_any hd.dim hp (u.fine hd.dim) hs).levels hd hp hg hs

theorem CommonField.torus_levels (u : CommonField R) (hd : Allowed d p) (hp : 0 < p)
    (hg : p < ((d : ℝ)-2)/2) (hs : BrownianSample P W Y (phase d)) :
    TowerUpper d p (u.model.profile p) atTop (root p ∘ torusPerVolume p P W Y) := by
  obtain ⟨_,ht⟩ := u.quarter_transport hd.dim
  exact (ht.torus_rational_real hd.dim hp (u.fine hd.dim) hs).levels tendsto_id hd hp hg hs

theorem CommonField.gap_limit (u : CommonField R) (hd : Allowed d p) (hp : 0 < p)
    (hg : p < ((d : ℝ)-2)/2) (hs : BrownianSample P W Y (ballInitial d))
    (hb : BallObservations u.model P W Y) (hc : u.model.Correction p) :
    CommonLimitAt d p := by
  let ht := canonical_brownianSample d (phase d)
  exact u.limit_of_transport_estimates hd hp hs ht hb hc
    (u.ball_levels hd hp hg hs) (u.torus_levels hd hp hg ht)

end
end SharpTorus
