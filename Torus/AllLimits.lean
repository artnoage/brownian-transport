module

public import Torus.GridCancellation
public import Torus.BallLargePower
public import Torus.Compat

@[expose] public section

/-! The two finite models at every admissible power, and the explicit
common constant once the field correction is available. -/

namespace SharpTorus
open MeasureTheory ProbabilityTheory Filter OMA.S_arxiv_2307_10325 OMA.R_arxiv_2307_10325_R1
open scoped ENNReal NNReal Topology
noncomputable section

variable {d : ℕ} {R : ProbabilityMeasure (CellSpace d)} {p : ℝ} {Ω : Type}
  [MeasurableSpace Ω] {P : Measure Ω} {W : Motion d Ω} {Y : ℕ → Ω → Vec d}

theorem CommonField.ball_levels_all (u : CommonField R) (hd : Allowed d p) (hp : 0 < p)
    (h : BrownianSample P W Y (ballInitial d)) :
    TowerUpper d p (u.model.profile p) atTop (root p ∘ ballPerVolume p P W Y) := by
  rcases hd.convex_or_gap with ⟨hd',hp'⟩ | hg
  · exact u.ball_large_power_upper hd' hp' h
  · exact u.ball_levels hd hp hg h

theorem CommonField.ball_model (u : CommonField R) (hd : Allowed d p) (hp : 0 < p)
    (h : BrownianSample P W Y (ballInitial d)) :
    FiniteModel u.model p atTop (ballSeq p P W Y) :=
  finite_ball_of_windows hd h ⟨u.ball_levels_all hd hp h,
    (u.ball_observations hd.dim h).edges hd.dim hp h⟩

theorem CommonField.torus_model (u : CommonField R) (hd : Allowed d p) (hp : 0 < p)
    (h : BrownianSample P W Y (phase d)) :
    FiniteModel u.model p atTop (torusSeq p P W Y) := by
  have := brownianSample_isProbabilityMeasure h
  exact finite_torus_of_windows hd h ⟨u.torus_levels_all hd hp h,
    (u.torus_observations hd.dim h).edges hd.dim hp h⟩

def CommonField.priceLimit (u : CommonField R) (p : ℝ) :=
  (limsup (u.model.profile p) atTop) ^ max 1 p

theorem CommonField.limits_of_correction (u : CommonField R) (hd : Allowed d p) (hp : 0 < p)
    (hc : u.model.Correction p) :
    0 < u.priceLimit p ∧
    (∀ {A : Type} [MeasurableSpace A] {L : Measure A} {B : Motion d A} {Z : ℕ → A → Vec d},
      BrownianSample L B Z (ballInitial d) → Tendsto (ballSeq p L B Z) atTop (𝓝 (u.priceLimit p))) ∧
    (∀ {A : Type} [MeasurableSpace A] {L : Measure A} {B : Motion d A} {Z : ℕ → A → Vec d},
      BrownianSample L B Z (phase d) → Tendsto (torusSeq p L B Z) atTop (𝓝 (u.priceLimit p))) := by
  have T := u.torus_model hd hp (canonical_brownianSample d (phase d))
  refine ⟨Real.rpow_pos_of_pos (T.bounds hp hd hc).pos _,?_,?_⟩
  · intro A _ L B Z h
    exact (u.ball_model hd hp h).converges hp hd hc (.of_forall (ballSeq_nonneg hd L B Z))
  · intro A _ L B Z h
    exact (u.torus_model hd hp h).converges hp hd hc
      ((eventually_ge_atTop (0 : ℝ)).mono (torusSeq_nonneg p L B Z))

theorem CommonField.all_correction (u : CommonField R) (hd : Allowed d p)
    (h : 5 ≤ d → 1 ≤ p → SymmetricCancellation R p) :
    u.model.Correction p := by
  rcases lt_or_ge p 1 with hp | hp
  · exact u.model.correction_of_lt_one hp
  have hd5 : 5 ≤ d := by
    rcases hd with ⟨he,hg⟩ | he
    · rcases he with rfl | rfl <;> norm_num at hg <;> linarith
    · exact he
  exact u.correction_of_symmetric hd.dim (u.correction_of_cancellation hd5 hp (h hd5 hp))

end
end SharpTorus
