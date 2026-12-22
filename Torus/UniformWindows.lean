module

public import Torus.WindowCost
public import Torus.Canonical
public import Torus.LocalCosts
public import Torus.Compat

@[expose] public section

/-! Existence and uniqueness of the limiting window law, and a bound
uniform over all admissible translated windows, including windows
arbitrarily close to the sphere. -/

namespace SharpTorus
open MeasureTheory ProbabilityTheory Filter OMA.S_arxiv_2307_10325
open scoped ENNReal NNReal Topology
noncomputable section

variable {d m : ℕ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  {W : Motion d Ω} {Y : ℕ → Ω → Vec d}
  {F : Fin m → Vec d → ℝ≥0∞} {Q : ProbabilityMeasure (Fin m → ℝ)}

theorem exists_unique_window_law (hd : 3 ≤ d) (h : WindowTests F)
    {R : ℝ} (hb : ∀ i x, R < euclideanNorm x → F i x = 0) :
    ∃! Q : ProbabilityMeasure (Fin m → ℝ), IsWindowLimit F Q := by
  obtain ⟨n₀,h₀⟩ := eventually_atTop.1 ((ballLength_tendsto hd).eventually (eventually_gt_atTop R))
  let N (t : ℕ) := n₀ + t + 1
  have ht : Tendsto N atTop atTop := by
    refine tendsto_atTop.2 fun b ↦ ?_
    filter_upwards [eventually_ge_atTop b] with t ht
    dsimp [N]
    omega
  have hn (t : ℕ) : 0 < N t := Nat.succ_pos _
  have hs (t : ℕ) : TestsInside F (N t) 0 := by
    intro i x hx
    rw [zero_add]
    change ¬ euclideanNorm x < ballLength d (N t) at hx
    exact hb i x ((h₀ (N t) (by dsimp [N]; omega)).trans_le (le_of_not_gt hx))
  obtain ⟨Q,hQ,_⟩ := ball_window_law hd (canonical_brownianSample d (ballInitial d)) h ht hn hs
  exact ⟨Q,hQ,fun R hR ↦ hR.unique hQ hd h⟩

theorem uniform_ball_window_cost (hd : 3 ≤ d) (hS : BrownianSample P W Y (ballInitial d))
    (h : WindowTests F) (hQ : IsWindowLimit F Q)
    {G : (Fin m → ℝ) → ℝ} (hg : Continuous G)
    {C : ℝ} (hc : 0 < C) (hb : ∀ x, |G x| ≤ C * (1 + absMass x))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ a, TestsInside F n a →
      |(∫ ω, G (ballVector W Y F n a ω) ∂P) - ∫ x, G x ∂(Q : Measure (Fin m → ℝ))| < ε := by
  rw [eventually_atTop]
  by_contra! hbad
  have hfail (t : ℕ) := hbad (t+1)
  choose N hn u hu using hfail
  have ht : Tendsto N atTop atTop := by
    refine tendsto_atTop.2 fun b ↦ ?_
    filter_upwards [eventually_ge_atTop b] with t hbt
    exact hbt.trans ((Nat.le_succ t).trans (hn t))
  have hpos (t : ℕ) : 0 < N t := (Nat.succ_pos t).trans_le (hn t)
  have hl := ball_window_cost hd hS h ht hpos (u := u) (fun t ↦ (hu t).1) hQ hg hc hb
  obtain ⟨t,ht'⟩ := (Metric.tendsto_nhds.mp hl ε hε).exists
  rw [Real.dist_eq] at ht'
  exact (hu t).2.not_gt ht'

end
end SharpTorus
