module

public import Torus.CodeLimit
public import Torus.RootFits
public import Torus.BallRootMarks
public import Torus.Compat

@[expose] public section

/-! The cell array at a fixed interior point of the ball converges to
every weak limit of the torus array at a uniform root. -/

namespace SharpTorus
open MeasureTheory ProbabilityTheory Filter OMA.S_arxiv_2307_10325
open scoped ENNReal Topology BoundedContinuousFunction
noncomputable section

variable {d m n : ℕ} {a : Fin m → CellAddress d} {b : Grid d} {r : ℝ}
  {Ω Ξ : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ]
  {P : Measure Ω} {W : Motion d Ω} {Y : ℕ → Ω → Vec d}
  {U : Measure Ξ} {V : Motion d Ξ} {X : ℕ → Ξ → Vec d}
  {H : CellSpace d →ᵇ ℝ} {G : (Fin m → ℝ) →ᵇ ℝ}
  {Q : ProbabilityMeasure (Fin m → ℝ)} {R : ProbabilityMeasure (CellSpace d)}

theorem ballRoot_finite (h : BrownianSample P W Y (ballInitial d)) (n : ℕ)
    (x : Vec d) (ω : Ω) : ∀ c, cellEntry c (ballRoot h n x ω) ≠ ∞ :=
  finite_shift_entries (codeEntry_finite (ballWindow h n ω)) (label (ballLength d n • x))

theorem CodeFits.ball (hf : CodeFits a b r) (hd : 3 ≤ d)
    (h : BrownianSample P W Y (ballInitial d)) (hn : 0 < n)
    {x : Vec d} (hi : box (embedCell (label (ballLength d n • x) - b)) r ⊆
      openBallAt d (ballLength d n)) :
    ∀ᵐ ω ∂P, cellVector a (ballRoot h n x ω) =
      ballVector W Y (codeTest b ∘ a) n (-embedCell (label (ballLength d n • x) - b)) ω := by
  filter_upwards [ballWindow_ae_eq_restrict_on_ball hd h hn] with ω hω
  have he := hf.vector (measurableSet_openBallAt _ _) hi
    (blowUp (ballLength d n) (ballOccupation W Y n ω))
  rw [← hω,add_sub_cancel] at he
  exact he

variable [IsProbabilityMeasure P]

theorem CodeFits.ball_read (hf : CodeFits a b r) (hd : 3 ≤ d)
    (h : BrownianSample P W Y (ballInitial d)) (hn : 0 < n)
    (hg : ∀ e, (∀ c, cellEntry c e ≠ ∞) → H e = G (cellVector a e))
    {x : Vec d} (hi : box (embedCell (label (ballLength d n • x) - b)) r ⊆
      openBallAt d (ballLength d n)) :
    (∫ e, H e ∂(ballRootLaw h n x : Measure (CellSpace d))) =
      ∫ ω, G (ballVector W Y (codeTest b ∘ a) n (-embedCell (label (ballLength d n • x) - b)) ω) ∂P := by
  change (∫ e, H e ∂P.map (ballRoot h n x)) = _
  rw [integral_map (measurable_ballRoot h n x).aemeasurable H.continuous.aestronglyMeasurable]
  refine integral_congr_ae ?_
  filter_upwards [hf.ball hd h hn hi] with ω hω
  exact (hg _ (ballRoot_finite h n x ω)).trans (congrArg G hω)

theorem CodeFits.ball_limit (hf : CodeFits a b r) (hd : 3 ≤ d) (hr : 0 < r)
    (h : BrownianSample P W Y (ballInitial d))
    (hg : ∀ e, (∀ c, cellEntry c e ≠ ∞) → H e = G (cellVector a e))
    (hQ : IsWindowLimit (codeTest b ∘ a) Q)
    {x : Vec d} (hx : x ∈ unitBall d) :
    Tendsto (fun n ↦ ∫ e, H e ∂(ballRootLaw h n x : Measure (CellSpace d))) atTop
      (𝓝 (∫ v, G v ∂(Q : Measure (Fin m → ℝ)))) := by
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  have hu := uniform_ball_window_cost hd h hf.tests hQ G.continuous
    (by positivity : 0 < ‖G‖ + 1) (bounded_window_growth G) hε
  filter_upwards [hu,ball_root_fits hd hx b hr,eventually_gt_atTop 0] with n hn hi hn'
  rw [Real.dist_eq,hf.ball_read hd h hn' hg hi]
  exact hn _ (hf.vanish hi)

theorem approx_field_mean {F H : CellSpace d →ᵇ ℝ} {ε : ℝ}
    (ha : ∀ e, |H e - F e| < ε) (R : ProbabilityMeasure (CellSpace d)) :
    |(∫ e, H e ∂(R : Measure (CellSpace d))) - ∫ e, F e ∂(R : Measure (CellSpace d))| ≤ ε := by
  have hi (G : CellSpace d →ᵇ ℝ) : Integrable G (R : Measure (CellSpace d)) :=
    Integrable.of_bound G.continuous.aestronglyMeasurable ‖G‖ (.of_forall G.norm_coe_le_norm)
  rw [← integral_sub (hi H) (hi F),← Real.norm_eq_abs]
  simpa using (norm_integral_le_of_norm_le_const (μ := (R : Measure (CellSpace d)))
    (f := fun e ↦ H e - F e) (C := ε) (.of_forall fun e ↦ (ha e).le))

theorem ball_root_limit [IsProbabilityMeasure U] (hd : 3 ≤ d)
    (h : BrownianSample P W Y (ballInitial d)) (ht : BrownianSample U V X (phase d))
    {N : ℕ → ℕ} (hN : Tendsto N atTop atTop)
    (hl : Tendsto (torusFieldLaw ht ∘ N) atTop (𝓝 R)) :
    BallRootLimit h R := by
  intro x hx
  refine ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr fun F ↦
    Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  have hδ : 0 < ε/3 := by positivity
  obtain ⟨m,a,G,H,ha,hg⟩ := finite_cell_approx F hδ
  obtain ⟨b,r,hr,hf⟩ := exists_codeFits a
  obtain ⟨Q,hQ,_⟩ := hf.law hd hr
  have hm := hf.ball_limit hd hr h hg hQ hx
  rw [← hf.expectation hd hr ht hg hQ hN hl] at hm
  filter_upwards [Metric.tendsto_nhds.mp hm _ hδ] with n hn
  rw [Real.dist_eq] at hn ⊢
  have h1 := abs_le.mp (approx_field_mean ha (ballRootLaw h n x))
  have h2 := abs_le.mp (approx_field_mean ha R)
  have h3 := abs_lt.mp hn
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

end
end SharpTorus
