module

public import Torus.OrderedFuture
public import Torus.Compat

@[expose] public section

/-! Ordered moments at infinite horizon. The induction only uses the
finite-dimensional Markov law and the power rule for tails. -/

namespace SharpTorus
open MeasureTheory ProbabilityTheory Filter OMA.S_arxiv_2307_10325
open scoped ENNReal NNReal
noncomputable section

variable {d : ℕ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  {W : Motion d Ω} {Y : ℕ → Ω → Vec d} {μ : Measure (Vec d)}
  {X : ℝ → Ω → Vec d} {a : ℝ≥0} {A : Ω → ℝ≥0∞} {V : Vec d → ℝ≥0∞}

theorem tail_shift (f : ℝ → ℝ≥0∞) (a : ℝ) :
    tailIntegral f a = ∫⁻ u : ℝ in Set.Ici 0, f (a+u) := by
  rw [tailIntegral, ← lintegral_indicator measurableSet_Ici,
    ← lintegral_add_left_eq_self (μ := (volume : Measure ℝ)) _ a,
    ← lintegral_indicator measurableSet_Ici]
  refine lintegral_congr fun u ↦ ?_
  by_cases hu : 0 ≤ u <;> simp [hu]

variable [IsProbabilityMeasure P]

theorem OrderedFuture.integrated (h : OrderedFuture P X a A) (ha : Measurable A)
    (hx : Measurable (Function.uncurry X)) (hv : Measurable V) :
    (∫⁻ s in Set.Ici (a : ℝ), ∫⁻ ω, A ω * V (X s ω) ∂P) =
      ∫⁻ ω, A ω * greenOp V (X a ω) ∂P := by
  change tailIntegral (fun s ↦ ∫⁻ ω, A ω * V (X s ω) ∂P) a = _
  rw [tail_shift]
  have hmt : Measurable (X a) := hx.comp measurable_prodMk_left
  have hm : Measurable (fun u : ℝ × Ω ↦ A u.2 * heatOp u.1.toNNReal V (X a u.2)) :=
    (ha.comp measurable_snd).mul ((measurable_heatOp_uncurry hv).comp
      (measurable_fst.prodMk (hmt.comp measurable_snd)))
  have he (t : ℝ) (ht : t ∈ Set.Ici (0 : ℝ)) :
      (∫⁻ ω, A ω * V (X ((a : ℝ)+t) ω) ∂P) =
        ∫⁻ ω, A ω * heatOp t.toNNReal V (X a ω) ∂P := by
    have H := h.one (s := a+t.toNNReal) le_self_add hv
    simpa only [NNReal.coe_add, Real.coe_toNNReal t ht, add_tsub_cancel_left] using H
  rw [setLIntegral_congr_fun measurableSet_Ici he, lintegral_lintegral_swap hm.aemeasurable]
  refine lintegral_congr fun ω ↦ ?_
  have h' : Measurable (fun t : ℝ ↦ heatOp t.toNNReal V (X a ω)) :=
    (measurable_heatOp_uncurry hv).comp (measurable_id.prodMk measurable_const)
  exact lintegral_const_mul _ h'

theorem OrderedFuture.power (h : OrderedFuture P X a A) (ha : Measurable A)
    (hx : Measurable (Function.uncurry X)) (hv : Measurable V) (k : ℕ) :
    (∫⁻ ω, A ω * tailIntegral (fun t ↦ V (X t ω)) a ^ k ∂P) =
      (k.factorial : ℝ≥0∞) * ∫⁻ ω, A ω * chainTail V k (X a ω) ∂P := by
  induction k generalizing A a with
  | zero => simp [chainTail]
  | succ k ih =>
    let F (u : ℝ × Ω) := V (X u.1 u.2)
    have hF : Measurable F := hv.comp hx
    let B (t : ℝ) (ω : Ω) := (A ω * F (t,ω)) * tailIntegral (fun u ↦ F (u,ω)) t ^ k
    have hB : Measurable (Function.uncurry B) :=
      ((ha.comp measurable_snd).mul hF).mul ((measurable_moving_tail hF).pow_const _)
    have h1 (ω) : A ω * tailIntegral (fun t ↦ V (X t ω)) a ^ (k+1) =
        ((k+1 : ℕ) : ℝ≥0∞) * ∫⁻ t in Set.Ici (a : ℝ), B t ω := by
      have hw : Measurable (fun t ↦ V (X t ω)) := hF.comp measurable_prodMk_right
      have hg : Measurable (fun t ↦ V (X t ω) * tailIntegral (fun u ↦ V (X u ω)) t ^ k) :=
        hw.mul ((measurable_tailIntegral hw).pow_const k)
      rw [tail_power hw, mul_left_comm, tailIntegral, ← lintegral_const_mul _ hg]
      simp only [B,F,mul_assoc]
    let G (x : Vec d) := V x * chainTail V k x
    have hg : Measurable G := hv.mul (measurable_chainTail hv k)
    have h2 (t : ℝ) (ht : t ∈ Set.Ici (a : ℝ)) :
        (∫⁻ ω, B t ω ∂P) = (k.factorial : ℝ≥0∞) * ∫⁻ ω, A ω * G (X t ω) ∂P := by
      have ht' : 0 ≤ t := a.coe_nonneg.trans ht
      have hle : a ≤ t.toNNReal := by
        exact_mod_cast (show (a : ℝ) ≤ (t.toNNReal : ℝ) by rwa [Real.coe_toNNReal t ht'])
      have hm : Measurable (fun ω ↦ A ω * V (X t.toNNReal ω)) :=
        ha.mul (hF.comp measurable_prodMk_left)
      have H := ih (h.observe hle hv) hm
      simpa only [B,F,G,Real.coe_toNNReal t ht',mul_assoc] using H
    simp_rw [h1]
    rw [lintegral_const_mul' _ _ (by simp), ← lintegral_lintegral_swap hB.aemeasurable,
      setLIntegral_congr_fun measurableSet_Ici h2, lintegral_const_mul' _ _ (by simp),
      h.integrated ha hx hg, Nat.factorial_succ,Nat.cast_mul,mul_assoc]
    rfl

omit [IsProbabilityMeasure P] in
theorem singleOccupation_moment (hS : BrownianSample P W Y μ) (i : ℕ)
    (hv : Measurable V) (k : ℕ) :
    (∫⁻ ω, (∫⁻ x, V x ∂Measure.map (path W Y i ω) (volume.restrict (Set.Ici (0 : ℝ)))) ^ k ∂P) =
      (k.factorial : ℝ≥0∞) * ∫⁻ x, chainTail V k x ∂μ := by
  have : IsProbabilityMeasure P := brownianSample_isProbabilityMeasure hS
  have H := (jointPath_ordered hS i).power measurable_const (measurable_jointPath hS i) hv k
  simp only [one_mul, NNReal.coe_zero] at H
  rw [jointPath_initial hS i (measurable_chainTail hv k)] at H
  refine Eq.trans ?_ H
  refine lintegral_congr_ae ?_
  filter_upwards [path_version_eq hS i] with ω hw
  have hm : Measurable (path (dyadicMotionVersion hS) (dyadicInitialVersion hS) i ω) :=
    (measurable_jointPath hS i).comp measurable_prodMk_right
  rw [← hw, lintegral_map hv hm]
  rfl

theorem lintegral_blowUp_scaleTest (hv : Measurable V) (L : ℝ) (ν : Measure (Vec d)) :
    (∫⁻ x, V x ∂blowUp L ν) = ∫⁻ y, scaleTest L V y ∂ν := by
  unfold blowUp scaleTest
  rw [lintegral_smul_measure, smul_eq_mul, lintegral_map hv (measurable_const_smul L),
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

omit [IsProbabilityMeasure P] in
theorem singleOccupation_scaled_moment {n : ℕ} (hd : 3 ≤ d) (hn : 0 < n)
    (hS : BrownianSample P W Y (ballInitial d)) (i : ℕ)
    (hv : Measurable V) (hs : ∀ x ∉ openBallAt d (ballLength d n), V x = 0) (k : ℕ) :
    (∫⁻ ω, (∫⁻ x, V x ∂blowUp (ballLength d n)
        (Measure.map (path W Y i ω) (volume.restrict (Set.Ici (0 : ℝ))))) ^ (k+1) ∂P) =
      ((k+1).factorial : ℝ≥0∞) * ((n : ℝ≥0∞)⁻¹ * freeChain V k) := by
  simp_rw [lintegral_blowUp_scaleTest hv]
  rw [singleOccupation_moment hS i (measurable_scaleTest hv _), scaled_chain_entrance hd hn hv hs]

end
end SharpTorus
