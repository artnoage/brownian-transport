module

public import Torus.TimeTail
public import Torus.FiniteTail
public import Torus.Compat

@[expose] public section

/-! The Brownian occupation moment identity at a finite horizon. -/

namespace SharpTorus
open MeasureTheory ProbabilityTheory Filter OMA.S_arxiv_2307_10325
open scoped ENNReal NNReal
noncomputable section

variable {d : ℕ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  {W : Motion d Ω} {Y : ℕ → Ω → Vec d} {μ : Measure (Vec d)}
  {X : ℝ → Ω → Vec d} {a : ℝ≥0} {A : Ω → ℝ≥0∞} {V : Vec d → ℝ≥0∞}

variable [IsProbabilityMeasure P]

theorem OrderedFuture.time_step (h : OrderedFuture P X a A) (ha : Measurable A)
    (hx : Measurable (Function.uncurry X)) (hv : Measurable V) (k : ℕ) (T : ℝ) :
    (∫⁻ s in Set.Icc (a : ℝ) T, ∫⁻ ω,
      A ω * (V (X s ω) * timeTail V k (T-s) (X s ω)) ∂P) =
      ∫⁻ ω, A ω * timeTail V (k+1) (T-a) (X a ω) ∂P := by
  let G (s : ℝ) (x : Vec d) := V x * timeTail V k (T-a-s) x
  have hg : Measurable (Function.uncurry G) :=
    (hv.comp measurable_snd).mul ((measurable_timeTail hv k).comp
      ((measurable_const.sub measurable_fst).prodMk measurable_snd))
  have hmt : Measurable (X a) := hx.comp measurable_prodMk_left
  let B (s : ℝ) (ω : Ω) := heatOp s.toNNReal (G s) (X a ω)
  have hm : Measurable (Function.uncurry B) := by
    refine measurable_heatOp_family (t := Prod.fst) (x := fun u : ℝ × Ω ↦ X a u.2)
      (g := fun u ↦ G u.1) measurable_fst (hmt.comp measurable_snd) ?_
    exact hg.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  have hm' : Measurable (fun u : ℝ × Ω ↦ A u.2 * B u.1 u.2) := (ha.comp measurable_snd).mul hm
  have he (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) (T-a)) :
      (∫⁻ ω, A ω * (V (X ((a : ℝ)+t) ω) *
          timeTail V k (T-(a+t)) (X ((a : ℝ)+t) ω)) ∂P) =
        ∫⁻ ω, A ω * B t ω ∂P := by
    have hg' : Measurable (G t) := hg.comp measurable_prodMk_left
    have H := h.one (s := a+t.toNNReal) le_self_add hg'
    simpa only [B,G,NNReal.coe_add, Real.coe_toNNReal t ht.1, add_tsub_cancel_left,
      sub_add_eq_sub_sub] using H
  rw [← finiteTail, finiteTail_shift, setLIntegral_congr_fun measurableSet_Icc he,
    lintegral_lintegral_swap hm'.aemeasurable]
  refine lintegral_congr fun ω ↦ ?_
  have h' : Measurable (fun t ↦ B t ω) := hm.comp measurable_prodMk_right
  exact lintegral_const_mul _ h'

theorem OrderedFuture.finite_power (h : OrderedFuture P X a A) (ha : Measurable A)
    (hx : Measurable (Function.uncurry X)) (hv : Measurable V) (k : ℕ) (T : ℝ) :
    (∫⁻ ω, A ω * finiteTail (fun t ↦ V (X t ω)) T a ^ k ∂P) =
      (k.factorial : ℝ≥0∞) * ∫⁻ ω, A ω * timeTail V k (T-a) (X a ω) ∂P := by
  induction k generalizing A a with
  | zero => simp [timeTail]
  | succ k ih =>
    let F (u : ℝ × Ω) := V (X u.1 u.2)
    have hF : Measurable F := hv.comp hx
    let B (t : ℝ) (ω : Ω) := (A ω * F (t,ω)) * finiteTail (fun u ↦ F (u,ω)) T t ^ k
    have hB : Measurable (Function.uncurry B) :=
      ((ha.comp measurable_snd).mul hF).mul ((measurable_moving_finiteTail hF T).pow_const _)
    have h1 (ω) : A ω * finiteTail (fun t ↦ V (X t ω)) T a ^ (k+1) =
        ((k+1 : ℕ) : ℝ≥0∞) * ∫⁻ t in Set.Icc (a : ℝ) T, B t ω := by
      have hw : Measurable (fun t ↦ V (X t ω)) := hF.comp measurable_prodMk_right
      have hg : Measurable (fun t ↦ V (X t ω) * finiteTail (fun u ↦ V (X u ω)) T t ^ k) :=
        hw.mul ((measurable_finiteTail hw T).pow_const k)
      rw [finiteTail_power hw, mul_left_comm, finiteTail, ← lintegral_const_mul _ hg]
      simp only [B,F,mul_assoc]
    have h2 (t : ℝ) (ht : t ∈ Set.Icc (a : ℝ) T) :
        (∫⁻ ω, B t ω ∂P) = (k.factorial : ℝ≥0∞) *
          ∫⁻ ω, A ω * (V (X t ω) * timeTail V k (T-t) (X t ω)) ∂P := by
      have ht' : 0 ≤ t := a.coe_nonneg.trans ht.1
      have hle : a ≤ t.toNNReal := by
        exact_mod_cast (show (a : ℝ) ≤ (t.toNNReal : ℝ) by rw [Real.coe_toNNReal t ht']; exact ht.1)
      have hm : Measurable (fun ω ↦ A ω * V (X t.toNNReal ω)) :=
        ha.mul (hF.comp measurable_prodMk_left)
      have H := ih (h.observe hle hv) hm
      simpa only [B,F,Real.coe_toNNReal t ht',mul_assoc] using H
    simp_rw [h1]
    rw [lintegral_const_mul' _ _ (by simp), ← lintegral_lintegral_swap hB.aemeasurable,
      setLIntegral_congr_fun measurableSet_Icc h2, lintegral_const_mul' _ _ (by simp),
      h.time_step ha hx hv, Nat.factorial_succ,Nat.cast_mul,mul_assoc]

omit [IsProbabilityMeasure P] in
theorem singleOccupation_finite_moment (hS : BrownianSample P W Y μ) (i : ℕ)
    (hv : Measurable V) (k : ℕ) (T : ℝ) :
    (∫⁻ ω, (∫⁻ x, V x ∂Measure.map (path W Y i ω) (volume.restrict (Set.Icc (0 : ℝ) T))) ^ k ∂P) =
      (k.factorial : ℝ≥0∞) * ∫⁻ x, timeTail V k T x ∂μ := by
  have : IsProbabilityMeasure P := brownianSample_isProbabilityMeasure hS
  have H := (jointPath_ordered hS i).finite_power measurable_const (measurable_jointPath hS i) hv k T
  simp only [one_mul, NNReal.coe_zero, sub_zero] at H
  rw [jointPath_initial hS i (measurable_timeTail_at hv k T)] at H
  refine Eq.trans ?_ H
  refine lintegral_congr_ae ?_
  filter_upwards [path_version_eq hS i] with ω hw
  have hm : Measurable (path (dyadicMotionVersion hS) (dyadicInitialVersion hS) i ω) :=
    (measurable_jointPath hS i).comp measurable_prodMk_right
  rw [← hw, lintegral_map hv hm]
  rfl

end
end SharpTorus
