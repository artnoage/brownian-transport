module

public import Torus.TorusMoments
public import Torus.MovingMesh
public import Torus.Compat

@[expose] public section

namespace SharpTorus

open Filter MeasureTheory ProbabilityTheory OMA.S_arxiv_2307_10325
open scoped NNReal ENNReal BigOperators Topology

noncomputable section

variable {d n m : ℕ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  {W : Motion d Ω} {Y : ℕ → Ω → Vec d} {F : Fin m → Vec d → ℝ≥0∞}

/-! ### Section 1: Torus local test vectors and `IsWindowLimit` -/

/-- Local test vector of the blown-up torus occupation at side `n` shifted by `a`. -/
def torusVector (W : Motion d Ω) (Y : ℕ → Ω → Vec d)
    (F : Fin m → Vec d → ℝ≥0∞) (n : ℕ) (a : Vec d) (ω : Ω) (i : Fin m) : ℝ :=
  scaledTorusTest W Y n (fun x => F i (-a + x)) ω

lemma aemeasurable_torusVector (hS : BrownianSample P W Y (phase d))
    (hF : ∀ i, Measurable (F i)) (n : ℕ) (a : Vec d) :
    AEMeasurable (torusVector W Y F n a) P :=
  AEMeasurable.of_eval fun i =>
    aemeasurable_scaledTorusTest hS ((hF i).comp (measurable_const.add measurable_id)) n

/-- Law of `torusVector W Y F n a` as a `ProbabilityMeasure (Fin m → ℝ)`. -/
def torusWindowLaw (hS : BrownianSample P W Y (phase d))
    (hF : ∀ i, Measurable (F i)) (n : ℕ) (a : Vec d) : ProbabilityMeasure (Fin m → ℝ) :=
  have : IsProbabilityMeasure P := brownianSample_isProbabilityMeasure hS
  ⟨P.map (torusVector W Y F n a),
    SharpTorus.isProbabilityMeasure_map (aemeasurable_torusVector hS hF n a)⟩

theorem torusWindowLaw_nonneg (hS : BrownianSample P W Y (phase d))
    (hF : ∀ i, Measurable (F i)) (n : ℕ) (a : Vec d) :
    ∀ᵐ x ∂(torusWindowLaw hS hF n a : Measure (Fin m → ℝ)), ∀ i, 0 ≤ x i := by
  have he : MeasurableSet {x : Fin m → ℝ | ∀ i, 0 ≤ x i} := by
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i => measurableSet_le measurable_const (measurable_pi_apply i)
  apply (ae_map_iff (aemeasurable_torusVector hS hF n a) he).mpr
  exact ae_of_all _ fun _ _ => ENNReal.toReal_nonneg

lemma windowTests_of_boxBound {R : ℝ} {b : ℝ≥0∞} (hb : b ≠ ∞)
    (hF : ∀ i, Measurable (F i))
    (hFb : ∀ i x, F i x ≤ b * (box (0 : Vec d) R).indicator 1 x) :
    WindowTests F :=
  ⟨hF, box (0 : Vec d) R, b, box_measurable 0 R, box_volume_finite 0 R, hb, hFb⟩

lemma testSum_boxBound {R : ℝ} {b : ℝ≥0∞} (hb : b ≠ ∞)
    (hFb : ∀ i x, F i x ≤ b * (box (0 : Vec d) R).indicator 1 x) (c : Fin m → ℕ) :
    (∑ i : Fin m, (c i : ℝ≥0∞) * b) ≠ ∞ ∧
      ∀ x, testSum F c x ≤ (∑ i : Fin m, (c i : ℝ≥0∞) * b) * (box (0 : Vec d) R).indicator 1 x := by
  refine ⟨ENNReal.sum_ne_top.mpr fun i _ => ENNReal.mul_ne_top (by simp) hb, fun x => ?_⟩
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ => by
    rw [mul_assoc]
    exact mul_le_mul' le_rfl (hFb i x)

lemma torusVector_projection (hd : 3 ≤ d) (hn : 0 < n)
    (hS : BrownianSample P W Y (phase d)) {R : ℝ} {b : ℝ≥0∞} (hR : 0 < R) (hb : b ≠ ∞)
    (hF : ∀ i, Measurable (F i))
    (hFb : ∀ i x, F i x ≤ b * (box (0 : Vec d) R).indicator 1 x)
    {a : Vec d} (hsub : box a R ⊆ box (0 : Vec d) (n : ℝ)) (c : Fin m → ℕ) :
    (fun ω => natLinComb c (torusVector W Y F n a ω)) =ᵐ[P]
      scaledTorusTest W Y n (fun x => testSum F c (-a + x)) := by
  have hfin : ∀ i : Fin m, ∀ᵐ ω ∂P,
      (∫⁻ x, F i (-a + x) ∂blowUp (n : ℝ) (torusOccupation W Y (gridTime d n) ω)) ≠ ∞ := by
    intro i
    have h1 := (scaledTorusTest_moment hd hn hS hR hb (hF i) (hFb i) hsub 1).1
    have hm := aemeasurable_scaledTorusTest_enn hS
      (V := fun x => F i (-a + x)) ((hF i).comp (measurable_const.add measurable_id)) n
    have hlt := ae_lt_top' hm (by simpa only [pow_one] using h1)
    exact hlt.mono fun _ h => h.ne
  filter_upwards [ae_all_iff.mpr hfin] with ω hω
  simp only [natLinComb, torusVector, scaledTorusTest, testSum]
  rw [lintegral_finsetSum (f := fun i x => (c i : ℝ≥0∞) * F i (-a + x)) Finset.univ
    fun i _ => measurable_const.mul ((hF i).comp (measurable_const.add measurable_id))]
  rw [ENNReal.toReal_sum]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [lintegral_const_mul' _ _ (by simp), ENNReal.toReal_mul, ENNReal.toReal_natCast]
  · intro i _
    rw [lintegral_const_mul' _ _ (by simp)]
    exact ENNReal.mul_ne_top (by simp) (hω i)

/-- Exact `k`-th moment of any nonnegative integer linear combination under `torusWindowLaw`. -/
theorem torusWindowLaw_moment (hd : 3 ≤ d) (hn : 0 < n)
    (hS : BrownianSample P W Y (phase d)) {R : ℝ} {b : ℝ≥0∞} (hR : 0 < R) (hb : b ≠ ∞)
    (hF : ∀ i, Measurable (F i))
    (hFb : ∀ i x, F i x ≤ b * (box (0 : Vec d) R).indicator 1 x)
    {a : Vec d} (hsub : box a R ⊆ box (0 : Vec d) (n : ℝ)) (c : Fin m → ℕ) (k : ℕ) :
    Integrable (fun x => natLinComb c x ^ k) (torusWindowLaw hS hF n a : Measure (Fin m → ℝ)) ∧
    (∫ x, natLinComb c x ^ k ∂(torusWindowLaw hS hF n a : Measure (Fin m → ℝ))) =
      (k.factorial : ℝ) * torusOrdered d (n : ℝ) (box (0 : Vec d) R)
        (fun x => (testSum F c x).toReal) k ((n : ℝ) ^ d) := by
  have hm := aemeasurable_torusVector hS hF n a
  have hg := ((continuous_natLinComb c).pow k).aestronglyMeasurable
    (μ := P.map (torusVector W Y F n a))
  have he : ((fun x => natLinComb c x ^ k) ∘ torusVector W Y F n a) =ᵐ[P]
      (fun ω => scaledTorusTest W Y n (fun x => testSum F c (-a + x)) ω ^ k) := by
    filter_upwards [torusVector_projection hd hn hS hR hb hF hFb hsub c] with ω hω
    exact congrArg (· ^ k) hω
  have hsum_meas : Measurable (testSum F c) :=
    Finset.measurable_fun_sum _ fun i _ => measurable_const.mul (hF i)
  obtain ⟨hcb, hVb⟩ := testSum_boxBound hb hFb c
  obtain ⟨_, hi, hval⟩ := scaledTorusTest_moment hd hn hS hR hcb hsum_meas hVb hsub k
  refine ⟨(integrable_map_measure hg hm).mpr (hi.congr he.symm), ?_⟩
  exact (integral_map hm hg).trans ((integral_congr_ae he).trans hval)

/-- Weak convergence of `torusWindowLaw` along any sequence of translated boxes
`box (u t) R ⊆ box 0 (N t)` (`N t → ∞`) to the unique `IsWindowLimit F Q`. -/
theorem torus_window_law (hd : 3 ≤ d) (hS : BrownianSample P W Y (phase d))
    {R : ℝ} {b : ℝ≥0∞} (hR : 0 < R) (hb : b ≠ ∞)
    (hF : ∀ i, Measurable (F i))
    (hFb : ∀ i x, F i x ≤ b * (box (0 : Vec d) R).indicator 1 x)
    {N : ℕ → ℕ} (hN : Tendsto N atTop atTop) (hn : ∀ t, 0 < N t)
    {u : ℕ → Vec d} (hsub : ∀ t, box (u t) R ⊆ box (0 : Vec d) (N t : ℝ)) :
    ∃ Q : ProbabilityMeasure (Fin m → ℝ), IsWindowLimit F Q ∧
      Tendsto (fun t => torusWindowLaw hS hF (N t) (u t)) atTop (𝓝 Q) := by
  have hW : WindowTests F := windowTests_of_boxBound hb hF hFb
  have hh (c : Fin m → ℕ) (k : ℕ) (t : ℕ) :=
    torusWindowLaw_moment hd (hn t) hS hR hb hF hFb (hsub t) c k
  have hlim : ∀ (c : Fin m → ℕ) (k : ℕ),
      Tendsto (fun t => ∫ x, natLinComb c x ^ k ∂(torusWindowLaw hS hF (N t) (u t) :
        Measure (Fin m → ℝ))) atTop (𝓝 (windowMoment F c k)) := by
    intro c k
    have hsum_meas : Measurable (testSum F c) :=
      Finset.measurable_fun_sum _ fun i _ => measurable_const.mul (hF i)
    obtain ⟨hcb, hVb⟩ := testSum_boxBound hb hFb c
    have hVR_meas : Measurable (fun x => (testSum F c x).toReal) :=
      ENNReal.measurable_toReal.comp hsum_meas
    have hVR_nn : ∀ x ∈ box (0 : Vec d) R, 0 ≤ (testSum F c x).toReal :=
      fun _ _ => ENNReal.toReal_nonneg
    have hVR_le : ∀ x ∈ box (0 : Vec d) R, (testSum F c x).toReal ≤
        (∑ i : Fin m, (c i : ℝ≥0∞) * b).toReal := fun x hx => by
      have h1 := hVb x
      rw [Set.indicator_of_mem hx, Pi.one_apply, mul_one] at h1
      exact ENNReal.toReal_mono hcb h1
    have hbox_eq : boxTestENN (box (0 : Vec d) R) (fun x => (testSum F c x).toReal) = testSum F c :=
      boxTestENN_toReal_eq hcb hVb
    have hord := (tendsto_torusOrdered hd hR ENNReal.toReal_nonneg hVR_meas hVR_nn hVR_le k).comp
      (tendsto_natCast_atTop_atTop.comp hN)
    rw [hbox_eq] at hord
    exact hord.congr fun t => (hh c k t).2.symm
  obtain ⟨Q, ⟨hQ, h0, hM⟩, _⟩ := tendsto_of_factorial_moments
    (fun t => torusWindowLaw hS hF (N t) (u t))
    (fun t => torusWindowLaw_nonneg hS hF (N t) (u t))
    (windowMoment F) (fun c => (hW.sum c).factorial hd)
    (fun c k => ⟨fun t => (hh c k t).1, hlim c k⟩)
  exact ⟨Q, ⟨h0, hM⟩, hQ⟩

/-- Both the ball and torus local window laws converge weakly to the exact same unique limit `Q`. -/
theorem ball_torus_same_window_law {Ξ : Type} [MeasurableSpace Ξ] {P' : Measure Ξ}
    {W' : Motion d Ξ} {Y' : ℕ → Ξ → Vec d}
    (hd : 3 ≤ d)
    (hB : BrownianSample P' W' Y' (ballInitial d))
    (hT : BrownianSample P W Y (phase d))
    {R : ℝ} {b : ℝ≥0∞} (hR : 0 < R) (hb : b ≠ ∞)
    (hF : ∀ i, Measurable (F i))
    (hFb : ∀ i x, F i x ≤ b * (box (0 : Vec d) R).indicator 1 x)
    {Nb Nt : ℕ → ℕ} (hNb : Tendsto Nb atTop atTop) (hNb_pos : ∀ t, 0 < Nb t)
    (hNt : Tendsto Nt atTop atTop) (hNt_pos : ∀ t, 0 < Nt t)
    {ub ut : ℕ → Vec d}
    (hsb : ∀ t, TestsInside F (Nb t) (ub t))
    (hst : ∀ t, box (ut t) R ⊆ box (0 : Vec d) (Nt t : ℝ)) :
    ∃ Q : ProbabilityMeasure (Fin m → ℝ), IsWindowLimit F Q ∧
      Tendsto (fun t => ballWindowLaw hB (windowTests_of_boxBound hb hF hFb) (Nb t) (ub t))
        atTop (𝓝 Q) ∧
      Tendsto (fun t => torusWindowLaw hT hF (Nt t) (ut t)) atTop (𝓝 Q) := by
  have hW : WindowTests F := windowTests_of_boxBound hb hF hFb
  obtain ⟨Qb, hQb, hlimb⟩ := ball_window_law hd hB hW hNb hNb_pos hsb
  obtain ⟨Qt, hQt, hlimt⟩ := torus_window_law hd hT hR hb hF hFb hNt hNt_pos hst
  rw [hQt.unique hQb hd hW] at hlimt
  exact ⟨Qb, hQb, hlimb, hlimt⟩

/-! ### Section 2: Continuous linear-growth observables and uniform torus window/mesh cost -/

theorem torus_absMass_sq (hd : 3 ≤ d) (hn : 0 < n)
    (hS : BrownianSample P W Y (phase d)) {R : ℝ} {b : ℝ≥0∞} (hR : 0 < R) (hb : b ≠ ∞)
    (hF : ∀ i, Measurable (F i))
    (hFb : ∀ i x, F i x ≤ b * (box (0 : Vec d) R).indicator 1 x)
    {a : Vec d} (hsub : box a R ⊆ box (0 : Vec d) (n : ℝ)) :
    Integrable (fun ω => absMass (torusVector W Y F n a ω) ^ 2) P ∧
    (∫ ω, absMass (torusVector W Y F n a ω) ^ 2 ∂P) =
      (Nat.factorial 2 : ℝ) * torusOrdered d (n : ℝ) (box (0 : Vec d) R)
        (fun x => (testSum F 1 x).toReal) 2 ((n : ℝ) ^ d) := by
  have he (ω : Ω) : absMass (torusVector W Y F n a ω) =
      natLinComb 1 (torusVector W Y F n a ω) := by
    simp only [absMass, natLinComb, Pi.one_apply, Nat.cast_one, one_mul]
    exact Finset.sum_congr rfl fun i _ => abs_of_nonneg ENNReal.toReal_nonneg
  simp_rw [he]
  have hsum_meas : Measurable (testSum F 1) :=
    Finset.measurable_fun_sum _ fun i _ => measurable_const.mul (hF i)
  obtain ⟨hcb, hVb⟩ := testSum_boxBound hb hFb 1
  obtain ⟨_, hi, hval⟩ := scaledTorusTest_moment hd hn hS hR hcb hsum_meas hVb hsub 2
  have ha := torusVector_projection hd hn hS hR hb hF hFb hsub 1
  have heq : (fun ω => natLinComb 1 (torusVector W Y F n a ω) ^ 2) =ᵐ[P]
      (fun ω => scaledTorusTest W Y n (fun x => testSum F 1 (-a + x)) ω ^ 2) := by
    filter_upwards [ha] with ω hω
    exact congrArg (· ^ 2) hω
  exact ⟨hi.congr heq.symm, (integral_congr_ae heq).trans hval⟩

theorem torus_window_cost (hd : 3 ≤ d) (hS : BrownianSample P W Y (phase d))
    {R : ℝ} {b : ℝ≥0∞} (hR : 0 < R) (hb : b ≠ ∞)
    (hF : ∀ i, Measurable (F i))
    (hFb : ∀ i x, F i x ≤ b * (box (0 : Vec d) R).indicator 1 x)
    {N : ℕ → ℕ} (hN : Tendsto N atTop atTop) (hn : ∀ t, 0 < N t)
    {u : ℕ → Vec d} (hsub : ∀ t, box (u t) R ⊆ box (0 : Vec d) (N t : ℝ))
    {Q : ProbabilityMeasure (Fin m → ℝ)} (hQ : IsWindowLimit F Q)
    {G : (Fin m → ℝ) → ℝ} (hg : Continuous G)
    {C : ℝ} (hc : 0 < C) (hGb : ∀ x, |G x| ≤ C * (1 + absMass x)) :
    Tendsto (fun t => ∫ ω, G (torusVector W Y F (N t) (u t) ω) ∂P)
      atTop (𝓝 (∫ x, G x ∂(Q : Measure (Fin m → ℝ)))) := by
  have : IsProbabilityMeasure P := brownianSample_isProbabilityMeasure hS
  have hW : WindowTests F := windowTests_of_boxBound hb hF hFb
  obtain ⟨Q', hQ', hl⟩ := torus_window_law hd hS hR hb hF hFb hN hn hsub
  rw [hQ'.unique hQ hd hW] at hl
  have hm (t : ℕ) := aemeasurable_torusVector hS hF (N t) (u t)
  let X (t : ℕ) := (hm t).mk (torusVector W Y F (N t) (u t))
  have hx (t : ℕ) : torusVector W Y F (N t) (u t) =ᵐ[P] X t := (hm t).ae_eq_mk
  have hmap (t : ℕ) : (torusWindowLaw hS hF (N t) (u t) : Measure (Fin m → ℝ)) = P.map (X t) :=
    Measure.map_congr (hx t)
  have hsum_meas : Measurable (testSum F 1) :=
    Finset.measurable_fun_sum _ fun i _ => measurable_const.mul (hF i)
  obtain ⟨hcb, hVb⟩ := testSum_boxBound hb hFb 1
  have hVR_meas : Measurable (fun x => (testSum F 1 x).toReal) :=
    ENNReal.measurable_toReal.comp hsum_meas
  have hVR_nn : ∀ x ∈ box (0 : Vec d) R, 0 ≤ (testSum F 1 x).toReal :=
    fun _ _ => ENNReal.toReal_nonneg
  have hVR_le : ∀ x ∈ box (0 : Vec d) R, (testSum F 1 x).toReal ≤
      (∑ i : Fin m, ((1 : Fin m → ℕ) i : ℝ≥0∞) * b).toReal := fun x hx => by
    have h1 := hVb x
    rw [Set.indicator_of_mem hx, Pi.one_apply, mul_one] at h1
    exact ENNReal.toReal_mono hcb h1
  have h2_lim := (tendsto_torusOrdered hd hR ENNReal.toReal_nonneg hVR_meas hVR_nn hVR_le 2).comp
    (tendsto_natCast_atTop_atTop.comp hN)
  obtain ⟨K, hK⟩ := h2_lim.bddAbove_range
  have h2 (t : ℕ) : Integrable (fun ω => absMass (X t ω) ^ 2) P ∧
      (∫ ω, absMass (X t ω) ^ 2 ∂P) ≤ max K 0 := by
    have he : (fun ω => absMass (torusVector W Y F (N t) (u t) ω) ^ 2) =ᵐ[P]
        fun ω => absMass (X t ω) ^ 2 := by
      filter_upwards [hx t] with ω hω
      rw [hω]
    obtain ⟨hi, hval⟩ := torus_absMass_sq hd (hn t) hS hR hb hF hFb (hsub t)
    refine ⟨hi.congr he, ?_⟩
    rw [← integral_congr_ae he, hval]
    exact le_trans (hK (Set.mem_range_self t)) (le_max_left _ _)
  have hc' := tendsto_integral_of_weak_mass (fun t => (hm t).measurable_mk) hmap hl
    (le_max_right K 0) h2 hg hc hGb
  apply hc'.congr' (Eventually.of_forall fun t => integral_congr_ae ?_)
  filter_upwards [hx t] with ω hω
  exact congrArg G hω.symm

theorem uniform_torus_window_cost (hd : 3 ≤ d) (hS : BrownianSample P W Y (phase d))
    {R : ℝ} {b : ℝ≥0∞} (hR : 0 < R) (hb : b ≠ ∞)
    (hF : ∀ i, Measurable (F i))
    (hFb : ∀ i x, F i x ≤ b * (box (0 : Vec d) R).indicator 1 x)
    {Q : ProbabilityMeasure (Fin m → ℝ)} (hQ : IsWindowLimit F Q)
    {G : (Fin m → ℝ) → ℝ} (hg : Continuous G)
    {C : ℝ} (hc : 0 < C) (hGb : ∀ x, |G x| ≤ C * (1 + absMass x))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ (n : ℕ) in atTop, ∀ a : Vec d, box a R ⊆ box (0 : Vec d) (n : ℝ) →
      |(∫ ω, G (torusVector W Y F n a ω) ∂P) - ∫ x, G x ∂(Q : Measure (Fin m → ℝ))| < ε := by
  rw [eventually_atTop]
  by_contra! hbad
  have hfail (t : ℕ) := hbad (t + 1)
  choose N hN u hu using hfail
  have ht : Tendsto N atTop atTop := by
    refine tendsto_atTop.2 fun k => ?_
    filter_upwards [eventually_ge_atTop k] with t hkt
    exact hkt.trans ((Nat.le_succ t).trans (hN t))
  have hpos (t : ℕ) : 0 < N t := (Nat.succ_pos t).trans_le (hN t)
  have hl := torus_window_cost hd hS hR hb hF hFb ht hpos (fun t => (hu t).1) hQ hg hc hGb
  obtain ⟨t, ht'⟩ := (Metric.tendsto_nhds.mp hl ε hε).exists
  rw [Real.dist_eq] at ht'
  exact (hu t).2.not_gt ht'

omit [MeasurableSpace Ω] in
lemma torusCellMass_eq_torusVector {r δ : ℝ} (D : BoxMesh d r δ)
    (W : Motion d Ω) (Y : ℕ → Ω → Vec d) (n : ℕ) (a : Vec d) (ω : Ω) :
    cellMass (blowUp (n : ℝ) (torusOccupation W Y (gridTime d n) ω)) (D.atCorner a) =
      torusVector W Y (massTests D.cell) n a ω := by
  funext i
  have he : (fun x : Vec d => massTests D.cell i (-a + x)) =
      (D.atCorner a i).indicator (1 : Vec d → ℝ≥0∞) := by
    funext x
    by_cases hx : x ∈ D.atCorner a i
    · have hx' : -a + x ∈ D.cell i := hx
      simp [massTests, hx, hx']
    · have hx' : -a + x ∉ D.cell i := hx
      simp [massTests, hx, hx']
  rw [torusVector, scaledTorusTest, he, lintegral_indicator_one (D.atCorner_meas a i)]
  rfl

/-- Torus analogue of `MovingMesh.BoxMesh.uniform`: for any fixed mesh `D : BoxMesh d r δ` and
limiting law `Q` satisfying `IsWindowLimit (massTests D.cell) Q`, the torus expected mesh cost
converges uniformly over all translated boxes `box a r ⊆ box 0 n` to `D.limitCost p Q`. -/
theorem BoxMesh.torus_uniform {r δ : ℝ} (D : BoxMesh d r δ)
    (hd : 3 ≤ d) (hr : 0 < r) (hS : BrownianSample P W Y (phase d))
    {Q : ProbabilityMeasure (Fin D.size → ℝ)} (hQ : IsWindowLimit (massTests D.cell) Q)
    (p : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ (n : ℕ) in atTop, ∀ a : Vec d, box a r ⊆ box (0 : Vec d) (n : ℝ) →
      |D.mean P (fun ω => blowUp (n : ℝ) (torusOccupation W Y (gridTime d n) ω)) p a -
        D.limitCost p Q| < ε := by
  have hFb : ∀ i x, massTests D.cell i x ≤ (1 : ℝ≥0∞) * (box (0 : Vec d) r).indicator 1 x := by
    intro i x
    by_cases hx : x ∈ D.cell i
    · simp only [massTests, Set.indicator_of_mem hx, Set.indicator_of_mem (D.subset i hx),
        Pi.one_apply, one_mul, le_rfl]
    · simp [massTests, hx]
  have hmeas : ∀ i, Measurable (massTests D.cell i) :=
    fun i => measurable_const.indicator (D.meas i)
  have hGb (x : Fin D.size → ℝ) :
      |meshCost p D.point D.weights x| ≤ meshBound D.point p * (1 + absMass x) := by
    rw [abs_of_nonneg (meshCost_nonneg p D.point D.weights x)]
    exact meshCost_linear_le p D.point D.weights_nonneg (D.weights_sum hr) x
  filter_upwards [uniform_torus_window_cost hd hS hr (by simp : (1 : ℝ≥0∞) ≠ ∞) hmeas hFb hQ
    (continuous_meshCost p D.point D.weights_nonneg (D.weights_sum hr))
    (meshBound_pos D.point p) hGb hε] with n hn
  intro a ha
  have hmean :
      D.mean P (fun ω => blowUp (n : ℝ) (torusOccupation W Y (gridTime d n) ω)) p a =
        ∫ ω, meshCost p D.point D.weights
          (torusVector W Y (massTests D.cell) n a ω) ∂P := by
    unfold BoxMesh.mean
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    dsimp only
    rw [meshCost_translate, torusCellMass_eq_torusVector D W Y n a ω]
  rw [hmean]
  exact hn a ha

end

end SharpTorus
