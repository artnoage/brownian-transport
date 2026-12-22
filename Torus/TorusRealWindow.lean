module

public import Torus.TorusWindowLaw
public import Torus.PowerMesh
public import Torus.RationalCosts
public import Torus.GridSize
public import Torus.Compat

@[expose] public section

namespace SharpTorus

open Filter MeasureTheory ProbabilityTheory OMA.S_arxiv_2307_10325
open scoped NNReal ENNReal BigOperators Topology

noncomputable section

variable {d m : ℕ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  {W : Motion d Ω} {Y : ℕ → Ω → Vec d} {F : Fin m → Vec d → ℝ≥0∞}

/-! ### Section 1: Exact real-horizon moments and convergence -/

lemma lengthAt_budget {d : ℕ} (hd : 3 ≤ d) {T : ℝ} (hT : 0 < T) :
    lengthAt d T ^ 2 * T = lengthAt d T ^ d := by
  calc
    lengthAt d T ^ 2 * T = lengthAt d T ^ 2 * lengthAt d T ^ (d - 2) := by
      rw [lengthAt_pow_sub_two hd hT]
    _ = lengthAt d T ^ (2 + (d - 2)) := (pow_add _ _ _).symm
    _ = lengthAt d T ^ d := by rw [show 2 + (d - 2) = d by omega]

lemma lengthAt_rpow_sub_two {d : ℕ} (hd : 3 ≤ d) {L : ℝ} (hL : 0 < L) :
    lengthAt d (L ^ (d - 2)) = L := by
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hcast : ((d - 2 : ℕ) : ℝ) = (d : ℝ) - 2 := Nat.cast_sub (by omega)
  unfold lengthAt
  rw [← Real.rpow_natCast, ← Real.rpow_mul hL.le, hcast, one_div,
    mul_inv_cancel₀ (by linarith : (d : ℝ) - 2 ≠ 0), Real.rpow_one]

/-- Real-valued linear observable of the blown-up torus occupation at arbitrary real time `T`
and matching side `lengthAt d T`. -/
def scaledTorusTestReal {d : ℕ} {Ω : Type} (W : Motion d Ω) (Y : ℕ → Ω → Vec d) (T : ℝ)
    (V : Vec d → ℝ≥0∞) (ω : Ω) : ℝ :=
  (∫⁻ x, V x ∂blowUp (lengthAt d T) (torusOccupation W Y T ω)).toReal

lemma aemeasurable_scaledTorusTestReal_enn {d : ℕ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {W : Motion d Ω} {Y : ℕ → Ω → Vec d} (hS : BrownianSample P W Y (phase d))
    {V : Vec d → ℝ≥0∞} (hV : Measurable V) (T : ℝ) :
    AEMeasurable (fun ω => ∫⁻ x, V x ∂blowUp (lengthAt d T) (torusOccupation W Y T ω)) P :=
  (Measure.measurable_lintegral hV).comp_aemeasurable
    ((measurable_blowUp (lengthAt d T)).comp_aemeasurable
      (brownianSample_aemeasurable_torusOccupation hS T))

lemma aemeasurable_scaledTorusTestReal {d : ℕ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {W : Motion d Ω} {Y : ℕ → Ω → Vec d} (hS : BrownianSample P W Y (phase d))
    {V : Vec d → ℝ≥0∞} (hV : Measurable V) (T : ℝ) :
    AEMeasurable (scaledTorusTestReal W Y T V) P :=
  ENNReal.measurable_toReal.comp_aemeasurable (aemeasurable_scaledTorusTestReal_enn hS hV T)

/-- Exact `k`-th moment of `scaledTorusTestReal W Y T (fun x => V (-a + x))` on any translated
box `box a R ⊆ box 0 (lengthAt d T)` for arbitrary real time `T > 0`, completely independent
of the translation `a`. -/
theorem scaledTorusTestReal_moment {d : ℕ} (hd : 3 ≤ d) {T : ℝ} (hT : 0 < T)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {W : Motion d Ω} {Y : ℕ → Ω → Vec d} (hS : BrownianSample P W Y (phase d))
    {V : Vec d → ℝ≥0∞} {R : ℝ} {b : ℝ≥0∞} (hR : 0 < R) (hb : b ≠ ∞)
    (hV : Measurable V) (hVb : ∀ x, V x ≤ b * (box (0 : Vec d) R).indicator 1 x)
    {a : Vec d} (hsub : box a R ⊆ box (0 : Vec d) (lengthAt d T)) (k : ℕ) :
    (∫⁻ ω, (∫⁻ x, V (-a + x) ∂blowUp (lengthAt d T) (torusOccupation W Y T ω)) ^ k ∂P) ≠ ∞ ∧
    Integrable (fun ω => scaledTorusTestReal W Y T (fun x => V (-a + x)) ω ^ k) P ∧
    (∫ ω, scaledTorusTestReal W Y T (fun x => V (-a + x)) ω ^ k ∂P) =
      (k.factorial : ℝ) * torusOrdered d (lengthAt d T) (box (0 : Vec d) R)
        (fun x => (V x).toReal) k (lengthAt d T ^ d) := by
  have hd_pos : 0 < d := by omega
  let L : ℝ := lengthAt d T
  have hL : 0 < L := Real.rpow_pos_of_pos hT _
  have hRL : R ≤ L := le_of_box_subset hd_pos hL hR hsub
  let Va : Vec d → ℝ≥0∞ := fun x => V (-a + x)
  have hVa_meas : Measurable Va := hV.comp (measurable_const.add measurable_id)
  have hVa_b : ∀ x, Va x ≤ b * (box a R).indicator 1 x := by
    intro x
    have hmem : -a + x ∈ box (0 : Vec d) R ↔ x ∈ box a R := by
      simp only [mem_box, Pi.add_apply, Pi.neg_apply, Pi.zero_apply, zero_add]
      exact forall_congr' fun j =>
        ⟨fun h => ⟨by linarith, by linarith⟩, fun h => ⟨by linarith, by linarith⟩⟩
    have h1 := hVb (-a + x)
    by_cases hx : x ∈ box a R
    · rw [Set.indicator_of_mem (hmem.mpr hx)] at h1
      rw [Set.indicator_of_mem hx]
      exact h1
    · rw [Set.indicator_of_notMem (mt hmem.mp hx)] at h1
      rw [Set.indicator_of_notMem hx]
      exact h1
  let VaR : Vec d → ℝ := fun x => (Va x).toReal
  have hVaR_meas : Measurable VaR := ENNReal.measurable_toReal.comp hVa_meas
  have hVaR_nn : ∀ x ∈ box a R, 0 ≤ VaR x := fun _ _ => ENNReal.toReal_nonneg
  have hVaR_le : ∀ x ∈ box a R, VaR x ≤ b.toReal := fun x hx => by
    have h1 := hVa_b x
    rw [Set.indicator_of_mem hx, Pi.one_apply, mul_one] at h1
    exact ENNReal.toReal_mono hb h1
  have hbox_eq : boxTestENN (box a R) VaR = Va := boxTestENN_toReal_eq hb hVa_b
  have hmom_enn :
      (∫⁻ ω, (∫⁻ x, Va x ∂blowUp L (torusOccupation W Y T ω)) ^ k ∂P) =
        ENNReal.ofReal ((k.factorial : ℝ) *
          torusOrdered d L (box (0 : Vec d) R) (fun x => (V x).toReal) k (L ^ d)) := by
    rw [torus_path_moment hL hS hVa_meas k T, lengthAt_budget hd hT, ← hbox_eq,
      lintegral_timeTail_periodicLift_eq_ofReal_torusOrdered hd_pos hL hR ENNReal.toReal_nonneg
        hsub hVaR_meas hVaR_nn hVaR_le k (pow_nonneg hL.le d)]
    have htr : torusOrdered d L (box a R) VaR k (L ^ d) =
        torusOrdered d L (box (0 : Vec d) R) (fun x => (V x).toReal) k (L ^ d) :=
      torusOrdered_translate L R a (fun x => (V x).toReal) k (L ^ d)
    rw [htr, ← ENNReal.ofReal_natCast k.factorial,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg k.factorial)]
  have hfin :
      (∫⁻ ω, (∫⁻ x, Va x ∂blowUp L (torusOccupation W Y T ω)) ^ k ∂P) ≠ ∞ := by
    rw [hmom_enn]
    exact ENNReal.ofReal_ne_top
  have hm := (aemeasurable_scaledTorusTestReal_enn hS hVa_meas T).pow_const k
  have hVR_nn : ∀ x ∈ box (0 : Vec d) R, 0 ≤ (V x).toReal := fun _ _ => ENNReal.toReal_nonneg
  have hVR_le : ∀ x ∈ box (0 : Vec d) R, (V x).toReal ≤ b.toReal := fun x hx => by
    have h1 := hVb x
    rw [Set.indicator_of_mem hx, Pi.one_apply, mul_one] at h1
    exact ENNReal.toReal_mono hb h1
  have hord_nn : 0 ≤ torusOrdered d L (box (0 : Vec d) R) (fun x => (V x).toReal) k (L ^ d) :=
    (torusOrdered_bounds hL hR.le hRL ENNReal.toReal_nonneg hVR_nn hVR_le k (L ^ d)).1
  refine ⟨hfin, ?_, ?_⟩
  · simpa only [scaledTorusTestReal, ENNReal.toReal_pow] using
      integrable_toReal_of_lintegral_ne_top hm hfin
  · simp_rw [scaledTorusTestReal, ← ENNReal.toReal_pow]
    rw [integral_toReal hm (ae_lt_top' hm hfin), hmom_enn,
      ENNReal.toReal_ofReal (mul_nonneg (Nat.cast_nonneg k.factorial) hord_nn)]

/-- Convergence of the `k`-th moment of `scaledTorusTestReal` along any diverging sequence
of positive real horizons `S t → ∞` and translated boxes `box (a t) R ⊆ box 0 (lengthAt d (S t))`. -/
theorem scaledTorusTestReal_tendsto {d : ℕ} (hd : 3 ≤ d)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {W : Motion d Ω} {Y : ℕ → Ω → Vec d} (hS : BrownianSample P W Y (phase d))
    {V : Vec d → ℝ≥0∞} {R : ℝ} {b : ℝ≥0∞} (hR : 0 < R) (hb : b ≠ ∞)
    (hV : Measurable V) (hVb : ∀ x, V x ≤ b * (box (0 : Vec d) R).indicator 1 x)
    {S : ℕ → ℝ} (hS_lim : Tendsto S atTop atTop) (hS_pos : ∀ t, 0 < S t)
    {a : ℕ → Vec d} (hsub : ∀ t, box (a t) R ⊆ box (0 : Vec d) (lengthAt d (S t))) (k : ℕ) :
    Tendsto (fun t => ∫ ω, scaledTorusTestReal W Y (S t) (fun x => V (-a t + x)) ω ^ k ∂P)
      atTop (𝓝 (chainMoment (realChain V) k)) := by
  let VR : Vec d → ℝ := fun x => (V x).toReal
  have hVR_meas : Measurable VR := ENNReal.measurable_toReal.comp hV
  have hVR_nn : ∀ x ∈ box (0 : Vec d) R, 0 ≤ VR x := fun _ _ => ENNReal.toReal_nonneg
  have hVR_le : ∀ x ∈ box (0 : Vec d) R, VR x ≤ b.toReal := fun x hx => by
    have h1 := hVb x
    rw [Set.indicator_of_mem hx, Pi.one_apply, mul_one] at h1
    exact ENNReal.toReal_mono hb h1
  have hbox_eq : boxTestENN (box (0 : Vec d) R) VR = V := boxTestENN_toReal_eq hb hVb
  have hL_lim : Tendsto (fun t => lengthAt d (S t)) atTop atTop :=
    (lengthAt_tendsto hd).comp hS_lim
  have hlim := (tendsto_torusOrdered hd hR ENNReal.toReal_nonneg hVR_meas hVR_nn hVR_le k).comp hL_lim
  rw [hbox_eq] at hlim
  refine hlim.congr fun t => ?_
  exact (scaledTorusTestReal_moment hd (hS_pos t) hS hR hb hV hVb (hsub t) k).2.2.symm

/-! ### Section 2: Real-horizon torus window law and uniform mesh-cost convergence -/

/-- Local test vector of the blown-up torus occupation at real time `T` shifted by `a`. -/
def torusVectorReal (W : Motion d Ω) (Y : ℕ → Ω → Vec d)
    (F : Fin m → Vec d → ℝ≥0∞) (T : ℝ) (a : Vec d) (ω : Ω) (i : Fin m) : ℝ :=
  scaledTorusTestReal W Y T (fun x => F i (-a + x)) ω

lemma aemeasurable_torusVectorReal (hS : BrownianSample P W Y (phase d))
    (hF : ∀ i, Measurable (F i)) (T : ℝ) (a : Vec d) :
    AEMeasurable (torusVectorReal W Y F T a) P :=
  AEMeasurable.of_eval fun i =>
    aemeasurable_scaledTorusTestReal hS ((hF i).comp (measurable_const.add measurable_id)) T

/-- Law of `torusVectorReal W Y F T a` as a `ProbabilityMeasure (Fin m → ℝ)`. -/
def torusWindowLawReal (hS : BrownianSample P W Y (phase d))
    (hF : ∀ i, Measurable (F i)) (T : ℝ) (a : Vec d) : ProbabilityMeasure (Fin m → ℝ) :=
  have : IsProbabilityMeasure P := brownianSample_isProbabilityMeasure hS
  ⟨P.map (torusVectorReal W Y F T a),
    SharpTorus.isProbabilityMeasure_map (aemeasurable_torusVectorReal hS hF T a)⟩

theorem torusWindowLawReal_nonneg (hS : BrownianSample P W Y (phase d))
    (hF : ∀ i, Measurable (F i)) (T : ℝ) (a : Vec d) :
    ∀ᵐ x ∂(torusWindowLawReal hS hF T a : Measure (Fin m → ℝ)), ∀ i, 0 ≤ x i := by
  have he : MeasurableSet {x : Fin m → ℝ | ∀ i, 0 ≤ x i} := by
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i => measurableSet_le measurable_const (measurable_pi_apply i)
  apply (ae_map_iff (aemeasurable_torusVectorReal hS hF T a) he).mpr
  exact ae_of_all _ fun _ _ => ENNReal.toReal_nonneg

lemma torusVectorReal_projection (hd : 3 ≤ d) {T : ℝ} (hT : 0 < T)
    (hS : BrownianSample P W Y (phase d)) {R : ℝ} {b : ℝ≥0∞} (hR : 0 < R) (hb : b ≠ ∞)
    (hF : ∀ i, Measurable (F i))
    (hFb : ∀ i x, F i x ≤ b * (box (0 : Vec d) R).indicator 1 x)
    {a : Vec d} (hsub : box a R ⊆ box (0 : Vec d) (lengthAt d T)) (c : Fin m → ℕ) :
    (fun ω => natLinComb c (torusVectorReal W Y F T a ω)) =ᵐ[P]
      scaledTorusTestReal W Y T (fun x => testSum F c (-a + x)) := by
  have hfin : ∀ i : Fin m, ∀ᵐ ω ∂P,
      (∫⁻ x, F i (-a + x) ∂blowUp (lengthAt d T) (torusOccupation W Y T ω)) ≠ ∞ := by
    intro i
    have h1 := (scaledTorusTestReal_moment hd hT hS hR hb (hF i) (hFb i) hsub 1).1
    have hm := aemeasurable_scaledTorusTestReal_enn hS
      (V := fun x => F i (-a + x)) ((hF i).comp (measurable_const.add measurable_id)) T
    have hlt := ae_lt_top' hm (by simpa only [pow_one] using h1)
    exact hlt.mono fun _ h => h.ne
  filter_upwards [ae_all_iff.mpr hfin] with ω hω
  simp only [natLinComb, torusVectorReal, scaledTorusTestReal, testSum]
  rw [lintegral_finsetSum (f := fun i x => (c i : ℝ≥0∞) * F i (-a + x)) Finset.univ
    fun i _ => measurable_const.mul ((hF i).comp (measurable_const.add measurable_id))]
  rw [ENNReal.toReal_sum]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [lintegral_const_mul' _ _ (by simp), ENNReal.toReal_mul, ENNReal.toReal_natCast]
  · intro i _
    rw [lintegral_const_mul' _ _ (by simp)]
    exact ENNReal.mul_ne_top (by simp) (hω i)

theorem torusWindowLawReal_moment (hd : 3 ≤ d) {T : ℝ} (hT : 0 < T)
    (hS : BrownianSample P W Y (phase d)) {R : ℝ} {b : ℝ≥0∞} (hR : 0 < R) (hb : b ≠ ∞)
    (hF : ∀ i, Measurable (F i))
    (hFb : ∀ i x, F i x ≤ b * (box (0 : Vec d) R).indicator 1 x)
    {a : Vec d} (hsub : box a R ⊆ box (0 : Vec d) (lengthAt d T)) (c : Fin m → ℕ) (k : ℕ) :
    Integrable (fun x => natLinComb c x ^ k)
      (torusWindowLawReal hS hF T a : Measure (Fin m → ℝ)) ∧
    (∫ x, natLinComb c x ^ k ∂(torusWindowLawReal hS hF T a : Measure (Fin m → ℝ))) =
      (k.factorial : ℝ) * torusOrdered d (lengthAt d T) (box (0 : Vec d) R)
        (fun x => (testSum F c x).toReal) k (lengthAt d T ^ d) := by
  have hm := aemeasurable_torusVectorReal hS hF T a
  have hg := ((continuous_natLinComb c).pow k).aestronglyMeasurable
    (μ := P.map (torusVectorReal W Y F T a))
  have he : ((fun x => natLinComb c x ^ k) ∘ torusVectorReal W Y F T a) =ᵐ[P]
      (fun ω => scaledTorusTestReal W Y T (fun x => testSum F c (-a + x)) ω ^ k) := by
    filter_upwards [torusVectorReal_projection hd hT hS hR hb hF hFb hsub c] with ω hω
    exact congrArg (· ^ k) hω
  have hsum_meas : Measurable (testSum F c) :=
    Finset.measurable_fun_sum _ fun i _ => measurable_const.mul (hF i)
  obtain ⟨hcb, hVb⟩ := testSum_boxBound hb hFb c
  obtain ⟨_, hi, hval⟩ := scaledTorusTestReal_moment hd hT hS hR hcb hsum_meas hVb hsub k
  refine ⟨(integrable_map_measure hg hm).mpr (hi.congr he.symm), ?_⟩
  exact (integral_map hm hg).trans ((integral_congr_ae he).trans hval)

/-- Weak convergence of `torusWindowLawReal` along any sequence of positive real horizons
`S t → ∞` and translated boxes `box (u t) R ⊆ box 0 (lengthAt d (S t))` to the unique
`IsWindowLimit F Q`. -/
theorem torus_window_law_real (hd : 3 ≤ d) (hS : BrownianSample P W Y (phase d))
    {R : ℝ} {b : ℝ≥0∞} (hR : 0 < R) (hb : b ≠ ∞)
    (hF : ∀ i, Measurable (F i))
    (hFb : ∀ i x, F i x ≤ b * (box (0 : Vec d) R).indicator 1 x)
    {S : ℕ → ℝ} (hS_lim : Tendsto S atTop atTop) (hS_pos : ∀ t, 0 < S t)
    {u : ℕ → Vec d} (hsub : ∀ t, box (u t) R ⊆ box (0 : Vec d) (lengthAt d (S t))) :
    ∃ Q : ProbabilityMeasure (Fin m → ℝ), IsWindowLimit F Q ∧
      Tendsto (fun t => torusWindowLawReal hS hF (S t) (u t)) atTop (𝓝 Q) := by
  have hW : WindowTests F := windowTests_of_boxBound hb hF hFb
  have hh (c : Fin m → ℕ) (k : ℕ) (t : ℕ) :=
    torusWindowLawReal_moment hd (hS_pos t) hS hR hb hF hFb (hsub t) c k
  have hlim : ∀ (c : Fin m → ℕ) (k : ℕ),
      Tendsto (fun t => ∫ x, natLinComb c x ^ k ∂(torusWindowLawReal hS hF (S t) (u t) :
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
      ((lengthAt_tendsto hd).comp hS_lim)
    rw [hbox_eq] at hord
    exact hord.congr fun t => (hh c k t).2.symm
  obtain ⟨Q, ⟨hQ, h0, hM⟩, _⟩ := tendsto_of_factorial_moments
    (fun t => torusWindowLawReal hS hF (S t) (u t))
    (fun t => torusWindowLawReal_nonneg hS hF (S t) (u t))
    (windowMoment F) (fun c => (hW.sum c).factorial hd)
    (fun c k => ⟨fun t => (hh c k t).1, hlim c k⟩)
  exact ⟨Q, ⟨h0, hM⟩, hQ⟩

theorem torus_absMass_sq_real (hd : 3 ≤ d) {T : ℝ} (hT : 0 < T)
    (hS : BrownianSample P W Y (phase d)) {R : ℝ} {b : ℝ≥0∞} (hR : 0 < R) (hb : b ≠ ∞)
    (hF : ∀ i, Measurable (F i))
    (hFb : ∀ i x, F i x ≤ b * (box (0 : Vec d) R).indicator 1 x)
    {a : Vec d} (hsub : box a R ⊆ box (0 : Vec d) (lengthAt d T)) :
    Integrable (fun ω => absMass (torusVectorReal W Y F T a ω) ^ 2) P ∧
    (∫ ω, absMass (torusVectorReal W Y F T a ω) ^ 2 ∂P) =
      (Nat.factorial 2 : ℝ) * torusOrdered d (lengthAt d T) (box (0 : Vec d) R)
        (fun x => (testSum F 1 x).toReal) 2 (lengthAt d T ^ d) := by
  have he (ω : Ω) : absMass (torusVectorReal W Y F T a ω) =
      natLinComb 1 (torusVectorReal W Y F T a ω) := by
    simp only [absMass, natLinComb, Pi.one_apply, Nat.cast_one, one_mul]
    exact Finset.sum_congr rfl fun i _ => abs_of_nonneg ENNReal.toReal_nonneg
  simp_rw [he]
  have hsum_meas : Measurable (testSum F 1) :=
    Finset.measurable_fun_sum _ fun i _ => measurable_const.mul (hF i)
  obtain ⟨hcb, hVb⟩ := testSum_boxBound hb hFb 1
  obtain ⟨_, hi, hval⟩ := scaledTorusTestReal_moment hd hT hS hR hcb hsum_meas hVb hsub 2
  have ha := torusVectorReal_projection hd hT hS hR hb hF hFb hsub 1
  have heq : (fun ω => natLinComb 1 (torusVectorReal W Y F T a ω) ^ 2) =ᵐ[P]
      (fun ω => scaledTorusTestReal W Y T (fun x => testSum F 1 (-a + x)) ω ^ 2) := by
    filter_upwards [ha] with ω hω
    exact congrArg (· ^ 2) hω
  exact ⟨hi.congr heq.symm, (integral_congr_ae heq).trans hval⟩

theorem torus_window_cost_real (hd : 3 ≤ d) (hS : BrownianSample P W Y (phase d))
    {R : ℝ} {b : ℝ≥0∞} (hR : 0 < R) (hb : b ≠ ∞)
    (hF : ∀ i, Measurable (F i))
    (hFb : ∀ i x, F i x ≤ b * (box (0 : Vec d) R).indicator 1 x)
    {S : ℕ → ℝ} (hS_lim : Tendsto S atTop atTop) (hS_pos : ∀ t, 0 < S t)
    {u : ℕ → Vec d} (hsub : ∀ t, box (u t) R ⊆ box (0 : Vec d) (lengthAt d (S t)))
    {Q : ProbabilityMeasure (Fin m → ℝ)} (hQ : IsWindowLimit F Q)
    {G : (Fin m → ℝ) → ℝ} (hg : Continuous G)
    {C : ℝ} (hc : 0 < C) (hGb : ∀ x, |G x| ≤ C * (1 + absMass x)) :
    Tendsto (fun t => ∫ ω, G (torusVectorReal W Y F (S t) (u t) ω) ∂P)
      atTop (𝓝 (∫ x, G x ∂(Q : Measure (Fin m → ℝ)))) := by
  have : IsProbabilityMeasure P := brownianSample_isProbabilityMeasure hS
  have hW : WindowTests F := windowTests_of_boxBound hb hF hFb
  obtain ⟨Q', hQ', hl⟩ := torus_window_law_real hd hS hR hb hF hFb hS_lim hS_pos hsub
  rw [hQ'.unique hQ hd hW] at hl
  have hm (t : ℕ) := aemeasurable_torusVectorReal hS hF (S t) (u t)
  let X (t : ℕ) := (hm t).mk (torusVectorReal W Y F (S t) (u t))
  have hx (t : ℕ) : torusVectorReal W Y F (S t) (u t) =ᵐ[P] X t := (hm t).ae_eq_mk
  have hmap (t : ℕ) :
      (torusWindowLawReal hS hF (S t) (u t) : Measure (Fin m → ℝ)) = P.map (X t) :=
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
    ((lengthAt_tendsto hd).comp hS_lim)
  obtain ⟨K, hK⟩ := h2_lim.bddAbove_range
  have h2 (t : ℕ) : Integrable (fun ω => absMass (X t ω) ^ 2) P ∧
      (∫ ω, absMass (X t ω) ^ 2 ∂P) ≤ max K 0 := by
    have he : (fun ω => absMass (torusVectorReal W Y F (S t) (u t) ω) ^ 2) =ᵐ[P]
        fun ω => absMass (X t ω) ^ 2 := by
      filter_upwards [hx t] with ω hω
      rw [hω]
    obtain ⟨hi, hval⟩ := torus_absMass_sq_real hd (hS_pos t) hS hR hb hF hFb (hsub t)
    refine ⟨hi.congr he, ?_⟩
    rw [← integral_congr_ae he, hval]
    exact le_trans (hK (Set.mem_range_self t)) (le_max_left _ _)
  have hc' := tendsto_integral_of_weak_mass (fun t => (hm t).measurable_mk) hmap hl
    (le_max_right K 0) h2 hg hc hGb
  apply hc'.congr' (Eventually.of_forall fun t => integral_congr_ae ?_)
  filter_upwards [hx t] with ω hω
  exact congrArg G hω.symm

theorem uniform_torus_window_cost_real (hd : 3 ≤ d) (hS : BrownianSample P W Y (phase d))
    {R : ℝ} {b : ℝ≥0∞} (hR : 0 < R) (hb : b ≠ ∞)
    (hF : ∀ i, Measurable (F i))
    (hFb : ∀ i x, F i x ≤ b * (box (0 : Vec d) R).indicator 1 x)
    {Q : ProbabilityMeasure (Fin m → ℝ)} (hQ : IsWindowLimit F Q)
    {G : (Fin m → ℝ) → ℝ} (hg : Continuous G)
    {C : ℝ} (hc : 0 < C) (hGb : ∀ x, |G x| ≤ C * (1 + absMass x))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ (T : ℝ) in atTop, ∀ a : Vec d, box a R ⊆ box (0 : Vec d) (lengthAt d T) →
      |(∫ ω, G (torusVectorReal W Y F T a ω) ∂P) - ∫ x, G x ∂(Q : Measure (Fin m → ℝ))| < ε := by
  rw [eventually_atTop]
  by_contra! hbad
  have hfail (t : ℕ) := hbad ((t : ℝ) + 1)
  choose S hS_ge u hu using hfail
  have ht : Tendsto S atTop atTop := by
    refine tendsto_atTop.2 fun M => ?_
    obtain ⟨k, hk⟩ := exists_nat_ge M
    filter_upwards [eventually_ge_atTop k] with t hkt
    have hkt' : (k : ℝ) ≤ (t : ℝ) := by exact_mod_cast hkt
    linarith [hS_ge t]
  have hpos (t : ℕ) : 0 < S t := by linarith [hS_ge t, Nat.cast_nonneg (α := ℝ) t]
  have hl := torus_window_cost_real hd hS hR hb hF hFb ht hpos (fun t => (hu t).1) hQ hg hc hGb
  obtain ⟨t, ht'⟩ := (Metric.tendsto_nhds.mp hl ε hε).exists
  rw [Real.dist_eq] at ht'
  exact (hu t).2.not_gt ht'

omit [MeasurableSpace Ω] in
lemma torusCellMassReal_eq_torusVectorReal {r δ : ℝ} (D : BoxMesh d r δ)
    (W : Motion d Ω) (Y : ℕ → Ω → Vec d) (T : ℝ) (a : Vec d) (ω : Ω) :
    cellMass (blowUp (lengthAt d T) (torusOccupation W Y T ω)) (D.atCorner a) =
      torusVectorReal W Y (massTests D.cell) T a ω := by
  funext i
  have he : (fun x : Vec d => massTests D.cell i (-a + x)) =
      (D.atCorner a i).indicator (1 : Vec d → ℝ≥0∞) := by
    funext x
    by_cases hx : x ∈ D.atCorner a i
    · have hx' : -a + x ∈ D.cell i := hx
      simp [massTests, hx, hx']
    · have hx' : -a + x ∉ D.cell i := hx
      simp [massTests, hx, hx']
  rw [torusVectorReal, scaledTorusTestReal, he, lintegral_indicator_one (D.atCorner_meas a i)]
  rfl

/-- Real-horizon torus analogue of `MovingMesh.BoxMesh.uniform` and `BoxMesh.torus_uniform`:
for any fixed mesh `D : BoxMesh d r δ` and limiting law `Q` satisfying
`IsWindowLimit (massTests D.cell) Q`, the torus expected mesh cost converges uniformly over all
translated boxes `box a r ⊆ box 0 (lengthAt d T)` as `T → ∞` in `ℝ`. -/
theorem BoxMesh.torus_uniform_real {r δ : ℝ} (D : BoxMesh d r δ)
    (hd : 3 ≤ d) (hr : 0 < r) (hS : BrownianSample P W Y (phase d))
    {Q : ProbabilityMeasure (Fin D.size → ℝ)} (hQ : IsWindowLimit (massTests D.cell) Q)
    (p : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ (T : ℝ) in atTop, ∀ a : Vec d, box a r ⊆ box (0 : Vec d) (lengthAt d T) →
      |D.mean P (fun ω => blowUp (lengthAt d T) (torusOccupation W Y T ω)) p a -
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
  filter_upwards [uniform_torus_window_cost_real hd hS hr (by simp : (1 : ℝ≥0∞) ≠ ∞) hmeas hFb hQ
    (continuous_meshCost p D.point D.weights_nonneg (D.weights_sum hr))
    (meshBound_pos D.point p) hGb hε] with T hT
  intro a ha
  have hmean :
      D.mean P (fun ω => blowUp (lengthAt d T) (torusOccupation W Y T ω)) p a =
        ∫ ω, meshCost p D.point D.weights
          (torusVectorReal W Y (massTests D.cell) T a ω) ∂P := by
    unfold BoxMesh.mean
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    dsimp only
    rw [meshCost_translate, torusCellMassReal_eq_torusVectorReal D W Y T a ω]
  rw [hmean]
  exact hT a ha

/-! ### Section 3: Real-horizon uniform box limit and `TorusRational id` for all `p > 0` -/

/-- Uniform local box-cost limit on the real-time torus for ALL powers `p > 0`
(`0 < p ≤ 1` and `1 ≤ p`), matching `ballBoxValue d p r`. -/
theorem uniform_torus_box_limit_real {r p ε : ℝ} (hd : 3 ≤ d) (hr : 0 < r) (hp : 0 < p)
    (hs : BrownianSample P W Y (phase d)) (hε : 0 < ε) :
    ∀ᶠ (T : ℝ) in atTop, ∀ a : Vec d, box a r ⊆ box (0 : Vec d) (lengthAt d T) →
      |expectedCost P (fun ω => blowUp (lengthAt d T) (torusOccupation W Y T ω))
        p (flatAt (lengthAt d T)) (box a r) - ballBoxValue d p r| < ε := by
  have : IsProbabilityMeasure P := brownianSample_isProbabilityMeasure hs
  have he : 0 < ε / 3 := by positivity
  obtain ⟨δ, hδ, hle⟩ := exists_mesh_radius_any d hp hr he
  obtain ⟨D⟩ := exists_box_mesh d hr hδ
  obtain ⟨U, hU, _⟩ := exists_unique_mass_law hd hr D.meas D.subset
  have hb : |D.limitCost p U - ballBoxValue d p r| ≤ ε / 3 := by
    rw [abs_sub_comm]
    exact (D.price_error_any hd hr hδ hp hU).trans hle
  filter_upwards [D.torus_uniform_real hd hr hs hU p he, eventually_gt_atTop (0 : ℝ),
    (lengthAt_tendsto hd).eventually (eventually_ge_atTop (2 * r))] with T hTn hTpos hL
  intro a ha
  have hl := torus_partition_law hd hs hTpos
  have H := (D.mean_error_any a hr hδ.le hp hl.meas (hl.mean (box_measurable _ _) ha)).trans hle
  have H' := (abs_sub_le _ _ _).trans_lt (add_lt_add_of_le_of_lt H (hTn a ha))
  have H'' := (abs_sub_le _ _ _).trans_lt (add_lt_add_of_lt_of_le H' hb)
  rw [show ε / 3 + ε / 3 + ε / 3 = ε by ring] at H''
  unfold expectedCost
  simp_rw [uniformCost_on_box _ _ a hL]
  exact H''

/-- `TorusRational τ M p P W Y` for any diverging horizon schedule `τ : ι → ℝ` and ALL
positive powers `p > 0`, using `FieldTransport M t b` at an arbitrary power `t` independent
of `p`. -/
theorem FieldTransport.torus_rational_of_tendsto {ι : Type} [Preorder ι] {τ : ι → ℝ}
    {M : CellModel d} {t p b : ℝ}
    (ht : FieldTransport M t b) (hτ : Tendsto τ atTop atTop)
    (hd : 3 ≤ d) (hp : 0 < p) (hM : M.FineMassIdentities)
    (hs : BrownianSample P W Y (phase d)) :
    TorusRational τ M p P W Y := by
  intro q hq ε hε
  have hpos : 0 < ε * (q : ℝ) ^ d := mul_pos hε (pow_pos hq d)
  filter_upwards [hτ.eventually (uniform_torus_box_limit_real hd hq hp hs hpos)] with i hi
  intro a ha
  have H := (abs_lt.mp (hi a ha)).2
  rw [ht.profile_price_any hd hp hM q hq] at H
  rw [add_mul]
  exact (sub_lt_iff_lt_add'.mp H).le

/-- Real-time `TorusRational id M p P W Y` for ALL positive powers `p > 0`, using
`FieldTransport M t b` at an arbitrary power `t` independent of `p`. -/
theorem FieldTransport.torus_rational_real {M : CellModel d} {t p b : ℝ}
    (ht : FieldTransport M t b) (hd : 3 ≤ d) (hp : 0 < p)
    (hM : M.FineMassIdentities) (hs : BrownianSample P W Y (phase d)) :
    TorusRational id M p P W Y :=
  ht.torus_rational_of_tendsto tendsto_id hd hp hM hs

end

end SharpTorus
