module

public import Torus.TwoScaleRepair
public import Torus.Cost
public import Torus.Tower
public import Torus.Compat

@[expose] public section

namespace SharpTorus

open Filter MeasureTheory ProbabilityTheory OMA.S_arxiv_2307_10325
open scoped NNReal ENNReal BigOperators Topology

noncomputable section

/-! ### Section 1: Elementary `L^p` Minkowski helpers and dyadic scale existence -/

section MinkowskiHelpers

/-- Real-valued `L^p` Minkowski inequality for nonnegative integrable functions via
`ENNReal.lintegral_Lp_add_le`. -/
theorem integral_rpow_inv_le_add {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {p : ℝ} (hp : 1 ≤ p) {U W V : Ω → ℝ}
    (hU_nn : ∀ ω, 0 ≤ U ω) (hW_nn : ∀ ω, 0 ≤ W ω) (hV_nn : ∀ ω, 0 ≤ V ω)
    (hU_int : Integrable U P) (hW_int : Integrable W P) (hV_int : Integrable V P)
    (hle : ∀ᵐ ω ∂P, (U ω) ^ p⁻¹ ≤ (W ω) ^ p⁻¹ + (V ω) ^ p⁻¹) :
    (∫ ω, U ω ∂P) ^ p⁻¹ ≤ (∫ ω, W ω ∂P) ^ p⁻¹ + (∫ ω, V ω ∂P) ^ p⁻¹ := by
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hpinv_nn : 0 ≤ p⁻¹ := inv_nonneg.mpr hp_pos.le
  let f : Ω → ℝ≥0∞ := fun ω => ENNReal.ofReal ((W ω) ^ p⁻¹)
  let g : Ω → ℝ≥0∞ := fun ω => ENNReal.ofReal ((V ω) ^ p⁻¹)
  have hf_meas : AEMeasurable f P :=
    ENNReal.measurable_ofReal.comp_aemeasurable (hW_int.aemeasurable.pow_const p⁻¹)
  have hg_meas : AEMeasurable g P :=
    ENNReal.measurable_ofReal.comp_aemeasurable (hV_int.aemeasurable.pow_const p⁻¹)
  have hf_pow : ∀ ω, (f ω) ^ p = ENNReal.ofReal (W ω) := fun ω => by
    dsimp only [f]
    rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (hW_nn ω) p⁻¹) hp_pos.le,
      Real.rpow_inv_rpow (hW_nn ω) hp_pos.ne']
  have hg_pow : ∀ ω, (g ω) ^ p = ENNReal.ofReal (V ω) := fun ω => by
    dsimp only [g]
    rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (hV_nn ω) p⁻¹) hp_pos.le,
      Real.rpow_inv_rpow (hV_nn ω) hp_pos.ne']
  have hpt : (fun ω => ENNReal.ofReal (U ω)) ≤ᵐ[P] fun ω => (f ω + g ω) ^ p := by
    filter_upwards [hle] with ω hω
    have h1 : ENNReal.ofReal ((U ω) ^ p⁻¹) ≤ f ω + g ω := by
      dsimp only [f, g]
      rw [← ENNReal.ofReal_add (Real.rpow_nonneg (hW_nn ω) p⁻¹) (Real.rpow_nonneg (hV_nn ω) p⁻¹)]
      exact ENNReal.ofReal_le_ofReal hω
    have h2 : (ENNReal.ofReal ((U ω) ^ p⁻¹)) ^ p ≤ (f ω + g ω) ^ p :=
      ENNReal.rpow_le_rpow h1 hp_pos.le
    rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (hU_nn ω) p⁻¹) hp_pos.le,
      Real.rpow_inv_rpow (hU_nn ω) hp_pos.ne'] at h2
    exact h2
  have hmink := ENNReal.lintegral_Lp_add_le hf_meas hg_meas hp
  rw [one_div] at hmink
  have hstep :
      (∫⁻ ω, ENNReal.ofReal (U ω) ∂P) ^ p⁻¹ ≤
        (∫⁻ ω, ENNReal.ofReal (W ω) ∂P) ^ p⁻¹ + (∫⁻ ω, ENNReal.ofReal (V ω) ∂P) ^ p⁻¹ := by
    calc
      (∫⁻ ω, ENNReal.ofReal (U ω) ∂P) ^ p⁻¹
          ≤ (∫⁻ ω, (f ω + g ω) ^ p ∂P) ^ p⁻¹ :=
            ENNReal.rpow_le_rpow (lintegral_mono_ae hpt) hpinv_nn
      _ ≤ (∫⁻ ω, (f ω) ^ p ∂P) ^ p⁻¹ + (∫⁻ ω, (g ω) ^ p ∂P) ^ p⁻¹ := hmink
      _ = (∫⁻ ω, ENNReal.ofReal (W ω) ∂P) ^ p⁻¹ + (∫⁻ ω, ENNReal.ofReal (V ω) ∂P) ^ p⁻¹ := by
            simp_rw [hf_pow, hg_pow]
  have hIU : ∫⁻ ω, ENNReal.ofReal (U ω) ∂P = ENNReal.ofReal (∫ ω, U ω ∂P) :=
    (ofReal_integral_eq_lintegral_ofReal hU_int (Eventually.of_forall hU_nn)).symm
  have hIW : ∫⁻ ω, ENNReal.ofReal (W ω) ∂P = ENNReal.ofReal (∫ ω, W ω ∂P) :=
    (ofReal_integral_eq_lintegral_ofReal hW_int (Eventually.of_forall hW_nn)).symm
  have hIV : ∫⁻ ω, ENNReal.ofReal (V ω) ∂P = ENNReal.ofReal (∫ ω, V ω ∂P) :=
    (ofReal_integral_eq_lintegral_ofReal hV_int (Eventually.of_forall hV_nn)).symm
  have hU_int_nn : 0 ≤ ∫ ω, U ω ∂P := integral_nonneg hU_nn
  have hW_int_nn : 0 ≤ ∫ ω, W ω ∂P := integral_nonneg hW_nn
  have hV_int_nn : 0 ≤ ∫ ω, V ω ∂P := integral_nonneg hV_nn
  rw [hIU, hIW, hIV, ENNReal.ofReal_rpow_of_nonneg hU_int_nn hpinv_nn,
    ENNReal.ofReal_rpow_of_nonneg hW_int_nn hpinv_nn,
    ENNReal.ofReal_rpow_of_nonneg hV_int_nn hpinv_nn,
    ← ENNReal.ofReal_add (Real.rpow_nonneg hW_int_nn p⁻¹) (Real.rpow_nonneg hV_int_nn p⁻¹)] at hstep
  exact (ENNReal.ofReal_le_ofReal_iff
    (add_nonneg (Real.rpow_nonneg hW_int_nn p⁻¹) (Real.rpow_nonneg hV_int_nn p⁻¹))).mp hstep

/-- Finite-sum `L^p` Minkowski inequality for nonnegative reals (`1 ≤ p`). -/
theorem finset_sum_rpow_inv_le_add {ι : Type*} [Fintype ι] {p : ℝ} (hp : 1 ≤ p)
    {u w v : ι → ℝ} (hu : ∀ i, 0 ≤ u i) (hw : ∀ i, 0 ≤ w i) (hv : ∀ i, 0 ≤ v i)
    (hle : ∀ i, (u i) ^ p⁻¹ ≤ (w i) ^ p⁻¹ + (v i) ^ p⁻¹) :
    (∑ i : ι, u i) ^ p⁻¹ ≤ (∑ i : ι, w i) ^ p⁻¹ + (∑ i : ι, v i) ^ p⁻¹ := by
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hpinv_nn : 0 ≤ p⁻¹ := inv_nonneg.mpr hp_pos.le
  let _ : MeasurableSpace ι := ⊤
  have _ : DiscreteMeasurableSpace ι := ⟨fun _ => trivial⟩
  let f : ι → ℝ≥0∞ := fun i => ENNReal.ofReal ((w i) ^ p⁻¹)
  let g : ι → ℝ≥0∞ := fun i => ENNReal.ofReal ((v i) ^ p⁻¹)
  have hmink := ENNReal.lintegral_Lp_add_le (μ := (Measure.count : Measure ι))
    (measurable_of_countable f).aemeasurable (measurable_of_countable g).aemeasurable hp
  rw [one_div] at hmink
  have hf_pow : ∀ i, (f i) ^ p = ENNReal.ofReal (w i) := fun i => by
    dsimp only [f]
    rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (hw i) p⁻¹) hp_pos.le,
      Real.rpow_inv_rpow (hw i) hp_pos.ne']
  have hg_pow : ∀ i, (g i) ^ p = ENNReal.ofReal (v i) := fun i => by
    dsimp only [g]
    rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (hv i) p⁻¹) hp_pos.le,
      Real.rpow_inv_rpow (hv i) hp_pos.ne']
  have hpt : ∀ i, ENNReal.ofReal (u i) ≤ (f i + g i) ^ p := fun i => by
    have h1 : ENNReal.ofReal ((u i) ^ p⁻¹) ≤ f i + g i := by
      dsimp only [f, g]
      rw [← ENNReal.ofReal_add (Real.rpow_nonneg (hw i) p⁻¹) (Real.rpow_nonneg (hv i) p⁻¹)]
      exact ENNReal.ofReal_le_ofReal (hle i)
    have h2 := ENNReal.rpow_le_rpow h1 hp_pos.le
    rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (hu i) p⁻¹) hp_pos.le,
      Real.rpow_inv_rpow (hu i) hp_pos.ne'] at h2
    exact h2
  have hstep :
      (∫⁻ i, ENNReal.ofReal (u i) ∂Measure.count) ^ p⁻¹ ≤
        (∫⁻ i, ENNReal.ofReal (w i) ∂Measure.count) ^ p⁻¹ +
          (∫⁻ i, ENNReal.ofReal (v i) ∂Measure.count) ^ p⁻¹ := by
    calc
      (∫⁻ i, ENNReal.ofReal (u i) ∂Measure.count) ^ p⁻¹
          ≤ (∫⁻ i, (f i + g i) ^ p ∂Measure.count) ^ p⁻¹ :=
            ENNReal.rpow_le_rpow (lintegral_mono hpt) hpinv_nn
      _ ≤ (∫⁻ i, (f i) ^ p ∂Measure.count) ^ p⁻¹ + (∫⁻ i, (g i) ^ p ∂Measure.count) ^ p⁻¹ := hmink
      _ = (∫⁻ i, ENNReal.ofReal (w i) ∂Measure.count) ^ p⁻¹ +
            (∫⁻ i, ENNReal.ofReal (v i) ∂Measure.count) ^ p⁻¹ := by
            simp_rw [hf_pow, hg_pow]
  have hcnt : ∀ (h : ι → ℝ), (∀ i, 0 ≤ h i) →
      ∫⁻ i, ENNReal.ofReal (h i) ∂Measure.count = ENNReal.ofReal (∑ i : ι, h i) := fun h hh => by
    rw [lintegral_count, tsum_fintype, ENNReal.ofReal_sum_of_nonneg fun i _ => hh i]
  have huS : 0 ≤ ∑ i : ι, u i := Finset.sum_nonneg fun i _ => hu i
  have hwS : 0 ≤ ∑ i : ι, w i := Finset.sum_nonneg fun i _ => hw i
  have hvS : 0 ≤ ∑ i : ι, v i := Finset.sum_nonneg fun i _ => hv i
  rw [hcnt u hu, hcnt w hw, hcnt v hv, ENNReal.ofReal_rpow_of_nonneg huS hpinv_nn,
    ENNReal.ofReal_rpow_of_nonneg hwS hpinv_nn, ENNReal.ofReal_rpow_of_nonneg hvS hpinv_nn,
    ← ENNReal.ofReal_add (Real.rpow_nonneg hwS p⁻¹) (Real.rpow_nonneg hvS p⁻¹)] at hstep
  exact (ENNReal.ofReal_le_ofReal_iff
    (add_nonneg (Real.rpow_nonneg hwS p⁻¹) (Real.rpow_nonneg hvS p⁻¹))).mp hstep

/-- Elementary dyadic scale finder: for any `0 < m ≤ L`, there is `N : ℕ` with
`m ≤ L / 2^N ≤ 2 * m`. -/
lemma exists_dyadic_scale {m L : ℝ} (hm : 0 < m) (hL : m ≤ L) :
    ∃ N : ℕ, m ≤ L / (2 : ℝ) ^ N ∧ L / (2 : ℝ) ^ N ≤ 2 * m := by
  obtain ⟨k, hk⟩ := exists_nat_gt (L / m)
  have hbound : L ≤ (2 : ℝ) ^ k * m := by
    have h1 : L < (k : ℝ) * m := (div_lt_iff₀ hm).mp hk
    have h2 : (k : ℝ) ≤ (2 : ℝ) ^ k := by
      exact_mod_cast (Nat.lt_two_pow_self (n := k)).le
    nlinarith
  clear hk
  induction k generalizing L with
  | zero =>
    refine ⟨0, ?_, ?_⟩ <;> simp only [pow_zero, div_one] at hbound ⊢ <;> linarith
  | succ k ih =>
    by_cases hsmall : L ≤ 2 * m
    · exact ⟨0, by simpa using hL, by simpa using hsmall⟩
    · have hhalf_ge : m ≤ L / 2 := by linarith
      have hhalf_le : L / 2 ≤ (2 : ℝ) ^ k * m := by
        rw [pow_succ'] at hbound
        linarith
      obtain ⟨N, hN1, hN2⟩ := ih hhalf_ge hhalf_le
      refine ⟨N + 1, ?_, ?_⟩
      · have heq : L / (2 : ℝ) ^ (N + 1) = (L / 2) / (2 : ℝ) ^ N := by
          rw [pow_succ', div_div]
        rw [heq]; exact hN1
      · have heq : L / (2 : ℝ) ^ (N + 1) = (L / 2) / (2 : ℝ) ^ N := by
          rw [pow_succ', div_div]
        rw [heq]; exact hN2

/-- Subadditivity of `x ↦ x ^ p⁻¹` for `1 ≤ p` and `a, b ≥ 0`. -/
lemma rpow_inv_add_le {p a b : ℝ} (hp : 1 ≤ p) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a + b) ^ p⁻¹ ≤ a ^ p⁻¹ + b ^ p⁻¹ := by
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hpinv_le1 : p⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hp
  exact Real.rpow_add_le_add_rpow ha hb (inv_nonneg.mpr hp_pos.le) hpinv_le1

end MinkowskiHelpers

/-! ### Section 2: Weighted target, `weightedCost`, measurability, and diameter bound -/

section WeightedCostDef

variable {d : ℕ}

/-- Weighted reference measure `(volume.restrict S).withDensity (ENNReal.ofReal ∘ w)` rescaled
to match the total mass `m S`. -/
def weightedTarget (S : Set (Vec d)) (w : Vec d → ℝ) (m : Measure (Vec d)) : Measure (Vec d) :=
  (m S / (volume.restrict S).withDensity (fun x => ENNReal.ofReal (w x)) Set.univ) •
    (volume.restrict S).withDensity (fun x => ENNReal.ofReal (w x))

/-- Optimal `L^p` transport cost on `S` from `m.restrict S` to `weightedTarget S w m`. -/
def weightedCost (p : ℝ) (dist : Vec d → Vec d → ℝ) (S : Set (Vec d)) (w : Vec d → ℝ)
    (m : Measure (Vec d)) : ℝ :=
  transportCost p dist (m.restrict S) (weightedTarget S w m)

lemma weightedCost_nonneg (p : ℝ) {dist : Vec d → Vec d → ℝ}
    (hn : ∀ x y, 0 ≤ dist x y) (S : Set (Vec d)) (w : Vec d → ℝ) (m : Measure (Vec d)) :
    0 ≤ weightedCost p dist S w m :=
  transportCost_nonneg p hn _ _

/-- For unit weight `w ≡ 1`, `weightedTarget` and `weightedCost` agree identically with
`uniformCost`. -/
lemma weightedTarget_one (S : Set (Vec d)) (m : Measure (Vec d)) :
    weightedTarget S (fun _ => (1 : ℝ)) m = (m S / volume S) • volume.restrict S := by
  unfold weightedTarget
  have h1 : (volume.restrict S).withDensity (fun _ => ENNReal.ofReal (1 : ℝ)) =
      volume.restrict S := by
    have hfun : (fun _ : Vec d => ENNReal.ofReal (1 : ℝ)) = 1 := by funext _; simp
    rw [hfun, withDensity_one]
  rw [h1, Measure.restrict_apply_univ]

lemma weightedCost_one_eq_uniformCost (p : ℝ) (dist : Vec d → Vec d → ℝ)
    (S : Set (Vec d)) (m : Measure (Vec d)) :
    weightedCost p dist S (fun _ => (1 : ℝ)) m = uniformCost p dist S m := by
  unfold weightedCost uniformCost
  rw [weightedTarget_one]

/-- On `box c r`, `weightedTarget` equals `boxDensity c r (fun x => a * w x)` where
`a = (m (box c r)).toReal / ∫ x in box c r, w x`. -/
lemma weightedTarget_box_eq_boxDensity {c : Vec d} {r : ℝ} {w : Vec d → ℝ}
    (hw_meas : Measurable w) (hw_nn : ∀ x ∈ box c r, 0 ≤ w x)
    (hw_int : IntegrableOn w (box c r)) (hM_pos : 0 < ∫ x in box c r, w x)
    {m : Measure (Vec d)} (hm_fin : m (box c r) ≠ ∞) :
    let a : ℝ := (m (box c r)).toReal / ∫ x in box c r, w x
    weightedTarget (box c r) w m = boxDensity c r (fun x => a * w x) := by
  dsimp only
  let a : ℝ := (m (box c r)).toReal / ∫ x in box c r, w x
  have ha_nn : 0 ≤ a := div_nonneg ENNReal.toReal_nonneg hM_pos.le
  have hwd_univ :
      (volume.restrict (box c r)).withDensity (fun x => ENNReal.ofReal (w x)) Set.univ =
        ENNReal.ofReal (∫ x in box c r, w x) := by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact (ofReal_integral_eq_lintegral_ofReal hw_int
      (ae_restrict_of_forall_mem (box_measurable c r) hw_nn)).symm
  have hratio : m (box c r) / ENNReal.ofReal (∫ x in box c r, w x) = ENNReal.ofReal a := by
    rw [← ENNReal.ofReal_toReal hm_fin, ← ENNReal.ofReal_div_of_pos hM_pos]
  have hm_w : Measurable (fun x => ENNReal.ofReal (w x)) :=
    ENNReal.measurable_ofReal.comp hw_meas
  unfold weightedTarget boxDensity
  rw [hwd_univ, hratio]
  refine Measure.ext fun s hs => ?_
  rw [Measure.smul_apply, smul_eq_mul, withDensity_apply _ hs, withDensity_apply _ hs,
    ← lintegral_const_mul _ hm_w]
  refine setLIntegral_congr_fun hs fun x _ => ?_
  exact (ENNReal.ofReal_mul ha_nn).symm

/-- Measurable version of `weightedCost` on a compactly contained measurable set `S`,
mirroring `Torus.Cost.measurable_uniform_version`. -/
theorem measurable_weightedCost_version {S K : Set (Vec d)} {p : ℝ} {dist : Vec d → Vec d → ℝ}
    {w : Vec d → ℝ} (hK : IsCompact K) (hs : MeasurableSet S) (hsub : S ⊆ K)
    (hp : 0 < p) (hc : Continuous (fun z : Vec d × Vec d => dist z.1 z.2))
    (hn : ∀ x y, 0 ≤ dist x y)
    (hν_pos : (volume.restrict S).withDensity (fun x => ENNReal.ofReal (w x)) Set.univ ≠ 0)
    (hν_top : (volume.restrict S).withDensity (fun x => ENNReal.ofReal (w x)) Set.univ ≠ ∞) :
    ∃ F : Measure (Vec d) → ℝ, Measurable F ∧
      ∀ m : Measure (Vec d), m S ≠ ∞ → F m = weightedCost p dist S w m := by
  let νref : Measure (Vec d) := (volume.restrict S).withDensity (fun x => ENNReal.ofReal (w x))
  let α : Measure (Vec d) → Measure (Vec d) := finiteRestriction S
  let β : Measure (Vec d) → Measure (Vec d) := fun m => (α m Set.univ / νref Set.univ) • νref
  have ha : Measurable α := finiteRestriction_measurable hs
  have hb : Measurable β :=
    (((Measure.measurable_coe MeasurableSet.univ).comp ha).div_const _).smul_measure _
  have hf : ∀ m, IsFiniteMeasure (α m) := finiteRestriction_finite S
  have he : ∀ m, α m Set.univ = β m Set.univ := fun m => by
    simp only [β, Measure.smul_apply, smul_eq_mul]
    exact (ENNReal.div_mul_cancel hν_pos hν_top).symm
  have hg : ∀ m, IsFiniteMeasure (β m) := fun m =>
    ⟨(he m).symm.trans_lt (measure_lt_top _ _)⟩
  have hx : ∀ m, ∀ᵐ x ∂α m, x ∈ K := fun m => by
    unfold α finiteRestriction
    split
    · simp
    · exact (ae_restrict_mem hs).mono fun _ h => hsub h
  have hy : ∀ m, ∀ᵐ x ∂β m, x ∈ K := fun m => by
    refine Measure.ae_smul_measure (ae_iff.mpr ?_) _
    have h1 : ∀ᵐ x ∂volume.restrict S, x ∈ K := (ae_restrict_mem hs).mono fun _ h => hsub h
    change νref Kᶜ = 0
    dsimp only [νref]
    rw [withDensity_apply _ hK.measurableSet.compl]
    exact setLIntegral_measure_zero _ _ (ae_iff.mp h1)
  refine ⟨_, measurable_transportCost hK hp hc hn ha hb hf hg hx hy he, ?_⟩
  intro m hm
  simp only [β, α, finiteRestriction, if_neg hm, Measure.restrict_apply_univ, weightedCost,
    weightedTarget, νref]

/-- Deterministic diameter bound for `weightedCost`. -/
lemma weightedCost_le_diameter {S : Set (Vec d)} {p D : ℝ} {dist : Vec d → Vec d → ℝ}
    {w : Vec d → ℝ} {m : Measure (Vec d)}
    (hfin : m S ≠ ∞) (hS : MeasurableSet S)
    (hν_pos : (volume.restrict S).withDensity (fun x => ENNReal.ofReal (w x)) Set.univ ≠ 0)
    (hν_top : (volume.restrict S).withDensity (fun x => ENNReal.ofReal (w x)) Set.univ ≠ ∞)
    (hn : ∀ x y, 0 ≤ dist x y) (hp : 0 < p)
    (hc : Measurable (fun z : Vec d × Vec d => dist z.1 z.2 ^ p))
    (_hD : 0 ≤ D) (hb : ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ D) :
    weightedCost p dist S w m ≤ D ^ p * (m S).toReal := by
  let νref : Measure (Vec d) := (volume.restrict S).withDensity (fun x => ENNReal.ofReal (w x))
  let c : ℝ≥0∞ := m S / νref Set.univ
  have hc_ne : c ≠ ∞ := ENNReal.div_ne_top hfin hν_pos
  let : IsFiniteMeasure (m.restrict S) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.mpr hfin⟩
  let : IsFiniteMeasure νref := ⟨lt_top_iff_ne_top.mpr hν_top⟩
  let : IsFiniteMeasure (c • νref) := Measure.smul_finite νref hc_ne
  have hmass : (m.restrict S) Set.univ = (c • νref) Set.univ := by
    rw [Measure.restrict_apply_univ, Measure.smul_apply, smul_eq_mul]
    exact (ENNReal.div_mul_cancel hν_pos hν_top).symm
  have hνS : ∀ᵐ y ∂(c • νref), y ∈ S := by
    apply Measure.ae_smul_measure
    have hnull : νref Sᶜ = 0 := by
      dsimp only [νref]
      rw [withDensity_apply _ hS.compl]
      have h0 : (volume.restrict S) Sᶜ = 0 := by
        rw [Measure.restrict_apply hS.compl, Set.compl_inter_self, measure_empty]
      exact setLIntegral_measure_zero _ _ h0
    exact ae_iff.mpr hnull
  have H := transportCost_le_subplan (π := (0 : Measure (Vec d × Vec d)))
    (μ := m.restrict S) (ν := c • νref) (dist := dist) (p := p) (D := D) hmass
    (by simp; exact bot_le) (by simp; exact bot_le) hn hp.le hc hS (ae_restrict_mem hS) hνS hb
  simpa only [weightedCost, weightedTarget, c, νref, Measure.fst_zero, Measure.snd_zero,
    Measure.sub_zero, Measure.restrict_apply_univ, Measure.coe_zero, Pi.zero_apply, tsub_zero,
    integral_zero_measure, zero_add] using H

/-- Integrability of `weightedCost` from integrability of the random mass `(η ω S).toReal`. -/
theorem integrable_weightedCost_of_mass {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {S K : Set (Vec d)} {p : ℝ} {dist : Vec d → Vec d → ℝ} {w : Vec d → ℝ}
    (hK : IsCompact K) (hs : MeasurableSet S) (hsub : S ⊆ K) (hp : 0 < p)
    (hc : Continuous (fun z : Vec d × Vec d => dist z.1 z.2))
    (hn : ∀ x y, 0 ≤ dist x y)
    (hν_pos : (volume.restrict S).withDensity (fun x => ENNReal.ofReal (w x)) Set.univ ≠ 0)
    (hν_top : (volume.restrict S).withDensity (fun x => ENNReal.ofReal (w x)) Set.univ ≠ ∞)
    {η : Ω → Measure (Vec d)} (hm : AEMeasurable η P) (hfin : ∀ᵐ ω ∂P, η ω S ≠ ∞)
    (hi : Integrable (fun ω => (η ω S).toReal) P) :
    Integrable (fun ω => weightedCost p dist S w (η ω)) P := by
  obtain ⟨B, hB⟩ := (hK.prod hK).bddAbove_image hc.continuousOn
  let D : ℝ := max B 0
  have hD : 0 ≤ D := le_max_right B 0
  have hb : ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ D := fun x hx y hy =>
    (hB ⟨(x, y), ⟨hsub hx, hsub hy⟩, rfl⟩).trans (le_max_left B 0)
  obtain ⟨F, hF, he⟩ := measurable_weightedCost_version hK hs hsub hp hc hn hν_pos hν_top
  have hg : AEStronglyMeasurable (fun ω => weightedCost p dist S w (η ω)) P :=
    (hF.comp_aemeasurable hm).aestronglyMeasurable.congr (hfin.mono fun ω hω => he (η ω) hω)
  refine (hi.const_mul (D ^ p)).mono' hg ?_
  filter_upwards [hfin] with ω hω
  rw [Real.norm_eq_abs, abs_of_nonneg (weightedCost_nonneg p hn S w _)]
  exact weightedCost_le_diameter hω hs hν_pos hν_top hn hp (hc.measurable.pow_const p) hD hb

end WeightedCostDef

/-! ### Section 3: Arbitrary-corner subcubes and dyadic parent-child bijection -/

section DyadicSubcubes

variable {d : ℕ}

/-- Lower corner of the `i`-th subcube in the `k × ⋯ × k` subdivision of `box c R`. -/
def boxSubCorner (c : Vec d) (R : ℝ) (k : ℕ) (i : Fin d → Fin k) : Vec d :=
  fun j => c j + ((i j : ℕ) : ℝ) * (R / (k : ℝ))

/-- The `i`-th subcube of `box c R` of side length `R / k`. -/
def boxSub (c : Vec d) (R : ℝ) (k : ℕ) (i : Fin d → Fin k) : Set (Vec d) :=
  box (boxSubCorner c R k i) (R / (k : ℝ))

lemma boxSub_measurable (c : Vec d) (R : ℝ) (k : ℕ) (i : Fin d → Fin k) :
    MeasurableSet (boxSub c R k i) :=
  box_measurable _ _

lemma boxSub_eq_image_subCube (c : Vec d) (R : ℝ) (k : ℕ) (i : Fin d → Fin k) :
    boxSub c R k i = (fun x => c + x) '' subCube R k i := by
  ext y
  simp only [boxSub, boxSubCorner, subCube, subCubeCorner, Set.mem_image, mem_box]
  constructor
  · intro hy
    refine ⟨y - c, fun j => ?_, by simp⟩
    have hj := hy j
    simp only [Pi.sub_apply]
    constructor <;> linarith
  · rintro ⟨x, hx, rfl⟩ j
    have hj := hx j
    simp only [Pi.add_apply]
    constructor <;> linarith

lemma boxSub_subset {c : Vec d} {R : ℝ} {k : ℕ} (hR : 0 < R) (hk : 0 < k)
    (i : Fin d → Fin k) :
    boxSub c R k i ⊆ box c R := by
  intro y hy
  rw [boxSub_eq_image_subCube] at hy
  rcases hy with ⟨x, hx, rfl⟩
  have hx' := subCube_subset_box hR hk i hx
  rw [mem_box] at hx' ⊢
  intro j
  have hj := hx' j
  simp only [Pi.zero_apply, zero_add] at hj
  simp only [Pi.add_apply]
  constructor <;> linarith

lemma boxSub_disjoint {c : Vec d} {R : ℝ} {k : ℕ} (hR : 0 < R) (hk : 0 < k) :
    Pairwise (fun i₁ i₂ : Fin d → Fin k => Disjoint (boxSub c R k i₁) (boxSub c R k i₂)) := by
  intro i₁ i₂ hne
  rw [boxSub_eq_image_subCube, boxSub_eq_image_subCube]
  exact Set.disjoint_image_of_injective (add_right_injective c) (subCube_disjoint hR hk hne)

lemma boxSub_iUnion_eq {c : Vec d} {R : ℝ} {k : ℕ} (hR : 0 < R) (hk : 0 < k) :
    (⋃ i : Fin d → Fin k, boxSub c R k i) = box c R := by
  ext y
  simp only [Set.mem_iUnion, boxSub_eq_image_subCube, Set.mem_image]
  constructor
  · rintro ⟨i, x, hx, rfl⟩
    have hx' := subCube_subset_box hR hk i hx
    rw [mem_box] at hx' ⊢
    intro j
    have hj := hx' j
    simp only [Pi.zero_apply, zero_add] at hj
    simp only [Pi.add_apply]
    constructor <;> linarith
  · intro hy
    have hy' : y - c ∈ box (0 : Vec d) R := by
      rw [mem_box] at hy ⊢
      intro j
      have hj := hy j
      simp only [Pi.zero_apply, zero_add, Pi.sub_apply]
      constructor <;> linarith
    rw [← subCube_iUnion_eq_box hR hk, Set.mem_iUnion] at hy'
    rcases hy' with ⟨i, hi⟩
    exact ⟨i, y - c, hi, by simp⟩

lemma boxSub_one_eq (c : Vec d) (R : ℝ) (i : Fin d → Fin 1) :
    boxSub c R 1 i = box c R := by
  unfold boxSub boxSubCorner
  have hcorner : (fun j : Fin d => c j + ((i j : ℕ) : ℝ) * (R / (1 : ℕ))) = c := by
    funext j
    have : (i j).val = 0 := Nat.lt_one_iff.mp (i j).isLt
    simp
  rw [hcorner, Nat.cast_one, div_one]

/-- Exact bijection splitting a `(2 * m)`-grid into `m`-parents and `2`-children. -/
def dyadicSplitEquiv (d m : ℕ) :
    (Fin d → Fin m) × (Fin d → Fin 2) ≃ (Fin d → Fin (2 * m)) where
  toFun p j := ⟨2 * (p.1 j).val + (p.2 j).val, by
    have h1 := (p.1 j).isLt
    have h2 := (p.2 j).isLt
    omega⟩
  invFun γ := (fun j => ⟨(γ j).val / 2, by
      have h := (γ j).isLt
      omega⟩,
    fun j => ⟨(γ j).val % 2, Nat.mod_lt _ (by decide)⟩)
  left_inv p := by
    ext j
    · dsimp only
      have h2 := (p.2 j).isLt
      omega
    · dsimp only
      have h2 := (p.2 j).isLt
      omega
  right_inv γ := by
    ext j
    dsimp only
    exact Nat.div_add_mod (γ j).val 2

lemma boxSubCorner_dyadicSplit (c : Vec d) (R : ℝ) {m : ℕ} (hm : 0 < m)
    (α : Fin d → Fin m) (β : Fin d → Fin 2) :
    boxSubCorner c R (2 * m) (dyadicSplitEquiv d m (α, β)) =
      boxSubCorner (boxSubCorner c R m α) (R / (m : ℝ)) 2 β := by
  have hm_ne : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  funext j
  simp only [boxSubCorner, dyadicSplitEquiv, Equiv.coe_fn_mk]
  push_cast
  field_simp [hm_ne]
  ring

lemma boxSub_dyadicSplit (c : Vec d) (R : ℝ) {m : ℕ} (hm : 0 < m)
    (α : Fin d → Fin m) (β : Fin d → Fin 2) :
    boxSub c R (2 * m) (dyadicSplitEquiv d m (α, β)) =
      boxSub (boxSubCorner c R m α) (R / (m : ℝ)) 2 β := by
  unfold boxSub
  rw [boxSubCorner_dyadicSplit c R hm α β]
  congr 1
  have hm_ne : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  push_cast
  field_simp [hm_ne]

/-- Dyadic parent-child bijection indexed directly by `2 ^ (N - (j + 1))` and `2 ^ (N - j)`. -/
def dyadicLevelEquiv (d N j : ℕ) (hj : j < N) :
    (Fin d → Fin (2 ^ (N - (j + 1)))) × (Fin d → Fin 2) ≃ (Fin d → Fin (2 ^ (N - j))) :=
  (dyadicSplitEquiv d (2 ^ (N - (j + 1)))).trans
    (Equiv.piCongrRight fun _ => finCongr (by
      have hsub : N - j = (N - (j + 1)) + 1 := by omega
      rw [hsub, pow_succ']))

lemma boxSub_dyadicLevel (c : Vec d) (R : ℝ) {N j : ℕ} (hj : j < N)
    (α : Fin d → Fin (2 ^ (N - (j + 1)))) (β : Fin d → Fin 2) :
    boxSub c R (2 ^ (N - j)) (dyadicLevelEquiv d N j hj (α, β)) =
      boxSub (boxSubCorner c R (2 ^ (N - (j + 1))) α) (R / (2 ^ (N - (j + 1)) : ℕ)) 2 β := by
  have hm_pos : 0 < 2 ^ (N - (j + 1)) := pow_pos (by decide) _
  have h2m : 2 * 2 ^ (N - (j + 1)) = 2 ^ (N - j) := by
    have hsub : N - j = (N - (j + 1)) + 1 := by omega
    rw [hsub, pow_succ']
  have h1 := boxSub_dyadicSplit c R hm_pos α β
  rw [← h1]
  unfold boxSub boxSubCorner
  simp only [dyadicLevelEquiv, Equiv.trans_apply, Equiv.piCongrRight_apply, Pi.map_apply,
    finCongr_apply, Fin.val_cast, h2m]

lemma setIntegral_box_eq_sum_boxSub {c : Vec d} {R : ℝ} {k : ℕ} (hR : 0 < R) (hk : 0 < k)
    {f : Vec d → ℝ} (hf : IntegrableOn f (box c R)) :
    ∫ x in box c R, f x = ∑ i : Fin d → Fin k, ∫ x in boxSub c R k i, f x := by
  have h1 : (volume : Measure (Vec d)).restrict (box c R) =
      Measure.sum (fun i : Fin d → Fin k => volume.restrict (boxSub c R k i)) := by
    rw [← boxSub_iUnion_eq hR hk,
      Measure.restrict_iUnion (boxSub_disjoint hR hk) (boxSub_measurable c R k)]
  rw [h1, integral_sum_measure (by
    rw [← h1]
    exact hf)]
  exact tsum_fintype _

lemma measure_restrict_box_eq_sum_boxSub {c : Vec d} {R : ℝ} {k : ℕ} (hR : 0 < R) (hk : 0 < k)
    (μ : Measure (Vec d)) :
    μ.restrict (box c R) = ∑ i : Fin d → Fin k, μ.restrict (boxSub c R k i) := by
  rw [← boxSub_iUnion_eq hR hk,
    Measure.restrict_iUnion (boxSub_disjoint hR hk) (boxSub_measurable c R k),
    Measure.sum_fintype]

end DyadicSubcubes

/-! ### Section 4: Deterministic weighted one-parent cube-merging inequality -/

section WeightedParentMerge

variable {d : ℕ}

/-- Weighted mass `∫ x in S, w x`. -/
def weightMass (w : Vec d → ℝ) (S : Set (Vec d)) : ℝ :=
  ∫ x in S, w x

/-- Weighted density ratio `(μ S).toReal / ∫ x in S, w x`. -/
def weightedRatio (w : Vec d → ℝ) (S : Set (Vec d)) (μ : Measure (Vec d)) : ℝ :=
  (μ S).toReal / weightMass w S

lemma weightMass_box_bounds {c : Vec d} {r t K : ℝ} {w : Vec d → ℝ}
    (hr : 0 < r) (ht : 0 < t)
    (hw_meas : Measurable w)
    (hw_lo : ∀ x ∈ box c r, t ≤ w x) (hw_hi : ∀ x ∈ box c r, w x ≤ K * t) :
    IntegrableOn w (box c r) ∧
      t * r ^ d ≤ weightMass w (box c r) ∧
      weightMass w (box c r) ≤ K * t * r ^ d ∧
      0 < weightMass w (box c r) := by
  have hK_nn : 0 ≤ K * t := by
    have hmem : c ∈ box c r := mem_box.mpr fun j => ⟨le_rfl, by linarith⟩
    linarith [hw_lo c hmem, hw_hi c hmem]
  have hw_int : IntegrableOn w (box c r) := by
    refine (integrableOn_const (C := K * t) (box_volume_finite c r)).mono'
      hw_meas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (box_measurable c r)] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (ht.le.trans (hw_lo x hx))]
    exact hw_hi x hx
  have hlo : t * r ^ d ≤ weightMass w (box c r) := by
    unfold weightMass
    calc
      t * r ^ d = ∫ _x in box c r, t := by
            rw [setIntegral_const, box_real_volume c hr.le, smul_eq_mul, mul_comm]
      _ ≤ ∫ x in box c r, w x :=
            setIntegral_mono_on (integrableOn_const (box_volume_finite c r)) hw_int
              (box_measurable c r) hw_lo
  have hhi : weightMass w (box c r) ≤ K * t * r ^ d := by
    unfold weightMass
    calc
      ∫ x in box c r, w x ≤ ∫ _x in box c r, K * t :=
            setIntegral_mono_on hw_int (integrableOn_const (box_volume_finite c r))
              (box_measurable c r) hw_hi
      _ = K * t * r ^ d := by
            rw [setIntegral_const, box_real_volume c hr.le, smul_eq_mul, mul_comm]
  exact ⟨hw_int, hlo, hhi, lt_of_lt_of_le (mul_pos ht (pow_pos hr d)) hlo⟩

lemma withDensity_box_pos_ne_top {c : Vec d} {r t K : ℝ} {w : Vec d → ℝ}
    (hr : 0 < r) (ht : 0 < t) (hw_meas : Measurable w)
    (hw_lo : ∀ x ∈ box c r, t ≤ w x) (hw_hi : ∀ x ∈ box c r, w x ≤ K * t) :
    (volume.restrict (box c r)).withDensity (fun x => ENNReal.ofReal (w x)) Set.univ ≠ 0 ∧
      (volume.restrict (box c r)).withDensity (fun x => ENNReal.ofReal (w x)) Set.univ ≠ ∞ := by
  obtain ⟨hw_int, _, _, hM_pos⟩ := weightMass_box_bounds hr ht hw_meas hw_lo hw_hi
  have heq : (volume.restrict (box c r)).withDensity (fun x => ENNReal.ofReal (w x)) Set.univ =
      ENNReal.ofReal (weightMass w (box c r)) := by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact (ofReal_integral_eq_lintegral_ofReal hw_int
      (ae_restrict_of_forall_mem (box_measurable c r) fun x hx => ht.le.trans (hw_lo x hx))).symm
  rw [heq]
  exact ⟨(ENNReal.ofReal_pos.mpr hM_pos).ne', ENNReal.ofReal_ne_top⟩

/-- Deterministic one-parent weighted merging inequality on `box c (2 * r)` (`1 ≤ p`, `r > 0`)
for any weight `t ≤ w ≤ K * t` (`t > 0`, `K ≥ 1`) and any locally finite measure `μ`. -/
theorem weightedCost_parent_root_le {c : Vec d} {r p t K : ℝ} {w : Vec d → ℝ}
    (hr : 0 < r) (hp : 1 ≤ p) (ht : 0 < t) (hK : 1 ≤ K)
    (hw_meas : Measurable w)
    (hw_lo : ∀ x ∈ box c (2 * r), t ≤ w x) (hw_hi : ∀ x ∈ box c (2 * r), w x ≤ K * t)
    {μ : Measure (Vec d)} (hμ_fin : μ (box c (2 * r)) ≠ ∞) :
    let Pset := box c (2 * r)
    let Q := fun β : Fin d → Fin 2 => boxSub c (2 * r) 2 β
    (weightedCost p euclid Pset w μ) ^ p⁻¹ ≤
      (∑ β : Fin d → Fin 2, weightedCost p euclid (Q β) w μ) ^ p⁻¹ +
        (cubeRepairConst d p * (4 * K) ^ (p - 1) * (2 * r) ^ p *
            ((∑ β : Fin d → Fin 2, weightMass w (Q β) * |weightedRatio w (Q β) μ - 1| ^ p) +
              weightMass w Pset * |weightedRatio w Pset μ - 1| ^ p) +
          if weightedRatio w Pset μ < 1 / 2 then
            (Real.sqrt (d : ℝ) * (2 * r)) ^ p * (weightMass w Pset / 2)
          else 0) ^ p⁻¹ := by
  dsimp only
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have h2r : 0 < 2 * r := by linarith
  have h2pos : (0 : ℕ) < 2 := by decide
  let Pset : Set (Vec d) := box c (2 * r)
  let Q : (Fin d → Fin 2) → Set (Vec d) := fun β => boxSub c (2 * r) 2 β
  let Qcorner : (Fin d → Fin 2) → Vec d := fun β => boxSubCorner c (2 * r) 2 β
  have hQ_eq : ∀ β, Q β = box (Qcorner β) r := fun β => by
    dsimp only [Q, Qcorner, boxSub]
    congr 1
    norm_num
  have hQ_sub : ∀ β, Q β ⊆ Pset := fun β => boxSub_subset h2r h2pos β
  have hQ_disj : Pairwise fun β₁ β₂ => Disjoint (Q β₁) (Q β₂) := boxSub_disjoint h2r h2pos
  have hQ_union : (⋃ β, Q β) = Pset := boxSub_iUnion_eq h2r h2pos
  obtain ⟨hwP_int, _, _, hMP_pos⟩ := weightMass_box_bounds h2r ht hw_meas hw_lo hw_hi
  have hMQ_bd : ∀ β, IntegrableOn w (Q β) ∧ 0 < weightMass w (Q β) := fun β => by
    rw [hQ_eq β]
    have h := weightMass_box_bounds hr ht hw_meas
      (fun x hx => hw_lo x (hQ_sub β (by rwa [hQ_eq β])))
      (fun x hx => hw_hi x (hQ_sub β (by rwa [hQ_eq β])))
    exact ⟨h.1, h.2.2.2⟩
  have hμQ_fin : ∀ β, μ (Q β) ≠ ∞ := fun β =>
    ne_top_of_le_ne_top hμ_fin (measure_mono (hQ_sub β))
  have hMP_sum : weightMass w Pset = ∑ β : Fin d → Fin 2, weightMass w (Q β) :=
    setIntegral_box_eq_sum_boxSub h2r h2pos hwP_int
  let aP : ℝ := weightedRatio w Pset μ
  let aQ : (Fin d → Fin 2) → ℝ := fun β => weightedRatio w (Q β) μ
  have haP_nn : 0 ≤ aP := div_nonneg ENNReal.toReal_nonneg hMP_pos.le
  have haQ_nn : ∀ β, 0 ≤ aQ β := fun β => div_nonneg ENNReal.toReal_nonneg (hMQ_bd β).2.le
  let u : Vec d → ℝ := fun x => ∑ β : Fin d → Fin 2, (Q β).indicator (fun y => aQ β * w y) x
  let v : Vec d → ℝ := fun x => aP * w x
  have hu_meas : Measurable u :=
    Finset.measurable_sum Finset.univ fun β _ =>
      (measurable_const.mul hw_meas).indicator (boxSub_measurable c (2 * r) 2 β)
  have hv_meas : Measurable v := measurable_const.mul hw_meas
  have hu_eq_on : ∀ β, ∀ x ∈ Q β, u x = aQ β * w x := fun β x hx => by
    dsimp only [u]
    rw [Finset.sum_eq_single β]
    · exact Set.indicator_of_mem hx _
    · intro β' _ hne
      exact Set.indicator_of_notMem (Set.disjoint_left.mp (hQ_disj hne.symm) hx) _
    · intro h; exact (h (Finset.mem_univ β)).elim
  have hu_nn : ∀ x ∈ Pset, 0 ≤ u x := fun x hx => by
    rw [← hQ_union, Set.mem_iUnion] at hx
    rcases hx with ⟨β, hβ⟩
    rw [hu_eq_on β x hβ]
    exact mul_nonneg (haQ_nn β) (ht.le.trans (hw_lo x (hQ_sub β hβ)))
  have hv_nn : ∀ x ∈ Pset, 0 ≤ v x := fun x hx =>
    mul_nonneg haP_nn (ht.le.trans (hw_lo x hx))
  have hu_int : IntegrableOn u Pset := by
    have hsum : IntegrableOn (fun x => ∑ β : Fin d → Fin 2,
        (Q β).indicator (fun y => aQ β * w y) x) Pset :=
      integrable_finsetSum Finset.univ fun β _ =>
        (hwP_int.const_mul (aQ β)).indicator (boxSub_measurable c (2 * r) 2 β)
    exact hsum
  have hv_int : IntegrableOn v Pset := hwP_int.const_mul aP
  have hwtP : weightedTarget Pset w μ = boxDensity c (2 * r) v :=
    weightedTarget_box_eq_boxDensity hw_meas (fun x hx => ht.le.trans (hw_lo x hx))
      hwP_int hMP_pos hμ_fin
  have hwtQ : ∀ β, weightedTarget (Q β) w μ =
      boxDensity (Qcorner β) r (fun x => aQ β * w x) := fun β => by
    have h := weightedTarget_box_eq_boxDensity (c := Qcorner β) (r := r) (w := w) hw_meas
      (fun x hx => ht.le.trans (hw_lo x (hQ_sub β (by rwa [hQ_eq β]))))
      (by rw [← hQ_eq β]; exact (hMQ_bd β).1) (by rw [← hQ_eq β]; exact (hMQ_bd β).2)
      (by rw [← hQ_eq β]; exact hμQ_fin β)
    simpa only [← hQ_eq β, aQ, weightedRatio, weightMass] using h
  have hboxU_eq_sum' : boxDensity c (2 * r) u = ∑ β : Fin d → Fin 2, weightedTarget (Q β) w μ := by
    refine Measure.ext fun s hs => ?_
    have hvol_sum := measure_restrict_box_eq_sum_boxSub (c := c) (R := 2 * r) (k := 2)
      h2r h2pos (volume : Measure (Vec d))
    unfold boxDensity
    rw [withDensity_apply _ hs, Measure.finsetSum_apply, hvol_sum,
      ← lintegral_indicator hs, lintegral_finsetSum_measure]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [lintegral_indicator hs, hwtQ β, boxDensity, withDensity_apply _ hs, ← hQ_eq β,
      Measure.restrict_restrict hs]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_restrict_mem (hs.inter (boxSub_measurable c (2 * r) 2 β))] with x hx
    rw [hu_eq_on β x hx.2]
  have hμP_eq_sum : μ.restrict Pset = ∑ β : Fin d → Fin 2, μ.restrict (Q β) :=
    measure_restrict_box_eq_sum_boxSub h2r h2pos μ
  let Kset : Set (Vec d) := closedCubeAt c (2 * r)
  have hK_cpt : IsCompact Kset := by
    dsimp only [Kset, closedCubeAt]
    exact isCompact_univ_pi fun _ => isCompact_Icc
  have hP_sub_K : Pset ⊆ Kset := fun x hx j _ => by
    have hj := mem_box.mp hx j
    exact ⟨hj.1, hj.2.le⟩
  have hstep1 :
      transportCost p euclid (μ.restrict Pset) (boxDensity c (2 * r) u) ≤
        ∑ β : Fin d → Fin 2, weightedCost p euclid (Q β) w μ := by
    rw [hμP_eq_sum, hboxU_eq_sum']
    let : ∀ β : Fin d → Fin 2, IsFiniteMeasure (μ.restrict (Q β)) := fun β =>
      ⟨by rw [Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.mpr (hμQ_fin β)⟩
    let : ∀ β : Fin d → Fin 2, IsFiniteMeasure (weightedTarget (Q β) w μ) := fun β => by
      rw [hwtQ β, boxDensity, ← hQ_eq β]
      refine ⟨?_⟩
      rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
      have hfin := (ofReal_integral_eq_lintegral_ofReal ((hMQ_bd β).1.const_mul (aQ β))
        (ae_restrict_of_forall_mem (boxSub_measurable c (2 * r) 2 β) fun x hx =>
          mul_nonneg (haQ_nn β) (ht.le.trans (hw_lo x (hQ_sub β hx))))).symm
      rw [hfin]
      exact ENNReal.ofReal_lt_top
    refine transportCost_finset_sum_le hK_cpt hp_pos ?_ ?_ ?_
    · intro β
      exact (ae_restrict_mem (boxSub_measurable c (2 * r) 2 β)).mono fun x hx =>
        hP_sub_K (hQ_sub β hx)
    · intro β
      rw [hwtQ β, boxDensity, ← hQ_eq β]
      have hnull : ((volume.restrict (Q β)).withDensity
          (fun x => ENNReal.ofReal (aQ β * w x))) Ksetᶜ = 0 := by
        rw [withDensity_apply _ hK_cpt.measurableSet.compl]
        have h0 : (volume.restrict (Q β)) Ksetᶜ = 0 := by
          rw [Measure.restrict_apply hK_cpt.measurableSet.compl]
          have hempty : Ksetᶜ ∩ Q β = ∅ := Set.eq_empty_iff_forall_notMem.mpr
            fun x ⟨hx1, hx2⟩ => hx1 (hP_sub_K (hQ_sub β hx2))
          rw [hempty, measure_empty]
        exact setLIntegral_measure_zero _ _ h0
      exact ae_iff.mpr hnull
    · intro β
      obtain ⟨hνQ_pos, hνQ_top⟩ := withDensity_box_pos_ne_top (c := Qcorner β) (r := r) (w := w)
        hr ht hw_meas (fun x hx => hw_lo x (hQ_sub β (by rwa [hQ_eq β])))
        (fun x hx => hw_hi x (hQ_sub β (by rwa [hQ_eq β])))
      rw [← hQ_eq β] at hνQ_pos hνQ_top
      rw [Measure.restrict_apply_univ, weightedTarget, Measure.smul_apply, smul_eq_mul,
        ENNReal.div_mul_cancel hνQ_pos hνQ_top]
  obtain ⟨hνP_pos, hνP_top⟩ := withDensity_box_pos_ne_top h2r ht hw_meas hw_lo hw_hi
  have hmass_P : (μ.restrict Pset) Set.univ = (weightedTarget Pset w μ) Set.univ := by
    rw [Measure.restrict_apply_univ, weightedTarget, Measure.smul_apply, smul_eq_mul,
      ENNReal.div_mul_cancel hνP_pos hνP_top]
  have hmass_U : (μ.restrict Pset) Set.univ = (boxDensity c (2 * r) u) Set.univ := by
    rw [hμP_eq_sum, hboxU_eq_sum', Measure.finsetSum_apply, Measure.finsetSum_apply]
    refine Finset.sum_congr rfl fun β _ => ?_
    obtain ⟨hνQ_pos, hνQ_top⟩ := withDensity_box_pos_ne_top (c := Qcorner β) (r := r) (w := w)
      hr ht hw_meas (fun x hx => hw_lo x (hQ_sub β (by rwa [hQ_eq β])))
      (fun x hx => hw_hi x (hQ_sub β (by rwa [hQ_eq β])))
    rw [← hQ_eq β] at hνQ_pos hνQ_top
    rw [Measure.restrict_apply_univ, weightedTarget, Measure.smul_apply, smul_eq_mul,
      ENNReal.div_mul_cancel hνQ_pos hνQ_top]
  let : IsFiniteMeasure (μ.restrict Pset) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.mpr hμ_fin⟩
  let : IsFiniteMeasure (boxDensity c (2 * r) u) :=
    ⟨hmass_U.symm.trans_lt (measure_lt_top _ _)⟩
  let : IsFiniteMeasure (weightedTarget Pset w μ) :=
    ⟨hmass_P.symm.trans_lt (measure_lt_top _ _)⟩
  have hae_μ : ∀ᵐ x ∂μ.restrict Pset, x ∈ Kset :=
    (ae_restrict_mem (box_measurable c (2 * r))).mono fun x hx => hP_sub_K hx
  have hae_u : ∀ᵐ x ∂boxDensity c (2 * r) u, x ∈ Kset := by
    have hnull : boxDensity c (2 * r) u Ksetᶜ = 0 := by
      unfold boxDensity
      rw [withDensity_apply _ hK_cpt.measurableSet.compl]
      have h0 : (volume.restrict Pset) Ksetᶜ = 0 := by
        rw [Measure.restrict_apply hK_cpt.measurableSet.compl]
        have hempty : Ksetᶜ ∩ Pset = ∅ := Set.eq_empty_iff_forall_notMem.mpr
          fun x ⟨hx1, hx2⟩ => hx1 (hP_sub_K hx2)
        rw [hempty, measure_empty]
      exact setLIntegral_measure_zero _ _ h0
    exact ae_iff.mpr hnull
  have hae_v : ∀ᵐ x ∂weightedTarget Pset w μ, x ∈ Kset := by
    rw [hwtP]
    have hnull : boxDensity c (2 * r) v Ksetᶜ = 0 := by
      unfold boxDensity
      rw [withDensity_apply _ hK_cpt.measurableSet.compl]
      have h0 : (volume.restrict Pset) Ksetᶜ = 0 := by
        rw [Measure.restrict_apply hK_cpt.measurableSet.compl]
        have hempty : Ksetᶜ ∩ Pset = ∅ := Set.eq_empty_iff_forall_notMem.mpr
          fun x ⟨hx1, hx2⟩ => hx1 (hP_sub_K hx2)
        rw [hempty, measure_empty]
      exact setLIntegral_measure_zero _ _ h0
    exact ae_iff.mpr hnull
  have htri := root_transportCost_triangle (K := Kset) (p := p) (dist := euclid)
    (μ := μ.restrict Pset) (η := boxDensity c (2 * r) u) (ν := weightedTarget Pset w μ)
    (N := ((μ.restrict Pset).real Set.univ).toNNReal)
    hK_cpt hp_pos euclid_continuous_pair euclid_nonneg_pair euclid_triangle_pair
    hae_μ hae_u hae_v hmass_U (hmass_U.symm.trans hmass_P)
    (Real.le_coe_toNNReal _)
  have hroot_eq : ∀ x : ℝ, root p x = x ^ p⁻¹ := fun x => by simp [root, max_eq_right hp]
  simp only [hroot_eq] at htri
  have hstep1_rpow :
      (transportCost p euclid (μ.restrict Pset) (boxDensity c (2 * r) u)) ^ p⁻¹ ≤
        (∑ β : Fin d → Fin 2, weightedCost p euclid (Q β) w μ) ^ p⁻¹ :=
    Real.rpow_le_rpow (transportCost_nonneg p euclid_nonneg_pair _ _) hstep1 (inv_nonneg.mpr hp_pos.le)
  have hgood_nn : 0 ≤ cubeRepairConst d p * (4 * K) ^ (p - 1) * (2 * r) ^ p *
      ((∑ β : Fin d → Fin 2, weightMass w (Q β) * |aQ β - 1| ^ p) +
        weightMass w Pset * |aP - 1| ^ p) := by
    have h1 := cubeRepairConst_nonneg d p
    have h2 : 0 ≤ (4 * K) ^ (p - 1) := Real.rpow_nonneg (by linarith) (p - 1)
    have h3 : 0 ≤ (2 * r) ^ p := Real.rpow_nonneg h2r.le p
    have h4 : 0 ≤ ∑ β : Fin d → Fin 2, weightMass w (Q β) * |aQ β - 1| ^ p :=
      Finset.sum_nonneg fun β _ => mul_nonneg (hMQ_bd β).2.le (Real.rpow_nonneg (abs_nonneg _) p)
    have h5 : 0 ≤ weightMass w Pset * |aP - 1| ^ p :=
      mul_nonneg hMP_pos.le (Real.rpow_nonneg (abs_nonneg _) p)
    exact mul_nonneg (mul_nonneg (mul_nonneg h1 h2) h3) (add_nonneg h4 h5)
  have hbad_nn : 0 ≤ if aP < 1 / 2 then
      (Real.sqrt (d : ℝ) * (2 * r)) ^ p * (weightMass w Pset / 2) else 0 := by
    split_ifs
    · exact mul_nonneg (Real.rpow_nonneg (by positivity) p) (by linarith)
    · exact le_rfl
  have hstep2 :
      transportCost p euclid (boxDensity c (2 * r) u) (weightedTarget Pset w μ) ≤
        cubeRepairConst d p * (4 * K) ^ (p - 1) * (2 * r) ^ p *
            ((∑ β : Fin d → Fin 2, weightMass w (Q β) * |aQ β - 1| ^ p) +
              weightMass w Pset * |aP - 1| ^ p) +
          if aP < 1 / 2 then
            (Real.sqrt (d : ℝ) * (2 * r)) ^ p * (weightMass w Pset / 2)
          else 0 := by
    by_cases haP_lo : 1 / 2 ≤ aP
    · have hnot : ¬ aP < 1 / 2 := not_lt.mpr haP_lo
      rw [if_neg hnot, add_zero, hwtP]
      have hb_pos : 0 < t / 2 := half_pos ht
      have hv_ge : ∀ x ∈ Pset, t / 2 ≤ v x := fun x hx => by
        dsimp only [v]
        have h1 : (1 / 2 : ℝ) * t ≤ aP * w x :=
          mul_le_mul haP_lo (hw_lo x hx) ht.le haP_nn
        linarith
      have hmass_uv : ∫ x in Pset, u x = ∫ x in Pset, v x := by
        have hu_s : ∫ x in Pset, u x = ∑ β : Fin d → Fin 2, ∫ x in Q β, u x :=
          setIntegral_box_eq_sum_boxSub h2r h2pos hu_int
        have hsum_u : ∑ β : Fin d → Fin 2, ∫ x in Q β, u x = (μ Pset).toReal := by
          have h1 : ∀ β, ∫ x in Q β, u x = (μ (Q β)).toReal := fun β => by
            have hcongr : ∫ x in Q β, u x = ∫ x in Q β, aQ β * w x :=
              setIntegral_congr_fun (boxSub_measurable c (2 * r) 2 β) (hu_eq_on β)
            rw [hcongr, integral_const_mul]
            exact div_mul_cancel₀ _ (hMQ_bd β).2.ne'
          simp_rw [h1]
          have hμ_sum : μ Pset = ∑ β : Fin d → Fin 2, μ (Q β) := by
            rw [← hQ_union, measure_iUnion hQ_disj (boxSub_measurable c (2 * r) 2), tsum_fintype]
          rw [hμ_sum, ENNReal.toReal_sum fun β _ => hμQ_fin β]
        have hv_s : ∫ x in Pset, v x = (μ Pset).toReal := by
          dsimp only [v]
          rw [integral_const_mul]
          exact div_mul_cancel₀ _ hMP_pos.ne'
        rw [hu_s, hsum_u, hv_s]
      have hLp_uv : IntegrableOn (fun x => |u x - v x| ^ p) Pset := by
        have hbd : ∀ x ∈ Pset, |u x - v x| ^ p ≤
            ((∑ β : Fin d → Fin 2, aQ β) + aP) ^ p * (K * t) ^ p := fun x hx => by
          rw [← Real.mul_rpow (add_nonneg (Finset.sum_nonneg fun β _ => haQ_nn β) haP_nn)
            (by positivity : 0 ≤ K * t)]
          refine Real.rpow_le_rpow (abs_nonneg _) ?_ hp_pos.le
          rw [← hQ_union, Set.mem_iUnion] at hx
          rcases hx with ⟨β, hβ⟩
          rw [hu_eq_on β x hβ]
          dsimp only [v]
          have haQ_le : aQ β ≤ ∑ γ : Fin d → Fin 2, aQ γ :=
            Finset.single_le_sum (fun γ _ => haQ_nn γ) (Finset.mem_univ β)
          have hw_nn_x : 0 ≤ w x := ht.le.trans (hw_lo x (hQ_sub β hβ))
          have hwx_le : w x ≤ K * t := hw_hi x (hQ_sub β hβ)
          calc
            |aQ β * w x - aP * w x| = |aQ β - aP| * w x := by
                  rw [← sub_mul, abs_mul, abs_of_nonneg hw_nn_x]
            _ ≤ (aQ β + aP) * w x := by
                  refine mul_le_mul_of_nonneg_right ?_ hw_nn_x
                  exact (abs_sub _ _).trans_eq (by rw [abs_of_nonneg (haQ_nn β), abs_of_nonneg haP_nn])
            _ ≤ ((∑ γ : Fin d → Fin 2, aQ γ) + aP) * (K * t) :=
                  mul_le_mul (by linarith) hwx_le hw_nn_x
                    (add_nonneg (Finset.sum_nonneg fun γ _ => haQ_nn γ) haP_nn)
        refine (integrableOn_const (C := ((∑ β : Fin d → Fin 2, aQ β) + aP) ^ p * (K * t) ^ p)
          (box_volume_finite c (2 * r))).mono'
          (((hu_meas.sub hv_meas).abs.pow_const p).aestronglyMeasurable) ?_
        filter_upwards [ae_restrict_mem (box_measurable c (2 * r))] with x hx
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) p)]
        exact hbd x hx
      have hrep := transportCost_box_repair h2r hb_pos hp hu_meas hv_meas hu_nn hv_ge
        hu_int hv_int hLp_uv hmass_uv
      have hint_uv :
          ∫ x in Pset, |u x - v x| ^ p ≤
            (K * t) ^ (p - 1) * 2 ^ (p - 1) *
              ((∑ β : Fin d → Fin 2, weightMass w (Q β) * |aQ β - 1| ^ p) +
                weightMass w Pset * |aP - 1| ^ p) := by
        rw [setIntegral_box_eq_sum_boxSub h2r h2pos hLp_uv]
        have hpiece : ∀ β : Fin d → Fin 2,
            ∫ x in Q β, |u x - v x| ^ p ≤
              (K * t) ^ (p - 1) * 2 ^ (p - 1) *
                (weightMass w (Q β) * |aQ β - 1| ^ p + weightMass w (Q β) * |aP - 1| ^ p) := by
          intro β
          have hdiff : |aQ β - aP| ^ p ≤ 2 ^ (p - 1) * (|aQ β - 1| ^ p + |aP - 1| ^ p) := by
            have htri_abs : |aQ β - aP| ≤ |aQ β - 1| + |aP - 1| := by
              have : aQ β - aP = (aQ β - 1) - (aP - 1) := by ring
              rw [this]; exact abs_sub _ _
            exact (Real.rpow_le_rpow (abs_nonneg _) htri_abs hp_pos.le).trans
              (add_rpow_le_two_rpow (abs_nonneg _) (abs_nonneg _) hp)
          have hcongr : ∫ x in Q β, |u x - v x| ^ p =
              ∫ x in Q β, |aQ β - aP| ^ p * (w x) ^ p := by
            refine setIntegral_congr_fun (boxSub_measurable c (2 * r) 2 β) fun x hx => ?_
            rw [hu_eq_on β x hx]
            dsimp only [v]
            rw [← sub_mul, abs_mul, abs_of_nonneg (ht.le.trans (hw_lo x (hQ_sub β hx))),
              Real.mul_rpow (abs_nonneg _) (ht.le.trans (hw_lo x (hQ_sub β hx)))]
          rw [hcongr]
          have hpt_w : ∀ x ∈ Q β, |aQ β - aP| ^ p * (w x) ^ p ≤
              (|aQ β - aP| ^ p * (K * t) ^ (p - 1)) * w x := fun x hx => by
            have hwx_pos : 0 < w x := lt_of_lt_of_le ht (hw_lo x (hQ_sub β hx))
            have hwx_pow : (w x) ^ p = (w x) ^ (p - 1) * w x := by
              rw [← Real.rpow_add_one hwx_pos.ne' (p - 1)]
              congr 1; ring
            have hwx_le : (w x) ^ (p - 1) ≤ (K * t) ^ (p - 1) :=
              Real.rpow_le_rpow hwx_pos.le (hw_hi x (hQ_sub β hx)) (by linarith)
            rw [hwx_pow, mul_assoc]
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hwx_le hwx_pos.le)
              (Real.rpow_nonneg (abs_nonneg _) p)
          have hmono : ∫ x in Q β, |aQ β - aP| ^ p * (w x) ^ p ≤
              (|aQ β - aP| ^ p * (K * t) ^ (p - 1)) * weightMass w (Q β) := by
            unfold weightMass
            rw [← integral_const_mul]
            refine setIntegral_mono_on ?_ ((hMQ_bd β).1.const_mul _)
              (boxSub_measurable c (2 * r) 2 β) hpt_w
            exact (hLp_uv.mono_set (hQ_sub β)).congr_fun (fun x hx => by
              dsimp only
              rw [hu_eq_on β x hx]
              dsimp only [v]
              rw [← sub_mul, abs_mul, abs_of_nonneg (ht.le.trans (hw_lo x (hQ_sub β hx))),
                Real.mul_rpow (abs_nonneg _) (ht.le.trans (hw_lo x (hQ_sub β hx)))])
              (boxSub_measurable c (2 * r) 2 β)
          calc
            ∫ x in Q β, |aQ β - aP| ^ p * (w x) ^ p
                ≤ (|aQ β - aP| ^ p * (K * t) ^ (p - 1)) * weightMass w (Q β) := hmono
            _ ≤ ((2 ^ (p - 1) * (|aQ β - 1| ^ p + |aP - 1| ^ p)) * (K * t) ^ (p - 1)) *
                  weightMass w (Q β) := by
                  have hMQ_nn : 0 ≤ weightMass w (Q β) := (hMQ_bd β).2.le
                  have hKt_nn : 0 ≤ (K * t) ^ (p - 1) :=
                    Real.rpow_nonneg (mul_nonneg (by linarith) ht.le) (p - 1)
                  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hdiff hKt_nn) hMQ_nn
            _ = (K * t) ^ (p - 1) * 2 ^ (p - 1) *
                  (weightMass w (Q β) * |aQ β - 1| ^ p + weightMass w (Q β) * |aP - 1| ^ p) := by
                  ring
        calc
          ∑ β : Fin d → Fin 2, ∫ x in Q β, |u x - v x| ^ p
              ≤ ∑ β : Fin d → Fin 2, (K * t) ^ (p - 1) * 2 ^ (p - 1) *
                  (weightMass w (Q β) * |aQ β - 1| ^ p + weightMass w (Q β) * |aP - 1| ^ p) :=
                Finset.sum_le_sum fun β _ => hpiece β
          _ = (K * t) ^ (p - 1) * 2 ^ (p - 1) *
                ((∑ β : Fin d → Fin 2, weightMass w (Q β) * |aQ β - 1| ^ p) +
                  (∑ β : Fin d → Fin 2, weightMass w (Q β)) * |aP - 1| ^ p) := by
                rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul]
          _ = (K * t) ^ (p - 1) * 2 ^ (p - 1) *
                ((∑ β : Fin d → Fin 2, weightMass w (Q β) * |aQ β - 1| ^ p) +
                  weightMass w Pset * |aP - 1| ^ p) := by rw [← hMP_sum]
      have hcancel : (t / 2) ^ (1 - p) * ((K * t) ^ (p - 1) * 2 ^ (p - 1)) = (4 * K) ^ (p - 1) := by
        have ht2_pos : 0 < t / 2 := half_pos ht
        have hinv : (t / 2) ^ (1 - p) = (2 / t) ^ (p - 1) := by
          rw [show (1 : ℝ) - p = -(p - 1) by ring, Real.rpow_neg ht2_pos.le,
            ← Real.inv_rpow ht2_pos.le, inv_div]
        rw [hinv, ← Real.mul_rpow (by positivity : (0 : ℝ) ≤ K * t) (by norm_num : (0 : ℝ) ≤ 2),
          ← Real.mul_rpow (by positivity : (0 : ℝ) ≤ 2 / t) (by positivity : (0 : ℝ) ≤ K * t * 2)]
        congr 1
        field_simp [ht.ne']
        ring
      calc
        transportCost p euclid (boxDensity c (2 * r) u) (boxDensity c (2 * r) v)
            ≤ cubeRepairConst d p * (2 * r) ^ p * (t / 2) ^ (1 - p) *
                ∫ x in Pset, |u x - v x| ^ p := hrep
        _ ≤ cubeRepairConst d p * (2 * r) ^ p * (t / 2) ^ (1 - p) *
              ((K * t) ^ (p - 1) * 2 ^ (p - 1) *
                ((∑ β : Fin d → Fin 2, weightMass w (Q β) * |aQ β - 1| ^ p) +
                  weightMass w Pset * |aP - 1| ^ p)) := by
              refine mul_le_mul_of_nonneg_left hint_uv ?_
              exact mul_nonneg (mul_nonneg (cubeRepairConst_nonneg d p)
                (Real.rpow_nonneg h2r.le p)) (Real.rpow_nonneg hb_pos.le (1 - p))
        _ = cubeRepairConst d p * ((t / 2) ^ (1 - p) * ((K * t) ^ (p - 1) * 2 ^ (p - 1))) *
              (2 * r) ^ p *
              ((∑ β : Fin d → Fin 2, weightMass w (Q β) * |aQ β - 1| ^ p) +
                weightMass w Pset * |aP - 1| ^ p) := by ring
        _ = cubeRepairConst d p * (4 * K) ^ (p - 1) * (2 * r) ^ p *
              ((∑ β : Fin d → Fin 2, weightMass w (Q β) * |aQ β - 1| ^ p) +
                weightMass w Pset * |aP - 1| ^ p) := by rw [hcancel]
    · have haP_lt : aP < 1 / 2 := lt_of_not_ge haP_lo
      rw [if_pos haP_lt]
      have hdiam : ∀ x ∈ Kset, ∀ y ∈ Kset, euclid x y ≤ Real.sqrt (d : ℝ) * (2 * r) := by
        intro x hx y hy
        have hx' : x - c ∈ closedCube d (2 * r) := fun j _ => by
          have hj := hx j (Set.mem_univ j)
          simp only [Pi.sub_apply, Set.mem_Icc] at hj ⊢
          constructor <;> linarith
        have hy' : y - c ∈ closedCube d (2 * r) := fun j _ => by
          have hj := hy j (Set.mem_univ j)
          simp only [Pi.sub_apply, Set.mem_Icc] at hj ⊢
          constructor <;> linarith
        have hsub : x - y = (x - c) - (y - c) := by abel
        change euclideanNorm (x - y) ≤ Real.sqrt (d : ℝ) * (2 * r)
        rw [hsub]
        exact closedCube_diameter h2r.le hx' hy'
      have hbad := transportCost_le_subplan (π := (0 : Measure (Vec d × Vec d)))
        (μ := boxDensity c (2 * r) u) (ν := weightedTarget Pset w μ)
        (dist := euclid) (p := p) (D := Real.sqrt (d : ℝ) * (2 * r))
        (hmass_U.symm.trans hmass_P) (by simp; exact bot_le) (by simp; exact bot_le)
        euclid_nonneg_pair hp_pos.le (euclid_continuous_pair.measurable.pow_const p)
        hK_cpt.measurableSet hae_u hae_v hdiam
      simp only [Measure.coe_zero, Pi.zero_apply, tsub_zero, integral_zero_measure, zero_add] at hbad
      have hmass_le : ((boxDensity c (2 * r) u) Set.univ).toReal ≤ weightMass w Pset / 2 := by
        rw [← hmass_U, Measure.restrict_apply_univ]
        have hmul : (μ Pset).toReal = aP * weightMass w Pset := (div_mul_cancel₀ _ hMP_pos.ne').symm
        rw [hmul]
        nlinarith [hMP_pos]
      have hle_bad : transportCost p euclid (boxDensity c (2 * r) u) (weightedTarget Pset w μ) ≤
          (Real.sqrt (d : ℝ) * (2 * r)) ^ p * (weightMass w Pset / 2) :=
        hbad.trans (mul_le_mul_of_nonneg_left hmass_le (Real.rpow_nonneg (by positivity) p))
      linarith [hgood_nn]
  have hstep2_rpow := Real.rpow_le_rpow
    (transportCost_nonneg p euclid_nonneg_pair _ _) hstep2 (inv_nonneg.mpr hp_pos.le)
  exact htri.trans (add_le_add hstep1_rpow hstep2_rpow)

end WeightedParentMerge

/-! ### Section 5: Expected dyadic merging tower and standalone `weighted_block_estimate` -/

section DyadicTower

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- Scale-invariant ratio-moment hypothesis on all dyadic subcubes of `box c R` of depth `N`. -/
structure DyadicRatioBound (P : Measure Ω) (η : Ω → Measure (Vec d)) (w : Vec d → ℝ)
    (p : ℝ) (c : Vec d) (R : ℝ) (N : ℕ) (Bp Btail : ℝ) : Prop where
  aemeas : AEMeasurable η P
  fin : ∀ᵐ ω ∂P, η ω (box c R) ≠ ∞
  rpow_int : ∀ j ≤ N, ∀ i : Fin d → Fin (2 ^ (N - j)),
    Integrable (fun ω => |weightedRatio w (boxSub c R (2 ^ (N - j)) i) (η ω) - 1| ^ p) P
  rpow_le : ∀ j ≤ N, ∀ i : Fin d → Fin (2 ^ (N - j)),
    ∫ ω, |weightedRatio w (boxSub c R (2 ^ (N - j)) i) (η ω) - 1| ^ p ∂P ≤
      Bp * (R / (2 ^ (N - j) : ℕ)) ^ (-(((d : ℝ) - 2) / 2) * p)
  tail_le : ∀ j ≤ N, ∀ i : Fin d → Fin (2 ^ (N - j)),
    (P {ω | weightedRatio w (boxSub c R (2 ^ (N - j)) i) (η ω) < 1 / 2}).toReal ≤
      Btail * (R / (2 ^ (N - j) : ℕ)) ^ (-(((d : ℝ) - 2) / 2) * p)

/-- Sum of expected weighted costs over the `(2^(N - j))^d` dyadic subcubes at level `j`. -/
def levelWeightedCost (P : Measure Ω) (η : Ω → Measure (Vec d)) (w : Vec d → ℝ)
    (p : ℝ) (c : Vec d) (R : ℝ) (N j : ℕ) : ℝ :=
  ∑ i : Fin d → Fin (2 ^ (N - j)),
    ∫ ω, weightedCost p euclid (boxSub c R (2 ^ (N - j)) i) w (η ω) ∂P

/-- Explicit per-step merge constant (independent of `c`, `R`, `t`, `N`, `j`). -/
def weightedMergeConst (d : ℕ) (p K Bp Btail : ℝ) : ℝ :=
  (cubeRepairConst d p * (4 * K) ^ (p - 1) * (2 : ℝ) ^ p * (2 * Bp) +
    (Real.sqrt (d : ℝ) * 2) ^ p * (Btail / 2)) ^ p⁻¹

lemma weightedMergeConst_nonneg (d : ℕ) {p K Bp Btail : ℝ}
    (_hp : 1 ≤ p) (hK : 1 ≤ K) (hBp : 0 ≤ Bp) (hBtail : 0 ≤ Btail) :
    0 ≤ weightedMergeConst d p K Bp Btail := by
  unfold weightedMergeConst
  have h1 := cubeRepairConst_nonneg d p
  have h2 : 0 ≤ (4 * K) ^ (p - 1) := Real.rpow_nonneg (by linarith) (p - 1)
  have h3 : 0 ≤ (2 : ℝ) ^ p := Real.rpow_nonneg (by norm_num) p
  have h4 : 0 ≤ (Real.sqrt (d : ℝ) * 2) ^ p := Real.rpow_nonneg (by positivity) p
  exact Real.rpow_nonneg (add_nonneg (mul_nonneg (mul_nonneg (mul_nonneg h1 h2) h3) (by linarith))
    (mul_nonneg h4 (by linarith))) p⁻¹

lemma integrable_mass_of_dyadicRatio [IsProbabilityMeasure P]
    {η : Ω → Measure (Vec d)} {w : Vec d → ℝ} {p c R Bp Btail} {N : ℕ}
    (hp : 1 ≤ p) (hM_pos : ∀ j ≤ N, ∀ i : Fin d → Fin (2 ^ (N - j)),
      0 < weightMass w (boxSub c R (2 ^ (N - j)) i))
    (hD : DyadicRatioBound P η w p c R N Bp Btail) (j : ℕ) (hj : j ≤ N)
    (i : Fin d → Fin (2 ^ (N - j))) :
    Integrable (fun ω => (η ω (boxSub c R (2 ^ (N - j)) i)).toReal) P := by
  let Q := boxSub c R (2 ^ (N - j)) i
  have hM : 0 < weightMass w Q := hM_pos j hj i
  have hmeas_ratio : AEMeasurable (fun ω => weightedRatio w Q (η ω)) P :=
    ((ENNReal.measurable_toReal.comp (Measure.measurable_coe (boxSub_measurable c R _ i))).comp_aemeasurable
      hD.aemeas).div_const _
  have hsub_int : Integrable (fun ω => |weightedRatio w Q (η ω) - 1|) P := by
    refine ((integrable_const (1 : ℝ)).add (hD.rpow_int j hj i)).mono'
      (continuous_abs.comp_aestronglyMeasurable (hmeas_ratio.sub aemeasurable_const).aestronglyMeasurable) ?_
    filter_upwards with ω
    rw [Real.norm_eq_abs, abs_abs]
    change |weightedRatio w Q (η ω) - 1| ≤ 1 + |weightedRatio w Q (η ω) - 1| ^ p
    by_cases hle1 : |weightedRatio w Q (η ω) - 1| ≤ 1
    · linarith [Real.rpow_nonneg (abs_nonneg (weightedRatio w Q (η ω) - 1)) p]
    · have hgt1 : 1 ≤ |weightedRatio w Q (η ω) - 1| := (not_le.mp hle1).le
      have hpow : |weightedRatio w Q (η ω) - 1| ≤ |weightedRatio w Q (η ω) - 1| ^ p := by
        simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hgt1 hp
      linarith
  have hratio_int : Integrable (fun ω => weightedRatio w Q (η ω)) P := by
    refine ((integrable_const (1 : ℝ)).add hsub_int).mono' hmeas_ratio.aestronglyMeasurable ?_
    filter_upwards with ω
    rw [Real.norm_eq_abs]
    have hnn : 0 ≤ weightedRatio w Q (η ω) := div_nonneg ENNReal.toReal_nonneg hM.le
    rw [abs_of_nonneg hnn]
    change weightedRatio w Q (η ω) ≤ 1 + |weightedRatio w Q (η ω) - 1|
    linarith [le_abs_self (weightedRatio w Q (η ω) - 1)]
  have heq : (fun ω => (η ω Q).toReal) = fun ω => weightMass w Q * weightedRatio w Q (η ω) := by
    funext ω
    unfold weightedRatio
    field_simp [hM.ne']
  rw [heq]
  exact hratio_int.const_mul (weightMass w Q)

/-- One-level expected weighted dyadic merge step (`j < N`), valid for all `d ≥ 3`, `1 ≤ p`,
`0 < t ≤ w ≤ K * t` (`1 ≤ K`). -/
theorem weighted_dyadic_step [IsProbabilityMeasure P]
    {η : Ω → Measure (Vec d)} {w : Vec d → ℝ} {p t K R Bp Btail : ℝ} {c : Vec d} {N j : ℕ}
    (hd : 3 ≤ d) (hp : 1 ≤ p) (ht : 0 < t) (hK : 1 ≤ K) (hR : 0 < R)
    (hBp : 0 ≤ Bp) (hBtail : 0 ≤ Btail) (hj : j < N)
    (hw_meas : Measurable w)
    (hw_lo : ∀ x ∈ box c R, t ≤ w x) (hw_hi : ∀ x ∈ box c R, w x ≤ K * t)
    (hD : DyadicRatioBound P η w p c R N Bp Btail) :
    let rj : ℝ := R / (2 ^ (N - j) : ℕ)
    (levelWeightedCost P η w p c R N (j + 1)) ^ p⁻¹ ≤
      (levelWeightedCost P η w p c R N j) ^ p⁻¹ +
        weightedMergeConst d p K Bp Btail * (weightMass w (box c R)) ^ p⁻¹ *
          rj ^ (1 - ((d : ℝ) - 2) / 2) := by
  dsimp only
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
  let m : ℕ := 2 ^ (N - (j + 1))
  have hm_pos : 0 < m := pow_pos (by decide) _
  have h2m_eq : 2 * m = 2 ^ (N - j) := by
    dsimp only [m]
    have hsub : N - j = (N - (j + 1)) + 1 := by omega
    rw [hsub, pow_succ']
  let rj : ℝ := R / (2 ^ (N - j) : ℕ)
  have hrj_pos : 0 < rj := div_pos hR (by positivity)
  have h2rj_eq : 2 * rj = R / (m : ℝ) := by
    dsimp only [rj]
    rw [← h2m_eq]
    have hm_ne : (m : ℝ) ≠ 0 := by exact_mod_cast hm_pos.ne'
    push_cast
    field_simp [hm_ne]
  have hM_pos_all : ∀ l ≤ N, ∀ i : Fin d → Fin (2 ^ (N - l)),
      0 < weightMass w (boxSub c R (2 ^ (N - l)) i) := fun l _ i => by
    have hk_pos : 0 < 2 ^ (N - l) := pow_pos (by decide) _
    have hsub : boxSub c R (2 ^ (N - l)) i ⊆ box c R := boxSub_subset (c := c) hR hk_pos i
    exact (weightMass_box_bounds (div_pos hR (by positivity)) ht hw_meas
      (fun x hx => hw_lo x (hsub hx)) (fun x hx => hw_hi x (hsub hx))).2.2.2
  have hcost_int : ∀ l ≤ N, ∀ i : Fin d → Fin (2 ^ (N - l)),
      Integrable (fun ω => weightedCost p euclid (boxSub c R (2 ^ (N - l)) i) w (η ω)) P := by
    intro l hl i
    have hk_pos : 0 < 2 ^ (N - l) := pow_pos (by decide) _
    let rl : ℝ := R / (2 ^ (N - l) : ℕ)
    have hrl_pos : 0 < rl := div_pos hR (by positivity)
    let S := boxSub c R (2 ^ (N - l)) i
    have hS_sub : S ⊆ box c R := boxSub_subset (c := c) hR hk_pos i
    have hK_cpt : IsCompact (closedCubeAt (boxSubCorner c R (2 ^ (N - l)) i) rl) :=
      isCompact_univ_pi fun _ => isCompact_Icc
    have hS_sub_K : S ⊆ closedCubeAt (boxSubCorner c R (2 ^ (N - l)) i) rl := fun x hx idx _ => by
      have hj := mem_box.mp hx idx
      exact ⟨hj.1, hj.2.le⟩
    obtain ⟨hν_pos, hν_top⟩ := withDensity_box_pos_ne_top hrl_pos ht hw_meas
      (fun x hx => hw_lo x (hS_sub hx)) (fun x hx => hw_hi x (hS_sub hx))
    have hfin_S : ∀ᵐ ω ∂P, η ω S ≠ ∞ :=
      hD.fin.mono fun ω hω => ne_top_of_le_ne_top hω (measure_mono hS_sub)
    exact integrable_weightedCost_of_mass hK_cpt (boxSub_measurable c R _ i) hS_sub_K hp_pos
      euclid_continuous_pair euclid_nonneg_pair hν_pos hν_top hD.aemeas hfin_S
      (integrable_mass_of_dyadicRatio hp hM_pos_all hD l hl i)
  let Par : (Fin d → Fin m) → Set (Vec d) := fun α => boxSub c R m α
  let Ch : (Fin d → Fin m) → (Fin d → Fin 2) → Set (Vec d) :=
    fun α β => boxSub (boxSubCorner c R m α) (2 * rj) 2 β
  have hCh_eq : ∀ α β, Ch α β = boxSub c R (2 ^ (N - j)) (dyadicLevelEquiv d N j hj (α, β)) :=
    fun α β => by
      dsimp only [Ch]
      rw [h2rj_eq, boxSub_dyadicLevel c R hj α β]
  let Err : (Fin d → Fin m) → Ω → ℝ := fun α ω =>
    cubeRepairConst d p * (4 * K) ^ (p - 1) * (2 * rj) ^ p *
        ((∑ β : Fin d → Fin 2, weightMass w (Ch α β) * |weightedRatio w (Ch α β) (η ω) - 1| ^ p) +
          weightMass w (Par α) * |weightedRatio w (Par α) (η ω) - 1| ^ p) +
      if weightedRatio w (Par α) (η ω) < 1 / 2 then
        (Real.sqrt (d : ℝ) * (2 * rj)) ^ p * (weightMass w (Par α) / 2)
      else 0
  have hErr_nn : ∀ α ω, 0 ≤ Err α ω := fun α ω => by
    dsimp only [Err]
    have h1 := cubeRepairConst_nonneg d p
    have h2 : 0 ≤ (4 * K) ^ (p - 1) := Real.rpow_nonneg (by linarith) (p - 1)
    have h3 : 0 ≤ (2 * rj) ^ p := Real.rpow_nonneg (by positivity) p
    have h4 : 0 ≤ ∑ β : Fin d → Fin 2, weightMass w (Ch α β) *
        |weightedRatio w (Ch α β) (η ω) - 1| ^ p := by
      refine Finset.sum_nonneg fun β _ => mul_nonneg ?_ (Real.rpow_nonneg (abs_nonneg _) p)
      rw [hCh_eq α β]
      exact (hM_pos_all j (Nat.le_of_lt hj) _).le
    have h5 : 0 ≤ weightMass w (Par α) * |weightedRatio w (Par α) (η ω) - 1| ^ p :=
      mul_nonneg (hM_pos_all (j + 1) hj α).le (Real.rpow_nonneg (abs_nonneg _) p)
    have h6 : 0 ≤ if weightedRatio w (Par α) (η ω) < 1 / 2 then
        (Real.sqrt (d : ℝ) * (2 * rj)) ^ p * (weightMass w (Par α) / 2) else 0 := by
      split_ifs
      · exact mul_nonneg (Real.rpow_nonneg (by positivity) p)
          (div_nonneg (hM_pos_all (j + 1) hj α).le two_pos.le)
      · exact le_rfl
    exact add_nonneg (mul_nonneg (mul_nonneg (mul_nonneg h1 h2) h3) (add_nonneg h4 h5)) h6
  have hErr_int_le : ∀ α : Fin d → Fin m,
      Integrable (Err α) P ∧
        ∫ ω, Err α ω ∂P ≤
          (cubeRepairConst d p * (4 * K) ^ (p - 1) * (2 : ℝ) ^ p * (2 * Bp) +
            (Real.sqrt (d : ℝ) * 2) ^ p * (Btail / 2)) *
          weightMass w (Par α) * rj ^ (p * (1 - ((d : ℝ) - 2) / 2)) := by
    intro α
    have hPar_sub : Par α ⊆ box c R := boxSub_subset (c := c) hR hm_pos α
    have hPar_int_w : IntegrableOn w (Par α) :=
      (weightMass_box_bounds (div_pos hR (by positivity)) ht hw_meas
        (fun x hx => hw_lo x (hPar_sub hx)) (fun x hx => hw_hi x (hPar_sub hx))).1
    have hMP_sum : weightMass w (Par α) = ∑ β : Fin d → Fin 2, weightMass w (Ch α β) := by
      dsimp only [Par, Ch, boxSub, weightMass]
      rw [← h2rj_eq]
      exact setIntegral_box_eq_sum_boxSub (by positivity) (by decide)
        (by rwa [h2rj_eq])
    have hCh_rpow : ∀ β, Integrable (fun ω => |weightedRatio w (Ch α β) (η ω) - 1| ^ p) P ∧
        ∫ ω, |weightedRatio w (Ch α β) (η ω) - 1| ^ p ∂P ≤
          Bp * rj ^ (-(((d : ℝ) - 2) / 2) * p) := fun β => by
      rw [hCh_eq α β]
      exact ⟨hD.rpow_int j (Nat.le_of_lt hj) _, hD.rpow_le j (Nat.le_of_lt hj) _⟩
    have hPar_rpow_int := hD.rpow_int (j + 1) hj α
    have hPar_rpow_le : ∫ ω, |weightedRatio w (Par α) (η ω) - 1| ^ p ∂P ≤
        Bp * rj ^ (-(((d : ℝ) - 2) / 2) * p) := by
      have h1 := hD.rpow_le (j + 1) hj α
      have hside : (R / (m : ℝ)) = 2 * rj := h2rj_eq.symm
      rw [hside] at h1
      have hexp_neg : -(((d : ℝ) - 2) / 2) * p ≤ 0 := by
        have hd3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
        nlinarith
      have hmon : (2 * rj) ^ (-(((d : ℝ) - 2) / 2) * p) ≤ rj ^ (-(((d : ℝ) - 2) / 2) * p) :=
        Real.rpow_le_rpow_of_nonpos hrj_pos (by linarith) hexp_neg
      exact h1.trans (mul_le_mul_of_nonneg_left hmon hBp)
    have hPar_tail_le : (P {ω | weightedRatio w (Par α) (η ω) < 1 / 2}).toReal ≤
        Btail * rj ^ (-(((d : ℝ) - 2) / 2) * p) := by
      have h1 := hD.tail_le (j + 1) hj α
      have hside : (R / (m : ℝ)) = 2 * rj := h2rj_eq.symm
      rw [hside] at h1
      have hexp_neg : -(((d : ℝ) - 2) / 2) * p ≤ 0 := by
        have hd3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
        nlinarith
      have hmon : (2 * rj) ^ (-(((d : ℝ) - 2) / 2) * p) ≤ rj ^ (-(((d : ℝ) - 2) / 2) * p) :=
        Real.rpow_le_rpow_of_nonpos hrj_pos (by linarith) hexp_neg
      exact h1.trans (mul_le_mul_of_nonneg_left hmon hBtail)
    let Cbad : ℝ := (Real.sqrt (d : ℝ) * (2 * rj)) ^ p * (weightMass w (Par α) / 2)
    have hCbad_nn : 0 ≤ Cbad :=
      mul_nonneg (Real.rpow_nonneg (by positivity) p) (div_nonneg (hM_pos_all (j + 1) hj α).le two_pos.le)
    let η' : Ω → Measure (Vec d) := hD.aemeas.mk η
    have hη'_meas : Measurable η' := hD.aemeas.measurable_mk
    have hη_ae : η =ᵐ[P] η' := hD.aemeas.ae_eq_mk
    let Sbad : Set Ω := {ω | weightedRatio w (Par α) (η ω) < 1 / 2}
    let Sbad' : Set Ω := {ω | weightedRatio w (Par α) (η' ω) < 1 / 2}
    have hSbad'_meas : MeasurableSet Sbad' := by
      have hm_rat : Measurable (fun ω => weightedRatio w (Par α) (η' ω)) :=
        ((ENNReal.measurable_toReal.comp (Measure.measurable_coe (boxSub_measurable c R m α))).comp
          hη'_meas).div_const _
      exact measurableSet_lt hm_rat measurable_const
    have hbad_ae : (fun ω => if weightedRatio w (Par α) (η ω) < 1 / 2 then Cbad else 0) =ᵐ[P]
        Sbad'.indicator (fun _ => Cbad) := by
      filter_upwards [hη_ae] with ω hω
      by_cases hlt : weightedRatio w (Par α) (η' ω) < 1 / 2
      · have hlt' : weightedRatio w (Par α) (η ω) < 1 / 2 := by rwa [hω]
        simp only [Sbad', Set.mem_ofPred_eq, hlt, hlt', if_true, Set.indicator_of_mem]
      · have hlt' : ¬ weightedRatio w (Par α) (η ω) < 1 / 2 := by rwa [hω]
        simp only [Sbad', Set.mem_ofPred_eq, hlt, hlt', if_false, Set.indicator_of_notMem,
          not_false_eq_true]
    have hSbad_eq : P Sbad = P Sbad' := by
      refine measure_congr ?_
      change ∀ᵐ ω ∂P, (ω ∈ Sbad ↔ ω ∈ Sbad')
      filter_upwards [hη_ae] with ω hω
      simp only [Sbad, Sbad', Set.mem_ofPred_eq, hω]
    have hbad_int : Integrable (fun ω => if weightedRatio w (Par α) (η ω) < 1 / 2 then Cbad else 0) P :=
      ((integrable_const Cbad).indicator hSbad'_meas).congr hbad_ae.symm
    have hbad_val :
        ∫ ω, (if weightedRatio w (Par α) (η ω) < 1 / 2 then Cbad else 0) ∂P =
          Cbad * (P Sbad).toReal := by
      rw [integral_congr_ae hbad_ae, integral_indicator_const _ hSbad'_meas, smul_eq_mul,
        Measure.real, ← hSbad_eq, mul_comm]
    have hsumCh_int : Integrable (fun ω => ∑ β : Fin d → Fin 2,
        weightMass w (Ch α β) * |weightedRatio w (Ch α β) (η ω) - 1| ^ p) P :=
      integrable_finsetSum Finset.univ fun β _ => (hCh_rpow β).1.const_mul _
    have hgood_int : Integrable (fun ω =>
        cubeRepairConst d p * (4 * K) ^ (p - 1) * (2 * rj) ^ p *
          ((∑ β : Fin d → Fin 2, weightMass w (Ch α β) * |weightedRatio w (Ch α β) (η ω) - 1| ^ p) +
            weightMass w (Par α) * |weightedRatio w (Par α) (η ω) - 1| ^ p)) P :=
      (hsumCh_int.add (hPar_rpow_int.const_mul _)).const_mul _
    refine ⟨hgood_int.add hbad_int, ?_⟩
    change ∫ ω, (cubeRepairConst d p * (4 * K) ^ (p - 1) * (2 * rj) ^ p *
        ((∑ β : Fin d → Fin 2, weightMass w (Ch α β) * |weightedRatio w (Ch α β) (η ω) - 1| ^ p) +
          weightMass w (Par α) * |weightedRatio w (Par α) (η ω) - 1| ^ p) +
        if weightedRatio w (Par α) (η ω) < 1 / 2 then Cbad else 0) ∂P ≤ _
    rw [integral_add hgood_int hbad_int, integral_const_mul,
      integral_add hsumCh_int (hPar_rpow_int.const_mul _),
      integral_finsetSum Finset.univ fun β _ => (hCh_rpow β).1.const_mul _,
      integral_const_mul, hbad_val]
    have hsumCh_le :
        ∑ β : Fin d → Fin 2, ∫ ω, weightMass w (Ch α β) * |weightedRatio w (Ch α β) (η ω) - 1| ^ p ∂P ≤
          weightMass w (Par α) * (Bp * rj ^ (-(((d : ℝ) - 2) / 2) * p)) := by
      have h1 : ∀ β : Fin d → Fin 2,
          ∫ ω, weightMass w (Ch α β) * |weightedRatio w (Ch α β) (η ω) - 1| ^ p ∂P ≤
            weightMass w (Ch α β) * (Bp * rj ^ (-(((d : ℝ) - 2) / 2) * p)) := fun β => by
        rw [integral_const_mul]
        have hMβ_nn : 0 ≤ weightMass w (Ch α β) := by
          rw [hCh_eq α β]
          exact (hM_pos_all j (Nat.le_of_lt hj) _).le
        exact mul_le_mul_of_nonneg_left (hCh_rpow β).2 hMβ_nn
      calc
        ∑ β : Fin d → Fin 2, ∫ ω, weightMass w (Ch α β) * |weightedRatio w (Ch α β) (η ω) - 1| ^ p ∂P
            ≤ ∑ β : Fin d → Fin 2,
                weightMass w (Ch α β) * (Bp * rj ^ (-(((d : ℝ) - 2) / 2) * p)) :=
              Finset.sum_le_sum fun β _ => h1 β
        _ = (∑ β : Fin d → Fin 2, weightMass w (Ch α β)) * (Bp * rj ^ (-(((d : ℝ) - 2) / 2) * p)) :=
              (Finset.sum_mul _ _ _).symm
        _ = weightMass w (Par α) * (Bp * rj ^ (-(((d : ℝ) - 2) / 2) * p)) := by rw [← hMP_sum]
    have hPar_term :
        weightMass w (Par α) * ∫ ω, |weightedRatio w (Par α) (η ω) - 1| ^ p ∂P ≤
          weightMass w (Par α) * (Bp * rj ^ (-(((d : ℝ) - 2) / 2) * p)) :=
      mul_le_mul_of_nonneg_left hPar_rpow_le (hM_pos_all (j + 1) hj α).le
    have hbad_term :
        Cbad * (P Sbad).toReal ≤
          ((Real.sqrt (d : ℝ) * 2) ^ p * (Btail / 2)) * weightMass w (Par α) *
            rj ^ (p * (1 - ((d : ℝ) - 2) / 2)) := by
      have h1 : Cbad * (P Sbad).toReal ≤ Cbad * (Btail * rj ^ (-(((d : ℝ) - 2) / 2) * p)) :=
        mul_le_mul_of_nonneg_left hPar_tail_le hCbad_nn
      refine h1.trans_eq ?_
      dsimp only [Cbad]
      rw [show Real.sqrt (d : ℝ) * (2 * rj) = (Real.sqrt (d : ℝ) * 2) * rj by ring,
        Real.mul_rpow (by positivity) hrj_pos.le]
      have hpow : rj ^ p * rj ^ (-(((d : ℝ) - 2) / 2) * p) = rj ^ (p * (1 - ((d : ℝ) - 2) / 2)) := by
        rw [← Real.rpow_add hrj_pos]
        congr 1; ring
      calc
        (Real.sqrt (d : ℝ) * 2) ^ p * rj ^ p * (weightMass w (Par α) / 2) *
            (Btail * rj ^ (-(((d : ℝ) - 2) / 2) * p))
            = (Real.sqrt (d : ℝ) * 2) ^ p * (Btail / 2) * weightMass w (Par α) *
                (rj ^ p * rj ^ (-(((d : ℝ) - 2) / 2) * p)) := by ring
        _ = (Real.sqrt (d : ℝ) * 2) ^ p * (Btail / 2) * weightMass w (Par α) *
              rj ^ (p * (1 - ((d : ℝ) - 2) / 2)) := by rw [hpow]
    have hgood_term :
        cubeRepairConst d p * (4 * K) ^ (p - 1) * (2 * rj) ^ p *
            ((∑ β : Fin d → Fin 2,
                ∫ ω, weightMass w (Ch α β) * |weightedRatio w (Ch α β) (η ω) - 1| ^ p ∂P) +
              weightMass w (Par α) * ∫ ω, |weightedRatio w (Par α) (η ω) - 1| ^ p ∂P) ≤
          (cubeRepairConst d p * (4 * K) ^ (p - 1) * (2 : ℝ) ^ p * (2 * Bp)) *
            weightMass w (Par α) * rj ^ (p * (1 - ((d : ℝ) - 2) / 2)) := by
      have hpref_nn : 0 ≤ cubeRepairConst d p * (4 * K) ^ (p - 1) * (2 * rj) ^ p :=
        mul_nonneg (mul_nonneg (cubeRepairConst_nonneg d p)
          (Real.rpow_nonneg (by linarith) (p - 1))) (Real.rpow_nonneg (by positivity) p)
      have h1 := mul_le_mul_of_nonneg_left (add_le_add hsumCh_le hPar_term) hpref_nn
      refine h1.trans_eq ?_
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hrj_pos.le]
      have hpow : rj ^ p * rj ^ (-(((d : ℝ) - 2) / 2) * p) = rj ^ (p * (1 - ((d : ℝ) - 2) / 2)) := by
        rw [← Real.rpow_add hrj_pos]
        congr 1; ring
      calc
        cubeRepairConst d p * (4 * K) ^ (p - 1) * ((2 : ℝ) ^ p * rj ^ p) *
            (weightMass w (Par α) * (Bp * rj ^ (-(((d : ℝ) - 2) / 2) * p)) +
              weightMass w (Par α) * (Bp * rj ^ (-(((d : ℝ) - 2) / 2) * p)))
            = cubeRepairConst d p * (4 * K) ^ (p - 1) * (2 : ℝ) ^ p * (2 * Bp) *
                weightMass w (Par α) * (rj ^ p * rj ^ (-(((d : ℝ) - 2) / 2) * p)) := by ring
        _ = cubeRepairConst d p * (4 * K) ^ (p - 1) * (2 : ℝ) ^ p * (2 * Bp) *
              weightMass w (Par α) * rj ^ (p * (1 - ((d : ℝ) - 2) / 2)) := by rw [hpow]
    linarith [hgood_term, hbad_term]
  have hPar_mink : ∀ α : Fin d → Fin m,
      (∫ ω, weightedCost p euclid (Par α) w (η ω) ∂P) ^ p⁻¹ ≤
        (∫ ω, ∑ β : Fin d → Fin 2, weightedCost p euclid (Ch α β) w (η ω) ∂P) ^ p⁻¹ +
          (∫ ω, Err α ω ∂P) ^ p⁻¹ := by
    intro α
    have hPar_sub : Par α ⊆ box c R := boxSub_subset (c := c) hR hm_pos α
    have hCh_int_β : ∀ β, Integrable (fun ω => weightedCost p euclid (Ch α β) w (η ω)) P := fun β => by
      rw [hCh_eq α β]
      exact hcost_int j (Nat.le_of_lt hj) _
    refine integral_rpow_inv_le_add hp
      (fun ω => weightedCost_nonneg p euclid_nonneg_pair _ _ _)
      (fun ω => Finset.sum_nonneg fun β _ => weightedCost_nonneg p euclid_nonneg_pair _ _ _)
      (hErr_nn α)
      (hcost_int (j + 1) hj α)
      (integrable_finsetSum Finset.univ fun β _ => hCh_int_β β)
      (hErr_int_le α).1 ?_
    filter_upwards [hD.fin] with ω hω
    have hPar_fin : η ω (Par α) ≠ ∞ := ne_top_of_le_ne_top hω (measure_mono hPar_sub)
    have hPar_box : Par α = box (boxSubCorner c R m α) (2 * rj) := by
      dsimp only [Par, boxSub]
      rw [h2rj_eq]
    have hstep := weightedCost_parent_root_le (c := boxSubCorner c R m α) (r := rj) (p := p)
      (t := t) (K := K) (w := w) hrj_pos hp ht hK hw_meas
      (fun x hx => hw_lo x (hPar_sub (by rwa [hPar_box])))
      (fun x hx => hw_hi x (hPar_sub (by rwa [hPar_box])))
      (by rwa [← hPar_box])
    simpa only [← hPar_box, Ch, Err] using hstep
  have hsum_mink := finset_sum_rpow_inv_le_add hp
    (u := fun α : Fin d → Fin m => ∫ ω, weightedCost p euclid (Par α) w (η ω) ∂P)
    (w := fun α : Fin d → Fin m => ∫ ω, ∑ β : Fin d → Fin 2, weightedCost p euclid (Ch α β) w (η ω) ∂P)
    (v := fun α : Fin d → Fin m => ∫ ω, Err α ω ∂P)
    (fun α => integral_nonneg fun _ => weightedCost_nonneg p euclid_nonneg_pair _ _ _)
    (fun α => integral_nonneg fun _ =>
      Finset.sum_nonneg fun β _ => weightedCost_nonneg p euclid_nonneg_pair _ _ _)
    (fun α => integral_nonneg (hErr_nn α))
    hPar_mink
  have hLHS_eq : (∑ α : Fin d → Fin m, ∫ ω, weightedCost p euclid (Par α) w (η ω) ∂P) =
      levelWeightedCost P η w p c R N (j + 1) := rfl
  have hCh_sum_eq :
      (∑ α : Fin d → Fin m, ∫ ω, ∑ β : Fin d → Fin 2, weightedCost p euclid (Ch α β) w (η ω) ∂P) =
        levelWeightedCost P η w p c R N j := by
    have hswap : ∀ α : Fin d → Fin m,
        (∫ ω, ∑ β : Fin d → Fin 2, weightedCost p euclid (Ch α β) w (η ω) ∂P) =
          ∑ β : Fin d → Fin 2, ∫ ω, weightedCost p euclid (Ch α β) w (η ω) ∂P := fun α => by
      refine integral_finsetSum Finset.univ fun β _ => ?_
      rw [hCh_eq α β]
      exact hcost_int j (Nat.le_of_lt hj) _
    simp_rw [hswap, hCh_eq]
    rw [← Fintype.sum_prod_type']
    exact Equiv.sum_comp (dyadicLevelEquiv d N j hj)
      (fun i : Fin d → Fin (2 ^ (N - j)) =>
        ∫ ω, weightedCost p euclid (boxSub c R (2 ^ (N - j)) i) w (η ω) ∂P)
  have hM_total_sum : ∑ α : Fin d → Fin m, weightMass w (Par α) = weightMass w (box c R) :=
    (setIntegral_box_eq_sum_boxSub hR hm_pos
      (weightMass_box_bounds hR ht hw_meas hw_lo hw_hi).1).symm
  have hErr_total :
      (∑ α : Fin d → Fin m, ∫ ω, Err α ω ∂P) ≤
        (cubeRepairConst d p * (4 * K) ^ (p - 1) * (2 : ℝ) ^ p * (2 * Bp) +
          (Real.sqrt (d : ℝ) * 2) ^ p * (Btail / 2)) *
        weightMass w (box c R) * rj ^ (p * (1 - ((d : ℝ) - 2) / 2)) := by
    calc
      ∑ α : Fin d → Fin m, ∫ ω, Err α ω ∂P
          ≤ ∑ α : Fin d → Fin m,
              (cubeRepairConst d p * (4 * K) ^ (p - 1) * (2 : ℝ) ^ p * (2 * Bp) +
                (Real.sqrt (d : ℝ) * 2) ^ p * (Btail / 2)) *
              weightMass w (Par α) * rj ^ (p * (1 - ((d : ℝ) - 2) / 2)) :=
            Finset.sum_le_sum fun α _ => (hErr_int_le α).2
      _ = (cubeRepairConst d p * (4 * K) ^ (p - 1) * (2 : ℝ) ^ p * (2 * Bp) +
            (Real.sqrt (d : ℝ) * 2) ^ p * (Btail / 2)) *
          (∑ α : Fin d → Fin m, weightMass w (Par α)) * rj ^ (p * (1 - ((d : ℝ) - 2) / 2)) := by
            rw [Finset.mul_sum, Finset.sum_mul]
      _ = _ := by rw [hM_total_sum]
  have hC_nn : 0 ≤ cubeRepairConst d p * (4 * K) ^ (p - 1) * (2 : ℝ) ^ p * (2 * Bp) +
      (Real.sqrt (d : ℝ) * 2) ^ p * (Btail / 2) := by
    have h1 := cubeRepairConst_nonneg d p
    have h2 : 0 ≤ (4 * K) ^ (p - 1) := Real.rpow_nonneg (by linarith) (p - 1)
    have h3 : 0 ≤ (2 : ℝ) ^ p := Real.rpow_nonneg (by norm_num) p
    have h4 : 0 ≤ (Real.sqrt (d : ℝ) * 2) ^ p := Real.rpow_nonneg (by positivity) p
    exact add_nonneg (mul_nonneg (mul_nonneg (mul_nonneg h1 h2) h3) (by linarith))
      (mul_nonneg h4 (by linarith))
  have hM_tot_nn : 0 ≤ weightMass w (box c R) :=
    (weightMass_box_bounds hR ht hw_meas hw_lo hw_hi).2.2.2.le
  have hErr_rpow :
      (∑ α : Fin d → Fin m, ∫ ω, Err α ω ∂P) ^ p⁻¹ ≤
        weightedMergeConst d p K Bp Btail * (weightMass w (box c R)) ^ p⁻¹ *
          rj ^ (1 - ((d : ℝ) - 2) / 2) := by
    have hmono := Real.rpow_le_rpow
      (Finset.sum_nonneg fun α _ => integral_nonneg (hErr_nn α))
      hErr_total (inv_nonneg.mpr hp_pos.le)
    refine hmono.trans_eq ?_
    rw [Real.mul_rpow (mul_nonneg hC_nn hM_tot_nn) (Real.rpow_nonneg hrj_pos.le _),
      Real.mul_rpow hC_nn hM_tot_nn, ← Real.rpow_mul hrj_pos.le]
    congr 1
    field_simp [hp_pos.ne']
  rw [hLHS_eq, hCh_sum_eq] at hsum_mink
  exact hsum_mink.trans (add_le_add le_rfl hErr_rpow)

/-- Telescoped weighted dyadic tower on `box c R` (`5 ≤ d`, `1 ≤ p`) from bottom scale
`s = R / 2^N` up to the full box `box c R`. -/
theorem weighted_dyadic_tower [IsProbabilityMeasure P]
    {η : Ω → Measure (Vec d)} {w : Vec d → ℝ} {p t K R Bp Btail : ℝ} {c : Vec d} {N : ℕ}
    (hd : 5 ≤ d) (hp : 1 ≤ p) (ht : 0 < t) (hK : 1 ≤ K) (hR : 0 < R)
    (hBp : 0 ≤ Bp) (hBtail : 0 ≤ Btail)
    (hw_meas : Measurable w)
    (hw_lo : ∀ x ∈ box c R, t ≤ w x) (hw_hi : ∀ x ∈ box c R, w x ≤ K * t)
    (hD : DyadicRatioBound P η w p c R N Bp Btail) :
    (∫ ω, weightedCost p euclid (box c R) w (η ω) ∂P) ^ p⁻¹ ≤
      (levelWeightedCost P η w p c R N 0) ^ p⁻¹ +
        weightedMergeConst d p K Bp Btail * scaleSum d p *
          (weightMass w (box c R)) ^ p⁻¹ * (R / (2 ^ N : ℕ)) ^ gap d p := by
  have hd3 : 3 ≤ d := by omega
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hgap_eq : gap d p = 1 - ((d : ℝ) - 2) / 2 := by
    unfold gap; rw [min_eq_right hp]
  let s : ℝ := R / (2 ^ N : ℕ)
  have hs_pos : 0 < s := div_pos hR (by positivity)
  let A : ℝ := weightedMergeConst d p K Bp Btail * (weightMass w (box c R)) ^ p⁻¹
  have hA_nn : 0 ≤ A := mul_nonneg (weightedMergeConst_nonneg d hp hK hBp hBtail)
    (Real.rpow_nonneg (weightMass_box_bounds hR ht hw_meas hw_lo hw_hi).2.2.2.le p⁻¹)
  let C : ℕ → ℝ := fun j => (levelWeightedCost P η w p c R N j) ^ p⁻¹
  have hstep : ∀ j, j < N → C (j + 1) ≤ C j + A * ((2 : ℝ) ^ j * s) ^ gap d p := by
    intro j hj
    have h1 := weighted_dyadic_step hd3 hp ht hK hR hBp hBtail hj hw_meas hw_lo hw_hi hD
    have hrj_eq : R / (2 ^ (N - j) : ℕ) = (2 : ℝ) ^ j * s := by
      dsimp only [s]
      have hpow : (2 : ℝ) ^ j * (2 : ℝ) ^ (N - j) = (2 : ℝ) ^ N := by
        rw [← pow_add, Nat.add_sub_of_le hj.le]
      push_cast
      field_simp [pow_ne_zero (N - j) (two_ne_zero : (2 : ℝ) ≠ 0),
        pow_ne_zero N (two_ne_zero : (2 : ℝ) ≠ 0)]
      nlinarith [hpow]
    rw [hrj_eq, ← hgap_eq] at h1
    exact h1
  have htower := tower_sum hp_pos (Or.inr hd) hA_nn hs_pos hstep
  have hCN_eq : C N = (∫ ω, weightedCost p euclid (box c R) w (η ω) ∂P) ^ p⁻¹ := by
    dsimp only [C, levelWeightedCost]
    rw [Nat.sub_self, pow_zero]
    congr 1
    have huniq : (Finset.univ : Finset (Fin d → Fin 1)) = {fun _ => 0} := by
      ext i; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      funext j; exact Fin.eq_zero (i j)
    rw [huniq, Finset.sum_singleton, boxSub_one_eq c R (fun _ => 0)]
  rw [hCN_eq] at htower
  exact htower.trans_eq (by dsimp only [A]; ring)

/-- Explicit constant in the standalone weighted block estimate (`sharp-torus.tex` §3 Eq. (5)). -/
def weightedBlockConst (d : ℕ) (p K Bp Btail : ℝ) : ℝ :=
  (Real.sqrt (d : ℝ) * 2 * (1 + Bp ^ p⁻¹) ^ p⁻¹ +
    weightedMergeConst d p K Bp Btail * scaleSum d p) ^ p

/-- Standalone weighted block estimate (`sharp-torus.tex` §3 Eq. (5), `eq:block`):
for `5 ≤ d`, `1 ≤ p`, any box `box c R` (`1 ≤ R`), any measurable weight `0 < t ≤ w ≤ K * t`
(`1 ≤ K`, e.g. `1 ≤ w ≤ 2` with `t = 1, K = 2`), and any `N : ℕ` with bottom side
`1 ≤ R / 2^N ≤ 2` satisfying `DyadicRatioBound`,
`∫ ω, weightedCost p euclid (box c R) w (η ω) ∂P ≤ weightedBlockConst d p K Bp Btail * ∫ x in box c R, w x`,
uniformly in `c`, `R`, `t`, and `w`. -/
theorem weighted_block_estimate [IsProbabilityMeasure P]
    {η : Ω → Measure (Vec d)} {w : Vec d → ℝ} {p t K R Bp Btail : ℝ} {c : Vec d} {N : ℕ}
    (hd : 5 ≤ d) (hp : 1 ≤ p) (ht : 0 < t) (hK : 1 ≤ K)
    (hBp : 0 ≤ Bp) (hBtail : 0 ≤ Btail)
    (hs1 : 1 ≤ R / (2 ^ N : ℕ)) (hs2 : R / (2 ^ N : ℕ) ≤ 2)
    (hw_meas : Measurable w)
    (hw_lo : ∀ x ∈ box c R, t ≤ w x) (hw_hi : ∀ x ∈ box c R, w x ≤ K * t)
    (hD : DyadicRatioBound P η w p c R N Bp Btail) :
    ∫ ω, weightedCost p euclid (box c R) w (η ω) ∂P ≤
      weightedBlockConst d p K Bp Btail * weightMass w (box c R) := by
  have hd3 : 3 ≤ d := by omega
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
  let s : ℝ := R / (2 ^ N : ℕ)
  have hs_pos : 0 < s := lt_of_lt_of_le zero_lt_one hs1
  have h2N_pos : (0 : ℝ) < (2 ^ N : ℕ) := by positivity
  have hR : 0 < R := by
    have : R = s * (2 ^ N : ℕ) := by dsimp only [s]; field_simp [h2N_pos.ne']
    rw [this]; exact mul_pos hs_pos h2N_pos
  have hM_tot := (weightMass_box_bounds hR ht hw_meas hw_lo hw_hi).2.2.2
  have h2N_nat : 0 < 2 ^ N := pow_pos (by decide) N
  have hM_pos_all : ∀ l ≤ N, ∀ i : Fin d → Fin (2 ^ (N - l)),
      0 < weightMass w (boxSub c R (2 ^ (N - l)) i) := fun l _ i => by
    have hk_pos : 0 < 2 ^ (N - l) := pow_pos (by decide) _
    have hsub : boxSub c R (2 ^ (N - l)) i ⊆ box c R := boxSub_subset (c := c) hR hk_pos i
    exact (weightMass_box_bounds (div_pos hR (by positivity)) ht hw_meas
      (fun x hx => hw_lo x (hsub hx)) (fun x hx => hw_hi x (hsub hx))).2.2.2
  have hbase_piece : ∀ i : Fin d → Fin (2 ^ N),
      ∫ ω, weightedCost p euclid (boxSub c R (2 ^ N) i) w (η ω) ∂P ≤
        (Real.sqrt (d : ℝ) * 2) ^ p * (1 + Bp ^ p⁻¹) * weightMass w (boxSub c R (2 ^ N) i) := by
    intro i
    let Q := boxSub c R (2 ^ N) i
    have hQ_sub : Q ⊆ box c R := boxSub_subset (c := c) hR h2N_nat i
    have hMQ_pos : 0 < weightMass w Q := by
      simpa only [Nat.sub_zero] using hM_pos_all 0 (Nat.zero_le N) i
    obtain ⟨hν_pos, hν_top⟩ := withDensity_box_pos_ne_top hs_pos ht hw_meas
      (fun x hx => hw_lo x (hQ_sub hx)) (fun x hx => hw_hi x (hQ_sub hx))
    have hmass_int : Integrable (fun ω => (η ω Q).toReal) P := by
      simpa only [Nat.sub_zero] using integrable_mass_of_dyadicRatio hp hM_pos_all hD 0
        (Nat.zero_le N) i
    have hK_cpt : IsCompact (closedCubeAt (boxSubCorner c R (2 ^ N) i) s) :=
      isCompact_univ_pi fun _ => isCompact_Icc
    have hQ_sub_K : Q ⊆ closedCubeAt (boxSubCorner c R (2 ^ N) i) s := fun x hx j _ => by
      have hj := mem_box.mp hx j
      exact ⟨hj.1, hj.2.le⟩
    have hcost_int : Integrable (fun ω => weightedCost p euclid Q w (η ω)) P :=
      integrable_weightedCost_of_mass hK_cpt (boxSub_measurable c R (2 ^ N) i) hQ_sub_K hp_pos
        euclid_continuous_pair euclid_nonneg_pair hν_pos hν_top hD.aemeas
        (hD.fin.mono fun ω hω => ne_top_of_le_ne_top hω (measure_mono hQ_sub)) hmass_int
    have hdiam_Q : ∀ x ∈ Q, ∀ y ∈ Q, euclid x y ≤ Real.sqrt (d : ℝ) * 2 := fun x hx y hy => by
      have hx' : x - boxSubCorner c R (2 ^ N) i ∈ closedCube d s := fun j _ => by
        have hj := mem_box.mp hx j
        simp only [Pi.sub_apply, Set.mem_Icc] at hj ⊢
        constructor <;> linarith
      have hy' : y - boxSubCorner c R (2 ^ N) i ∈ closedCube d s := fun j _ => by
        have hj := mem_box.mp hy j
        simp only [Pi.sub_apply, Set.mem_Icc] at hj ⊢
        constructor <;> linarith
      have hsub : x - y = (x - boxSubCorner c R (2 ^ N) i) - (y - boxSubCorner c R (2 ^ N) i) := by
        abel
      change euclideanNorm (x - y) ≤ Real.sqrt (d : ℝ) * 2
      rw [hsub]
      exact (closedCube_diameter hs_pos.le hx' hy').trans
        (mul_le_mul_of_nonneg_left hs2 (Real.sqrt_nonneg _))
    have hpt : ∀ᵐ ω ∂P,
        weightedCost p euclid Q w (η ω) ≤ (Real.sqrt (d : ℝ) * 2) ^ p * (η ω Q).toReal := by
      filter_upwards [hD.fin] with ω hω
      exact weightedCost_le_diameter (ne_top_of_le_ne_top hω (measure_mono hQ_sub))
        (boxSub_measurable c R (2 ^ N) i) hν_pos hν_top euclid_nonneg_pair hp_pos
        (euclid_continuous_pair.measurable.pow_const p) (by positivity) hdiam_Q
    have hmean_rat : ∫ ω, weightedRatio w Q (η ω) ∂P ≤ 1 + Bp ^ p⁻¹ := by
      have hrpow_int : Integrable (fun ω => |weightedRatio w Q (η ω) - 1| ^ p) P := by
        simpa only [Nat.sub_zero] using hD.rpow_int 0 (Nat.zero_le N) i
      have hrpow_le : ∫ ω, |weightedRatio w Q (η ω) - 1| ^ p ∂P ≤
          Bp * s ^ (-(((d : ℝ) - 2) / 2) * p) := by
        simpa only [Nat.sub_zero, s] using hD.rpow_le 0 (Nat.zero_le N) i
      have hs_pow_le1 : s ^ (-(((d : ℝ) - 2) / 2) * p) ≤ 1 := by
        have hexp : -(((d : ℝ) - 2) / 2) * p ≤ 0 := by
          have hd5 : (5 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
          nlinarith
        exact Real.rpow_le_one_of_one_le_of_nonpos hs1 hexp
      have hBp_le : ∫ ω, |weightedRatio w Q (η ω) - 1| ^ p ∂P ≤ Bp :=
        hrpow_le.trans (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hs_pow_le1 hBp)
      have hratio_int : Integrable (fun ω => weightedRatio w Q (η ω)) P :=
        hmass_int.div_const (weightMass w Q)
      have habs_int : Integrable (fun ω => |weightedRatio w Q (η ω) - 1|) P :=
        (hratio_int.sub (integrable_const 1)).abs
      have habs_le : ∫ ω, |weightedRatio w Q (η ω) - 1| ∂P ≤ Bp ^ p⁻¹ := by
        have h1 : (∫ ω, |weightedRatio w Q (η ω) - 1| ∂P) ^ p ≤
            ∫ ω, |weightedRatio w Q (η ω) - 1| ^ p ∂P := by
          rcases eq_or_lt_of_le hp with rfl | hgt
          · simp only [Real.rpow_one, le_refl]
          · let I : ℝ := ∫ ω, |weightedRatio w Q (η ω) - 1| ^ p ∂P
            have hI_nn : 0 ≤ I := integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) p
            rcases eq_or_lt_of_le hI_nn with hI0 | hI_pos
            · have hae0 : (fun ω => |weightedRatio w Q (η ω) - 1| ^ p) =ᵐ[P] 0 :=
                (integral_eq_zero_iff_of_nonneg
                  (fun _ => Real.rpow_nonneg (abs_nonneg _) p) hrpow_int).mp hI0.symm
              have hae1 : (fun ω => |weightedRatio w Q (η ω) - 1|) =ᵐ[P] fun _ => (0 : ℝ) := by
                filter_upwards [hae0] with ω hω
                change |weightedRatio w Q (η ω) - 1| ^ p = 0 at hω
                by_contra hne
                have hpos : 0 < |weightedRatio w Q (η ω) - 1| :=
                  lt_of_le_of_ne (abs_nonneg _) (Ne.symm hne)
                exact (Real.rpow_pos_of_pos hpos p).ne' hω
              rw [integral_congr_ae hae1, integral_zero, Real.zero_rpow hp_pos.ne']
              exact hI_nn
            · let θ : ℝ := p⁻¹
              have hθ_pos : 0 < θ := inv_pos.mpr hp_pos
              have hθ_lt1 : θ < 1 := inv_lt_one_of_one_lt₀ hgt
              have h1θ_nn : 0 ≤ 1 - θ := sub_nonneg.mpr hθ_lt1.le
              have hsum1 : θ + (1 - θ) = 1 := add_sub_cancel θ 1
              have hdom : ∀ ω, |weightedRatio w Q (η ω) - 1| ≤
                  I ^ θ * (θ * (|weightedRatio w Q (η ω) - 1| ^ p / I) + (1 - θ)) := fun ω => by
                have hgm := Real.geom_mean_le_arith_mean2_weighted hθ_pos.le h1θ_nn
                  (div_nonneg (Real.rpow_nonneg (abs_nonneg (weightedRatio w Q (η ω) - 1)) p) hI_pos.le)
                  zero_le_one hsum1
                rw [Real.one_rpow, mul_one, mul_one,
                  Real.div_rpow (Real.rpow_nonneg (abs_nonneg (weightedRatio w Q (η ω) - 1)) p) hI_pos.le θ,
                  ← Real.rpow_mul (abs_nonneg (weightedRatio w Q (η ω) - 1)),
                  show p * θ = 1 from mul_inv_cancel₀ hp_pos.ne',
                  Real.rpow_one] at hgm
                have hIθ_pos : 0 < I ^ θ := Real.rpow_pos_of_pos hI_pos θ
                have hmul := mul_le_mul_of_nonneg_left hgm hIθ_pos.le
                rwa [mul_div_cancel₀ _ hIθ_pos.ne'] at hmul
              have hterm_int : Integrable (fun ω => θ * (|weightedRatio w Q (η ω) - 1| ^ p / I)) P :=
                (hrpow_int.div_const I).const_mul θ
              have hadd_int : Integrable (fun ω =>
                  θ * (|weightedRatio w Q (η ω) - 1| ^ p / I) + (1 - θ)) P :=
                hterm_int.add (integrable_const (1 - θ))
              have hint_le := integral_mono habs_int (hadd_int.const_mul (I ^ θ)) hdom
              rw [integral_const_mul, integral_add hterm_int (integrable_const (1 - θ)),
                integral_const_mul, integral_div, integral_const, probReal_univ, one_smul] at hint_le
              have hII : I / I = 1 := div_self hI_pos.ne'
              have hle_Iθ : ∫ ω, |weightedRatio w Q (η ω) - 1| ∂P ≤ I ^ θ := by
                calc
                  ∫ ω, |weightedRatio w Q (η ω) - 1| ∂P
                      ≤ I ^ θ * (θ * (I / I) + (1 - θ)) := hint_le
                  _ = I ^ θ := by rw [hII]; ring
              have hpow_le := Real.rpow_le_rpow (integral_nonneg fun _ => abs_nonneg _)
                hle_Iθ hp_pos.le
              rwa [Real.rpow_inv_rpow hI_nn hp_pos.ne'] at hpow_le
        have hle_Bp : (∫ ω, |weightedRatio w Q (η ω) - 1| ∂P) ^ p ≤ Bp := h1.trans hBp_le
        have hinv := Real.rpow_le_rpow (Real.rpow_nonneg (integral_nonneg fun _ => abs_nonneg _) p)
          hle_Bp (inv_nonneg.mpr hp_pos.le)
        rwa [Real.rpow_rpow_inv (integral_nonneg fun _ => abs_nonneg _) hp_pos.ne'] at hinv
      have hpt_rat : ∀ ω, weightedRatio w Q (η ω) ≤ 1 + |weightedRatio w Q (η ω) - 1| := fun ω => by
        linarith [le_abs_self (weightedRatio w Q (η ω) - 1)]
      have h1add_int : Integrable (fun ω => 1 + |weightedRatio w Q (η ω) - 1|) P :=
        (integrable_const 1).add habs_int
      have hint_rat := integral_mono hratio_int h1add_int hpt_rat
      rw [integral_add (integrable_const 1) habs_int, integral_const, probReal_univ, one_smul] at hint_rat
      linarith
    have hmean_mass : ∫ ω, (η ω Q).toReal ∂P ≤ (1 + Bp ^ p⁻¹) * weightMass w Q := by
      have heq : (fun ω => (η ω Q).toReal) = fun ω => weightMass w Q * weightedRatio w Q (η ω) := by
        funext ω; unfold weightedRatio; field_simp [hMQ_pos.ne']
      rw [heq, integral_const_mul, mul_comm (1 + Bp ^ p⁻¹)]
      exact mul_le_mul_of_nonneg_left hmean_rat hMQ_pos.le
    calc
      ∫ ω, weightedCost p euclid Q w (η ω) ∂P
          ≤ ∫ ω, (Real.sqrt (d : ℝ) * 2) ^ p * (η ω Q).toReal ∂P :=
            integral_mono_ae hcost_int (hmass_int.const_mul _) hpt
      _ = (Real.sqrt (d : ℝ) * 2) ^ p * ∫ ω, (η ω Q).toReal ∂P := integral_const_mul _ _
      _ ≤ (Real.sqrt (d : ℝ) * 2) ^ p * ((1 + Bp ^ p⁻¹) * weightMass w Q) :=
            mul_le_mul_of_nonneg_left hmean_mass (Real.rpow_nonneg (by positivity) p)
      _ = (Real.sqrt (d : ℝ) * 2) ^ p * (1 + Bp ^ p⁻¹) * weightMass w Q := by ring
  have hM_sum : ∑ i : Fin d → Fin (2 ^ N), weightMass w (boxSub c R (2 ^ N) i) =
      weightMass w (box c R) :=
    (setIntegral_box_eq_sum_boxSub hR h2N_nat
      (weightMass_box_bounds hR ht hw_meas hw_lo hw_hi).1).symm
  have hlevel0 : levelWeightedCost P η w p c R N 0 ≤
      (Real.sqrt (d : ℝ) * 2) ^ p * (1 + Bp ^ p⁻¹) * weightMass w (box c R) := by
    unfold levelWeightedCost
    simp only [Nat.sub_zero]
    calc
      ∑ i : Fin d → Fin (2 ^ N), ∫ ω, weightedCost p euclid (boxSub c R (2 ^ N) i) w (η ω) ∂P
          ≤ ∑ i : Fin d → Fin (2 ^ N),
              (Real.sqrt (d : ℝ) * 2) ^ p * (1 + Bp ^ p⁻¹) * weightMass w (boxSub c R (2 ^ N) i) :=
            Finset.sum_le_sum fun i _ => hbase_piece i
      _ = (Real.sqrt (d : ℝ) * 2) ^ p * (1 + Bp ^ p⁻¹) *
            ∑ i : Fin d → Fin (2 ^ N), weightMass w (boxSub c R (2 ^ N) i) :=
            (Finset.mul_sum _ _ _).symm
      _ = (Real.sqrt (d : ℝ) * 2) ^ p * (1 + Bp ^ p⁻¹) * weightMass w (box c R) := by rw [hM_sum]
  have hlevel0_rpow : (levelWeightedCost P η w p c R N 0) ^ p⁻¹ ≤
      Real.sqrt (d : ℝ) * 2 * (1 + Bp ^ p⁻¹) ^ p⁻¹ * (weightMass w (box c R)) ^ p⁻¹ := by
    have h0_nn : 0 ≤ levelWeightedCost P η w p c R N 0 :=
      Finset.sum_nonneg fun i _ => integral_nonneg fun _ =>
        weightedCost_nonneg p euclid_nonneg_pair _ _ _
    have h1 := Real.rpow_le_rpow h0_nn hlevel0 (inv_nonneg.mpr hp_pos.le)
    refine h1.trans_eq ?_
    have hBp1 : 0 ≤ 1 + Bp ^ p⁻¹ := add_nonneg zero_le_one (Real.rpow_nonneg hBp p⁻¹)
    rw [Real.mul_rpow (mul_nonneg (Real.rpow_nonneg (by positivity) p) hBp1) hM_tot.le,
      Real.mul_rpow (Real.rpow_nonneg (by positivity) p) hBp1,
      Real.rpow_rpow_inv (by positivity) hp_pos.ne']
  have hgap_neg : gap d p ≤ 0 := by
    unfold gap
    rw [min_eq_right hp]
    have hd5 : (5 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hs_gap_le1 : s ^ gap d p ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hs1 hgap_neg
  have hscale_nn : 0 ≤ scaleSum d p :=
    tsum_nonneg fun j => Real.rpow_nonneg (by positivity) _
  have htower := weighted_dyadic_tower hd hp ht hK hR hBp hBtail hw_meas hw_lo hw_hi hD
  have hroot_le :
      (∫ ω, weightedCost p euclid (box c R) w (η ω) ∂P) ^ p⁻¹ ≤
        (Real.sqrt (d : ℝ) * 2 * (1 + Bp ^ p⁻¹) ^ p⁻¹ +
          weightedMergeConst d p K Bp Btail * scaleSum d p) *
          (weightMass w (box c R)) ^ p⁻¹ := by
    have h2nd :
        weightedMergeConst d p K Bp Btail * scaleSum d p * (weightMass w (box c R)) ^ p⁻¹ *
            s ^ gap d p ≤
          weightedMergeConst d p K Bp Btail * scaleSum d p * (weightMass w (box c R)) ^ p⁻¹ := by
      have hpref_nn : 0 ≤ weightedMergeConst d p K Bp Btail * scaleSum d p *
          (weightMass w (box c R)) ^ p⁻¹ :=
        mul_nonneg (mul_nonneg (weightedMergeConst_nonneg d hp hK hBp hBtail) hscale_nn)
          (Real.rpow_nonneg hM_tot.le p⁻¹)
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hs_gap_le1 hpref_nn
    calc
      (∫ ω, weightedCost p euclid (box c R) w (η ω) ∂P) ^ p⁻¹
          ≤ (levelWeightedCost P η w p c R N 0) ^ p⁻¹ +
              weightedMergeConst d p K Bp Btail * scaleSum d p *
                (weightMass w (box c R)) ^ p⁻¹ * s ^ gap d p := htower
      _ ≤ Real.sqrt (d : ℝ) * 2 * (1 + Bp ^ p⁻¹) ^ p⁻¹ * (weightMass w (box c R)) ^ p⁻¹ +
            weightedMergeConst d p K Bp Btail * scaleSum d p *
              (weightMass w (box c R)) ^ p⁻¹ := add_le_add hlevel0_rpow h2nd
      _ = (Real.sqrt (d : ℝ) * 2 * (1 + Bp ^ p⁻¹) ^ p⁻¹ +
            weightedMergeConst d p K Bp Btail * scaleSum d p) *
            (weightMass w (box c R)) ^ p⁻¹ := by ring
  have hLHS_nn : 0 ≤ ∫ ω, weightedCost p euclid (box c R) w (η ω) ∂P :=
    integral_nonneg fun _ => weightedCost_nonneg p euclid_nonneg_pair _ _ _
  have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hLHS_nn p⁻¹) hroot_le hp_pos.le
  rw [Real.rpow_inv_rpow hLHS_nn hp_pos.ne',
    Real.mul_rpow (add_nonneg (mul_nonneg (by positivity)
      (Real.rpow_nonneg (add_nonneg zero_le_one (Real.rpow_nonneg hBp p⁻¹)) p⁻¹))
      (mul_nonneg (weightedMergeConst_nonneg d hp hK hBp hBtail) hscale_nn))
      (Real.rpow_nonneg hM_tot.le p⁻¹),
    Real.rpow_inv_rpow hM_tot.le hp_pos.ne'] at hpow
  exact hpow

end DyadicTower

end

end SharpTorus
