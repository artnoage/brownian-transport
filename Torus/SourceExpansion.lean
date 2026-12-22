module

public import Torus.BoxDrift
public import Torus.EndpointPay
public import Torus.IncomingCharge
public import Torus.Compat

@[expose] public section

/-! Scaled cutoff differences on physical boxes.

Three routes were considered:
1. Taylor expand the smooth compactly supported cutoff at the target endpoint,
   split into the first-order weighted box drift and the second-order
   remainder, control the first-order term by freezing derivatives on a fixed
   finer grid and applying `BoxDrift.boxDrift_tendsto`, and control the
   remainder by the stationary displacement moment via
   `StationaryMean.endpoint_integral` (adopted).
2. Use explicit row sums for the weighted frozen terms directly (equivalent to
   the proof of `BoxDrift`, but more duplicated collar bookkeeping).
3. Use conditional displacement densities (unavailable and unnecessary).
-/

namespace SharpTorus
open MeasureTheory ProbabilityTheory Filter OMA.S_arxiv_2307_10325
open scoped ENNReal NNReal Topology ContDiff
noncomputable section

variable {d : ℕ}

lemma exists_fderiv_bound_of_contDiff_compact {η : Vec d → ℝ}
    (hη : ContDiff ℝ ∞ η) (hc : HasCompactSupport η) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : Vec d, ‖fderiv ℝ η x‖ ≤ C := by
  have hcont : Continuous (fderiv ℝ η) := hη.continuous_fderiv (by simp)
  obtain ⟨C, hC⟩ := (hc.fderiv (𝕜 := ℝ)).exists_bound_of_continuous hcont
  refine ⟨max 0 C, le_max_left 0 C, fun x => ?_⟩
  exact (hC x).trans (le_max_right 0 C)

lemma fderiv_lipschitz_of_contDiff_compact {η : Vec d → ℝ}
    (hη : ContDiff ℝ ∞ η) (hc : HasCompactSupport η) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x y : Vec d,
      ‖fderiv ℝ η y - fderiv ℝ η x‖ ≤ K * ‖y - x‖ := by
  have hD : ContDiff ℝ ∞ (fderiv ℝ η) := (contDiff_infty_iff_fderiv.mp hη).2
  have hDcomp : HasCompactSupport (fderiv ℝ η) := hc.fderiv (𝕜 := ℝ)
  obtain ⟨K, hK⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hDcomp hD (by simp)
  refine ⟨(K : ℝ), K.coe_nonneg, fun x y => ?_⟩
  have h := hK.norm_sub_le y x
  simpa [dist_eq_norm, Real.norm_eq_abs] using h

lemma taylor_second_bound_of_contDiff_compact {η : Vec d → ℝ}
    (hη : ContDiff ℝ ∞ η) (hc : HasCompactSupport η) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (x v : Vec d),
      |η (x + v) - η x - fderiv ℝ η x v| ≤ C * ‖v‖ ^ 2 := by
  obtain ⟨C1, _, _hC1⟩ := exists_fderiv_bound_of_contDiff_compact hη hc
  obtain ⟨C2, hC2_nonneg, hDlip⟩ := fderiv_lipschitz_of_contDiff_compact hη hc
  have hdiff : Differentiable ℝ η := hη.differentiable (by simp)
  refine ⟨max 1 C2, by positivity, fun x v => ?_⟩
  let L : Vec d →L[ℝ] ℝ := fderiv ℝ η x
  let g : Vec d → ℝ := fun y => η y - L (y - x)
  have hlin : HasFDerivAt (fun y : Vec d => L (y - x)) L x := by
    have h1 : HasFDerivAt (fun y : Vec d => y - x)
        (ContinuousLinearMap.id ℝ (Vec d)) x := hasFDerivAt_sub_const x
    exact L.hasFDerivAt.comp x h1
  have hlin_y : ∀ y : Vec d,
      HasFDerivAt (fun z : Vec d => L (z - x)) L y := by
    intro y
    have h1 : HasFDerivAt (fun z : Vec d => z - x)
        (ContinuousLinearMap.id ℝ (Vec d)) y := hasFDerivAt_sub_const x
    exact L.hasFDerivAt.comp y h1
  have hg_deriv : ∀ y : Vec d, HasFDerivAt g (fderiv ℝ η y - L) y := by
    intro y
    exact (hdiff y).hasFDerivAt.sub (hlin_y y)
  have hbound : ∀ y ∈ segment ℝ x (x + v), ‖fderiv ℝ g y‖ ≤ C2 * ‖v‖ := by
    intro y hy
    have hfg : fderiv ℝ g y = fderiv ℝ η y - L := (hg_deriv y).fderiv
    rw [hfg]
    have hy_norm : ‖y - x‖ ≤ ‖v‖ := by
      rw [segment_eq_image'] at hy
      obtain ⟨t, ht, rfl⟩ := hy
      have hsub : x + t • (x + v - x) - x = t • v := by
        abel
      rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
      exact mul_le_of_le_one_left (norm_nonneg v) ht.2
    calc
      ‖fderiv ℝ η y - fderiv ℝ η x‖ ≤ C2 * ‖y - x‖ := hDlip x y
      _ ≤ C2 * ‖v‖ := mul_le_mul_of_nonneg_left hy_norm hC2_nonneg
  have hseg : Convex ℝ (segment ℝ x (x + v)) := convex_segment x (x + v)
  have hmv := hseg.norm_image_sub_le_of_norm_fderiv_le
    (f := g) (C := C2 * ‖v‖) (x := x) (y := x + v)
    (fun y hy => (hg_deriv y).differentiableAt)
    hbound (left_mem_segment ℝ x (x + v)) (right_mem_segment ℝ x (x + v))
  have hgx : g x = η x := by simp [g]
  have hgxv : g (x + v) = η (x + v) - fderiv ℝ η x v := by
    simp [g, L]
  rw [hgxv, hgx] at hmv
  have hdist : ‖(x + v) - x‖ = ‖v‖ := by
    rw [add_sub_cancel_left]
  rw [hdist] at hmv
  have h1 : C2 * ‖v‖ * ‖v‖ = C2 * ‖v‖ ^ 2 := by ring
  have hmv' := hmv.trans_eq h1
  have hcoe : |η (x + v) - η x - fderiv ℝ η x v| =
      ‖η (x + v) - fderiv ℝ η x v - η x‖ := by
    rw [Real.norm_eq_abs, show η (x + v) - fderiv ℝ η x v - η x =
      η (x + v) - η x - fderiv ℝ η x v by ring]
  rw [hcoe]
  exact hmv'.trans (mul_le_mul_of_nonneg_right (le_max_right 1 C2)
    (sq_nonneg ‖v‖))

/-- Target integral of a bounded observable on the glued plan is a finite sum over
the deterministic enclosing cells. -/
lemma setIntegral_glued_bounded_eq_sum {κ : CellRows d} [IsMarkovKernel κ]
    {c : Vec d} {r : ℝ} {t : Vec d} {e : CellSpace d}
    (ht : t ∈ fundamentalCube d) {F : Vec d × Vec d → ℝ} (hF : Measurable F)
    {B : ℝ} (hFb : ∀ x, |F x| ≤ B) :
    (∫ x in targetBox c r, F x ∂(glued Subtype.val cellShift κ (e, t))) =
      ∑ i ∈ outerCells c r,
        ∫ x in targetBox c r, F x
          ∂((κ (cellShift i e)).map (cellPairAt t i)) := by
  rw [restrict_glued_eq_sum_outer (κ := κ) c r ht]
  rw [integral_finsetSum_measure]
  intro i _hi
  have hprob : IsProbabilityMeasure ((κ (cellShift i e)).map (cellPairAt t i)) :=
    SharpTorus.isProbabilityMeasure_map (measurable_pairAt_subtype t i).aemeasurable
  have hfin : IsFiniteMeasure ((κ (cellShift i e)).map (cellPairAt t i)) :=
    ⟨by rw [hprob.measure_univ]; simp⟩
  exact (int_bdd_real (f := F)
    (μ := (κ (cellShift i e)).map (cellPairAt t i)) hF
    (fun x => hFb x)).mono_measure Measure.restrict_le_self

/-- Measurability in `w` of the bounded target integral against one conditional row. -/
lemma measurable_row_bounded_integral {κ : CellRows d} [IsMarkovKernel κ]
    (c : Vec d) (r : ℝ) (i : Grid d) {F : Vec d × Vec d → ℝ} (hF : Measurable F) :
    Measurable (fun w : CellSpace d × Vec d =>
      ∫ x in targetBox c r, F x
        ∂((κ (cellShift i w.1)).map (cellPairAt w.2 i))) := by
  change Measurable (fun w : CellSpace d × Vec d =>
    ∫ x in targetBox c r, F x
      ∂((κ (cellShift i w.1)).map
        (pairAt (Subtype.val : UnitCell d → Vec d) w.2 i)))
  let G : (CellSpace d × Vec d) × CellEdge d → ℝ := fun p =>
    (targetBox c r).indicator F
      (pairAt (Subtype.val : UnitCell d → Vec d) p.1.2 i p.2)
  have hG_meas : Measurable G := by
    have hpair : Measurable (fun p : (CellSpace d × Vec d) × CellEdge d =>
        pairAt (Subtype.val : UnitCell d → Vec d) p.1.2 i p.2) := by
      unfold pairAt site
      fun_prop
    exact (hF.indicator (measurableSet_targetBox c r)).comp hpair
  let η : Kernel (CellSpace d × Vec d) (CellEdge d) :=
    κ.comap (fun w : CellSpace d × Vec d => cellShift i w.1)
      ((continuous_cellShift i).measurable.comp measurable_fst)
  have hsm : StronglyMeasurable (fun w : CellSpace d × Vec d =>
      ∫ m : CellEdge d, G (w, m) ∂η w) :=
    hG_meas.stronglyMeasurable.integral_kernel_prod_right' (κ := η)
  have heq : (fun w : CellSpace d × Vec d =>
      ∫ x in targetBox c r, F x
        ∂((κ (cellShift i w.1)).map
          (pairAt (Subtype.val : UnitCell d → Vec d) w.2 i))) =
      (fun w : CellSpace d × Vec d => ∫ m : CellEdge d, G (w, m) ∂η w) := by
    funext w
    change (∫ x in targetBox c r, F x
        ∂((κ (cellShift i w.1)).map
          (pairAt (Subtype.val : UnitCell d → Vec d) w.2 i))) =
      ∫ m : CellEdge d, G (w, m) ∂κ (cellShift i w.1)
    rw [setIntegral_map (measurableSet_targetBox c r)
      hF.aestronglyMeasurable
      (measurable_pairAt_subtype w.2 i).aemeasurable]
    rw [← integral_indicator (μ := κ (cellShift i w.1))
      (f := fun x => F (pairAt (Subtype.val : UnitCell d → Vec d) w.2 i x))
      (measurableSet_preimage (measurable_pairAt_subtype w.2 i)
        (measurableSet_targetBox c r))]
    apply integral_congr_ae
    filter_upwards with m
    by_cases hm : pairAt (Subtype.val : UnitCell d → Vec d) w.2 i m ∈ targetBox c r
    · simp [G, hm]
    · simp [G, hm]
  rw [heq]
  exact hsm.measurable

/-- A.e. strong measurability in `w` of the bounded target integral against the
glued plan. -/
lemma aestronglyMeasurable_glued_bounded_integral {R : ProbabilityMeasure (CellSpace d)}
    {κ : CellRows d} [IsMarkovKernel κ] (c : Vec d) (r : ℝ)
    {F : Vec d × Vec d → ℝ} (hF : Measurable F)
    {B : ℝ} (hFb : ∀ x, |F x| ≤ B) :
    AEStronglyMeasurable (fun w : CellSpace d × Vec d =>
      ∫ x in targetBox c r, F x
        ∂(glued Subtype.val cellShift κ w)) ((R : Measure (CellSpace d)).prod (phase d)) := by
  let P := (R : Measure (CellSpace d)).prod (phase d)
  have hphase : ∀ᵐ w : CellSpace d × Vec d ∂P, w.2 ∈ fundamentalCube d :=
    Measure.quasiMeasurePreserving_snd.ae
      (ae_restrict_mem (μ := volume) (measurableSet_fundamentalCube d))
  have hrow := fun i => measurable_row_bounded_integral (κ := κ) c r i hF
  have hsum : Measurable (fun w : CellSpace d × Vec d =>
      ∑ i ∈ outerCells c r,
        ∫ x in targetBox c r, F x
          ∂((κ (cellShift i w.1)).map (cellPairAt w.2 i))) :=
    Finset.measurable_sum _ fun i _ => hrow i
  have heq : (fun w : CellSpace d × Vec d =>
      ∫ x in targetBox c r, F x ∂(glued Subtype.val cellShift κ w)) =ᵐ[P]
      fun w : CellSpace d × Vec d =>
        ∑ i ∈ outerCells c r,
          ∫ x in targetBox c r, F x
            ∂((κ (cellShift i w.1)).map (cellPairAt w.2 i)) := by
    filter_upwards [hphase] with w hw
    rcases w with ⟨e, t⟩
    simpa [Prod.fst, Prod.snd] using
      setIntegral_glued_bounded_eq_sum (κ := κ) (c := c) (r := r) (e := e) (t := t)
        hw hF hFb
  exact hsum.aestronglyMeasurable.congr heq.symm

def edgeCutoffDifference (η : Vec d → ℝ) (L : ℝ) (z : Vec d × Vec d) : ℝ :=
  η (L⁻¹ • z.1) - η (L⁻¹ • z.2)

def sourceExpansionIntegral (κ : CellRows d) (η : Vec d → ℝ) (c : Vec d)
    (a L : ℝ) (w : CellSpace d × Vec d) : ℝ :=
  ∫ z in targetBox (L • c) (L / a), edgeCutoffDifference η L z
    ∂(glued Subtype.val cellShift κ w)

def sourceExpansionTerm (κ : CellRows d) (η : Vec d → ℝ) (c : Vec d)
    (a L : ℝ) (w : CellSpace d × Vec d) : ℝ :=
  (L * sourceExpansionIntegral κ η c a L w) / (L / a) ^ d

lemma measurable_edgeCutoffDifference {η : Vec d → ℝ} (hη : Continuous η) (L : ℝ) :
    Measurable (edgeCutoffDifference η L) := by
  unfold edgeCutoffDifference
  fun_prop

lemma abs_edgeCutoffDifference_le_one {η : Vec d → ℝ}
    (h0 : ∀ x, 0 ≤ η x) (h1 : ∀ x, η x ≤ 1) (L : ℝ) (z : Vec d × Vec d) :
    |edgeCutoffDifference η L z| ≤ 1 := by
  unfold edgeCutoffDifference
  have ha := h0 (L⁻¹ • z.1)
  have hb := h1 (L⁻¹ • z.1)
  have hc := h0 (L⁻¹ • z.2)
  have hd := h1 (L⁻¹ • z.2)
  rw [abs_le]
  constructor <;> linarith

lemma aestronglyMeasurable_sourceExpansionIntegral {R : ProbabilityMeasure (CellSpace d)}
    {κ : CellRows d} [IsMarkovKernel κ] {η : Vec d → ℝ} (hη : Continuous η)
    (h0 : ∀ x, 0 ≤ η x) (h1 : ∀ x, η x ≤ 1) (c : Vec d) (a L : ℝ) :
    AEStronglyMeasurable (sourceExpansionIntegral κ η c a L) (fieldProb R) := by
  unfold sourceExpansionIntegral
  exact aestronglyMeasurable_glued_bounded_integral (R := R) (κ := κ)
    (c := L • c) (r := L / a) (F := edgeCutoffDifference η L)
    (measurable_edgeCutoffDifference hη L) (fun z => abs_edgeCutoffDifference_le_one h0 h1 L z)

lemma sourceExpansionIntegral_abs_le {R : ProbabilityMeasure (CellSpace d)}
    {κ : CellRows d} [IsMarkovKernel κ] {η : Vec d → ℝ} (hη : Continuous η)
    (h0 : ∀ x, 0 ≤ η x) (h1 : ∀ x, η x ≤ 1) (c : Vec d) (a L : ℝ) :
    ∀ᵐ w : CellSpace d × Vec d ∂(fieldProb R),
      |sourceExpansionIntegral κ η c a L w| ≤ (Nat.ceil (L / a) + 2 : ℝ) ^ d := by
  let P := fieldProb R
  have hphase : ∀ᵐ w : CellSpace d × Vec d ∂P, w.2 ∈ fundamentalCube d :=
    Measure.quasiMeasurePreserving_snd.ae
      (ae_restrict_mem (μ := volume) (measurableSet_fundamentalCube d))
  filter_upwards [hphase] with w hw
  rcases w with ⟨e, t⟩
  unfold sourceExpansionIntegral
  rw [setIntegral_glued_bounded_eq_sum (κ := κ) (c := L • c) (r := L / a)
    (e := e) (t := t) hw (measurable_edgeCutoffDifference hη L)
    (fun z => abs_edgeCutoffDifference_le_one h0 h1 L z)]
  calc
    |∑ i ∈ outerCells (L • c) (L / a),
        ∫ x in targetBox (L • c) (L / a), edgeCutoffDifference η L x
          ∂((κ (cellShift i e)).map (cellPairAt t i))|
        ≤ ∑ i ∈ outerCells (L • c) (L / a),
            |∫ x in targetBox (L • c) (L / a), edgeCutoffDifference η L x
              ∂((κ (cellShift i e)).map (cellPairAt t i))| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ outerCells (L • c) (L / a), (1 : ℝ) := by
      refine Finset.sum_le_sum fun i _hi => ?_
      let μ := (κ (cellShift i e)).map (cellPairAt t i)
      have hprob : IsProbabilityMeasure μ :=
        SharpTorus.isProbabilityMeasure_map (measurable_pairAt_subtype t i).aemeasurable
      have hfin : IsFiniteMeasure μ :=
        ⟨by rw [hprob.measure_univ]; simp⟩
      have hsfin : μ (targetBox (L • c) (L / a)) < (⊤ : ℝ≥0∞) :=
        measure_lt_top (μ := μ) (s := targetBox (L • c) (L / a))
      have hbound := norm_setIntegral_le_of_norm_le_const (μ := μ)
        (s := targetBox (L • c) (L / a)) (f := edgeCutoffDifference η L)
        hsfin (fun x _hx => by
          rw [Real.norm_eq_abs]; exact abs_edgeCutoffDifference_le_one h0 h1 L x)
      have hreal : μ.real (targetBox (L • c) (L / a)) ≤ 1 := by
        calc μ.real (targetBox (L • c) (L / a)) ≤ μ.real Set.univ :=
              measureReal_mono (Set.subset_univ _) (measure_lt_top (μ := μ) (s := Set.univ)).ne
          _ = 1 := by simp
      have hbound' : ‖∫ x in targetBox (L • c) (L / a), edgeCutoffDifference η L x ∂μ‖ ≤ 1 := by
        calc ‖∫ x in targetBox (L • c) (L / a), edgeCutoffDifference η L x ∂μ‖
            ≤ 1 * μ.real (targetBox (L • c) (L / a)) := hbound
          _ ≤ 1 := by rw [one_mul]; exact hreal
      simpa [Real.norm_eq_abs, μ] using hbound'
    _ = (Nat.ceil (L / a) + 2 : ℝ) ^ d := by
      simp [card_outerCells]

lemma sourceExpansionTerm_abs_le {R : ProbabilityMeasure (CellSpace d)}
    {κ : CellRows d} [IsMarkovKernel κ] {η : Vec d → ℝ} (hη : Continuous η)
    (h0 : ∀ x, 0 ≤ η x) (h1 : ∀ x, η x ≤ 1) (c : Vec d) {a L : ℝ}
    (ha : 0 < a) (hL : 0 < L) :
    ∀ᵐ w : CellSpace d × Vec d ∂(fieldProb R),
      |sourceExpansionTerm κ η c a L w| ≤
        L * ((Nat.ceil (L / a) + 2 : ℝ) ^ d) / (L / a) ^ d := by
  have hint := sourceExpansionIntegral_abs_le (R := R) (κ := κ) hη h0 h1 c a L
  filter_upwards [hint] with w hw
  have hV : 0 < (L / a) ^ d := by positivity
  unfold sourceExpansionTerm
  rw [abs_div, abs_of_pos hV, abs_mul, abs_of_pos hL]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hw (le_of_lt hL)) hV.le

lemma sourceExpansionTerm_aestronglyMeasurable {R : ProbabilityMeasure (CellSpace d)}
    {κ : CellRows d} [IsMarkovKernel κ] {η : Vec d → ℝ} (hη : Continuous η)
    (h0 : ∀ x, 0 ≤ η x) (h1 : ∀ x, η x ≤ 1) (c : Vec d) (a L : ℝ) :
    AEStronglyMeasurable (sourceExpansionTerm κ η c a L) (fieldProb R) := by
  have h := aestronglyMeasurable_sourceExpansionIntegral (R := R) (κ := κ) hη h0 h1 c a L
  unfold sourceExpansionTerm
  have hc := h.const_mul (L / (L / a) ^ d)
  convert hc using 1
  funext w
  rw [div_mul_eq_mul_div]

lemma sourceExpansionTerm_rpow_integrable {R : ProbabilityMeasure (CellSpace d)}
    {κ : CellRows d} [IsMarkovKernel κ] {η : Vec d → ℝ} (hη : Continuous η)
    (h0 : ∀ x, 0 ≤ η x) (h1 : ∀ x, η x ≤ 1) (c : Vec d) {a L p : ℝ}
    (ha : 0 < a) (hL : 0 < L) (hp : 0 ≤ p) :
    Integrable (fun w : CellSpace d × Vec d =>
      |sourceExpansionTerm κ η c a L w| ^ p) (fieldProb R) := by
  have hae := sourceExpansionTerm_aestronglyMeasurable (R := R) (κ := κ) hη h0 h1 c a L
  have hcont : Continuous (fun x : ℝ => |x| ^ p) :=
    Real.continuous_rpow_const hp |>.comp continuous_abs
  have hae_p : AEStronglyMeasurable (fun w : CellSpace d × Vec d =>
      |sourceExpansionTerm κ η c a L w| ^ p) (fieldProb R) :=
    hcont.comp_aestronglyMeasurable hae
  let C := L * ((Nat.ceil (L / a) + 2 : ℝ) ^ d) / (L / a) ^ d
  have hC : 0 ≤ C := by
    have hLpos : 0 ≤ L := le_of_lt hL
    have hV : 0 < (L / a) ^ d := by positivity
    positivity
  refine Integrable.of_bound hae_p (C ^ p) ?_
  filter_upwards [sourceExpansionTerm_abs_le (R := R) (κ := κ) hη h0 h1 c ha hL] with w hw
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) p)]
  exact Real.rpow_le_rpow (abs_nonneg _) hw hp

lemma box_shift_iUnion_eq {c : Vec d} {R : ℝ} {k : ℕ} (hR : 0 < R) (hk : 0 < k) :
    (⋃ i : Fin d → Fin k,
      box (c + subCubeCorner R k i) (R / (k : ℝ))) = box c R := by
  ext y
  rw [Set.mem_iUnion]
  have hmem : ∀ i : Fin d → Fin k,
      (y ∈ box (c + subCubeCorner R k i) (R / (k : ℝ)) ↔
        y - c ∈ subCube R k i) := by
    intro i
    simp only [mem_box, subCube, Pi.sub_apply, Pi.add_apply, subCubeCorner]
    constructor
    · intro h j
      have hj := h j
      constructor <;> linarith [hj.1, hj.2]
    · intro h j
      have hj := h j
      constructor <;> linarith [hj.1, hj.2]
  have hmem0 : y ∈ box c R ↔ y - c ∈ box (0 : Vec d) R := by
    simp only [mem_box, Pi.sub_apply, Pi.zero_apply]
    constructor
    · intro h j
      have hj := h j
      constructor <;> linarith [hj.1, hj.2]
    · intro h j
      have hj := h j
      constructor <;> linarith [hj.1, hj.2]
  simp_rw [hmem]
  rw [hmem0, ← subCube_iUnion_eq_box hR hk]
  simp

lemma box_shift_pairwise_disjoint {c : Vec d} {R : ℝ} {k : ℕ}
    (hR : 0 < R) (hk : 0 < k) :
    Pairwise fun i₁ i₂ : Fin d → Fin k =>
      Disjoint (box (c + subCubeCorner R k i₁) (R / (k : ℝ)))
        (box (c + subCubeCorner R k i₂) (R / (k : ℝ))) := by
  intro i₁ i₂ hne
  rw [Set.disjoint_left]
  intro y hy₁ hy₂
  have hm1 : y - c ∈ subCube R k i₁ := by
    simp only [mem_box, subCube, Pi.sub_apply, Pi.add_apply, subCubeCorner] at hy₁ ⊢
    intro j; have hj := hy₁ j; constructor <;> linarith [hj.1, hj.2]
  have hm2 : y - c ∈ subCube R k i₂ := by
    simp only [mem_box, subCube, Pi.sub_apply, Pi.add_apply, subCubeCorner] at hy₂ ⊢
    intro j; have hj := hy₂ j; constructor <;> linarith [hj.1, hj.2]
  exact Set.disjoint_left.mp (subCube_disjoint hR hk hne) hm1 hm2

lemma targetBox_shift_iUnion_eq {c : Vec d} {R : ℝ} {k : ℕ}
    (hR : 0 < R) (hk : 0 < k) :
    (⋃ i : Fin d → Fin k,
      targetBox (c + subCubeCorner R k i) (R / (k : ℝ))) = targetBox c R := by
  ext z
  simp only [targetBox, Set.mem_ofPred_eq, Set.mem_iUnion]
  rw [← Set.mem_iUnion, box_shift_iUnion_eq hR hk]

lemma measurableSet_shift_subBox {c : Vec d} (R : ℝ) (k : ℕ) (i : Fin d → Fin k) :
    MeasurableSet (targetBox (c + subCubeCorner R k i) (R / (k : ℝ))) :=
  measurableSet_targetBox _ _

lemma restrict_targetBox_eq_sum_shift_subBox
    (μ : Measure (Vec d × Vec d)) {c : Vec d} {R : ℝ} {k : ℕ}
    (hR : 0 < R) (hk : 0 < k) :
    μ.restrict (targetBox c R) =
      ∑ i : Fin d → Fin k,
        μ.restrict (targetBox (c + subCubeCorner R k i) (R / (k : ℝ))) := by
  have hpair : Pairwise fun i₁ i₂ : Fin d → Fin k =>
      Disjoint (targetBox (c + subCubeCorner R k i₁) (R / (k : ℝ)))
        (targetBox (c + subCubeCorner R k i₂) (R / (k : ℝ))) := by
    intro i₁ i₂ hne
    rw [Set.disjoint_left]
    intro z hz₁ hz₂
    exact Set.disjoint_left.mp (box_shift_pairwise_disjoint hR hk hne)
      hz₁ hz₂
  rw [← targetBox_shift_iUnion_eq (c := c) hR hk,
    Measure.restrict_iUnion hpair (measurableSet_shift_subBox _ _),
    Measure.sum_fintype]

lemma setIntegral_targetBox_eq_sum_shift_subBox
    {μ : Measure (Vec d × Vec d)} {F : Vec d × Vec d → ℝ} {c : Vec d} {R : ℝ} {k : ℕ}
    (hR : 0 < R) (hk : 0 < k)
    (hF : Integrable F (μ.restrict (targetBox c R))) :
    (∫ z in targetBox c R, F z ∂μ) =
      ∑ i : Fin d → Fin k,
        ∫ z in targetBox (c + subCubeCorner R k i) (R / (k : ℝ)), F z ∂μ := by
  have hsub : ∀ i : Fin d → Fin k,
      Integrable F (μ.restrict (targetBox (c + subCubeCorner R k i) (R / (k : ℝ)))) := by
    intro i
    have hsub : targetBox (c + subCubeCorner R k i) (R / (k : ℝ)) ⊆
        targetBox c R := by
      intro z hz
      have hz' : z ∈ (⋃ j : Fin d → Fin k,
          targetBox (c + subCubeCorner R k j) (R / (k : ℝ))) :=
        Set.mem_iUnion.mpr ⟨i, hz⟩
      rwa [targetBox_shift_iUnion_eq (c := c) hR hk] at hz'
    exact hF.mono_measure (Measure.restrict_mono hsub le_rfl)
  change ∫ z, F z ∂(μ.restrict (targetBox c R)) = _
  rw [restrict_targetBox_eq_sum_shift_subBox μ hR hk,
    integral_finsetSum_measure (fun i _ => hsub i)]

def rowAbsCutIntegral (κ : CellRows d) (l : Fin d) (c : Vec d) (r : ℝ) (i : Grid d)
    (w : CellSpace d × Vec d) : ℝ :=
  ∫ m : CellEdge d, |jump Subtype.val m l| *
    (box c r).indicator (fun _ : Vec d => (1 : ℝ))
      (site Subtype.val w.2 i m.1) ∂κ (cellShift i w.1)

def boxAbsAvg (κ : CellRows d) (l : Fin d) (c : Vec d) (r : ℝ)
    (w : CellSpace d × Vec d) : ℝ :=
  (r ^ d)⁻¹ * ∫ x in targetBox c r, |((x.2 - x.1) l)|
    ∂(glued Subtype.val cellShift κ w)

lemma measurable_rowAbsCutIntegral {κ : CellRows d} [IsMarkovKernel κ] (c : Vec d) (r : ℝ) (l : Fin d)
    (i : Grid d) :
    Measurable (fun w : CellSpace d × Vec d => rowAbsCutIntegral κ l c r i w) := by
  let g : (CellSpace d × Vec d) × CellEdge d → ℝ := fun p =>
    |jump Subtype.val p.2 l| *
      (box c r).indicator (fun _ : Vec d => (1 : ℝ))
        (site Subtype.val p.1.2 i p.2.1)
  have hg_meas : Measurable g := by
    have hj : Measurable (fun p : (CellSpace d × Vec d) × CellEdge d =>
        |jump Subtype.val p.2 l|) :=
      measurable_jump_coord_abs l |>.comp measurable_snd
    have hsite : Measurable (fun p : (CellSpace d × Vec d) × CellEdge d =>
        site Subtype.val p.1.2 i p.2.1) := by
      unfold site
      have hbase : Measurable (fun p : (CellSpace d × Vec d) × CellEdge d =>
          embedCell i + p.1.2) := measurable_const.add measurable_fst.snd
      have hk : Measurable (fun p : (CellSpace d × Vec d) × CellEdge d =>
          (p.2.1).val) := measurable_subtype_coe.comp measurable_snd.fst
      exact hbase.add hk
    have hind : Measurable (fun z : Vec d =>
        (box c r).indicator (fun _ : Vec d => (1 : ℝ)) z) :=
      measurable_const.indicator (box_measurable c r)
    exact hj.mul (hind.comp hsite)
  let η : Kernel (CellSpace d × Vec d) (CellEdge d) :=
    κ.comap (fun w : CellSpace d × Vec d => cellShift i w.1)
      ((continuous_cellShift i).measurable.comp measurable_fst)
  have hsm : StronglyMeasurable (fun w : CellSpace d × Vec d =>
      ∫ m : CellEdge d, g (w, m) ∂η w) :=
    hg_meas.stronglyMeasurable.integral_kernel_prod_right' (κ := η)
  have heq : (fun w : CellSpace d × Vec d => rowAbsCutIntegral κ l c r i w) =
      (fun w : CellSpace d × Vec d => ∫ m : CellEdge d, g (w, m) ∂η w) := by
    funext w
    simp only [rowAbsCutIntegral, g, η, Kernel.comap_apply]
  rw [heq]
  exact hsm.measurable

lemma setIntegral_abs_row_eq_cut {κ : CellRows d} {c : Vec d} {r : ℝ} {t : Vec d} {e : CellSpace d}
    {i : Grid d} {l : Fin d} :
    (∫ x in targetBox c r, |((x.2 - x.1) l)|
        ∂((κ (cellShift i e)).map (cellPairAt t i))) =
      rowAbsCutIntegral κ l c r i (e, t) := by
  have hs := measurableSet_targetBox c r
  change (∫ x in targetBox c r, |((x.2 - x.1) l)|
      ∂((κ (cellShift i e)).map
        (pairAt (Subtype.val : UnitCell d → Vec d) t i))) =
    rowAbsCutIntegral κ l c r i (e, t)
  have hf : Measurable (fun x : Vec d × Vec d => |((x.2 - x.1) l)|) :=
    continuous_abs.measurable.comp
      ((measurable_pi_apply l).comp (measurable_snd.sub measurable_fst))
  rw [setIntegral_map hs hf.aestronglyMeasurable
    (measurable_pairAt_subtype t i).aemeasurable]
  have hpre : MeasurableSet ((pairAt (Subtype.val : UnitCell d → Vec d) t i) ⁻¹'
      targetBox c r) :=
    hs.preimage (measurable_pairAt_subtype t i)
  have hcomp : (fun m : CellEdge d =>
      |((pairAt (Subtype.val : UnitCell d → Vec d) t i m).2 -
        (pairAt (Subtype.val : UnitCell d → Vec d) t i m).1) l|) =
      (fun m : CellEdge d => |jump Subtype.val m l|) := by
    funext m
    rw [pairAt_diff_coord t i m l]
  rw [hcomp]
  rw [← integral_indicator (f := fun m : CellEdge d => |jump Subtype.val m l|) hpre]
  rw [rowAbsCutIntegral]
  congr 1
  funext m
  simp only [Set.indicator, Set.mem_preimage]
  by_cases hm : pairAt (Subtype.val : UnitCell d → Vec d) t i m ∈ targetBox c r
  · have hm' : site Subtype.val t i m.1 ∈ box c r := hm
    simp [hm, hm', mul_one]
  · have hm' : site Subtype.val t i m.1 ∉ box c r := hm
    simp [hm, hm']

lemma boxAbsAvg_ae_eq_sum_outer {R : ProbabilityMeasure (CellSpace d)} {κ : CellRows d} [IsMarkovKernel κ] (u : CommonField R)
    {p : ℝ} (hp : 1 ≤ p)
    (henergy : Integrable (edgeCost Subtype.val p)
      ((R : Measure (CellSpace d)) ⊗ₘ κ)) (l : Fin d)
    (c : Vec d) (r : ℝ) :
    (fun w : CellSpace d × Vec d => boxAbsAvg κ l c r w) =ᵐ[fieldProb R]
      fun w : CellSpace d × Vec d =>
        (r ^ d)⁻¹ * ∑ i ∈ outerCells c r, rowAbsCutIntegral κ l c r i w := by
  let P := fieldProb R
  have hphase : ∀ᵐ w : CellSpace d × Vec d ∂P, w.2 ∈ fundamentalCube d :=
    Measure.quasiMeasurePreserving_snd.ae
      (ae_restrict_mem (μ := volume) (measurableSet_fundamentalCube d))
  have hrowsR := ae_integrable_jump_coord_all_shifts (u := u) (κ := κ) hp henergy l
  have hrows : ∀ᵐ w : CellSpace d × Vec d ∂P, ∀ i : Grid d,
      Integrable (fun m : CellEdge d => jump Subtype.val m l)
        (κ (cellShift i w.1)) :=
    Measure.quasiMeasurePreserving_fst.ae hrowsR
  filter_upwards [hphase, hrows] with w hwphase hwrows
  rcases w with ⟨e, t⟩
  have hmeas_eq : (glued Subtype.val cellShift κ (e, t)).restrict (targetBox c r) =
      ∑ i ∈ outerCells c r,
        ((κ (cellShift i e)).map (cellPairAt t i)).restrict (targetBox c r) := by
    simpa [Prod.fst, Prod.snd] using
      restrict_glued_eq_sum_outer (κ := κ) c r hwphase
  have hf_meas : Measurable (fun x : Vec d × Vec d => |((x.2 - x.1) l)|) :=
    continuous_abs.measurable.comp
      ((measurable_pi_apply l).comp (measurable_snd.sub measurable_fst))
  have hint : (∫ x in targetBox c r, |((x.2 - x.1) l)|
      ∂(glued Subtype.val cellShift κ (e, t))) =
      ∑ i ∈ outerCells c r,
        ∫ x in targetBox c r, |((x.2 - x.1) l)|
          ∂((κ (cellShift i e)).map (cellPairAt t i)) := by
    rw [hmeas_eq, integral_finsetSum_measure]
    intro i _hi
    have hcomp : Integrable (fun x : Vec d × Vec d => |((x.2 - x.1) l)|)
        ((κ (cellShift i e)).map (cellPairAt t i)) := by
      refine ((integrable_coord_cellPairAt_comp (κ := κ) (e := cellShift i e)
        (t := t) (i := i) (l := l) (hwrows i)).abs)
    exact hcomp.mono_measure Measure.restrict_le_self
  unfold boxAbsAvg
  rw [hint]
  congr 1
  refine Finset.sum_congr rfl fun i _hi => ?_
  exact setIntegral_abs_row_eq_cut (κ := κ) (e := e) (t := t) (i := i) (l := l)

lemma boxAbsAvg_le_rowSum_ae {R : ProbabilityMeasure (CellSpace d)} {κ : CellRows d} [IsMarkovKernel κ] (u : CommonField R)
    {p : ℝ} (hp : 1 ≤ p)
    (henergy : Integrable (edgeCost Subtype.val p)
      ((R : Measure (CellSpace d)) ⊗ₘ κ)) (l : Fin d)
    (c : Vec d) (r : ℝ) (hr : 0 ≤ r) :
    ∀ᵐ w : CellSpace d × Vec d ∂(fieldProb R),
      boxAbsAvg κ l c r w ≤
        (r ^ d)⁻¹ * ∑ i ∈ outerCells c r, rowAbsDrift κ l (cellShift i w.1) := by
  let P := fieldProb R
  have hphase : ∀ᵐ w : CellSpace d × Vec d ∂P, w.2 ∈ fundamentalCube d :=
    Measure.quasiMeasurePreserving_snd.ae
      (ae_restrict_mem (μ := volume) (measurableSet_fundamentalCube d))
  have hrowsR := ae_integrable_jump_coord_all_shifts (u := u) (κ := κ) hp henergy l
  have hrows : ∀ᵐ w : CellSpace d × Vec d ∂P, ∀ i : Grid d,
      Integrable (fun m : CellEdge d => jump Subtype.val m l)
        (κ (cellShift i w.1)) :=
    Measure.quasiMeasurePreserving_fst.ae hrowsR
  filter_upwards [hphase, hrows] with w hwphase hwrows
  rcases w with ⟨e, t⟩
  have hmeas_eq : (glued Subtype.val cellShift κ (e, t)).restrict (targetBox c r) =
      ∑ i ∈ outerCells c r,
        ((κ (cellShift i e)).map (cellPairAt t i)).restrict (targetBox c r) := by
    simpa [Prod.fst, Prod.snd] using
      restrict_glued_eq_sum_outer (κ := κ) c r hwphase
  have hint_eq : (∫ x in targetBox c r, |((x.2 - x.1) l)|
      ∂(glued Subtype.val cellShift κ (e, t))) =
      ∑ i ∈ outerCells c r,
        ∫ x in targetBox c r, |((x.2 - x.1) l)|
          ∂((κ (cellShift i e)).map (cellPairAt t i)) := by
    rw [hmeas_eq, integral_finsetSum_measure]
    intro i _hi
    have hcomp : Integrable (fun x : Vec d × Vec d => |((x.2 - x.1) l)|)
        ((κ (cellShift i e)).map (cellPairAt t i)) := by
      refine ((integrable_coord_cellPairAt_comp (κ := κ) (e := cellShift i e)
        (t := t) (i := i) (l := l) (hwrows i)).abs)
    exact hcomp.mono_measure Measure.restrict_le_self
  have hrow_bound : ∀ i ∈ outerCells c r,
      (∫ x in targetBox c r, |((x.2 - x.1) l)|
          ∂((κ (cellShift i e)).map (cellPairAt t i))) ≤
        rowAbsDrift κ l (cellShift i e) := by
    intro i _hi
    have hmeas_row : AEStronglyMeasurable (fun x : Vec d × Vec d => |((x.2 - x.1) l)|)
        ((κ (cellShift i e)).map
          (pairAt (Subtype.val : UnitCell d → Vec d) t i)) :=
      (continuous_abs.measurable.comp
        ((measurable_pi_apply l).comp (measurable_snd.sub measurable_fst))).aestronglyMeasurable
    change (∫ x in targetBox c r, |((x.2 - x.1) l)|
      ∂((κ (cellShift i e)).map
        (pairAt (Subtype.val : UnitCell d → Vec d) t i))) ≤ _
    rw [setIntegral_map (measurableSet_targetBox c r) hmeas_row
      (measurable_pairAt_subtype t i).aemeasurable]
    have hcomp : (fun m : CellEdge d =>
        |((pairAt (Subtype.val : UnitCell d → Vec d) t i m).2 -
          (pairAt (Subtype.val : UnitCell d → Vec d) t i m).1) l|) =
        (fun m : CellEdge d => |jump Subtype.val m l|) := by
      funext m; rw [pairAt_diff_coord t i m l]
    rw [hcomp]
    exact setIntegral_le_integral (hwrows i).abs (Eventually.of_forall fun _ => abs_nonneg _)
  unfold boxAbsAvg
  rw [hint_eq]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (pow_nonneg hr d))
  exact Finset.sum_le_sum hrow_bound

lemma outerCells_card_le_four_pow (c : Vec d) {r : ℝ} (hr : 1 ≤ r) :
    ((outerCells c r).card : ℝ) ≤ (4 : ℝ) ^ d * r ^ d := by
  rw [card_outerCells]
  have hbase : ((Nat.ceil r + 2 : ℕ) : ℝ) ≤ 4 * r := by
    have h1 : ((Nat.ceil r : ℕ) : ℝ) < r + 1 :=
      Nat.ceil_lt_add_one (by linarith)
    push_cast
    linarith
  calc
    (((Nat.ceil r + 2) ^ d : ℕ) : ℝ) = (((Nat.ceil r + 2 : ℕ) : ℝ)) ^ d := by
      push_cast
      ring
    _ ≤ (4 * r) ^ d := pow_le_pow_left₀ (by positivity) hbase d
    _ = (4 : ℝ) ^ d * r ^ d := by rw [mul_pow]

lemma boxAbsAvg_nonneg {κ : CellRows d} (l : Fin d) (c : Vec d) (r : ℝ)
    (hr : 0 ≤ r) (w : CellSpace d × Vec d) :
    0 ≤ boxAbsAvg κ l c r w := by
  unfold boxAbsAvg
  exact mul_nonneg (inv_nonneg.mpr (pow_nonneg hr d))
    (integral_nonneg fun _ => abs_nonneg _)

lemma boxAbsAvg_integrable_and_integral_le {R : ProbabilityMeasure (CellSpace d)}
    {κ : CellRows d} [IsMarkovKernel κ] (u : CommonField R)
    {p : ℝ} (hp : 1 ≤ p)
    (henergy : Integrable (edgeCost Subtype.val p)
      ((R : Measure (CellSpace d)) ⊗ₘ κ)) (l : Fin d)
    (c : Vec d) {r : ℝ} (hr : 1 ≤ r) :
    Integrable (fun w : CellSpace d × Vec d => |boxAbsAvg κ l c r w| ^ p)
        (fieldProb R) ∧
      (∫ w : CellSpace d × Vec d, |boxAbsAvg κ l c r w| ^ p ∂(fieldProb R)) ≤
        (((4 : ℝ) ^ d) ^ p) *
          ∫ x, edgeCost Subtype.val p x
            ∂((R : Measure (CellSpace d)) ⊗ₘ κ) := by
  let μ := (R : Measure (CellSpace d))
  let P := fieldProb R
  let O := outerCells c r
  let C : ℝ := (O.card : ℝ)
  let V : ℝ := r ^ d
  let E0 : ℝ := ∫ x, edgeCost Subtype.val p x ∂(μ ⊗ₘ κ)
  let coeff : ℝ := (V⁻¹) ^ p * (C ^ (p - 1))
  have hp0 : 0 ≤ p := le_trans zero_le_one hp
  have hr0 : 0 ≤ r := by linarith
  have hrpos : 0 < r := by linarith
  have hVpos : 0 < V := by dsimp [V]; exact pow_pos hrpos d
  have hcoef_nonneg : 0 ≤ V⁻¹ := inv_nonneg.mpr (pow_nonneg hr0 d)
  have hC_nonneg : 0 ≤ C := Nat.cast_nonneg _
  have hE0_nonneg : 0 ≤ E0 := integral_nonneg fun x => edgeCost_nonneg _ p x
  have hrow_base : (∫ e, |rowAbsDrift κ l e| ^ p ∂μ) ≤ E0 :=
    (rowAbsDrift_rpow_integrable_and_integral_le (R := R) (κ := κ) hp henergy l).2
  have hshift_eq : ∀ i : Grid d,
      (∫ e, |rowAbsDrift κ l (cellShift i e)| ^ p ∂μ) =
        ∫ e, |rowAbsDrift κ l e| ^ p ∂μ :=
    fun i => rowAbsDrift_shift_rpow_integral (u := u) (κ := κ) hp0 l i
  have hsum_le : (∑ i ∈ O, ∫ e, |rowAbsDrift κ l (cellShift i e)| ^ p ∂μ) ≤
      C * E0 := by
    calc
      (∑ i ∈ O, ∫ e, |rowAbsDrift κ l (cellShift i e)| ^ p ∂μ)
          = ∑ i ∈ O, ∫ e, |rowAbsDrift κ l e| ^ p ∂μ := by
        refine Finset.sum_congr rfl fun i _ => hshift_eq i
      _ ≤ ∑ _i ∈ O, E0 := Finset.sum_le_sum fun i _ => hrow_base
      _ = C * E0 := by simp [C]
  have hpoint_sum : ∀ e : CellSpace d,
      |V⁻¹ * ∑ i ∈ O, rowAbsDrift κ l (cellShift i e)| ^ p ≤
        coeff * ∑ i ∈ O, |rowAbsDrift κ l (cellShift i e)| ^ p := by
    intro e
    have h1 : |V⁻¹ * ∑ i ∈ O, rowAbsDrift κ l (cellShift i e)| ^ p =
        |V⁻¹| ^ p * |∑ i ∈ O, rowAbsDrift κ l (cellShift i e)| ^ p := by
      rw [abs_mul, Real.mul_rpow (z := p) (abs_nonneg _) (abs_nonneg _)]
    have h2 : |V⁻¹| ^ p = V⁻¹ ^ p := by rw [abs_of_nonneg hcoef_nonneg]
    have h3 := abs_sum_rpow_le_card O
      (fun i : Grid d => rowAbsDrift κ l (cellShift i e)) hp
    rw [h1, h2]
    calc
      V⁻¹ ^ p * |∑ i ∈ O, rowAbsDrift κ l (cellShift i e)| ^ p
          ≤ V⁻¹ ^ p * (C ^ (p - 1) *
              ∑ i ∈ O, |rowAbsDrift κ l (cellShift i e)| ^ p) :=
        mul_le_mul_of_nonneg_left h3 (Real.rpow_nonneg hcoef_nonneg p)
      _ = coeff * ∑ i ∈ O, |rowAbsDrift κ l (cellShift i e)| ^ p := by
        dsimp [coeff]; ring
  let g : CellSpace d → ℝ := fun e =>
    |V⁻¹ * ∑ i ∈ O, rowAbsDrift κ l (cellShift i e)| ^ p
  have hmeas_sum : Measurable (fun e : CellSpace d =>
      ∑ i ∈ O, rowAbsDrift κ l (cellShift i e)) :=
    Finset.measurable_sum _ fun i _ =>
      (measurable_rowAbsDrift (d := d) (κ := κ) l).comp
        (continuous_cellShift i).measurable
  have hg_meas : AEStronglyMeasurable g μ := by
    have hcont : Continuous (fun y : ℝ => |y| ^ p) :=
      (Real.continuous_rpow_const hp0).comp continuous_abs
    exact (hcont.measurable.comp (measurable_const.mul hmeas_sum)).aestronglyMeasurable
  have hg_int : Integrable g μ := by
    have hsum_int : Integrable (fun e : CellSpace d =>
        coeff * ∑ i ∈ O, |rowAbsDrift κ l (cellShift i e)| ^ p) μ := by
      refine Integrable.const_mul ?_ coeff
      exact integrable_finsetSum O fun i _ =>
        integrable_rowAbsDrift_rpow_shift (u := u) (κ := κ) hp henergy l i
    refine Integrable.mono' hsum_int hg_meas ?_
    filter_upwards with e
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    exact hpoint_sum e
  have hg_integral_le : (∫ e, g e ∂μ) ≤ coeff * C * E0 := by
    have hle := integral_mono_ae hg_int
      (Integrable.const_mul (integrable_finsetSum O fun i _ =>
        integrable_rowAbsDrift_rpow_shift (u := u) (κ := κ) hp henergy l i) coeff)
      (Eventually.of_forall hpoint_sum)
    have heval : (∫ e : CellSpace d,
        coeff * ∑ i ∈ O, |rowAbsDrift κ l (cellShift i e)| ^ p ∂μ) =
        coeff * ∑ i ∈ O, ∫ e, |rowAbsDrift κ l (cellShift i e)| ^ p ∂μ := by
      rw [integral_const_mul]
      congr 1
      exact integral_finsetSum O fun i _ =>
        integrable_rowAbsDrift_rpow_shift (u := u) (κ := κ) hp henergy l i
    calc
      (∫ e, g e ∂μ) ≤ coeff * ∑ i ∈ O,
          ∫ e, |rowAbsDrift κ l (cellShift i e)| ^ p ∂μ := by
        simpa [heval] using hle
      _ ≤ coeff * (C * E0) := mul_le_mul_of_nonneg_left hsum_le
        (mul_nonneg (Real.rpow_nonneg hcoef_nonneg p)
          (Real.rpow_nonneg hC_nonneg _))
      _ = coeff * C * E0 := by ring
  have hcoeff_le : coeff * C ≤ ((4 : ℝ) ^ d) ^ p := by
    have hcard := outerCells_card_le_four_pow c hr
    have hCpow : C ^ (p - 1) * C = C ^ p := by
      dsimp [C]
      exact rpow_sub_one_mul hC_nonneg hp
    have hdiv : V⁻¹ * C ≤ (4 : ℝ) ^ d := by
      have hCdiv : C / V ≤ ((4 : ℝ) ^ d * V) / V :=
        div_le_div_of_nonneg_right hcard hVpos.le
      have hcalc : ((4 : ℝ) ^ d * V) / V = (4 : ℝ) ^ d := by
        field_simp [hVpos.ne']
      calc
        V⁻¹ * C = C / V := by rw [div_eq_mul_inv, mul_comm]
        _ ≤ ((4 : ℝ) ^ d * V) / V := hCdiv
        _ = (4 : ℝ) ^ d := hcalc
    have hmul : coeff * C = (V⁻¹ * C) ^ p := by
      dsimp [coeff]
      rw [mul_assoc, hCpow, ← Real.mul_rpow (le_of_lt (inv_pos.mpr hVpos)) hC_nonneg]
    rw [hmul]
    exact Real.rpow_le_rpow (mul_nonneg (le_of_lt (inv_pos.mpr hVpos)) hC_nonneg)
      hdiv hp0
  let F : CellSpace d × Vec d → ℝ := fun w => |boxAbsAvg κ l c r w| ^ p
  have hF_meas : AEStronglyMeasurable F P := by
    have hsum_meas : Measurable (fun w : CellSpace d × Vec d =>
        ∑ i ∈ O, rowAbsCutIntegral κ l c r i w) :=
      Finset.measurable_sum _ fun i _ => measurable_rowAbsCutIntegral c r l i
    have hcont : Continuous (fun y : ℝ => |y| ^ p) :=
      (Real.continuous_rpow_const hp0).comp continuous_abs
    have hEq := boxAbsAvg_ae_eq_sum_outer (R := R) (κ := κ) (u := u) hp henergy l c r
    have hright : AEStronglyMeasurable (fun w : CellSpace d × Vec d =>
        |V⁻¹ * ∑ i ∈ O, rowAbsCutIntegral κ l c r i w| ^ p) P :=
      (hcont.measurable.comp
        (measurable_const.mul hsum_meas)).aestronglyMeasurable
    refine hright.congr ?_
    filter_upwards [hEq] with w hw
    dsimp [F, V, O] at *
    rw [hw]
  have hpoint_F : ∀ᵐ w : CellSpace d × Vec d ∂P, ‖F w‖ ≤ g w.1 := by
    have hle_ae := boxAbsAvg_le_rowSum_ae (R := R) (κ := κ) (u := u) hp henergy l c r hr0
    filter_upwards [hle_ae] with w hw
    have hnonneg := boxAbsAvg_nonneg (κ := κ) l c r hr0 w
    have hsum_nonneg : 0 ≤ V⁻¹ * ∑ i ∈ O, rowAbsDrift κ l (cellShift i w.1) :=
      mul_nonneg hcoef_nonneg (Finset.sum_nonneg fun i _ => rowAbsDrift_nonneg l _)
    have h1 : |boxAbsAvg κ l c r w| = boxAbsAvg κ l c r w := abs_of_nonneg hnonneg
    have h3 : boxAbsAvg κ l c r w ^ p ≤
        (V⁻¹ * ∑ i ∈ O, rowAbsDrift κ l (cellShift i w.1)) ^ p :=
      Real.rpow_le_rpow hnonneg (by dsimp [V, O] at hw ⊢; exact hw) hp0
    have h4 : (V⁻¹ * ∑ i ∈ O, rowAbsDrift κ l (cellShift i w.1)) ^ p = g w.1 := by
      dsimp [g]
      rw [abs_of_nonneg hsum_nonneg]
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    rw [h1]
    exact h3.trans_eq h4
  have hF_int : Integrable F P := by
    refine Integrable.mono' (hg_int.comp_fst (phase d)) hF_meas ?_
    filter_upwards [hpoint_F] with w hw
    exact hw
  have hF_le_g : (∫ w : CellSpace d × Vec d, F w ∂P) ≤ ∫ e, g e ∂μ := by
    have hle := integral_mono_ae hF_int (hg_int.comp_fst (phase d))
      (hpoint_F.mono fun w hw => by
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)] at hw
        exact hw)
    have hP : P = μ.prod (phase d) := rfl
    rw [hP] at hle
    rwa [integral_prod_fst_eq (μ := μ) g hg_int] at hle
  refine ⟨hF_int, ?_⟩
  exact hF_le_g.trans (hg_integral_le.trans
    (mul_le_mul_of_nonneg_right hcoeff_le hE0_nonneg))

def weightedBoxAvg (κ : CellRows d) (h : Vec d → ℝ) (l : Fin d) (c0 : Vec d)
    (r : ℝ) (w : CellSpace d × Vec d) : ℝ :=
  (r ^ d)⁻¹ * ∫ x in targetBox (r • c0) r,
    h (r⁻¹ • x.2) * ((x.2 - x.1) l)
    ∂(glued Subtype.val cellShift κ w)

def frozenWeightedSum (κ : CellRows d) (h : Vec d → ℝ) (l : Fin d) (c0 : Vec d)
    (r : ℝ) (M : ℕ) (w : CellSpace d × Vec d) : ℝ :=
  (((M : ℝ) ^ d)⁻¹) * ∑ i : Fin d → Fin M,
    h (c0 + subCubeCorner (1 : ℝ) M i) *
      boxDrift κ l (r • c0 + subCubeCorner r M i) (r / (M : ℝ)) w

lemma norm_sub_lower_le_of_mem_box {c x : Vec d} {R : ℝ} (hR : 0 ≤ R)
    (hx : x ∈ box c R) : ‖x - c‖ ≤ R := by
  rw [pi_norm_le_iff_of_nonneg hR]
  intro j
  rw [Real.norm_eq_abs, Pi.sub_apply, abs_le]
  have hj := mem_box.mp hx j
  constructor <;> linarith [hj.1, hj.2]

lemma inv_smul_mem_box {c z : Vec d} {r : ℝ} (hr : 0 < r)
    (hz : z ∈ box (r • c) r) : r⁻¹ • z ∈ box c 1 := by
  rw [mem_box] at hz ⊢
  intro j
  have hj := hz j
  have hinv : 0 < r⁻¹ := inv_pos.mpr hr
  have hleft : r⁻¹ * (r * c j) = c j := by
    rw [← mul_assoc, inv_mul_cancel₀ hr.ne', one_mul]
  constructor
  · have h := mul_le_mul_of_nonneg_left hj.1 (le_of_lt hinv)
    have hgoal : c j ≤ r⁻¹ * z j := by
      rw [← hleft]
      exact h
    simpa [Pi.smul_apply, smul_eq_mul] using hgoal
  · have h := mul_lt_mul_of_pos_left hj.2 hinv
    have hright : r⁻¹ * (r * c j + r) = c j + 1 := by
      rw [mul_add, hleft]
      field_simp [hr.ne']
    have hgoal : r⁻¹ * z j < c j + 1 := h.trans_eq hright
    simpa [Pi.smul_apply, smul_eq_mul] using hgoal

lemma subCubeCorner_scale (r : ℝ) {M : ℕ} (hM : 0 < M) (i : Fin d → Fin M) :
    subCubeCorner r M i = r • subCubeCorner (1 : ℝ) M i := by
  ext j
  simp only [subCubeCorner, Pi.smul_apply, smul_eq_mul]
  have hMne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hM)
  field_simp [hMne]

lemma inv_smul_mem_scaled_box {c z : Vec d} {r R : ℝ} (hr : 0 < r)
    (hz : z ∈ box (r • c) (r * R)) : r⁻¹ • z ∈ box c R := by
  rw [mem_box] at hz ⊢
  intro j
  have hj := hz j
  have hinv : 0 < r⁻¹ := inv_pos.mpr hr
  have hleft : r⁻¹ * (r * c j) = c j := by
    rw [← mul_assoc, inv_mul_cancel₀ hr.ne', one_mul]
  constructor
  · have h := mul_le_mul_of_nonneg_left hj.1 (le_of_lt hinv)
    have hgoal : c j ≤ r⁻¹ * z j := by
      rw [← hleft]
      exact h
    simpa [Pi.smul_apply, smul_eq_mul] using hgoal
  · have h := mul_lt_mul_of_pos_left hj.2 hinv
    have hright : r⁻¹ * (r * c j + r * R) = c j + R := by
      rw [mul_add, hleft]
      field_simp [hr.ne']
    have hgoal : r⁻¹ * z j < c j + R := h.trans_eq hright
    simpa [Pi.smul_apply, smul_eq_mul] using hgoal

lemma inv_smul_mem_shifted_subbox {c0 : Vec d} {r : ℝ} (hr : 0 < r)
    {M : ℕ} (hM : 0 < M) (i : Fin d → Fin M) {z : Vec d}
    (hz : z ∈ box (r • c0 + subCubeCorner r M i) (r / (M : ℝ))) :
    r⁻¹ • z ∈ box (c0 + subCubeCorner (1 : ℝ) M i) (1 / (M : ℝ)) := by
  have hMc : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hcenter : r • c0 + subCubeCorner r M i =
      r • (c0 + subCubeCorner (1 : ℝ) M i) := by
    rw [subCubeCorner_scale r hM i, smul_add]
  have hside : r / (M : ℝ) = r * (1 / (M : ℝ)) := by ring
  rw [hcenter, hside] at hz
  exact inv_smul_mem_scaled_box hr hz

lemma frozenWeightedSum_eq_integrals {κ : CellRows d} (h : Vec d → ℝ) (l : Fin d)
    (c0 : Vec d) {r : ℝ} (hr : 0 < r) {M : ℕ} (hM : 0 < M)
    (w : CellSpace d × Vec d) :
    frozenWeightedSum κ h l c0 r M w =
      (r ^ d)⁻¹ * ∑ i : Fin d → Fin M,
        h (c0 + subCubeCorner (1 : ℝ) M i) *
          (∫ x in targetBox (r • c0 + subCubeCorner r M i) (r / (M : ℝ)),
            ((x.2 - x.1) l) ∂(glued Subtype.val cellShift κ w)) := by
  unfold frozenWeightedSum boxDrift
  have hMc : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hM)
  have hMd : ((M : ℝ) ^ d) ≠ 0 := by positivity
  have hrd : r ^ d ≠ 0 := by positivity
  have hsub_ne : (r / (M : ℝ)) ^ d ≠ 0 := by positivity
  have hcoef : ((M : ℝ) ^ d)⁻¹ * ((r / (M : ℝ)) ^ d)⁻¹ = (r ^ d)⁻¹ := by
    rw [div_pow]
    field_simp [hMd, hrd, hMc, hr.ne']
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  calc
    ((M : ℝ) ^ d)⁻¹ *
        (h (c0 + subCubeCorner (1 : ℝ) M i) *
          (((r / (M : ℝ)) ^ d)⁻¹ *
            (∫ x in targetBox (r • c0 + subCubeCorner r M i) (r / (M : ℝ)),
              ((x.2 - x.1) l) ∂(glued Subtype.val cellShift κ w))))
        = (((M : ℝ) ^ d)⁻¹ * ((r / (M : ℝ)) ^ d)⁻¹) *
            (h (c0 + subCubeCorner (1 : ℝ) M i) *
              (∫ x in targetBox (r • c0 + subCubeCorner r M i) (r / (M : ℝ)),
                ((x.2 - x.1) l) ∂(glued Subtype.val cellShift κ w))) := by ring
    _ = (r ^ d)⁻¹ *
            (h (c0 + subCubeCorner (1 : ℝ) M i) *
              (∫ x in targetBox (r • c0 + subCubeCorner r M i) (r / (M : ℝ)),
                ((x.2 - x.1) l) ∂(glued Subtype.val cellShift κ w))) := by
          rw [hcoef]

lemma weightedBoxAvg_error_le {R : ProbabilityMeasure (CellSpace d)}
    {κ : CellRows d} [IsMarkovKernel κ] (u : CommonField R)
    {p : ℝ} (hp : 1 ≤ p)
    (henergy : Integrable (edgeCost Subtype.val p)
      ((R : Measure (CellSpace d)) ⊗ₘ κ)) (l : Fin d)
    (h : Vec d → ℝ) (hh : Continuous h) {K : ℝ} (hK : 0 ≤ K)
    (hLip : ∀ x y : Vec d, |h x - h y| ≤ K * ‖x - y‖)
    (c0 : Vec d) {r : ℝ} (hr : 0 < r) {M : ℕ} (hM : 0 < M) :
    ∀ᵐ w : CellSpace d × Vec d ∂(fieldProb R),
      |weightedBoxAvg κ h l c0 r w - frozenWeightedSum κ h l c0 r M w| ≤
        (K / (M : ℝ)) * boxAbsAvg κ l (r • c0) r w := by
  let P := fieldProb R
  let cBig : Vec d := r • c0
  let subCenter : (Fin d → Fin M) → Vec d := fun i =>
    r • c0 + subCubeCorner r M i
  let subR : ℝ := r / (M : ℝ)
  have hphase : ∀ᵐ w : CellSpace d × Vec d ∂P, w.2 ∈ fundamentalCube d :=
    Measure.quasiMeasurePreserving_snd.ae
      (ae_restrict_mem (μ := volume) (measurableSet_fundamentalCube d))
  have hbig_ae : ∀ᵐ w : CellSpace d × Vec d ∂P,
      Integrable (fun x : Vec d × Vec d => ((x.2 - x.1) l))
        ((glued Subtype.val cellShift κ w).restrict (targetBox cBig r)) :=
    boxDrift_restrict_integrable_ae (u := u) (R := R) (κ := κ) hp henergy l cBig r
  have hsub_ae : ∀ i : Fin d → Fin M, ∀ᵐ w : CellSpace d × Vec d ∂P,
      Integrable (fun x : Vec d × Vec d => ((x.2 - x.1) l))
        ((glued Subtype.val cellShift κ w).restrict (targetBox (subCenter i) subR)) :=
    fun i => boxDrift_restrict_integrable_ae (u := u) (R := R) (κ := κ) hp henergy l
      (subCenter i) subR
  have hall : ∀ᵐ w : CellSpace d × Vec d ∂P, ∀ i : Fin d → Fin M,
      Integrable (fun x : Vec d × Vec d => ((x.2 - x.1) l))
        ((glued Subtype.val cellShift κ w).restrict (targetBox (subCenter i) subR)) :=
    ae_all_iff.mpr hsub_ae
  have hcoord_meas : Measurable (fun x : Vec d × Vec d => ((x.2 - x.1) l)) :=
    (measurable_pi_apply l).comp (measurable_snd.sub measurable_fst)
  have hsmul_meas : Measurable (fun x : Vec d × Vec d => r⁻¹ • x.2) :=
    measurable_snd.const_smul r⁻¹
  have hwt_meas : Measurable (fun x : Vec d × Vec d => h (r⁻¹ • x.2)) :=
    hh.measurable.comp hsmul_meas
  filter_upwards [hphase, hbig_ae, hall] with w hwphase hbig hsub
  rcases w with ⟨e, t⟩
  let μw := glued Subtype.val cellShift κ (e, t)
  have hphase' : t ∈ fundamentalCube d := by simpa using hwphase
  let coord : Vec d × Vec d → ℝ := fun x => ((x.2 - x.1) l)
  let wt : Vec d × Vec d → ℝ := fun x => h (r⁻¹ • x.2)
  let W : Vec d × Vec d → ℝ := fun x => wt x * coord x
  have hcoord : Measurable coord := hcoord_meas
  have hwt : Measurable wt := hwt_meas
  have hW_meas : Measurable W := hwt.mul hcoord
  have hwt_bound : ∀ x ∈ targetBox cBig r, |wt x| ≤ |h c0| + K := by
    intro x hx
    have hxmem : x.2 ∈ box (r • c0) r := hx
    have hxscaled : r⁻¹ • x.2 ∈ box c0 1 := inv_smul_mem_box hr hxmem
    have hnorm : ‖r⁻¹ • x.2 - c0‖ ≤ 1 :=
      norm_sub_lower_le_of_mem_box zero_le_one hxscaled
    have hdiff : |h (r⁻¹ • x.2) - h c0| ≤ K * 1 :=
      (hLip _ _).trans (mul_le_mul_of_nonneg_left hnorm hK)
    have hrewrite : h (r⁻¹ • x.2) = h c0 + (h (r⁻¹ • x.2) - h c0) := by ring
    dsimp [wt]
    rw [hrewrite]
    calc
      |h c0 + (h (r⁻¹ • x.2) - h c0)| ≤ |h c0| + |h (r⁻¹ • x.2) - h c0| :=
        abs_add_le _ _
      _ ≤ |h c0| + K := by linarith
  have hbig_abs : Integrable (fun x : Vec d × Vec d => |coord x|)
      (μw.restrict (targetBox cBig r)) := hbig.abs
  have hW_int : Integrable W (μw.restrict (targetBox cBig r)) := by
    refine Integrable.mono' (hbig_abs.const_mul (|h c0| + K)) hW_meas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (measurableSet_targetBox cBig r)] with x hx
    rw [Real.norm_eq_abs, abs_mul]
    have hcoord_abs : |coord x| = |((x.2 - x.1) l)| := rfl
    rw [hcoord_abs]
    exact mul_le_mul_of_nonneg_right (hwt_bound x hx) (abs_nonneg _)
  have hW_part := setIntegral_targetBox_eq_sum_shift_subBox
    (μ := μw) (F := W) (c := cBig) (R := r) (k := M) hr hM hW_int
  have hsum_coord : (∫ x in targetBox cBig r, |coord x| ∂μw) =
      ∑ i : Fin d → Fin M, ∫ x in targetBox (subCenter i) subR, |coord x| ∂μw :=
    setIntegral_targetBox_eq_sum_shift_subBox (μ := μw) (F := fun x => |coord x|)
      (c := cBig) (R := r) (k := M) hr hM hbig_abs
  have hsub_bound : ∀ i : Fin d → Fin M,
      |∫ x in targetBox (subCenter i) subR, W x ∂μw -
          h (c0 + subCubeCorner (1 : ℝ) M i) *
            ∫ x in targetBox (subCenter i) subR, coord x ∂μw| ≤
        (K / (M : ℝ)) * ∫ x in targetBox (subCenter i) subR, |coord x| ∂μw := by
    intro i
    let rep : Vec d := c0 + subCubeCorner (1 : ℝ) M i
    let Wi : Vec d × Vec d → ℝ := fun x => (wt x - h rep) * coord x
    have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
    have hweight_sub : ∀ x ∈ targetBox (subCenter i) subR,
        |wt x - h rep| ≤ K / (M : ℝ) := by
      intro x hx
      have hxmem : x.2 ∈ box (r • c0 + subCubeCorner r M i) (r / (M : ℝ)) := hx
      have hxscaled : r⁻¹ • x.2 ∈ box rep (1 / (M : ℝ)) :=
        inv_smul_mem_shifted_subbox hr hM i hxmem
      have hnorm : ‖r⁻¹ • x.2 - rep‖ ≤ 1 / (M : ℝ) :=
        norm_sub_lower_le_of_mem_box (by positivity) hxscaled
      have hd := (hLip (r⁻¹ • x.2) rep).trans
        (mul_le_mul_of_nonneg_left hnorm hK)
      dsimp [wt, rep]
      calc
        |h (r⁻¹ • x.2) - h (c0 + subCubeCorner (1 : ℝ) M i)| ≤ K * (1 / (M : ℝ)) := hd
        _ = K / (M : ℝ) := by ring
    have hsub_abs : Integrable (fun x : Vec d × Vec d => |coord x|)
        (μw.restrict (targetBox (subCenter i) subR)) := (hsub i).abs
    have hWi_meas : Measurable Wi := ((hwt.sub measurable_const).mul hcoord)
    have hWi_int : Integrable Wi (μw.restrict (targetBox (subCenter i) subR)) := by
      refine Integrable.mono' (hsub_abs.const_mul (K / (M : ℝ)))
        hWi_meas.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem (measurableSet_targetBox (subCenter i) subR)]
        with x hx
      rw [Real.norm_eq_abs, abs_mul]
      have hb := hweight_sub x hx
      exact mul_le_mul_of_nonneg_right hb (abs_nonneg _)
    have hW_sub_int : Integrable W (μw.restrict (targetBox (subCenter i) subR)) := by
      have hsub_le : targetBox (subCenter i) subR ⊆ targetBox cBig r := by
        intro z hz
        have hcenter_eq : subCenter i = cBig + subCubeCorner r M i := by
          dsimp [subCenter, cBig]
        -- use the partition union
        have hz' : z ∈ (⋃ j : Fin d → Fin M,
            targetBox (cBig + subCubeCorner r M j) (r / (M : ℝ))) := by
          refine Set.mem_iUnion.mpr ⟨i, ?_⟩
          simpa [hcenter_eq] using hz
        rwa [targetBox_shift_iUnion_eq (c := cBig) hr hM] at hz'
      exact hW_int.mono_measure (Measure.restrict_mono hsub_le le_rfl)
    have hconst_int : Integrable (fun x : Vec d × Vec d => h rep * coord x)
        (μw.restrict (targetBox (subCenter i) subR)) :=
      (hsub i).const_mul (h rep)
    have hsub_W_eq : (∫ x in targetBox (subCenter i) subR, W x ∂μw) =
        ∫ x in targetBox (subCenter i) subR, Wi x ∂μw +
          h rep * ∫ x in targetBox (subCenter i) subR, coord x ∂μw := by
      have hsplit : W = fun x => Wi x + h rep * coord x := by
        funext x; dsimp [W, Wi]; ring
      rw [hsplit]
      rw [integral_add hWi_int hconst_int, integral_const_mul]
    have hWi_bound_int : (∫ x in targetBox (subCenter i) subR, |Wi x| ∂μw) ≤
        (K / (M : ℝ)) * ∫ x in targetBox (subCenter i) subR, |coord x| ∂μw := by
      have hWi_abs_int : Integrable (fun x => |Wi x|)
          (μw.restrict (targetBox (subCenter i) subR)) := hWi_int.abs
      have hle := integral_mono_ae hWi_abs_int (hsub_abs.const_mul (K / (M : ℝ)))
        (ae_restrict_mem (measurableSet_targetBox (subCenter i) subR) |>.mono fun x hx => by
          dsimp [Wi]
          rw [abs_mul]
          have hb := hweight_sub x hx
          have hcoord_abs : |coord x| = |((x.2 - x.1) l)| := rfl
          rw [hcoord_abs]
          exact mul_le_mul_of_nonneg_right hb (abs_nonneg _))
      calc
        (∫ x in targetBox (subCenter i) subR, |Wi x| ∂μw)
            ≤ ∫ x in targetBox (subCenter i) subR,
                (K / (M : ℝ)) * |coord x| ∂μw := hle
        _ = (K / (M : ℝ)) * ∫ x in targetBox (subCenter i) subR, |coord x| ∂μw :=
          integral_const_mul _ _
    have habs_int := abs_integral_le_integral_abs
      (μ := μw.restrict (targetBox (subCenter i) subR)) (f := Wi)
    have hsub_eq : (∫ x in targetBox (subCenter i) subR, W x ∂μw) -
          h rep * ∫ x in targetBox (subCenter i) subR, coord x ∂μw =
        ∫ x in targetBox (subCenter i) subR, Wi x ∂μw := by
      rw [hsub_W_eq]; ring
    rw [hsub_eq]
    exact habs_int.trans (hWi_bound_int)
  have hsum_bound :
      |∑ i : Fin d → Fin M,
          (∫ x in targetBox (subCenter i) subR, W x ∂μw -
            h (c0 + subCubeCorner (1 : ℝ) M i) *
              ∫ x in targetBox (subCenter i) subR, coord x ∂μw)| ≤
        (K / (M : ℝ)) * ∑ i : Fin d → Fin M,
          ∫ x in targetBox (subCenter i) subR, |coord x| ∂μw := by
    calc
      |∑ i : Fin d → Fin M, _| ≤ ∑ i : Fin d → Fin M,
          |∫ x in targetBox (subCenter i) subR, W x ∂μw -
            h (c0 + subCubeCorner (1 : ℝ) M i) *
              ∫ x in targetBox (subCenter i) subR, coord x ∂μw| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin d → Fin M,
          (K / (M : ℝ)) * ∫ x in targetBox (subCenter i) subR, |coord x| ∂μw :=
        Finset.sum_le_sum fun i _ => hsub_bound i
      _ = (K / (M : ℝ)) * ∑ i : Fin d → Fin M,
          ∫ x in targetBox (subCenter i) subR, |coord x| ∂μw := by
        rw [Finset.mul_sum]
  have hfrozen_eq := frozenWeightedSum_eq_integrals (κ := κ) h l c0 hr hM (e, t)
  have hdiff_eq : weightedBoxAvg κ h l c0 r (e, t) - frozenWeightedSum κ h l c0 r M (e, t)
      = (r ^ d)⁻¹ * ∑ i : Fin d → Fin M,
          (∫ x in targetBox (subCenter i) subR, W x ∂μw -
            h (c0 + subCubeCorner (1 : ℝ) M i) *
              ∫ x in targetBox (subCenter i) subR, coord x ∂μw) := by
    unfold weightedBoxAvg
    rw [hfrozen_eq, hW_part]
    calc
      (r ^ d)⁻¹ * (∑ i : Fin d → Fin M,
          ∫ x in targetBox (cBig + subCubeCorner r M i) (r / (M : ℝ)), W x ∂μw) -
          (r ^ d)⁻¹ * (∑ i : Fin d → Fin M,
            h (c0 + subCubeCorner (1 : ℝ) M i) *
              ∫ x in targetBox (r • c0 + subCubeCorner r M i) (r / (M : ℝ)),
                coord x ∂μw)
          = ∑ i : Fin d → Fin M,
              ((r ^ d)⁻¹ *
                  ∫ x in targetBox (cBig + subCubeCorner r M i) (r / (M : ℝ)), W x ∂μw -
                (r ^ d)⁻¹ *
                  (h (c0 + subCubeCorner (1 : ℝ) M i) *
                    ∫ x in targetBox (r • c0 + subCubeCorner r M i) (r / (M : ℝ)),
                      coord x ∂μw)) := by
            rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      _ = (r ^ d)⁻¹ * ∑ i : Fin d → Fin M,
          (∫ x in targetBox (subCenter i) subR, W x ∂μw -
            h (c0 + subCubeCorner (1 : ℝ) M i) *
              ∫ x in targetBox (subCenter i) subR, coord x ∂μw) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            dsimp [cBig, subCenter, subR]
            ring
  rw [hdiff_eq]
  rw [abs_mul]
  have hVnonneg : 0 ≤ (r ^ d)⁻¹ := inv_nonneg.mpr (pow_nonneg hr.le d)
  rw [abs_of_nonneg hVnonneg]
  calc
    (r ^ d)⁻¹ * |∑ i : Fin d → Fin M, _|
        ≤ (r ^ d)⁻¹ * ((K / (M : ℝ)) *
            ∑ i : Fin d → Fin M,
              ∫ x in targetBox (subCenter i) subR, |coord x| ∂μw) :=
      mul_le_mul_of_nonneg_left hsum_bound hVnonneg
    _ = (K / (M : ℝ)) * ((r ^ d)⁻¹ *
          ∫ x in targetBox (r • c0) r, |coord x| ∂μw) := by
      have hsum_coord' : (∫ x in targetBox (r • c0) r, |coord x| ∂μw) =
          ∑ i : Fin d → Fin M,
            ∫ x in targetBox (subCenter i) subR, |coord x| ∂μw := by
        simpa [cBig, subCenter, subR, μw] using hsum_coord
      rw [hsum_coord']
      ring
    _ = (K / (M : ℝ)) * boxAbsAvg κ l (r • c0) r (e, t) := by
      unfold boxAbsAvg
      rfl

theorem frozenWeightedSum_tendsto {R : ProbabilityMeasure (CellSpace d)}
    {κ : CellRows d} [IsMarkovKernel κ] (u : CommonField R) (hd : 3 ≤ d)
    {p : ℝ} (hp : 1 ≤ p)
    (henergy : Integrable (edgeCost Subtype.val p)
      ((R : Measure (CellSpace d)) ⊗ₘ κ))
    (hsymm : (jumpLaw (R : Measure (CellSpace d)) κ Subtype.val).map Neg.neg =
      jumpLaw (R : Measure (CellSpace d)) κ Subtype.val)
    (l : Fin d) (h : Vec d → ℝ) (c0 : Vec d) (r : ℕ → ℝ)
    (hr : Tendsto r atTop atTop) {M : ℕ} (hM : 0 < M) :
    Tendsto (fun n => ∫ w : CellSpace d × Vec d,
      |frozenWeightedSum κ h l c0 (r n) M w| ^ p ∂(fieldProb R))
      atTop (𝓝 0) := by
  let P := fieldProb R
  let N : Finset (Fin d → Fin M) := Finset.univ
  let rad : ℕ → ℝ := fun n => r n / (M : ℝ)
  let cseq : (Fin d → Fin M) → ℕ → Vec d := fun i n =>
    r n • c0 + subCubeCorner (r n) M i
  let hrep : (Fin d → Fin M) → ℝ := fun i =>
    h (c0 + subCubeCorner (1 : ℝ) M i)
  let Im : (Fin d → Fin M) → ℕ → ℝ := fun i n =>
    ∫ w : CellSpace d × Vec d,
      |boxDrift κ l (cseq i n) (rad n) w| ^ p ∂P
  let Ccoef : ℝ := ((M : ℝ) ^ d)⁻¹
  let Ccoef2 : ℝ := |Ccoef| ^ p * (N.card : ℝ) ^ (p - 1)
  have hp0 : 0 ≤ p := le_trans zero_le_one hp
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hrad : Tendsto rad atTop atTop := by
    dsimp [rad]
    exact Tendsto.atTop_div_const hMpos hr
  have hlim_i : ∀ i : Fin d → Fin M, Tendsto (fun n => Im i n) atTop (𝓝 0) := by
    intro i
    have hb := boxDrift_tendsto (u := u) (κ := κ) hd hp henergy hsymm l
      (cseq i) rad hrad
    simpa [P, fieldProb, Im, cseq, rad] using hb
  have hsum_lim : Tendsto (fun n => Ccoef2 *
      ∑ i ∈ N, |hrep i| ^ p * Im i n) atTop (𝓝 0) := by
    have hsum : Tendsto (fun n => ∑ i ∈ N, |hrep i| ^ p * Im i n)
        atTop (𝓝 0) := by
      have := tendsto_finsetSum N (fun i _hi =>
        (hlim_i i).const_mul (|hrep i| ^ p))
      simpa [mul_zero] using this
    have := hsum.const_mul Ccoef2
    simpa [mul_zero] using this
  have hrad5 : ∀ᶠ n in atTop, 5 ≤ rad n :=
    hrad.eventually (eventually_ge_atTop 5)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum_lim
    (Eventually.of_forall fun n => integral_nonneg fun w =>
      Real.rpow_nonneg (abs_nonneg _) _) ?_
  filter_upwards [hrad5] with n hn
  let fn : (Fin d → Fin M) → CellSpace d × Vec d → ℝ := fun i w =>
    boxDrift κ l (cseq i n) (rad n) w
  have hfn_meas : ∀ i : Fin d → Fin M, AEStronglyMeasurable (fn i) P := by
    intro i
    have h := aeStronglyMeasurable_boxDrift (u := u) (κ := κ) hp henergy l
      (cseq i n) (rad n)
    simpa [P, fieldProb, fn] using h
  have hfn_int : ∀ i : Fin d → Fin M,
      Integrable (fun w : CellSpace d × Vec d => |fn i w| ^ p) P := by
    intro i
    have h := boxDrift_rpow_integrable (u := u) (κ := κ) hp henergy l
      (cseq i n) (rad n) hn
    simpa [P, fieldProb, fn] using h
  have hpt : ∀ w : CellSpace d × Vec d,
      |frozenWeightedSum κ h l c0 (r n) M w| ^ p ≤
        Ccoef2 * ∑ i ∈ N, |hrep i| ^ p * |fn i w| ^ p := by
    intro w
    have hrewrite : frozenWeightedSum κ h l c0 (r n) M w =
        Ccoef * ∑ i ∈ N, hrep i * fn i w := by
      rfl
    rw [hrewrite]
    have h1 : |Ccoef * ∑ i ∈ N, hrep i * fn i w| ^ p =
        |Ccoef| ^ p * |∑ i ∈ N, hrep i * fn i w| ^ p := by
      rw [abs_mul, Real.mul_rpow (z := p) (abs_nonneg _) (abs_nonneg _)]
    rw [h1]
    have h2 := abs_sum_rpow_le_card N (fun i => hrep i * fn i w) hp
    calc
      |Ccoef| ^ p * |∑ i ∈ N, hrep i * fn i w| ^ p
          ≤ |Ccoef| ^ p * ((N.card : ℝ) ^ (p - 1) *
              ∑ i ∈ N, |hrep i * fn i w| ^ p) :=
        mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg (abs_nonneg _) p)
      _ = Ccoef2 * ∑ i ∈ N, |hrep i| ^ p * |fn i w| ^ p := by
        dsimp [Ccoef2]
        rw [← mul_assoc]
        refine congrArg (fun z => (|Ccoef| ^ p * (N.card : ℝ) ^ (p - 1)) * z) ?_
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [abs_mul, Real.mul_rpow (z := p) (abs_nonneg _) (abs_nonneg _)]
  have hRHS_int : Integrable (fun w : CellSpace d × Vec d =>
      Ccoef2 * ∑ i ∈ N, |hrep i| ^ p * |fn i w| ^ p) P := by
    refine Integrable.const_mul ?_ Ccoef2
    exact integrable_finsetSum N fun i _hi => (hfn_int i).const_mul (|hrep i| ^ p)
  have hfrozen_meas : AEStronglyMeasurable (fun w : CellSpace d × Vec d =>
      |frozenWeightedSum κ h l c0 (r n) M w| ^ p) P := by
    have hcont : Continuous (fun y : ℝ => |y| ^ p) :=
      (Real.continuous_rpow_const hp0).comp continuous_abs
    have hsum_meas : AEStronglyMeasurable (fun w : CellSpace d × Vec d =>
        ∑ i ∈ N, hrep i * fn i w) P := by
      exact Finset.aestronglyMeasurable_fun_sum N fun i _hi =>
        (hfn_meas i).const_mul (hrep i)
    have hf : AEStronglyMeasurable (frozenWeightedSum κ h l c0 (r n) M) P := by
      have hEq : (frozenWeightedSum κ h l c0 (r n) M) =
          fun w => Ccoef * ∑ i ∈ N, hrep i * fn i w := by
        funext w
        rfl
      rw [hEq]
      exact hsum_meas.const_mul Ccoef
    exact hcont.comp_aestronglyMeasurable hf
  have hfrozen_int : Integrable (fun w : CellSpace d × Vec d =>
      |frozenWeightedSum κ h l c0 (r n) M w| ^ p) P := by
    refine Integrable.mono' hRHS_int hfrozen_meas ?_
    filter_upwards with w
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    exact hpt w
  have hle := integral_mono_ae hfrozen_int hRHS_int (Eventually.of_forall hpt)
  have hRHS_eval : (∫ w : CellSpace d × Vec d,
      Ccoef2 * ∑ i ∈ N, |hrep i| ^ p * |fn i w| ^ p ∂P) =
      Ccoef2 * ∑ i ∈ N, |hrep i| ^ p * Im i n := by
    rw [integral_const_mul]
    congr 1
    rw [integral_finsetSum N (fun i _hi => (hfn_int i).const_mul (|hrep i| ^ p))]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_const_mul]
  simpa [hRHS_eval] using hle

def rowWeightedBox (κ : CellRows d) (h : Vec d → ℝ) (l : Fin d) (c0 : Vec d)
    (r : ℝ) (i : Grid d) (w : CellSpace d × Vec d) : ℝ :=
  ∫ m : CellEdge d, h (r⁻¹ • site Subtype.val w.2 i m.1) * jump Subtype.val m l *
    (box (r • c0) r).indicator (fun _ : Vec d => (1 : ℝ))
      (site Subtype.val w.2 i m.1) ∂κ (cellShift i w.1)

lemma measurable_rowWeightedBox {κ : CellRows d} [IsMarkovKernel κ]
    (h : Vec d → ℝ) (hh : Continuous h) (l : Fin d) (c0 : Vec d) (r : ℝ)
    (i : Grid d) :
    Measurable (fun w : CellSpace d × Vec d => rowWeightedBox κ h l c0 r i w) := by
  let g : (CellSpace d × Vec d) × CellEdge d → ℝ := fun p =>
    h (r⁻¹ • site Subtype.val p.1.2 i p.2.1) * jump Subtype.val p.2 l *
      (box (r • c0) r).indicator (fun _ : Vec d => (1 : ℝ))
        (site Subtype.val p.1.2 i p.2.1)
  have hg_meas : Measurable g := by
    have hsite : Measurable (fun p : (CellSpace d × Vec d) × CellEdge d =>
        site Subtype.val p.1.2 i p.2.1) := by
      unfold site
      have hbase : Measurable (fun p : (CellSpace d × Vec d) × CellEdge d =>
          embedCell i + p.1.2) := measurable_const.add measurable_fst.snd
      have hk : Measurable (fun p : (CellSpace d × Vec d) × CellEdge d =>
          (p.2.1).val) := measurable_subtype_coe.comp measurable_snd.fst
      exact hbase.add hk
    have hweight : Measurable (fun p : (CellSpace d × Vec d) × CellEdge d =>
        h (r⁻¹ • site Subtype.val p.1.2 i p.2.1)) :=
      hh.measurable.comp (hsite.const_smul r⁻¹)
    have hj : Measurable (fun p : (CellSpace d × Vec d) × CellEdge d =>
        jump Subtype.val p.2 l) :=
      (measurable_jump_coord l).comp measurable_snd
    have hind : Measurable (fun z : Vec d =>
        (box (r • c0) r).indicator (fun _ : Vec d => (1 : ℝ)) z) :=
      measurable_const.indicator (box_measurable _ _)
    exact (hweight.mul hj).mul (hind.comp hsite)
  let η : Kernel (CellSpace d × Vec d) (CellEdge d) :=
    κ.comap (fun w : CellSpace d × Vec d => cellShift i w.1)
      ((continuous_cellShift i).measurable.comp measurable_fst)
  have hsm : StronglyMeasurable (fun w : CellSpace d × Vec d =>
      ∫ m : CellEdge d, g (w, m) ∂η w) :=
    hg_meas.stronglyMeasurable.integral_kernel_prod_right' (κ := η)
  have heq : (fun w : CellSpace d × Vec d => rowWeightedBox κ h l c0 r i w) =
      (fun w : CellSpace d × Vec d => ∫ m : CellEdge d, g (w, m) ∂η w) := by
    funext w
    simp only [rowWeightedBox, g, η, Kernel.comap_apply]
  rw [heq]
  exact hsm.measurable

lemma setIntegral_weighted_row_eq_cut {κ : CellRows d} (h : Vec d → ℝ)
    (hh : Continuous h) (l : Fin d) (c0 : Vec d) (r : ℝ) (i : Grid d)
    {t : Vec d} {e : CellSpace d} :
    (∫ x in targetBox (r • c0) r,
        h (r⁻¹ • x.2) * ((x.2 - x.1) l)
        ∂((κ (cellShift i e)).map (cellPairAt t i))) =
      rowWeightedBox κ h l c0 r i (e, t) := by
  let wt : Vec d × Vec d → ℝ := fun x => h (r⁻¹ • x.2)
  let W : Vec d × Vec d → ℝ := fun x => wt x * ((x.2 - x.1) l)
  have hsmul : Measurable (fun x : Vec d × Vec d => r⁻¹ • x.2) :=
    measurable_snd.const_smul r⁻¹
  have hwt : Measurable wt := hh.measurable.comp hsmul
  have hcoord : Measurable (fun x : Vec d × Vec d => ((x.2 - x.1) l)) :=
    (measurable_pi_apply l).comp (measurable_snd.sub measurable_fst)
  have hW_meas : Measurable W := hwt.mul hcoord
  change (∫ x in targetBox (r • c0) r, W x
      ∂((κ (cellShift i e)).map
        (pairAt (Subtype.val : UnitCell d → Vec d) t i))) =
    rowWeightedBox κ h l c0 r i (e, t)
  rw [setIntegral_map (measurableSet_targetBox (r • c0) r) hW_meas.aestronglyMeasurable
    (measurable_pairAt_subtype t i).aemeasurable]
  have hpre : MeasurableSet ((pairAt (Subtype.val : UnitCell d → Vec d) t i) ⁻¹'
      targetBox (r • c0) r) :=
    (measurableSet_targetBox _ _).preimage (measurable_pairAt_subtype t i)
  rw [← integral_indicator (f := fun m : CellEdge d =>
    W (pairAt (Subtype.val : UnitCell d → Vec d) t i m)) hpre]
  unfold rowWeightedBox
  congr 1
  funext m
  simp only [Set.indicator, Set.mem_preimage, W, wt]
  by_cases hm : pairAt (Subtype.val : UnitCell d → Vec d) t i m ∈ targetBox (r • c0) r
  · have hm' : site Subtype.val t i m.1 ∈ box (r • c0) r := hm
    have hsecond : (pairAt (Subtype.val : UnitCell d → Vec d) t i m).2 =
        site Subtype.val t i m.1 := rfl
    rw [if_pos (show m ∈ (pairAt (Subtype.val : UnitCell d → Vec d) t i) ⁻¹'
      targetBox (r • c0) r from hm), if_pos hm']
    dsimp [W, wt]
    have hcoord_eq' : (pairAt (Subtype.val : UnitCell d → Vec d) t i m).2 l -
        (pairAt (Subtype.val : UnitCell d → Vec d) t i m).1 l =
        jump Subtype.val m l := by
      rw [← Pi.sub_apply]
      exact pairAt_diff_coord t i m l
    rw [hcoord_eq', hsecond]
    ring
  · have hm' : site Subtype.val t i m.1 ∉ box (r • c0) r := hm
    rw [if_neg (show m ∉ (pairAt (Subtype.val : UnitCell d → Vec d) t i) ⁻¹'
      targetBox (r • c0) r from hm), if_neg hm']
    ring

lemma weightedBoxAvg_ae_eq_sum_rows {R : ProbabilityMeasure (CellSpace d)}
    {κ : CellRows d} [IsMarkovKernel κ] (u : CommonField R)
    {p : ℝ} (hp : 1 ≤ p)
    (henergy : Integrable (edgeCost Subtype.val p)
      ((R : Measure (CellSpace d)) ⊗ₘ κ)) (l : Fin d)
    (h : Vec d → ℝ) (hh : Continuous h) {K : ℝ} (hK : 0 ≤ K)
    (hLip : ∀ x y : Vec d, |h x - h y| ≤ K * ‖x - y‖)
    (c0 : Vec d) {r : ℝ} (hr : 0 < r) :
    AEStronglyMeasurable (weightedBoxAvg κ h l c0 r) (fieldProb R) ∧
      (weightedBoxAvg κ h l c0 r) =ᵐ[fieldProb R]
        fun w : CellSpace d × Vec d =>
          (r ^ d)⁻¹ * ∑ i ∈ outerCells (r • c0) r,
            rowWeightedBox κ h l c0 r i w := by
  let P := fieldProb R
  have hphase : ∀ᵐ w : CellSpace d × Vec d ∂P, w.2 ∈ fundamentalCube d :=
    Measure.quasiMeasurePreserving_snd.ae
      (ae_restrict_mem (μ := volume) (measurableSet_fundamentalCube d))
  have hrowsR := ae_integrable_jump_coord_all_shifts (u := u) (κ := κ) hp henergy l
  have hrows : ∀ᵐ w : CellSpace d × Vec d ∂P, ∀ i : Grid d,
      Integrable (fun m : CellEdge d => jump Subtype.val m l)
        (κ (cellShift i w.1)) :=
    Measure.quasiMeasurePreserving_fst.ae hrowsR
  have hmeas_row : ∀ i : Grid d, Measurable (fun w : CellSpace d × Vec d =>
      rowWeightedBox κ h l c0 r i w) :=
    fun i => measurable_rowWeightedBox h hh l c0 r i
  have heq : (weightedBoxAvg κ h l c0 r) =ᵐ[P]
      fun w : CellSpace d × Vec d =>
        (r ^ d)⁻¹ * ∑ i ∈ outerCells (r • c0) r,
          rowWeightedBox κ h l c0 r i w := by
    filter_upwards [hphase, hrows] with w hwphase hwrows
    rcases w with ⟨e, t⟩
    have hmeas_eq : (glued Subtype.val cellShift κ (e, t)).restrict
        (targetBox (r • c0) r) =
        ∑ i ∈ outerCells (r • c0) r,
          ((κ (cellShift i e)).map (cellPairAt t i)).restrict
            (targetBox (r • c0) r) := by
      simpa [Prod.fst, Prod.snd] using
        restrict_glued_eq_sum_outer (κ := κ) (r • c0) r hwphase
    have hwt_bound : ∀ x ∈ targetBox (r • c0) r, |h (r⁻¹ • x.2)| ≤ |h c0| + K := by
      intro x hx
      have hxmem : x.2 ∈ box (r • c0) r := hx
      have hxscaled : r⁻¹ • x.2 ∈ box c0 1 := inv_smul_mem_box hr hxmem
      have hnorm : ‖r⁻¹ • x.2 - c0‖ ≤ 1 :=
        norm_sub_lower_le_of_mem_box zero_le_one hxscaled
      have hdiff : |h (r⁻¹ • x.2) - h c0| ≤ K * 1 :=
        (hLip _ _).trans (mul_le_mul_of_nonneg_left hnorm hK)
      have hrewrite : h (r⁻¹ • x.2) = h c0 + (h (r⁻¹ • x.2) - h c0) := by ring
      rw [hrewrite]
      calc
        |h c0 + (h (r⁻¹ • x.2) - h c0)| ≤ |h c0| + |h (r⁻¹ • x.2) - h c0| :=
          abs_add_le _ _
        _ ≤ |h c0| + K := by linarith
    let W : Vec d × Vec d → ℝ := fun x => h (r⁻¹ • x.2) * ((x.2 - x.1) l)
    have hsmul : Measurable (fun x : Vec d × Vec d => r⁻¹ • x.2) :=
      measurable_snd.const_smul r⁻¹
    have hW_meas : Measurable W :=
      (hh.measurable.comp hsmul).mul
        ((measurable_pi_apply l).comp (measurable_snd.sub measurable_fst))
    have hrow_int : ∀ i ∈ outerCells (r • c0) r,
        Integrable W (((κ (cellShift i e)).map (cellPairAt t i)).restrict
          (targetBox (r • c0) r)) := by
      intro i _hi
      have hcoord_int : Integrable (fun x : Vec d × Vec d => ((x.2 - x.1) l))
          ((κ (cellShift i e)).map (cellPairAt t i)) :=
        integrable_coord_cellPairAt_comp (κ := κ) (e := cellShift i e) (t := t)
          (i := i) (l := l) (hwrows i)
      have hbound_int : Integrable (fun x : Vec d × Vec d =>
          (|h c0| + K) * |((x.2 - x.1) l)|)
          (((κ (cellShift i e)).map (cellPairAt t i)).restrict
            (targetBox (r • c0) r)) :=
        (hcoord_int.abs.const_mul (|h c0| + K)).mono_measure
          Measure.restrict_le_self
      refine Integrable.mono' hbound_int hW_meas.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem (measurableSet_targetBox (r • c0) r)]
        with x hx
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right (hwt_bound x hx) (abs_nonneg _)
    have hint_eq : (∫ x in targetBox (r • c0) r, W x
        ∂(glued Subtype.val cellShift κ (e, t))) =
        ∑ i ∈ outerCells (r • c0) r,
          ∫ x in targetBox (r • c0) r, W x
            ∂((κ (cellShift i e)).map (cellPairAt t i)) := by
      rw [hmeas_eq, integral_finsetSum_measure]
      intro i hi
      exact hrow_int i hi
    unfold weightedBoxAvg
    rw [hint_eq]
    congr 1
    refine Finset.sum_congr rfl fun i _hi => ?_
    exact setIntegral_weighted_row_eq_cut (κ := κ) h hh l c0 r i
  have hmeasRHS : AEStronglyMeasurable (fun w : CellSpace d × Vec d =>
      (r ^ d)⁻¹ * ∑ i ∈ outerCells (r • c0) r,
        rowWeightedBox κ h l c0 r i w) P := by
    have hsum : Measurable (fun w : CellSpace d × Vec d =>
        ∑ i ∈ outerCells (r • c0) r, rowWeightedBox κ h l c0 r i w) :=
      Finset.measurable_sum _ fun i _ => hmeas_row i
    exact (measurable_const.mul hsum).aestronglyMeasurable
  exact ⟨hmeasRHS.congr heq.symm, heq⟩

lemma aestronglyMeasurable_frozenWeightedSum {R : ProbabilityMeasure (CellSpace d)}
    {κ : CellRows d} [IsMarkovKernel κ] (u : CommonField R)
    {p : ℝ} (hp : 1 ≤ p)
    (henergy : Integrable (edgeCost Subtype.val p)
      ((R : Measure (CellSpace d)) ⊗ₘ κ)) (l : Fin d)
    (h : Vec d → ℝ) (c0 : Vec d) (r : ℝ) (M : ℕ) :
    AEStronglyMeasurable (frozenWeightedSum κ h l c0 r M) (fieldProb R) := by
  let P := fieldProb R
  have hmeas : AEStronglyMeasurable (fun w : CellSpace d × Vec d =>
      ∑ i : Fin d → Fin M,
        h (c0 + subCubeCorner (1 : ℝ) M i) *
          boxDrift κ l (r • c0 + subCubeCorner r M i) (r / (M : ℝ)) w) P := by
    exact Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ => by
      have hb := aeStronglyMeasurable_boxDrift (u := u) (κ := κ) hp henergy l
        (r • c0 + subCubeCorner r M i) (r / (M : ℝ))
      exact hb.const_mul (h (c0 + subCubeCorner (1 : ℝ) M i))
  have hEq : (frozenWeightedSum κ h l c0 r M) =
      fun w => (((M : ℝ) ^ d)⁻¹) * ∑ i : Fin d → Fin M,
        h (c0 + subCubeCorner (1 : ℝ) M i) *
          boxDrift κ l (r • c0 + subCubeCorner r M i) (r / (M : ℝ)) w := by
    funext w
    rfl
  rw [hEq]
  exact hmeas.const_mul _

lemma weightedBoxAvg_diff_integral_le {R : ProbabilityMeasure (CellSpace d)}
    {κ : CellRows d} [IsMarkovKernel κ] (u : CommonField R)
    {p : ℝ} (hp : 1 ≤ p)
    (henergy : Integrable (edgeCost Subtype.val p)
      ((R : Measure (CellSpace d)) ⊗ₘ κ)) (l : Fin d)
    (h : Vec d → ℝ) (hh : Continuous h) {K : ℝ} (hK : 0 ≤ K)
    (hLip : ∀ x y : Vec d, |h x - h y| ≤ K * ‖x - y‖)
    (c0 : Vec d) (r : ℕ → ℝ) (hr : Tendsto r atTop atTop)
    {M : ℕ} (hM : 0 < M) :
    ∀ᶠ n in atTop,
      Integrable (fun w : CellSpace d × Vec d =>
        |weightedBoxAvg κ h l c0 (r n) w - frozenWeightedSum κ h l c0 (r n) M w| ^ p)
          (fieldProb R) ∧
      (∫ w : CellSpace d × Vec d,
        |weightedBoxAvg κ h l c0 (r n) w - frozenWeightedSum κ h l c0 (r n) M w| ^ p
        ∂(fieldProb R)) ≤
        ((K / (M : ℝ)) ^ p) *
          ((((4 : ℝ) ^ d) ^ p) *
            ∫ x, edgeCost Subtype.val p x
              ∂((R : Measure (CellSpace d)) ⊗ₘ κ)) := by
  let P := fieldProb R
  let Cabs : ℝ := (((4 : ℝ) ^ d) ^ p) *
    ∫ x, edgeCost Subtype.val p x ∂((R : Measure (CellSpace d)) ⊗ₘ κ)
  have hp0 : 0 ≤ p := le_trans zero_le_one hp
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hα : 0 ≤ K / (M : ℝ) := div_nonneg hK hMpos.le
  have hCabs_nonneg : 0 ≤ Cabs := by
    dsimp [Cabs]
    exact mul_nonneg (Real.rpow_nonneg (pow_nonneg (by positivity) d) p)
      (integral_nonneg fun x => edgeCost_nonneg _ p x)
  have hr1 : ∀ᶠ n in atTop, 1 ≤ r n := hr.eventually (eventually_ge_atTop 1)
  filter_upwards [hr1] with n hn
  have hrpos : 0 < r n := by linarith
  have herr := weightedBoxAvg_error_le (R := R) (κ := κ) (u := u) hp henergy l
    h hh hK hLip c0 hrpos hM
  have huniform := boxAbsAvg_integrable_and_integral_le (R := R) (κ := κ) (u := u)
    hp henergy l (r n • c0) hn
  have hwmeas := (weightedBoxAvg_ae_eq_sum_rows (R := R) (κ := κ) (u := u) hp
    henergy l h hh hK hLip c0 hrpos).1
  have hfmeas := aestronglyMeasurable_frozenWeightedSum (R := R) (κ := κ) (u := u)
    hp henergy l h c0 (r n) M
  have hdiff_meas : AEStronglyMeasurable (fun w : CellSpace d × Vec d =>
      |weightedBoxAvg κ h l c0 (r n) w - frozenWeightedSum κ h l c0 (r n) M w| ^ p) P :=
    ((Real.continuous_rpow_const hp0).comp continuous_abs).comp_aestronglyMeasurable
      (hwmeas.sub hfmeas)
  have hright_int : Integrable (fun w : CellSpace d × Vec d =>
      ((K / (M : ℝ)) ^ p) * |boxAbsAvg κ l (r n • c0) (r n) w| ^ p) P :=
    huniform.1.const_mul _
  have hpoint : ∀ᵐ w : CellSpace d × Vec d ∂P,
      |weightedBoxAvg κ h l c0 (r n) w - frozenWeightedSum κ h l c0 (r n) M w| ^ p ≤
        ((K / (M : ℝ)) ^ p) * |boxAbsAvg κ l (r n • c0) (r n) w| ^ p := by
    filter_upwards [herr] with w hw
    have hboxnonneg := boxAbsAvg_nonneg (κ := κ) l (r n • c0) (r n) hrpos.le w
    have habs : |boxAbsAvg κ l (r n • c0) (r n) w| = boxAbsAvg κ l (r n • c0) (r n) w :=
      abs_of_nonneg hboxnonneg
    have hpow := Real.rpow_le_rpow (abs_nonneg _) hw hp0
    calc
      |weightedBoxAvg κ h l c0 (r n) w - frozenWeightedSum κ h l c0 (r n) M w| ^ p
          ≤ ((K / (M : ℝ)) * boxAbsAvg κ l (r n • c0) (r n) w) ^ p := hpow
      _ = (K / (M : ℝ)) ^ p * (boxAbsAvg κ l (r n • c0) (r n) w) ^ p :=
        Real.mul_rpow hα hboxnonneg
      _ = ((K / (M : ℝ)) ^ p) * |boxAbsAvg κ l (r n • c0) (r n) w| ^ p := by
        rw [habs]
  have hdiff_int : Integrable (fun w : CellSpace d × Vec d =>
      |weightedBoxAvg κ h l c0 (r n) w - frozenWeightedSum κ h l c0 (r n) M w| ^ p) P := by
    refine Integrable.mono' hright_int hdiff_meas ?_
    filter_upwards [hpoint] with w hw
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    exact hw
  have hle := integral_mono_ae hdiff_int hright_int hpoint
  have hright_eval : (∫ w : CellSpace d × Vec d,
      ((K / (M : ℝ)) ^ p) * |boxAbsAvg κ l (r n • c0) (r n) w| ^ p ∂P) =
      ((K / (M : ℝ)) ^ p) *
        ∫ w : CellSpace d × Vec d, |boxAbsAvg κ l (r n • c0) (r n) w| ^ p ∂P :=
    integral_const_mul _ _
  have hle2 : (∫ w : CellSpace d × Vec d,
      ((K / (M : ℝ)) ^ p) * |boxAbsAvg κ l (r n • c0) (r n) w| ^ p ∂P) ≤
      ((K / (M : ℝ)) ^ p) * Cabs := by
    rw [hright_eval]
    exact mul_le_mul_of_nonneg_left huniform.2 (Real.rpow_nonneg hα p)
  have hbound : (∫ w : CellSpace d × Vec d,
      |weightedBoxAvg κ h l c0 (r n) w - frozenWeightedSum κ h l c0 (r n) M w| ^ p ∂P) ≤
      ((K / (M : ℝ)) ^ p) * Cabs := by
    calc
      (∫ w : CellSpace d × Vec d,
        |weightedBoxAvg κ h l c0 (r n) w - frozenWeightedSum κ h l c0 (r n) M w| ^ p ∂P)
          ≤ ∫ w : CellSpace d × Vec d,
            ((K / (M : ℝ)) ^ p) * |boxAbsAvg κ l (r n • c0) (r n) w| ^ p ∂P := hle
      _ ≤ ((K / (M : ℝ)) ^ p) * Cabs := hle2
  exact ⟨hdiff_int, hbound⟩

lemma integrable_frozenWeightedSum_rpow {R : ProbabilityMeasure (CellSpace d)}
    {κ : CellRows d} [IsMarkovKernel κ] (u : CommonField R)
    {p : ℝ} (hp : 1 ≤ p)
    (henergy : Integrable (edgeCost Subtype.val p)
      ((R : Measure (CellSpace d)) ⊗ₘ κ)) (l : Fin d)
    (h : Vec d → ℝ) (c0 : Vec d) (r : ℝ) (M : ℕ)
    (hrad : 5 ≤ r / (M : ℝ)) :
    Integrable (fun w : CellSpace d × Vec d =>
      |frozenWeightedSum κ h l c0 r M w| ^ p) (fieldProb R) := by
  let P := fieldProb R
  let N : Finset (Fin d → Fin M) := Finset.univ
  let hrep : (Fin d → Fin M) → ℝ := fun i =>
    h (c0 + subCubeCorner (1 : ℝ) M i)
  let fn : (Fin d → Fin M) → CellSpace d × Vec d → ℝ := fun i w =>
    boxDrift κ l (r • c0 + subCubeCorner r M i) (r / (M : ℝ)) w
  let Ccoef : ℝ := ((M : ℝ) ^ d)⁻¹
  let Ccoef2 : ℝ := |Ccoef| ^ p * (N.card : ℝ) ^ (p - 1)
  have hp0 : 0 ≤ p := le_trans zero_le_one hp
  have hfn_meas : ∀ i : Fin d → Fin M, AEStronglyMeasurable (fn i) P := by
    intro i
    have h := aeStronglyMeasurable_boxDrift (u := u) (κ := κ) hp henergy l
      (r • c0 + subCubeCorner r M i) (r / (M : ℝ))
    simpa [P, fieldProb, fn] using h
  have hfn_int : ∀ i : Fin d → Fin M,
      Integrable (fun w : CellSpace d × Vec d => |fn i w| ^ p) P := by
    intro i
    have h := boxDrift_rpow_integrable (u := u) (κ := κ) hp henergy l
      (r • c0 + subCubeCorner r M i) (r / (M : ℝ)) hrad
    simpa [P, fieldProb, fn] using h
  have hpt : ∀ w : CellSpace d × Vec d,
      |frozenWeightedSum κ h l c0 r M w| ^ p ≤
        Ccoef2 * ∑ i ∈ N, |hrep i| ^ p * |fn i w| ^ p := by
    intro w
    have hrewrite : frozenWeightedSum κ h l c0 r M w =
        Ccoef * ∑ i ∈ N, hrep i * fn i w := by
      dsimp [frozenWeightedSum, hrep, fn]
    rw [hrewrite]
    have h1 : |Ccoef * ∑ i ∈ N, hrep i * fn i w| ^ p =
        |Ccoef| ^ p * |∑ i ∈ N, hrep i * fn i w| ^ p := by
      rw [abs_mul, Real.mul_rpow (z := p) (abs_nonneg _) (abs_nonneg _)]
    rw [h1]
    have h2 := abs_sum_rpow_le_card N (fun i => hrep i * fn i w) hp
    calc
      |Ccoef| ^ p * |∑ i ∈ N, hrep i * fn i w| ^ p
          ≤ |Ccoef| ^ p * ((N.card : ℝ) ^ (p - 1) *
              ∑ i ∈ N, |hrep i * fn i w| ^ p) :=
        mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg (abs_nonneg _) p)
      _ = Ccoef2 * ∑ i ∈ N, |hrep i| ^ p * |fn i w| ^ p := by
        dsimp [Ccoef2]
        rw [← mul_assoc]
        refine congrArg (fun z => (|Ccoef| ^ p * (N.card : ℝ) ^ (p - 1)) * z) ?_
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [abs_mul, Real.mul_rpow (z := p) (abs_nonneg _) (abs_nonneg _)]
  have hRHS_int : Integrable (fun w : CellSpace d × Vec d =>
      Ccoef2 * ∑ i ∈ N, |hrep i| ^ p * |fn i w| ^ p) P := by
    refine Integrable.const_mul ?_ Ccoef2
    exact integrable_finsetSum N fun i _hi => (hfn_int i).const_mul (|hrep i| ^ p)
  have hfrozen_meas : AEStronglyMeasurable (fun w : CellSpace d × Vec d =>
      |frozenWeightedSum κ h l c0 r M w| ^ p) P := by
    have hcont : Continuous (fun y : ℝ => |y| ^ p) :=
      (Real.continuous_rpow_const hp0).comp continuous_abs
    have hsum_meas : AEStronglyMeasurable (fun w : CellSpace d × Vec d =>
        ∑ i ∈ N, hrep i * fn i w) P := by
      exact Finset.aestronglyMeasurable_fun_sum N fun i _hi =>
        (hfn_meas i).const_mul (hrep i)
    have hf : AEStronglyMeasurable (frozenWeightedSum κ h l c0 r M) P := by
      have hEq : (frozenWeightedSum κ h l c0 r M) =
          fun w => Ccoef * ∑ i ∈ N, hrep i * fn i w := by
        funext w
        dsimp [frozenWeightedSum, hrep, fn]
      rw [hEq]
      exact hsum_meas.const_mul Ccoef
    exact hcont.comp_aestronglyMeasurable hf
  refine Integrable.mono' hRHS_int hfrozen_meas ?_
  filter_upwards with w
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
  exact hpt w

theorem weightedBoxAvg_tendsto {R : ProbabilityMeasure (CellSpace d)}
    {κ : CellRows d} [IsMarkovKernel κ] (u : CommonField R) (hd : 3 ≤ d)
    {p : ℝ} (hp : 1 ≤ p)
    (henergy : Integrable (edgeCost Subtype.val p)
      ((R : Measure (CellSpace d)) ⊗ₘ κ))
    (hsymm : (jumpLaw (R : Measure (CellSpace d)) κ Subtype.val).map Neg.neg =
      jumpLaw (R : Measure (CellSpace d)) κ Subtype.val)
    (l : Fin d) (h : Vec d → ℝ) (hh : Continuous h) {K : ℝ} (hK : 0 ≤ K)
    (hLip : ∀ x y : Vec d, |h x - h y| ≤ K * ‖x - y‖)
    (c0 : Vec d) (r : ℕ → ℝ) (hr : Tendsto r atTop atTop) :
    Tendsto (fun n => ∫ w : CellSpace d × Vec d,
      |weightedBoxAvg κ h l c0 (r n) w| ^ p ∂(fieldProb R))
      atTop (𝓝 0) := by
  let P := fieldProb R
  let Cp : ℝ := (2 : ℝ) ^ (p - 1)
  let Cabs : ℝ := (((4 : ℝ) ^ d) ^ p) *
    ∫ x, edgeCost Subtype.val p x ∂((R : Measure (CellSpace d)) ⊗ₘ κ)
  have hp0 : 0 ≤ p := le_trans zero_le_one hp
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hCp_pos : 0 < Cp := by
    dsimp [Cp]
    exact Real.rpow_pos_of_pos (by norm_num) _
  have hCabs_nonneg : 0 ≤ Cabs := by
    dsimp [Cabs]
    exact mul_nonneg (Real.rpow_nonneg (pow_nonneg (by positivity) d) p)
      (integral_nonneg fun x => edgeCost_nonneg _ p x)
  have hbase_zero : Tendsto (fun M : ℕ => K / (M : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hpowlim : Tendsto (fun M : ℕ => (K / (M : ℝ)) ^ p) atTop (𝓝 0) := by
    have hcont : Continuous (fun x : ℝ => x ^ p) := Real.continuous_rpow_const hp0
    have h := (hcont.tendsto (0 : ℝ)).comp hbase_zero
    simpa [Function.comp_def, Real.zero_rpow hp_pos.ne'] using h
  have hbound_lim : Tendsto (fun M : ℕ =>
      Cp * (((K / (M : ℝ)) ^ p) * Cabs)) atTop (𝓝 0) := by
    have h := (hpowlim.mul_const Cabs).const_mul Cp
    simpa [mul_zero] using h
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hMev : ∀ᶠ M : ℕ in atTop,
      Cp * (((K / (M : ℝ)) ^ p) * Cabs) < ε / 2 :=
    hbound_lim.eventually (Iio_mem_nhds (half_pos hε))
  have hMev2 : ∀ᶠ M : ℕ in atTop, 1 ≤ M := eventually_ge_atTop 1
  obtain ⟨M, hMbound, hMge⟩ := (hMev.and hMev2).exists
  have hM : 0 < M := by omega
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hF := frozenWeightedSum_tendsto (u := u) (κ := κ) hd hp henergy hsymm l
    h c0 r hr hM
  have hFev : ∀ᶠ n in atTop,
      Cp * (∫ w : CellSpace d × Vec d,
        |frozenWeightedSum κ h l c0 (r n) M w| ^ p ∂P) < ε / 2 := by
    have hδ : 0 < ε / (2 * Cp) := by positivity
    have hev := hF.eventually (Iio_mem_nhds hδ)
    filter_upwards [hev] with n hn
    have hEq : Cp * (ε / (2 * Cp)) = ε / 2 := by
      field_simp [hCp_pos.ne']
    exact (mul_lt_mul_of_pos_left hn hCp_pos).trans_eq hEq
  have hDiffEv : ∀ᶠ n in atTop,
      Integrable (fun w : CellSpace d × Vec d =>
        |weightedBoxAvg κ h l c0 (r n) w - frozenWeightedSum κ h l c0 (r n) M w| ^ p)
          P ∧
      (∫ w : CellSpace d × Vec d,
        |weightedBoxAvg κ h l c0 (r n) w - frozenWeightedSum κ h l c0 (r n) M w| ^ p
        ∂P) ≤ ((K / (M : ℝ)) ^ p) * Cabs :=
    weightedBoxAvg_diff_integral_le (R := R) (κ := κ) (u := u) hp
      henergy l h hh hK hLip c0 r hr hM
  have hDev : ∀ᶠ n in atTop,
      Cp * (∫ w : CellSpace d × Vec d,
        |weightedBoxAvg κ h l c0 (r n) w - frozenWeightedSum κ h l c0 (r n) M w| ^ p
        ∂P) < ε / 2 := by
    filter_upwards [hDiffEv] with n hn
    have h1 : Cp * (∫ w : CellSpace d × Vec d,
        |weightedBoxAvg κ h l c0 (r n) w - frozenWeightedSum κ h l c0 (r n) M w| ^ p
        ∂P) ≤ Cp * (((K / (M : ℝ)) ^ p) * Cabs) :=
      mul_le_mul_of_nonneg_left hn.2 hCp_pos.le
    exact h1.trans_lt hMbound
  have hr5M : ∀ᶠ n in atTop, 5 * (M : ℝ) ≤ r n :=
    hr.eventually (eventually_ge_atTop (5 * (M : ℝ)))
  filter_upwards [hFev, hDiffEv, hr5M] with n hFn hDhn hrn
  have hrpos : 0 < r n := by
    have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hMge
    nlinarith
  have hrad5 : 5 ≤ r n / (M : ℝ) := by
    rw [le_div_iff₀ hMpos]
    exact hrn
  let A : ℝ := ∫ w : CellSpace d × Vec d,
    |weightedBoxAvg κ h l c0 (r n) w| ^ p ∂P
  let F : ℝ := ∫ w : CellSpace d × Vec d,
    |frozenWeightedSum κ h l c0 (r n) M w| ^ p ∂P
  let D : ℝ := ∫ w : CellSpace d × Vec d,
    |weightedBoxAvg κ h l c0 (r n) w - frozenWeightedSum κ h l c0 (r n) M w| ^ p ∂P
  have hwmeas := (weightedBoxAvg_ae_eq_sum_rows (R := R) (κ := κ) (u := u) hp
    henergy l h hh hK hLip c0 hrpos).1
  have hfmeas := aestronglyMeasurable_frozenWeightedSum (R := R) (κ := κ) (u := u)
    hp henergy l h c0 (r n) M
  have hdmeas : AEStronglyMeasurable (fun w : CellSpace d × Vec d =>
      |weightedBoxAvg κ h l c0 (r n) w - frozenWeightedSum κ h l c0 (r n) M w| ^ p) P :=
    ((Real.continuous_rpow_const hp0).comp continuous_abs).comp_aestronglyMeasurable
      (hwmeas.sub hfmeas)
  have hw_p_meas : AEStronglyMeasurable (fun w : CellSpace d × Vec d =>
      |weightedBoxAvg κ h l c0 (r n) w| ^ p) P :=
    ((Real.continuous_rpow_const hp0).comp continuous_abs).comp_aestronglyMeasurable hwmeas
  have hf_int := integrable_frozenWeightedSum_rpow (R := R) (κ := κ) (u := u) hp
    henergy l h c0 (r n) M hrad5
  have hd_int : Integrable (fun w : CellSpace d × Vec d =>
      |weightedBoxAvg κ h l c0 (r n) w - frozenWeightedSum κ h l c0 (r n) M w| ^ p) P :=
    hDhn.1
  have hRHS_int : Integrable (fun w : CellSpace d × Vec d =>
      Cp * (|frozenWeightedSum κ h l c0 (r n) M w| ^ p +
        |weightedBoxAvg κ h l c0 (r n) w - frozenWeightedSum κ h l c0 (r n) M w| ^ p)) P := by
    refine Integrable.const_mul ?_ Cp
    exact hf_int.add hd_int
  have hpt : ∀ w : CellSpace d × Vec d,
      |weightedBoxAvg κ h l c0 (r n) w| ^ p ≤
        Cp * (|frozenWeightedSum κ h l c0 (r n) M w| ^ p +
          |weightedBoxAvg κ h l c0 (r n) w - frozenWeightedSum κ h l c0 (r n) M w| ^ p) := by
    intro w
    have hsplit : weightedBoxAvg κ h l c0 (r n) w =
        frozenWeightedSum κ h l c0 (r n) M w +
          (weightedBoxAvg κ h l c0 (r n) w - frozenWeightedSum κ h l c0 (r n) M w) := by
      ring
    rw [hsplit]
    simpa [Cp] using abs_add_rpow_le hp
      (frozenWeightedSum κ h l c0 (r n) M w)
      (weightedBoxAvg κ h l c0 (r n) w - frozenWeightedSum κ h l c0 (r n) M w)
  have hw_int : Integrable (fun w : CellSpace d × Vec d =>
      |weightedBoxAvg κ h l c0 (r n) w| ^ p) P := by
    refine Integrable.mono' hRHS_int hw_p_meas ?_
    filter_upwards with w
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    exact hpt w
  have hle := integral_mono_ae hw_int hRHS_int (Eventually.of_forall hpt)
  have hA_le : A ≤ Cp * (F + D) := by
    have hval : (∫ w : CellSpace d × Vec d,
        Cp * (|frozenWeightedSum κ h l c0 (r n) M w| ^ p +
          |weightedBoxAvg κ h l c0 (r n) w - frozenWeightedSum κ h l c0 (r n) M w| ^ p) ∂P)
        = Cp * (F + D) := by
      rw [integral_const_mul, integral_add hf_int hd_int]
    simpa [A, hval] using hle
  have hF_lt : Cp * F < ε / 2 := by
    simpa [F] using hFn
  have hD_lt : Cp * D < ε / 2 := by
    have h1 : Cp * D ≤ Cp * (((K / (M : ℝ)) ^ p) * Cabs) := by
      dsimp [D]
      exact mul_le_mul_of_nonneg_left hDhn.2 hCp_pos.le
    exact h1.trans_lt hMbound
  have hA_lt : A < ε := by
    have h1 : A ≤ Cp * F + Cp * D := by
      calc
        A ≤ Cp * (F + D) := hA_le
        _ = Cp * F + Cp * D := by ring
    linarith
  have hA_nonneg : 0 ≤ A := by
    dsimp [A]
    exact integral_nonneg fun w => Real.rpow_nonneg (abs_nonneg _) _
  rw [Real.dist_eq, sub_zero]
  change |A| < ε
  rw [abs_of_nonneg hA_nonneg]
  exact hA_lt

def taylorRemainder (η : Vec d → ℝ) (L : ℝ) (z : Vec d × Vec d) : ℝ :=
  edgeCutoffDifference η L z -
    fderiv ℝ η (L⁻¹ • z.2) (L⁻¹ • (z.1 - z.2))

lemma measurable_taylorRemainder {η : Vec d → ℝ} (hη : ContDiff ℝ ∞ η) (L : ℝ) :
    Measurable (taylorRemainder η L) := by
  have hcont : Continuous (taylorRemainder η L) := by
    unfold taylorRemainder edgeCutoffDifference
    have hηc : Continuous η := hη.continuous
    have hDcont : Continuous (fderiv ℝ η) := hη.continuous_fderiv (by simp)
    have harg : Continuous (fun z : Vec d × Vec d => L⁻¹ • z.2) :=
      continuous_snd.const_smul L⁻¹
    have hvec : Continuous (fun z : Vec d × Vec d => L⁻¹ • (z.1 - z.2)) := by
      have : Continuous (fun z : Vec d × Vec d => z.1 - z.2) :=
        continuous_fst.sub continuous_snd
      exact this.const_smul L⁻¹
    have hderiv : Continuous (fun z : Vec d × Vec d =>
        fderiv ℝ η (L⁻¹ • z.2) (L⁻¹ • (z.1 - z.2))) :=
      (hDcont.comp harg).clm_apply hvec
    have h1 : Continuous (fun z : Vec d × Vec d => η (L⁻¹ • z.1)) :=
      hηc.comp (continuous_fst.const_smul L⁻¹)
    have h2 : Continuous (fun z : Vec d × Vec d => η (L⁻¹ • z.2)) :=
      hηc.comp harg
    exact (h1.sub h2).sub hderiv
  exact hcont.measurable

lemma abs_taylorRemainder_le {η : Vec d → ℝ} (hη : ContDiff ℝ ∞ η)
    (hc : HasCompactSupport η) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ L z, 0 < L →
      |taylorRemainder η L z| ≤ C * ‖L⁻¹ • (z.1 - z.2)‖ ^ 2 := by
  obtain ⟨C, hCnonneg, hC⟩ := taylor_second_bound_of_contDiff_compact hη hc
  refine ⟨C, hCnonneg, fun L z hL => ?_⟩
  have hsum : L⁻¹ • z.2 + L⁻¹ • (z.1 - z.2) = L⁻¹ • z.1 := by
    rw [← smul_add]
    congr 1
    abel
  unfold taylorRemainder
  have h := hC (L⁻¹ • z.2) (L⁻¹ • (z.1 - z.2))
  rw [hsum] at h
  simpa [edgeCutoffDifference] using h

lemma abs_scaled_taylorRemainder_le {η : Vec d → ℝ} (hη : ContDiff ℝ ∞ η)
    (hc : HasCompactSupport η) (h0 : ∀ x, 0 ≤ η x) (h1 : ∀ x, η x ≤ 1) :
    ∃ C1 C2 : ℝ, 0 ≤ C1 ∧ 0 ≤ C2 ∧
      (∀ x : Vec d, ‖fderiv ℝ η x‖ ≤ C1) ∧
      (∀ L z, 0 < L →
        |L * taylorRemainder η L z| ≤
          min (C2 * ‖z.1 - z.2‖ ^ 2 / L)
            (2 * L + C1 * ‖z.1 - z.2‖)) := by
  obtain ⟨D1, hD1nonneg, hD1⟩ := exists_fderiv_bound_of_contDiff_compact hη hc
  obtain ⟨C2, hC2nonneg, hC2⟩ := taylor_second_bound_of_contDiff_compact hη hc
  refine ⟨D1, C2, hD1nonneg, hC2nonneg, hD1, fun L z hL => ?_⟩
  have hlinv_nonneg : 0 ≤ L⁻¹ := inv_nonneg.mpr hL.le
  have hnorm : ‖L⁻¹ • (z.1 - z.2)‖ = L⁻¹ * ‖z.1 - z.2‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hlinv_nonneg]
  have hsum : L⁻¹ • z.2 + L⁻¹ • (z.1 - z.2) = L⁻¹ • z.1 := by
    rw [← smul_add]
    congr 1
    abel
  have hA : |L * taylorRemainder η L z| ≤
      C2 * ‖z.1 - z.2‖ ^ 2 / L := by
    have ht := hC2 (L⁻¹ • z.2) (L⁻¹ • (z.1 - z.2))
    rw [hsum] at ht
    have hR : |taylorRemainder η L z| ≤
        C2 * (L⁻¹ * ‖z.1 - z.2‖) ^ 2 := by
      simp only [taylorRemainder, edgeCutoffDifference]
      simpa [hnorm] using ht
    calc
      |L * taylorRemainder η L z| = L * |taylorRemainder η L z| := by
        rw [abs_mul, abs_of_pos hL]
      _ ≤ L * (C2 * (L⁻¹ * ‖z.1 - z.2‖) ^ 2) :=
        mul_le_mul_of_nonneg_left hR hL.le
      _ = C2 * ‖z.1 - z.2‖ ^ 2 / L := by
        field_simp [hL.ne']
  have hB : |L * taylorRemainder η L z| ≤ 2 * L + D1 * ‖z.1 - z.2‖ := by
    have hcut : |edgeCutoffDifference η L z| ≤ 1 := abs_edgeCutoffDifference_le_one h0 h1 L z
    have hfirst : |L * fderiv ℝ η (L⁻¹ • z.2) (L⁻¹ • (z.1 - z.2))| ≤
        D1 * ‖z.1 - z.2‖ := by
      have hop := (fderiv ℝ η (L⁻¹ • z.2)).le_opNorm (L⁻¹ • (z.1 - z.2))
      have hDnorm := hD1 (L⁻¹ • z.2)
      have hstep : |L * fderiv ℝ η (L⁻¹ • z.2) (L⁻¹ • (z.1 - z.2))| =
          L * |fderiv ℝ η (L⁻¹ • z.2) (L⁻¹ • (z.1 - z.2))| := by
        rw [abs_mul, abs_of_pos hL]
      rw [hstep]
      have habs1 : |fderiv ℝ η (L⁻¹ • z.2) (L⁻¹ • (z.1 - z.2))| ≤
          D1 * ‖L⁻¹ • (z.1 - z.2)‖ := by
        calc
          |fderiv ℝ η (L⁻¹ • z.2) (L⁻¹ • (z.1 - z.2))|
              = ‖fderiv ℝ η (L⁻¹ • z.2) (L⁻¹ • (z.1 - z.2))‖ := rfl
          _ ≤ ‖fderiv ℝ η (L⁻¹ • z.2)‖ * ‖L⁻¹ • (z.1 - z.2)‖ := hop
          _ ≤ D1 * ‖L⁻¹ • (z.1 - z.2)‖ :=
            mul_le_mul_of_nonneg_right hDnorm (norm_nonneg _)
      calc
        L * |fderiv ℝ η (L⁻¹ • z.2) (L⁻¹ • (z.1 - z.2))|
            ≤ L * (D1 * ‖L⁻¹ • (z.1 - z.2)‖) :=
          mul_le_mul_of_nonneg_left habs1 hL.le
        _ = D1 * (L * (L⁻¹ * ‖z.1 - z.2‖)) := by rw [hnorm]; ring
        _ = D1 * ‖z.1 - z.2‖ := by
          field_simp [hL.ne']
    have hrewrite : L * taylorRemainder η L z =
        L * edgeCutoffDifference η L z -
          L * fderiv ℝ η (L⁻¹ • z.2) (L⁻¹ • (z.1 - z.2)) := by
      unfold taylorRemainder; ring
    rw [hrewrite]
    calc
      |L * edgeCutoffDifference η L z -
          L * fderiv ℝ η (L⁻¹ • z.2) (L⁻¹ • (z.1 - z.2))|
          ≤ |L * edgeCutoffDifference η L z| +
            |L * fderiv ℝ η (L⁻¹ • z.2) (L⁻¹ • (z.1 - z.2))| := abs_sub _ _
      _ ≤ L + D1 * ‖z.1 - z.2‖ := by
        have hc1 : |L * edgeCutoffDifference η L z| ≤ L := by
          rw [abs_mul, abs_of_pos hL]
          exact mul_le_of_le_one_right hL.le hcut
        linarith
      _ ≤ 2 * L + D1 * ‖z.1 - z.2‖ := by linarith
  exact le_min hA hB

lemma integrable_norm_rpow_jumpLaw {R : ProbabilityMeasure (CellSpace d)}
    {κ : CellRows d} [IsMarkovKernel κ] {p : ℝ} (hp : 1 ≤ p)
    (henergy : Integrable (edgeCost Subtype.val p)
      ((R : Measure (CellSpace d)) ⊗ₘ κ)) :
    Integrable (fun z : Vec d => ‖z‖ ^ p)
      (jumpLaw (R : Measure (CellSpace d)) κ Subtype.val) := by
  let μ := (R : Measure (CellSpace d)) ⊗ₘ κ
  have hp0 : 0 ≤ p := le_trans zero_le_one hp
  have hj : Measurable (fun x : CellSpace d × CellEdge d =>
      jump Subtype.val x.2) :=
    (measurable_jump (a := (Subtype.val : UnitCell d → Vec d))
      measurable_subtype_coe).comp measurable_snd
  have hcont : Continuous (fun z : Vec d => ‖z‖ ^ p) :=
    (Real.continuous_rpow_const hp0).comp continuous_norm
  have hcomp : Integrable (fun x : CellSpace d × CellEdge d =>
      ‖jump Subtype.val x.2‖ ^ p) μ := by
    refine Integrable.mono' henergy (hcont.measurable.comp hj).aestronglyMeasurable ?_
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    exact Real.rpow_le_rpow (norm_nonneg _) (norm_le_euclideanNorm _) hp0
  have := (integrable_map_measure hcont.measurable.aestronglyMeasurable hj.aemeasurable).mpr hcomp
  simpa [jumpLaw, Function.comp_def, μ] using this

lemma normalized_setIntegral_abs_rpow_le {μ : Measure (Vec d × Vec d)}
    {S : Set (Vec d × Vec d)} {R : ℝ} (hR : 0 < R)
    (hmass : μ.real S = R ^ d) {f : Vec d × Vec d → ℝ} {p : ℝ} (hp : 1 ≤ p)
    (hf : Integrable f (μ.restrict S))
    (hfp : Integrable (fun x => |f x| ^ p) (μ.restrict S)) :
    |(R ^ d)⁻¹ * ∫ x in S, f x ∂μ| ^ p ≤
      (R ^ d)⁻¹ * ∫ x in S, |f x| ^ p ∂μ := by
  let c : ℝ≥0∞ := ENNReal.ofReal (R ^ d)
  have hpowpos : 0 < R ^ d := pow_pos hR d
  have hcpos : 0 < c := ENNReal.ofReal_pos.mpr hpowpos
  have hc_pos : c ≠ 0 := hcpos.ne'
  have hc_top : c ≠ (⊤ : ℝ≥0∞) := ENNReal.ofReal_ne_top
  have hSfin : μ S ≠ (⊤ : ℝ≥0∞) := by
    intro htop
    have hreal : μ.real S = 0 := by simp [measureReal_def, htop]
    linarith
  have hmassE : μ S = c := by
    dsimp [c]
    rw [← hmass]
    exact (MeasureTheory.ofReal_measureReal hSfin).symm
  let ν : Measure (Vec d × Vec d) := c⁻¹ • (μ.restrict S)
  have hprob : IsProbabilityMeasure ν := by
    constructor
    dsimp only [ν]
    rw [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ, hmassE]
    exact ENNReal.inv_mul_cancel hc_pos hc_top
  have hcinv_top : c⁻¹ ≠ (⊤ : ℝ≥0∞) := by
    rw [ENNReal.inv_ne_top]
    exact hc_pos
  have hfν : Integrable f ν := hf.smul_measure hcinv_top
  have hfpν : Integrable (fun x => |f x| ^ p) ν := hfp.smul_measure hcinv_top
  have hcont : ContinuousOn (fun x : ℝ => |x| ^ p) Set.univ :=
    ((Real.continuous_rpow_const (le_trans zero_le_one hp)).comp continuous_abs).continuousOn
  have hJ := (convexOn_abs_rpow hp).map_integral_le hcont isClosed_univ
    (Eventually.of_forall fun _ => Set.mem_univ _) hfν hfpν
  have hval : (∫ x, f x ∂ν) = (R ^ d)⁻¹ * ∫ x in S, f x ∂μ := by
    dsimp [ν]
    rw [integral_smul_measure]
    have hcval : c⁻¹.toReal = (R ^ d)⁻¹ := by
      dsimp [c]
      rw [ENNReal.toReal_inv, ENNReal.toReal_ofReal (pow_nonneg hR.le d)]
    rw [hcval, smul_eq_mul]
  have hvalp : (∫ x, |f x| ^ p ∂ν) = (R ^ d)⁻¹ * ∫ x in S, |f x| ^ p ∂μ := by
    dsimp [ν]
    rw [integral_smul_measure]
    have hcval : c⁻¹.toReal = (R ^ d)⁻¹ := by
      dsimp [c]
      rw [ENNReal.toReal_inv, ENNReal.toReal_ofReal (pow_nonneg hR.le d)]
    rw [hcval, smul_eq_mul]
  simpa [hval, hvalp] using hJ

lemma clm_apply_eq_sum_single (L : Vec d →L[ℝ] ℝ) (v : Vec d) :
    L v = ∑ l : Fin d, v l * L (Pi.single l (1 : ℝ)) := by
  have hv : v = ∑ l : Fin d, v l • (Pi.single l (1 : ℝ) : Vec d) := by
    ext j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
    rw [Finset.sum_eq_single j]
    · simp
    · intro l _ hl; simp [Ne.symm hl]
    · intro hj; exact (hj (Finset.mem_univ j)).elim
  calc
    L v = L (∑ l : Fin d, v l • (Pi.single l (1 : ℝ) : Vec d)) := congrArg L hv
    _ = ∑ l : Fin d, L (v l • (Pi.single l (1 : ℝ) : Vec d)) := map_sum L _ _
    _ = ∑ l : Fin d, v l * L (Pi.single l (1 : ℝ)) := by
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [map_smul, smul_eq_mul]

def firstOrderScaled (η : Vec d → ℝ) (L : ℝ) (z : Vec d × Vec d) : ℝ :=
  fderiv ℝ η (L⁻¹ • z.2) (z.1 - z.2)

def firstOrderContribution (κ : CellRows d) (η : Vec d → ℝ) (c : Vec d)
    (a L : ℝ) (w : CellSpace d × Vec d) : ℝ :=
  (((L / a) ^ d)⁻¹) *
    ∫ z in targetBox (L • c) (L / a), firstOrderScaled η L z
      ∂(glued Subtype.val cellShift κ w)

def remainderContribution (κ : CellRows d) (η : Vec d → ℝ) (c : Vec d)
    (a L : ℝ) (w : CellSpace d × Vec d) : ℝ :=
  (L * (((L / a) ^ d)⁻¹)) *
    ∫ z in targetBox (L • c) (L / a), taylorRemainder η L z
      ∂(glued Subtype.val cellShift κ w)

def scaledCoordDeriv (η : Vec d → ℝ) (a : ℝ) (l : Fin d) : Vec d → ℝ :=
  fun x => fderiv ℝ η (a⁻¹ • x) (Pi.single l (1 : ℝ))

lemma firstOrderScaled_eq_sum (η : Vec d → ℝ) (L : ℝ) (z : Vec d × Vec d) :
    firstOrderScaled η L z =
      - ∑ l : Fin d,
          fderiv ℝ η (L⁻¹ • z.2) (Pi.single l (1 : ℝ)) * ((z.2 - z.1) l) := by
  unfold firstOrderScaled
  have hv : z.1 - z.2 = - (z.2 - z.1) := by abel
  rw [hv, map_neg, clm_apply_eq_sum_single]
  congr 1
  refine Finset.sum_congr rfl fun l _ => ?_
  ring

lemma scaledCoordDeriv_continuous {η : Vec d → ℝ} (hη : ContDiff ℝ ∞ η)
    (a : ℝ) (l : Fin d) : Continuous (scaledCoordDeriv η a l) := by
  have hD : Continuous (fderiv ℝ η) := hη.continuous_fderiv (by simp)
  have harg : Continuous (fun x : Vec d => a⁻¹ • x) := continuous_id.const_smul a⁻¹
  have heval : Continuous (fun x : Vec d => fderiv ℝ η (a⁻¹ • x)) := hD.comp harg
  exact heval.clm_apply continuous_const

lemma scaledCoordDeriv_lipschitz {η : Vec d → ℝ} (hη : ContDiff ℝ ∞ η)
    (hc : HasCompactSupport η) (a : ℝ) (l : Fin d) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x y : Vec d,
      |scaledCoordDeriv η a l x - scaledCoordDeriv η a l y| ≤ K * ‖x - y‖ := by
  obtain ⟨D, hDnonneg, hDlip⟩ := fderiv_lipschitz_of_contDiff_compact hη hc
  let e : Vec d := Pi.single l (1 : ℝ)
  refine ⟨D * ‖e‖ * |a⁻¹|, by positivity, fun x y => ?_⟩
  have hdiff : fderiv ℝ η (a⁻¹ • x) - fderiv ℝ η (a⁻¹ • y) =
      fderiv ℝ η (a⁻¹ • x) - fderiv ℝ η (a⁻¹ • y) := rfl
  have hval : scaledCoordDeriv η a l x - scaledCoordDeriv η a l y =
      (fderiv ℝ η (a⁻¹ • x) - fderiv ℝ η (a⁻¹ • y)) e := by
    dsimp [scaledCoordDeriv, e]
    simp
  rw [hval]
  have hop := (fderiv ℝ η (a⁻¹ • x) - fderiv ℝ η (a⁻¹ • y)).le_opNorm e
  have hlip := hDlip (a⁻¹ • y) (a⁻¹ • x)
  have hnorm : ‖a⁻¹ • x - a⁻¹ • y‖ = |a⁻¹| * ‖x - y‖ := by
    rw [← smul_sub, norm_smul, Real.norm_eq_abs]
  have hnonneg : 0 ≤ ‖e‖ := norm_nonneg _
  have hstep : ‖(fderiv ℝ η (a⁻¹ • x) - fderiv ℝ η (a⁻¹ • y)) e‖ ≤
      (D * ‖e‖) * (|a⁻¹| * ‖x - y‖) := by
    calc
      ‖(fderiv ℝ η (a⁻¹ • x) - fderiv ℝ η (a⁻¹ • y)) e‖
          ≤ ‖fderiv ℝ η (a⁻¹ • x) - fderiv ℝ η (a⁻¹ • y)‖ * ‖e‖ := hop
      _ ≤ (D * ‖a⁻¹ • x - a⁻¹ • y‖) * ‖e‖ :=
        mul_le_mul_of_nonneg_right hlip hnonneg
      _ = (D * ‖e‖) * (|a⁻¹| * ‖x - y‖) := by rw [hnorm]; ring
  calc
    |((fderiv ℝ η (a⁻¹ • x) - fderiv ℝ η (a⁻¹ • y)) e)|
        = ‖(fderiv ℝ η (a⁻¹ • x) - fderiv ℝ η (a⁻¹ • y)) e‖ :=
          (Real.norm_eq_abs _).symm
    _ ≤ (D * ‖e‖) * (|a⁻¹| * ‖x - y‖) := hstep
    _ = (D * ‖e‖ * |a⁻¹|) * ‖x - y‖ := by ring

lemma firstOrderContribution_ae_eq_sum {R : ProbabilityMeasure (CellSpace d)}
    {κ : CellRows d} [IsMarkovKernel κ] (u : CommonField R)
    {p : ℝ} (hp : 1 ≤ p)
    (henergy : Integrable (edgeCost Subtype.val p)
      ((R : Measure (CellSpace d)) ⊗ₘ κ))
    (η : Vec d → ℝ) (hη : ContDiff ℝ ∞ η) (hc : HasCompactSupport η)
    (c : Vec d) {a L : ℝ} (ha : 0 < a) (hL : 0 < L) :
    (firstOrderContribution κ η c a L) =ᵐ[fieldProb R]
      fun w : CellSpace d × Vec d =>
        - ∑ l : Fin d,
          weightedBoxAvg κ (scaledCoordDeriv η a l) l (a • c) (L / a) w := by
  let P := fieldProb R
  let r : ℝ := L / a
  have hrpos : 0 < r := div_pos hL ha
  let S : Set (Vec d × Vec d) := targetBox (L • c) r
  have hSmeas : MeasurableSet S := measurableSet_targetBox _ _
  obtain ⟨D1, hD1nonneg, hD1⟩ := exists_fderiv_bound_of_contDiff_compact hη hc
  have hall : ∀ᵐ w : CellSpace d × Vec d ∂P, ∀ l : Fin d,
      Integrable (fun z : Vec d × Vec d => ((z.2 - z.1) l))
        ((glued Subtype.val cellShift κ w).restrict S) := by
    refine ae_all_iff.mpr fun l => ?_
    exact boxDrift_restrict_integrable_ae (u := u) (R := R) (κ := κ) hp henergy l (L • c) r
  have hbox_center : r • (a • c) = L • c := by
    dsimp [r]
    rw [smul_smul, div_mul_cancel₀ L ha.ne']
  filter_upwards [hall] with w hwcoord
  let μw := (glued Subtype.val cellShift κ w).restrict S
  let e : Fin d → Vec d := fun l => Pi.single l (1 : ℝ)
  have hweight_bound : ∀ l : Fin d, ∀ x : Vec d,
      |scaledCoordDeriv η a l x| ≤ D1 * ‖e l‖ := by
    intro l x
    have hop := (fderiv ℝ η (a⁻¹ • x)).le_opNorm (e l)
    have hDnorm := hD1 (a⁻¹ • x)
    calc
      |scaledCoordDeriv η a l x|
          = ‖fderiv ℝ η (a⁻¹ • x) (e l)‖ := rfl
      _ ≤ ‖fderiv ℝ η (a⁻¹ • x)‖ * ‖e l‖ := hop
      _ ≤ D1 * ‖e l‖ := mul_le_mul_of_nonneg_right hDnorm (norm_nonneg _)
  have hterm_int : ∀ l : Fin d,
      Integrable (fun z : Vec d × Vec d =>
        scaledCoordDeriv η a l (r⁻¹ • z.2) * ((z.2 - z.1) l)) μw := by
    intro l
    let hmeas_l : Measurable (fun z : Vec d × Vec d =>
        scaledCoordDeriv η a l (r⁻¹ • z.2) * ((z.2 - z.1) l)) := by
      have hc0 : Continuous (scaledCoordDeriv η a l) :=
        scaledCoordDeriv_continuous hη a l
      have hsmul : Measurable (fun z : Vec d × Vec d => r⁻¹ • z.2) :=
        measurable_snd.const_smul r⁻¹
      exact ((hc0.measurable.comp hsmul).mul
        ((measurable_pi_apply l).comp (measurable_snd.sub measurable_fst)))
    have hbound_int : Integrable (fun z : Vec d × Vec d =>
        (D1 * ‖e l‖) * |((z.2 - z.1) l)|) μw :=
      (hwcoord l).abs.const_mul (D1 * ‖e l‖)
    refine Integrable.mono' hbound_int hmeas_l.aestronglyMeasurable ?_
    filter_upwards with z
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right (hweight_bound l (r⁻¹ • z.2)) (abs_nonneg _)
  have hfun : (firstOrderScaled η L) =ᵐ[μw]
      fun z : Vec d × Vec d =>
        - ∑ l : Fin d,
          scaledCoordDeriv η a l (r⁻¹ • z.2) * ((z.2 - z.1) l) := by
    filter_upwards with z
    rw [firstOrderScaled_eq_sum]
    congr 1
    refine Finset.sum_congr rfl fun l _ => ?_
    have hscalar : a⁻¹ • (r⁻¹ • z.2) = L⁻¹ • z.2 := by
      dsimp [r]
      rw [smul_smul, ← mul_inv]
      congr 1
      field_simp [ha.ne']
    have hfun_l : fderiv ℝ η (L⁻¹ • z.2) (e l) =
        scaledCoordDeriv η a l (r⁻¹ • z.2) := by
      unfold scaledCoordDeriv e
      rw [← hscalar]
    rw [hfun_l]
  have hint_eq : (∫ z in S, firstOrderScaled η L z ∂(glued Subtype.val cellShift κ w)) =
      - ∑ l : Fin d,
        ∫ z in S, scaledCoordDeriv η a l (r⁻¹ • z.2) * ((z.2 - z.1) l) ∂μw := by
    have h1 : (∫ z in S, firstOrderScaled η L z ∂(glued Subtype.val cellShift κ w))
        = ∫ z, firstOrderScaled η L z ∂μw := rfl
    rw [h1]
    rw [integral_congr_ae hfun, integral_neg,
      integral_finsetSum Finset.univ (fun l _ => hterm_int l)]
    congr 1
    refine Finset.sum_congr rfl fun l _ => ?_
    have hrestrict : μw.restrict S = μw := by
      dsimp [μw]
      rw [Measure.restrict_restrict hSmeas]
      simp
    rw [hrestrict]
  dsimp [firstOrderContribution]
  change (r ^ d)⁻¹ * (∫ z in S, firstOrderScaled η L z
      ∂(glued Subtype.val cellShift κ w)) = _
  rw [hint_eq, mul_neg, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun l _ => ?_
  unfold weightedBoxAvg
  have hbox : targetBox (r • (a • c)) r = S := by
    dsimp [S]
    rw [hbox_center]
  rw [hbox]
  have hleft : (∫ z in S,
        scaledCoordDeriv η a l (r⁻¹ • z.2) * ((z.2 - z.1) l) ∂μw) =
      ∫ z in S,
        scaledCoordDeriv η a l ((L / a)⁻¹ • z.2) * ((z.2 - z.1) l)
          ∂(glued Subtype.val cellShift κ w) := by
    dsimp [μw, r]
    rw [Measure.restrict_restrict hSmeas]
    simp
  rw [hleft]

lemma weightedBoxAvg_rpow_integrable {R : ProbabilityMeasure (CellSpace d)}
    {κ : CellRows d} [IsMarkovKernel κ] (u : CommonField R)
    {p : ℝ} (hp : 1 ≤ p)
    (henergy : Integrable (edgeCost Subtype.val p)
      ((R : Measure (CellSpace d)) ⊗ₘ κ)) (l : Fin d)
    (h : Vec d → ℝ) (hh : Continuous h) {K : ℝ} (hK : 0 ≤ K)
    (hLip : ∀ x y : Vec d, |h x - h y| ≤ K * ‖x - y‖)
    (c0 : Vec d) (r : ℝ) (hr : 5 ≤ r) :
    Integrable (fun w : CellSpace d × Vec d =>
      |weightedBoxAvg κ h l c0 r w| ^ p) (fieldProb R) := by
  let P := fieldProb R
  have hp0 : 0 ≤ p := le_trans zero_le_one hp
  have hrpos : 0 < r := by linarith
  have hr1 : 1 ≤ r := by linarith
  have herr := weightedBoxAvg_error_le (R := R) (κ := κ) (u := u) hp henergy l
    h hh hK hLip c0 hrpos (M := 1) (by norm_num)
  have hfrozen_int := integrable_frozenWeightedSum_rpow (R := R) (κ := κ) (u := u)
    hp henergy l h c0 r 1 (by simpa using hr)
  have hbox_int := boxAbsAvg_integrable_and_integral_le (R := R) (κ := κ) (u := u)
    hp henergy l (r • c0) hr1
  have hwmeas := (weightedBoxAvg_ae_eq_sum_rows (R := R) (κ := κ) (u := u) hp
    henergy l h hh hK hLip c0 hrpos).1
  have hfmeas := aestronglyMeasurable_frozenWeightedSum (R := R) (κ := κ) (u := u)
    hp henergy l h c0 r 1
  have hdiff_meas : AEStronglyMeasurable (fun w : CellSpace d × Vec d =>
      |weightedBoxAvg κ h l c0 r w - frozenWeightedSum κ h l c0 r 1 w| ^ p) P :=
    ((Real.continuous_rpow_const hp0).comp continuous_abs).comp_aestronglyMeasurable
      (hwmeas.sub hfmeas)
  have hdiff_point : ∀ᵐ w : CellSpace d × Vec d ∂P,
      |weightedBoxAvg κ h l c0 r w - frozenWeightedSum κ h l c0 r 1 w| ^ p ≤
        (K ^ p) * |boxAbsAvg κ l (r • c0) r w| ^ p := by
    filter_upwards [herr] with w hw
    have hboxnonneg := boxAbsAvg_nonneg (κ := κ) l (r • c0) r hrpos.le w
    have hpow := Real.rpow_le_rpow (abs_nonneg _) hw hp0
    calc
      |weightedBoxAvg κ h l c0 r w - frozenWeightedSum κ h l c0 r 1 w| ^ p
          ≤ (K * boxAbsAvg κ l (r • c0) r w) ^ p := by simpa using hpow
      _ = K ^ p * (boxAbsAvg κ l (r • c0) r w) ^ p :=
        Real.mul_rpow hK hboxnonneg
      _ = K ^ p * |boxAbsAvg κ l (r • c0) r w| ^ p := by
        rw [abs_of_nonneg hboxnonneg]
  have hright_int : Integrable (fun w : CellSpace d × Vec d =>
      K ^ p * |boxAbsAvg κ l (r • c0) r w| ^ p) P :=
    hbox_int.1.const_mul (K ^ p)
  have hdiff_int : Integrable (fun w : CellSpace d × Vec d =>
      |weightedBoxAvg κ h l c0 r w - frozenWeightedSum κ h l c0 r 1 w| ^ p) P := by
    refine Integrable.mono' hright_int hdiff_meas ?_
    filter_upwards [hdiff_point] with w hw
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    exact hw
  have hsum_int : Integrable (fun w : CellSpace d × Vec d =>
      (2 : ℝ) ^ (p - 1) *
        (|frozenWeightedSum κ h l c0 r 1 w| ^ p +
          |weightedBoxAvg κ h l c0 r w - frozenWeightedSum κ h l c0 r 1 w| ^ p)) P :=
    (hfrozen_int.add hdiff_int).const_mul _
  have hw_p_meas : AEStronglyMeasurable (fun w : CellSpace d × Vec d =>
      |weightedBoxAvg κ h l c0 r w| ^ p) P :=
    ((Real.continuous_rpow_const hp0).comp continuous_abs).comp_aestronglyMeasurable hwmeas
  refine Integrable.mono' hsum_int hw_p_meas ?_
  filter_upwards with w
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
  have hsplit : weightedBoxAvg κ h l c0 r w =
      frozenWeightedSum κ h l c0 r 1 w +
        (weightedBoxAvg κ h l c0 r w - frozenWeightedSum κ h l c0 r 1 w) := by ring
  conv_lhs => rw [hsplit]
  exact abs_add_rpow_le hp _ _

theorem firstOrderContribution_tendsto {R : ProbabilityMeasure (CellSpace d)}
    {κ : CellRows d} [IsMarkovKernel κ] (u : CommonField R) (hd : 3 ≤ d)
    {p : ℝ} (hp : 1 ≤ p)
    (henergy : Integrable (edgeCost Subtype.val p)
      ((R : Measure (CellSpace d)) ⊗ₘ κ))
    (hsymm : (jumpLaw (R : Measure (CellSpace d)) κ Subtype.val).map Neg.neg =
      jumpLaw (R : Measure (CellSpace d)) κ Subtype.val)
    (η : Vec d → ℝ) (hη : ContDiff ℝ ∞ η) (hc : HasCompactSupport η)
    (c : Vec d) {a : ℝ} (ha : 0 < a) (Lseq : ℕ → ℝ)
    (hL : Tendsto Lseq atTop atTop) :
    Tendsto (fun n => ∫ w : CellSpace d × Vec d,
      |firstOrderContribution κ η c a (Lseq n) w| ^ p ∂(fieldProb R))
      atTop (𝓝 0) := by
  let P := fieldProb R
  let r : ℕ → ℝ := fun n => Lseq n / a
  have hr : Tendsto r atTop atTop := by
    dsimp [r]
    exact Tendsto.atTop_div_const ha hL
  have hp0 : 0 ≤ p := le_trans zero_le_one hp
  let Csum : ℝ := ((Finset.univ : Finset (Fin d)).card : ℝ) ^ (p - 1)
  have hCsum_nonneg : 0 ≤ Csum := Real.rpow_nonneg (Nat.cast_nonneg _) _
  let W : (Fin d) → ℕ → CellSpace d × Vec d → ℝ := fun l n w =>
    weightedBoxAvg κ (scaledCoordDeriv η a l) l (a • c) (r n) w
  have hW_cont : ∀ l : Fin d, Continuous (scaledCoordDeriv η a l) :=
    fun l => scaledCoordDeriv_continuous hη a l
  have hW_lip : ∀ l : Fin d, ∃ K : ℝ, 0 ≤ K ∧ ∀ x y : Vec d,
      |scaledCoordDeriv η a l x - scaledCoordDeriv η a l y| ≤ K * ‖x - y‖ :=
    fun l => scaledCoordDeriv_lipschitz hη hc a l
  have hlim_l : ∀ l : Fin d, Tendsto (fun n => ∫ w : CellSpace d × Vec d,
      |W l n w| ^ p ∂P) atTop (𝓝 0) := by
    intro l
    obtain ⟨K, hK, hLip⟩ := hW_lip l
    exact weightedBoxAvg_tendsto (u := u) (κ := κ) hd hp henergy hsymm l
      (scaledCoordDeriv η a l) (hW_cont l) hK hLip (a • c) r hr
  have hsum_lim : Tendsto (fun n => Csum * ∑ l : Fin d,
      ∫ w : CellSpace d × Vec d, |W l n w| ^ p ∂P) atTop (𝓝 0) := by
    have hsum : Tendsto (fun n => ∑ l : Fin d,
        ∫ w : CellSpace d × Vec d, |W l n w| ^ p ∂P) atTop (𝓝 0) := by
      have := tendsto_finsetSum Finset.univ (fun l _ => hlim_l l)
      simpa using this
    have := hsum.const_mul Csum
    simpa [mul_zero] using this
  have hLpos_ev : ∀ᶠ n in atTop, 0 < Lseq n :=
    hL.eventually (eventually_gt_atTop 0)
  have hr5_ev : ∀ᶠ n in atTop, 5 ≤ r n :=
    hr.eventually (eventually_ge_atTop 5)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum_lim
    (Eventually.of_forall fun n => integral_nonneg fun w =>
      Real.rpow_nonneg (abs_nonneg _) _) ?_
  filter_upwards [hLpos_ev, hr5_ev] with n hLn hrn5
  have hrnpos : 0 < r n := by linarith
  have hrn1 : 1 ≤ r n := by linarith
  have heq := firstOrderContribution_ae_eq_sum (R := R) (κ := κ) (u := u) hp
    henergy η hη hc c ha hLn
  -- rewrite bounds using the a.e. equality
  have hW_int : ∀ l : Fin d,
      Integrable (fun w : CellSpace d × Vec d => |W l n w| ^ p) P := by
    intro l
    obtain ⟨K, hK, hLip⟩ := hW_lip l
    exact weightedBoxAvg_rpow_integrable (R := R) (κ := κ) (u := u) hp henergy l
      (scaledCoordDeriv η a l) (hW_cont l) hK hLip (a • c) (r n) hrn5
  have hW_meas : ∀ l : Fin d, AEStronglyMeasurable (fun w : CellSpace d × Vec d =>
      |W l n w| ^ p) P := by
    intro l
    obtain ⟨K, hK, hLip⟩ := hW_lip l
    have hw := (weightedBoxAvg_ae_eq_sum_rows (R := R) (κ := κ) (u := u) hp
      henergy l (scaledCoordDeriv η a l) (hW_cont l) hK hLip (a • c) hrnpos).1
    exact ((Real.continuous_rpow_const hp0).comp continuous_abs).comp_aestronglyMeasurable hw
  have hW_AEm : ∀ l : Fin d, AEStronglyMeasurable (fun w : CellSpace d × Vec d => W l n w) P := by
    intro l
    obtain ⟨K, hK, hLip⟩ := hW_lip l
    exact (weightedBoxAvg_ae_eq_sum_rows (R := R) (κ := κ) (u := u) hp
      henergy l (scaledCoordDeriv η a l) (hW_cont l) hK hLip (a • c) hrnpos).1
  have hsumW_meas : AEStronglyMeasurable (fun w : CellSpace d × Vec d =>
      ∑ l : Fin d, W l n w) P :=
    Finset.aestronglyMeasurable_fun_sum Finset.univ fun l _ => hW_AEm l
  have hfirst_raw_meas : AEStronglyMeasurable
      (firstOrderContribution κ η c a (Lseq n)) P :=
    (hsumW_meas.neg).congr heq.symm
  have hfirst_meas : AEStronglyMeasurable (fun w : CellSpace d × Vec d =>
      |firstOrderContribution κ η c a (Lseq n) w| ^ p) P :=
    ((Real.continuous_rpow_const hp0).comp continuous_abs).comp_aestronglyMeasurable
      hfirst_raw_meas
  have hpt : ∀ᵐ w : CellSpace d × Vec d ∂P,
      |firstOrderContribution κ η c a (Lseq n) w| ^ p ≤
        Csum * ∑ l : Fin d, |W l n w| ^ p := by
    filter_upwards [heq] with w hw
    rw [hw, abs_neg]
    simpa [Csum] using abs_sum_rpow_le_card (Finset.univ : Finset (Fin d)) (fun l => W l n w) hp
  have hRHS_int : Integrable (fun w : CellSpace d × Vec d =>
      Csum * ∑ l : Fin d, |W l n w| ^ p) P := by
    refine Integrable.const_mul ?_ Csum
    exact integrable_finsetSum Finset.univ (fun l _ => hW_int l)
  have hfirst_int : Integrable (fun w : CellSpace d × Vec d =>
      |firstOrderContribution κ η c a (Lseq n) w| ^ p) P := by
    refine Integrable.mono' hRHS_int hfirst_meas ?_
    filter_upwards [hpt] with w hw
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    exact hw
  have hle := integral_mono_ae hfirst_int hRHS_int hpt
  have hRHS_eval : (∫ w : CellSpace d × Vec d,
      Csum * ∑ l : Fin d, |W l n w| ^ p ∂P) =
      Csum * ∑ l : Fin d,
        ∫ w : CellSpace d × Vec d, |W l n w| ^ p ∂P := by
    rw [integral_const_mul]
    congr 1
    rw [integral_finsetSum Finset.univ (fun l _ => hW_int l)]
  simpa [hRHS_eval] using hle

lemma volume_preimage_targetBox (c : Vec d) (r : ℝ) (z : Vec d) :
    volume ((fun x : Vec d => (x, x + z)) ⁻¹' targetBox c r) =
      volume (box (0 : Vec d) r) := by
  have hpre : (fun x : Vec d => (x, x + z)) ⁻¹' targetBox c r =
      (fun x : Vec d => x + z) ⁻¹' box c r := rfl
  rw [hpre, measure_preimage_add_right]
  rw [box_volume c r, box_volume 0 r]

lemma ae_glued_snd_eq_volume {R : ProbabilityMeasure (CellSpace d)}
    {κ : CellRows d} [IsMarkovKernel κ]
    (hbal : RowBalance (R : Measure (CellSpace d)) cellShift
      (cellUniform d) (cellKernel d) κ) :
    ∀ᵐ w : CellSpace d × Vec d ∂(fieldProb R),
      (glued Subtype.val cellShift κ w).snd = volume := by
  let P := fieldProb R
  have hrowsR : ∀ᵐ e ∂(R : Measure (CellSpace d)),
      ∀ i : Grid d, (κ (cellShift i e)).fst = cellUniform d :=
    hbal.mono fun e he i => (he i).1
  have hrows : ∀ᵐ w : CellSpace d × Vec d ∂P,
      ∀ i : Grid d, (κ (cellShift i w.1)).fst = cellUniform d :=
    Measure.quasiMeasurePreserving_fst.ae hrowsR
  filter_upwards [hrows] with w hw
  rcases w with ⟨e, t⟩
  exact glued_snd (a := (Subtype.val : UnitCell d → Vec d))
    (u := cellUniform d) (τ := cellShift) (κ := κ)
    measurable_subtype_coe (cellUniform_map d) (fun i => hw i) t

lemma targetBox_mass_real_of_snd_eq_volume {π : Measure (Vec d × Vec d)}
    (hsnd : π.snd = volume) {c : Vec d} {r : ℝ} (hr : 0 ≤ r) :
    π.real (targetBox c r) = r ^ d := by
  have hπ : π (targetBox c r) = volume (box c r) := by
    change π (Prod.snd ⁻¹' box c r) = volume (box c r)
    have hmap : π.snd (box c r) = π (Prod.snd ⁻¹' box c r) := by
      rw [Measure.snd, Measure.map_apply measurable_snd (box_measurable c r)]
    rw [← hmap, hsnd]
  rw [measureReal_def, hπ, ← measureReal_def, box_real_volume c hr]

lemma ae_integrable_edgeCutoffDifference {R : ProbabilityMeasure (CellSpace d)}
    {κ : CellRows d} [IsMarkovKernel κ] {η : Vec d → ℝ} (hη : Continuous η)
    (h0 : ∀ x, 0 ≤ η x) (h1 : ∀ x, η x ≤ 1) (c : Vec d) (a L : ℝ) :
    ∀ᵐ w : CellSpace d × Vec d ∂(fieldProb R),
      Integrable (edgeCutoffDifference η L)
        ((glued Subtype.val cellShift κ w).restrict
          (targetBox (L • c) (L / a))) := by
  let P := fieldProb R
  have hphase : ∀ᵐ w : CellSpace d × Vec d ∂P, w.2 ∈ fundamentalCube d :=
    Measure.quasiMeasurePreserving_snd.ae
      (ae_restrict_mem (μ := volume) (measurableSet_fundamentalCube d))
  filter_upwards [hphase] with w hwphase
  rcases w with ⟨e, t⟩
  let S := targetBox (L • c) (L / a)
  have hSmeas : MeasurableSet S := measurableSet_targetBox _ _
  have hbase := measurable_edgeCutoffDifference hη L
  have hbd : ∀ z, |edgeCutoffDifference η L z| ≤ 1 :=
    fun z => abs_edgeCutoffDifference_le_one h0 h1 L z
  have hrow_int : ∀ i ∈ outerCells (L • c) (L / a),
      Integrable (edgeCutoffDifference η L)
        (((κ (cellShift i e)).map (cellPairAt t i)).restrict S) := by
    intro i _hi
    have hprob : IsProbabilityMeasure ((κ (cellShift i e)).map (cellPairAt t i)) :=
      SharpTorus.isProbabilityMeasure_map (measurable_pairAt_subtype t i).aemeasurable
    have hfin : IsFiniteMeasure ((κ (cellShift i e)).map (cellPairAt t i)) :=
      ⟨by rw [hprob.measure_univ]; simp⟩
    have hfinRestr : IsFiniteMeasure
        (((κ (cellShift i e)).map (cellPairAt t i)).restrict S) := by
      constructor
      rw [Measure.restrict_apply_univ]
      exact measure_lt_top (μ := ((κ (cellShift i e)).map (cellPairAt t i)))
        (s := S)
    exact int_bdd_real (f := edgeCutoffDifference η L)
      (μ := ((κ (cellShift i e)).map (cellPairAt t i)).restrict S) hbase hbd
  have hmeas_eq : (glued Subtype.val cellShift κ (e, t)).restrict S =
      ∑ i ∈ outerCells (L • c) (L / a),
        ((κ (cellShift i e)).map (cellPairAt t i)).restrict S := by
    simpa [S, Prod.fst, Prod.snd] using
      restrict_glued_eq_sum_outer (κ := κ) (L • c) (L / a) hwphase
  rw [hmeas_eq]
  exact integrable_finsetSum_measure.mpr hrow_int

lemma ae_integrable_firstOrderScaled {R : ProbabilityMeasure (CellSpace d)}
    {κ : CellRows d} [IsMarkovKernel κ] (u : CommonField R)
    {p : ℝ} (hp : 1 ≤ p)
    (henergy : Integrable (edgeCost Subtype.val p)
      ((R : Measure (CellSpace d)) ⊗ₘ κ))
    (η : Vec d → ℝ) (hη : ContDiff ℝ ∞ η) (hc : HasCompactSupport η)
    (c : Vec d) {a L : ℝ} (_ha : 0 < a) (_hL : 0 < L) :
    ∀ᵐ w : CellSpace d × Vec d ∂(fieldProb R),
      Integrable (firstOrderScaled η L)
        ((glued Subtype.val cellShift κ w).restrict
          (targetBox (L • c) (L / a))) := by
  let P := fieldProb R
  let S := targetBox (L • c) (L / a)
  have hall : ∀ᵐ w : CellSpace d × Vec d ∂P, ∀ l : Fin d,
      Integrable (fun z : Vec d × Vec d => ((z.2 - z.1) l))
        ((glued Subtype.val cellShift κ w).restrict S) := by
    refine ae_all_iff.mpr fun l => ?_
    exact boxDrift_restrict_integrable_ae (u := u) (R := R) (κ := κ) hp henergy l
      (L • c) (L / a)
  obtain ⟨D1, hD1nonneg, hD1⟩ := exists_fderiv_bound_of_contDiff_compact hη hc
  filter_upwards [hall] with w hwcoord
  let μw := (glued Subtype.val cellShift κ w).restrict S
  let e : Fin d → Vec d := fun l => Pi.single l (1 : ℝ)
  have hmeas : AEStronglyMeasurable (firstOrderScaled η L) μw := by
    have hDcont : Continuous (fderiv ℝ η) := hη.continuous_fderiv (by simp)
    have harg : Continuous (fun z : Vec d × Vec d => L⁻¹ • z.2) :=
      continuous_snd.const_smul L⁻¹
    have hvec : Continuous (fun z : Vec d × Vec d => z.1 - z.2) :=
      continuous_fst.sub continuous_snd
    exact ((hDcont.comp harg).clm_apply hvec).measurable.aestronglyMeasurable
  have hterm_int : ∀ l : Fin d,
      Integrable (fun z : Vec d × Vec d =>
        fderiv ℝ η (L⁻¹ • z.2) (e l) * ((z.2 - z.1) l)) μw := by
    intro l
    have hweight_bound : ∀ x : Vec d,
        |fderiv ℝ η (L⁻¹ • x) (e l)| ≤ D1 * ‖e l‖ := by
      intro x
      have hop := (fderiv ℝ η (L⁻¹ • x)).le_opNorm (e l)
      have hDnorm := hD1 (L⁻¹ • x)
      calc
        |fderiv ℝ η (L⁻¹ • x) (e l)|
            = ‖fderiv ℝ η (L⁻¹ • x) (e l)‖ := rfl
        _ ≤ ‖fderiv ℝ η (L⁻¹ • x)‖ * ‖e l‖ := hop
        _ ≤ D1 * ‖e l‖ := mul_le_mul_of_nonneg_right hDnorm (norm_nonneg _)
    have hmeas_term : Measurable (fun z : Vec d × Vec d =>
        fderiv ℝ η (L⁻¹ • z.2) (e l) * ((z.2 - z.1) l)) := by
      have hDcont : Continuous (fderiv ℝ η) := hη.continuous_fderiv (by simp)
      have harg : Continuous (fun z : Vec d × Vec d => L⁻¹ • z.2) :=
        continuous_snd.const_smul L⁻¹
      have hval : Continuous (fun z : Vec d × Vec d =>
          fderiv ℝ η (L⁻¹ • z.2) (e l)) :=
        (hDcont.comp harg).clm_apply continuous_const
      exact hval.measurable.mul
        ((measurable_pi_apply l).comp (measurable_snd.sub measurable_fst))
    refine Integrable.mono' ((hwcoord l).abs.const_mul (D1 * ‖e l‖))
      hmeas_term.aestronglyMeasurable ?_
    filter_upwards with z
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right (hweight_bound z.2) (abs_nonneg _)
  have hsum_int : Integrable (fun z : Vec d × Vec d =>
      ∑ l : Fin d,
        fderiv ℝ η (L⁻¹ • z.2) (e l) * ((z.2 - z.1) l)) μw :=
    integrable_finsetSum Finset.univ (fun l _ => hterm_int l)
  have hEq : firstOrderScaled η L =ᵐ[μw]
      fun z : Vec d × Vec d =>
        - ∑ l : Fin d,
          fderiv ℝ η (L⁻¹ • z.2) (e l) * ((z.2 - z.1) l) := by
    filter_upwards with z
    exact firstOrderScaled_eq_sum η L z
  exact (hsum_int.neg).congr hEq.symm

lemma aestronglyMeasurable_firstOrderContribution {R : ProbabilityMeasure (CellSpace d)}
    {κ : CellRows d} [IsMarkovKernel κ] (u : CommonField R)
    {p : ℝ} (hp : 1 ≤ p)
    (henergy : Integrable (edgeCost Subtype.val p)
      ((R : Measure (CellSpace d)) ⊗ₘ κ))
    (η : Vec d → ℝ) (hη : ContDiff ℝ ∞ η) (hc : HasCompactSupport η)
    (c : Vec d) {a L : ℝ} (ha : 0 < a) (hL : 0 < L) :
    AEStronglyMeasurable (firstOrderContribution κ η c a L) (fieldProb R) := by
  let P := fieldProb R
  let r : ℝ := L / a
  have hrpos : 0 < r := div_pos hL ha
  have heq := firstOrderContribution_ae_eq_sum (R := R) (κ := κ) (u := u) hp
    henergy η hη hc c ha hL
  have hW : ∀ l : Fin d, AEStronglyMeasurable
      (fun w : CellSpace d × Vec d =>
        weightedBoxAvg κ (scaledCoordDeriv η a l) l (a • c) (L / a) w) P := by
    intro l
    obtain ⟨K, hK, hLip⟩ := scaledCoordDeriv_lipschitz hη hc a l
    exact (weightedBoxAvg_ae_eq_sum_rows (R := R) (κ := κ) (u := u) hp henergy l
      (scaledCoordDeriv η a l) (scaledCoordDeriv_continuous hη a l) hK hLip
      (a • c) hrpos).1
  have hsum : AEStronglyMeasurable (fun w : CellSpace d × Vec d =>
      - ∑ l : Fin d,
        weightedBoxAvg κ (scaledCoordDeriv η a l) l (a • c) (L / a) w) P :=
    (Finset.aestronglyMeasurable_fun_sum Finset.univ fun l _ => hW l).neg
  exact hsum.congr heq.symm

lemma sourceExpansionTerm_ae_eq_parts {R : ProbabilityMeasure (CellSpace d)}
    {κ : CellRows d} [IsMarkovKernel κ] (u : CommonField R)
    {p : ℝ} (hp : 1 ≤ p)
    (henergy : Integrable (edgeCost Subtype.val p)
      ((R : Measure (CellSpace d)) ⊗ₘ κ))
    (η : Vec d → ℝ) (hη : ContDiff ℝ ∞ η) (hc : HasCompactSupport η)
    (h0 : ∀ x, 0 ≤ η x) (h1 : ∀ x, η x ≤ 1)
    (c : Vec d) {a L : ℝ} (ha : 0 < a) (hL : 0 < L) :
    (sourceExpansionTerm κ η c a L) =ᵐ[fieldProb R]
      fun w : CellSpace d × Vec d =>
        firstOrderContribution κ η c a L w +
          remainderContribution κ η c a L w := by
  let P := fieldProb R
  let S := targetBox (L • c) (L / a)
  have hcut := ae_integrable_edgeCutoffDifference (R := R) (κ := κ) (η := η)
    hη.continuous h0 h1 c a L
  have hder := ae_integrable_firstOrderScaled (R := R) (κ := κ) (u := u) hp
    henergy η hη hc c ha hL
  filter_upwards [hcut, hder] with w hcutw hderw
  let μw := (glued Subtype.val cellShift κ w).restrict S
  let derivPart : Vec d × Vec d → ℝ := fun z =>
    fderiv ℝ η (L⁻¹ • z.2) (L⁻¹ • (z.1 - z.2))
  have hderpart_int : Integrable derivPart μw := by
    have h1int : Integrable (fun z : Vec d × Vec d =>
        L⁻¹ * firstOrderScaled η L z) μw := hderw.const_mul L⁻¹
    refine h1int.congr (Eventually.of_forall fun z => ?_)
    unfold derivPart firstOrderScaled
    rw [map_smul, smul_eq_mul]
  have htay_int : Integrable (taylorRemainder η L) μw := by
    have hsub : Integrable (fun z : Vec d × Vec d =>
        edgeCutoffDifference η L z - derivPart z) μw := hcutw.sub hderpart_int
    refine hsub.congr (Eventually.of_forall fun z => ?_)
    unfold taylorRemainder derivPart
    rfl
  have hsplit_fun : edgeCutoffDifference η L = fun z =>
      derivPart z + taylorRemainder η L z := by
    funext z
    unfold taylorRemainder derivPart
    ring
  have hintegral_split : (∫ z in S, edgeCutoffDifference η L z
      ∂(glued Subtype.val cellShift κ w)) =
      (∫ z in S, derivPart z ∂(glued Subtype.val cellShift κ w)) +
        ∫ z in S, taylorRemainder η L z
          ∂(glued Subtype.val cellShift κ w) := by
    change (∫ z, edgeCutoffDifference η L z ∂μw) =
      (∫ z, derivPart z ∂μw) + ∫ z, taylorRemainder η L z ∂μw
    rw [hsplit_fun, integral_add hderpart_int htay_int]
  have hder_eval : (∫ z in S, derivPart z
      ∂(glued Subtype.val cellShift κ w)) =
      L⁻¹ * ∫ z in S, firstOrderScaled η L z
        ∂(glued Subtype.val cellShift κ w) := by
    change (∫ z, derivPart z ∂μw) =
      L⁻¹ * ∫ z, firstOrderScaled η L z ∂μw
    have hEq : derivPart =ᵐ[μw] fun z => L⁻¹ * firstOrderScaled η L z :=
      Eventually.of_forall fun z => by
        unfold derivPart firstOrderScaled
        rw [map_smul, smul_eq_mul]
    rw [integral_congr_ae hEq, integral_const_mul]
  have hVne : (L / a) ^ d ≠ 0 := by positivity
  unfold sourceExpansionTerm firstOrderContribution remainderContribution
  change (L * ∫ z in S, edgeCutoffDifference η L z
      ∂(glued Subtype.val cellShift κ w)) / (L / a) ^ d =
    (((L / a) ^ d)⁻¹ *
        ∫ z in S, firstOrderScaled η L z
          ∂(glued Subtype.val cellShift κ w)) +
      (L * (((L / a) ^ d)⁻¹)) *
        ∫ z in S, taylorRemainder η L z
          ∂(glued Subtype.val cellShift κ w)
  rw [hintegral_split, hder_eval]
  field_simp [hVne, hL.ne']

lemma remainderContribution_rpow_integral_le {R : ProbabilityMeasure (CellSpace d)}
    {κ : CellRows d} [IsMarkovKernel κ] (u : CommonField R)
    {p : ℝ} (hp : 1 ≤ p)
    (henergy : Integrable (edgeCost Subtype.val p)
      ((R : Measure (CellSpace d)) ⊗ₘ κ))
    (η : Vec d → ℝ) (hη : ContDiff ℝ ∞ η) (hc : HasCompactSupport η)
    (h0 : ∀ x, 0 ≤ η x) (h1 : ∀ x, η x ≤ 1)
    (c : Vec d) {a L : ℝ} (ha : 0 < a) (hL : 0 < L)
    (hbal : RowBalance (R : Measure (CellSpace d)) cellShift
      (cellUniform d) (cellKernel d) κ)
    {C1 C2 : ℝ} (hC1 : 0 ≤ C1) (hC2 : 0 ≤ C2)
    (hscaled : ∀ z : Vec d × Vec d,
      |L * taylorRemainder η L z| ≤
        min (C2 * ‖z.1 - z.2‖ ^ 2 / L)
          (2 * L + C1 * ‖z.1 - z.2‖)) :
    Integrable (fun w : CellSpace d × Vec d =>
      |remainderContribution κ η c a L w| ^ p) (fieldProb R) ∧
    (∫ w : CellSpace d × Vec d,
      |remainderContribution κ η c a L w| ^ p ∂(fieldProb R)) ≤
      ∫ z : Vec d,
        (min (C2 * ‖z‖ ^ 2 / L) (2 * L + C1 * ‖z‖)) ^ p
        ∂(jumpLaw (R : Measure (CellSpace d)) κ Subtype.val) := by
  let P := fieldProb R
  let ρ := jumpLaw (R : Measure (CellSpace d)) κ Subtype.val
  let r : ℝ := L / a
  have hrpos : 0 < r := div_pos hL ha
  let S := targetBox (L • c) r
  have hSmeas : MeasurableSet S := measurableSet_targetBox _ _
  let gL : Vec d → ℝ := fun z =>
    (min (C2 * ‖z‖ ^ 2 / L) (2 * L + C1 * ‖z‖)) ^ p
  let M : ℝ := max C2 (2 + C1)
  have hM_nonneg : 0 ≤ M := le_trans hC2 (le_max_left _ _)
  have hp0 : 0 ≤ p := le_trans zero_le_one hp
  have hmin_nonneg : ∀ z : Vec d,
      0 ≤ min (C2 * ‖z‖ ^ 2 / L) (2 * L + C1 * ‖z‖) := by
    intro z
    refine le_min ?_ ?_
    · exact div_nonneg (mul_nonneg hC2 (sq_nonneg _)) hL.le
    · have hz := norm_nonneg z
      positivity
  have hc1 : Continuous (fun z : Vec d => C2 * ‖z‖ ^ 2 / L) := by
    fun_prop
  have hc2 : Continuous (fun z : Vec d => 2 * L + C1 * ‖z‖) := by
    fun_prop
  have hmin_cont : Continuous (fun z : Vec d =>
      min (C2 * ‖z‖ ^ 2 / L) (2 * L + C1 * ‖z‖)) := hc1.min hc2
  have hg_cont : Continuous gL :=
    (Real.continuous_rpow_const hp0).comp hmin_cont
  have hg_meas : Measurable gL := hg_cont.measurable
  have hmin_le_M : ∀ z : Vec d,
      min (C2 * ‖z‖ ^ 2 / L) (2 * L + C1 * ‖z‖) ≤ M * ‖z‖ := by
    intro z
    let s := ‖z‖
    have hs : 0 ≤ s := norm_nonneg z
    by_cases hsL : s ≤ L
    · have hsq : s ^ 2 / L ≤ s := by
        rw [div_le_iff₀ hL]
        nlinarith [hs, hsL]
      have h1 : C2 * (s ^ 2 / L) ≤ C2 * s :=
        mul_le_mul_of_nonneg_left hsq hC2
      have h2 : C2 * s ≤ M * s :=
        mul_le_mul_of_nonneg_right (le_max_left C2 (2 + C1)) hs
      have hfirst : C2 * s ^ 2 / L ≤ M * s := by
        calc
          C2 * s ^ 2 / L = C2 * (s ^ 2 / L) := by ring
          _ ≤ C2 * s := h1
          _ ≤ M * s := h2
      exact (min_le_left _ _).trans hfirst
    · have hLs : L < s := lt_of_not_ge hsL
      have hleft : 2 * L + C1 * s ≤ M * s := by
        calc
          2 * L + C1 * s ≤ 2 * s + C1 * s := by linarith
          _ = (2 + C1) * s := by ring
          _ ≤ M * s := by
            have h2 : 2 + C1 ≤ M := le_max_right C2 (2 + C1)
            exact mul_le_mul_of_nonneg_right h2 hs
      exact (min_le_right _ _).trans hleft
  have hg_bound : ∀ z : Vec d, gL z ≤ M ^ p * ‖z‖ ^ p := by
    intro z
    have h1 := Real.rpow_le_rpow (hmin_nonneg z) (hmin_le_M z) hp0
    calc
      gL z ≤ (M * ‖z‖) ^ p := h1
      _ = M ^ p * ‖z‖ ^ p := Real.mul_rpow hM_nonneg (norm_nonneg z)
  have hmom := integrable_norm_rpow_jumpLaw (R := R) (κ := κ) hp henergy
  have hg_integrable : Integrable gL ρ := by
    refine Integrable.mono' (hmom.const_mul (M ^ p)) hg_meas.aestronglyMeasurable ?_
    filter_upwards with z
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (hmin_nonneg z) _)]
    exact hg_bound z
  have hstat : StationaryMean P (glued Subtype.val cellShift κ) ρ := by
    dsimp [P, ρ]
    exact stationary_glued (a := (Subtype.val : UnitCell d → Vec d))
      (τ := cellShift) (κ := κ) (P := (R : Measure (CellSpace d)))
      measurable_subtype_coe (fun i => u.properties.invariant i)
  have hπmeas : Measurable (glued Subtype.val cellShift κ) :=
    measurable_glued (κ := κ) measurable_subtype_coe
      (fun i => (continuous_cellShift i).measurable)
  have hpay := hstat.endpoint_integral hπmeas hSmeas hrpos
    (fun z => by simpa [S, r] using volume_preimage_targetBox (L • c) r z)
    hg_meas (fun z => Real.rpow_nonneg (hmin_nonneg z) p) hg_integrable
  obtain ⟨hpay_ae, hpay_int, hpay_val⟩ := hpay
  have hglued_snd := ae_glued_snd_eq_volume (R := R) (κ := κ) hbal
  let F : Vec d × Vec d → ℝ := fun z => L * taylorRemainder η L z
  have hF_meas : Measurable F := measurable_const.mul (measurable_taylorRemainder hη L)
  have hF_bound : ∀ z : Vec d × Vec d,
      |F z| ^ p ≤ gL (displacement z) := by
    intro z
    have hz := hscaled z
    have hnorm : ‖z.1 - z.2‖ = ‖displacement z‖ := by
      unfold displacement
      rw [show z.1 - z.2 = -(z.2 - z.1) by abel, norm_neg]
    rw [hnorm] at hz
    have hbase_nonneg : 0 ≤ min (C2 * ‖displacement z‖ ^ 2 / L)
        (2 * L + C1 * ‖displacement z‖) := hmin_nonneg (displacement z)
    have h := Real.rpow_le_rpow (abs_nonneg _) hz hp0
    simpa [F, gL, hnorm] using h
  have hpoint : ∀ᵐ w : CellSpace d × Vec d ∂P,
      |remainderContribution κ η c a L w| ^ p ≤
        (r ^ d)⁻¹ * endpointPay S gL (glued Subtype.val cellShift κ w) := by
    filter_upwards [hglued_snd, hpay_ae] with w hgs hpayw
    let πw := glued Subtype.val cellShift κ w
    let μw := πw.restrict S
    have hmass : πw.real S = r ^ d :=
      targetBox_mass_real_of_snd_eq_volume hgs hrpos.le
    have hSne_top : πw S ≠ (⊤ : ℝ≥0∞) := by
      intro htop
      have hreal : πw.real S = 0 := by simp [measureReal_def, htop]
      have hpowpos : 0 < r ^ d := pow_pos hrpos d
      linarith
    have hfinRestr : IsFiniteMeasure μw := by
      constructor
      rw [Measure.restrict_apply_univ]
      exact lt_top_iff_ne_top.mpr hSne_top
    have hpay_int_on : Integrable (fun z : Vec d × Vec d => gL (displacement z)) μw :=
      hpayw
    have hFp_int_on : Integrable (fun z : Vec d × Vec d => |F z| ^ p) μw := by
      have hmeas : AEStronglyMeasurable (fun z : Vec d × Vec d => |F z| ^ p) μw :=
        ((Real.continuous_rpow_const hp0).comp continuous_abs).comp_aestronglyMeasurable
          hF_meas.aestronglyMeasurable
      refine Integrable.mono' hpay_int_on hmeas ?_
      filter_upwards with z
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
      exact hF_bound z
    have hF_int_on : Integrable F μw := by
      have hle_pow : ∀ x : ℝ, |x| ≤ 1 + |x| ^ p := by
        intro x
        by_cases hx : |x| ≤ 1
        · linarith [abs_nonneg x, Real.rpow_nonneg (abs_nonneg x) p]
        · have hx1 : 1 ≤ |x| := le_of_lt (lt_of_not_ge hx)
          have hxpow : |x| ≤ |x| ^ p := by
            have h := Real.rpow_le_rpow_of_exponent_le hx1 hp
            simpa [Real.rpow_one] using h
          linarith
      have hconst : Integrable (fun _ : Vec d × Vec d => (1 : ℝ)) μw :=
        integrable_const 1
      refine Integrable.mono' (hconst.add hFp_int_on) hF_meas.aestronglyMeasurable ?_
      filter_upwards with z
      rw [Real.norm_eq_abs]
      exact hle_pow (F z)
    have hJ := normalized_setIntegral_abs_rpow_le (μ := πw) (S := S)
      (R := r) hrpos hmass hp hF_int_on hFp_int_on
    have htay_int : Integrable (taylorRemainder η L) μw := by
      have h := hF_int_on.const_mul L⁻¹
      refine h.congr (Eventually.of_forall fun z => ?_)
      dsimp [F]
      field_simp [hL.ne']
    have hrem_eq : remainderContribution κ η c a L w =
        (r ^ d)⁻¹ * ∫ z in S, F z ∂(glued Subtype.val cellShift κ w) := by
      unfold remainderContribution
      change (L * (((L / a) ^ d)⁻¹)) *
          ∫ z in S, taylorRemainder η L z ∂(glued Subtype.val cellShift κ w) =
        (r ^ d)⁻¹ * ∫ z in S, F z ∂(glued Subtype.val cellShift κ w)
      rw [show (r ^ d) = (L / a) ^ d by rfl]
      have hintF : (∫ z in S, F z ∂(glued Subtype.val cellShift κ w)) =
          L * ∫ z in S, taylorRemainder η L z
            ∂(glued Subtype.val cellShift κ w) := by
        have hEq : F =ᵐ[μw] fun z => L * taylorRemainder η L z :=
          Eventually.of_forall fun _ => rfl
        change (∫ z, F z ∂μw) = L * ∫ z, taylorRemainder η L z ∂μw
        rw [integral_congr_ae hEq, integral_const_mul]
      rw [hintF]
      ring
    have hJ' : |remainderContribution κ η c a L w| ^ p ≤
        (r ^ d)⁻¹ * ∫ z in S, |F z| ^ p
          ∂(glued Subtype.val cellShift κ w) := by
      simpa [hrem_eq] using hJ
    have hFp_le_pay : (∫ z in S, |F z| ^ p ∂(glued Subtype.val cellShift κ w)) ≤
        ∫ z in S, gL (displacement z) ∂(glued Subtype.val cellShift κ w) := by
      change (∫ z, |F z| ^ p ∂μw) ≤ ∫ z, gL (displacement z) ∂μw
      exact integral_mono_ae hFp_int_on hpay_int_on (Eventually.of_forall hF_bound)
    calc
      |remainderContribution κ η c a L w| ^ p
          ≤ (r ^ d)⁻¹ * ∫ z in S, |F z| ^ p
              ∂(glued Subtype.val cellShift κ w) := hJ'
      _ ≤ (r ^ d)⁻¹ * ∫ z in S, gL (displacement z)
              ∂(glued Subtype.val cellShift κ w) :=
        mul_le_mul_of_nonneg_left hFp_le_pay (inv_nonneg.mpr (pow_nonneg hrpos.le d))
      _ = (r ^ d)⁻¹ * endpointPay S gL (glued Subtype.val cellShift κ w) := by
        unfold endpointPay
        rfl
  have hsrc_ae := sourceExpansionTerm_aestronglyMeasurable (R := R) (κ := κ)
    hη.continuous h0 h1 c a L
  have hfirst_ae := aestronglyMeasurable_firstOrderContribution (R := R) (κ := κ)
    (u := u) hp henergy η hη hc c ha hL
  have hid := sourceExpansionTerm_ae_eq_parts (R := R) (κ := κ) (u := u) hp
    henergy η hη hc h0 h1 c ha hL
  have hrem_raw_ae : AEStronglyMeasurable (remainderContribution κ η c a L) P := by
    have hsub : AEStronglyMeasurable (fun w : CellSpace d × Vec d =>
        sourceExpansionTerm κ η c a L w - firstOrderContribution κ η c a L w) P :=
      hsrc_ae.sub hfirst_ae
    refine hsub.congr ?_
    filter_upwards [hid] with w hw
    rw [hw]
    ring
  have hrem_p_ae : AEStronglyMeasurable (fun w : CellSpace d × Vec d =>
      |remainderContribution κ η c a L w| ^ p) P :=
    ((Real.continuous_rpow_const hp0).comp continuous_abs).comp_aestronglyMeasurable hrem_raw_ae
  have hRHS_int : Integrable (fun w : CellSpace d × Vec d =>
      (r ^ d)⁻¹ * endpointPay S gL (glued Subtype.val cellShift κ w)) P :=
    hpay_int.const_mul ((r ^ d)⁻¹)
  have hrem_int : Integrable (fun w : CellSpace d × Vec d =>
      |remainderContribution κ η c a L w| ^ p) P := by
    refine Integrable.mono' hRHS_int hrem_p_ae ?_
    filter_upwards [hpoint] with w hw
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    exact hw
  have hle := integral_mono_ae hrem_int hRHS_int hpoint
  have hpay_eval : (∫ w : CellSpace d × Vec d,
      (r ^ d)⁻¹ * endpointPay S gL (glued Subtype.val cellShift κ w) ∂P) =
      ∫ z : Vec d, gL z ∂ρ := by
    rw [integral_const_mul, hpay_val]
    have hpowne : r ^ d ≠ 0 := ne_of_gt (pow_pos hrpos d)
    field_simp [hpowne]
  have hbound : (∫ w : CellSpace d × Vec d,
      |remainderContribution κ η c a L w| ^ p ∂P) ≤
      ∫ z : Vec d, gL z ∂ρ := by
    calc
      (∫ w : CellSpace d × Vec d,
        |remainderContribution κ η c a L w| ^ p ∂P)
          ≤ ∫ w : CellSpace d × Vec d,
            (r ^ d)⁻¹ * endpointPay S gL (glued Subtype.val cellShift κ w) ∂P := hle
      _ = ∫ z : Vec d, gL z ∂ρ := hpay_eval
  exact ⟨hrem_int, hbound⟩

theorem remainderContribution_tendsto {R : ProbabilityMeasure (CellSpace d)}
    {κ : CellRows d} [IsMarkovKernel κ] (u : CommonField R)
    {p : ℝ} (hp : 1 ≤ p)
    (henergy : Integrable (edgeCost Subtype.val p)
      ((R : Measure (CellSpace d)) ⊗ₘ κ))
    (η : Vec d → ℝ) (hη : ContDiff ℝ ∞ η) (hc : HasCompactSupport η)
    (h0 : ∀ x, 0 ≤ η x) (h1 : ∀ x, η x ≤ 1)
    (c : Vec d) {a : ℝ} (ha : 0 < a)
    (hbal : RowBalance (R : Measure (CellSpace d)) cellShift
      (cellUniform d) (cellKernel d) κ)
    (Lseq : ℕ → ℝ) (hL : Tendsto Lseq atTop atTop) :
    Tendsto (fun n => ∫ w : CellSpace d × Vec d,
      |remainderContribution κ η c a (Lseq n) w| ^ p ∂(fieldProb R))
      atTop (𝓝 0) := by
  let P := fieldProb R
  let ρ := jumpLaw (R : Measure (CellSpace d)) κ Subtype.val
  obtain ⟨C1, C2, hC1nonneg, hC2nonneg, _hderiv, hscaledAll⟩ :=
    abs_scaled_taylorRemainder_le hη hc h0 h1
  have hp0 : 0 ≤ p := le_trans zero_le_one hp
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
  let M : ℝ := max C2 (2 + C1)
  have hM_nonneg : 0 ≤ M := le_trans hC2nonneg (le_max_left _ _)
  let G : ℝ → Vec d → ℝ := fun r z =>
    (min (C2 * ‖z‖ ^ 2 / r) (2 * r + C1 * ‖z‖)) ^ p
  have hmin_nonneg_r : ∀ r : ℝ, 0 < r → ∀ z : Vec d,
      0 ≤ min (C2 * ‖z‖ ^ 2 / r) (2 * r + C1 * ‖z‖) := by
    intro r hr z
    refine le_min ?_ ?_
    · exact div_nonneg (mul_nonneg hC2nonneg (sq_nonneg _)) hr.le
    · have hz := norm_nonneg z
      positivity
  have hmin_le_M : ∀ r : ℝ, 0 < r → ∀ z : Vec d,
      min (C2 * ‖z‖ ^ 2 / r) (2 * r + C1 * ‖z‖) ≤ M * ‖z‖ := by
    intro r hr z
    let s := ‖z‖
    have hs : 0 ≤ s := norm_nonneg z
    by_cases hsL : s ≤ r
    · have hsq : s ^ 2 / r ≤ s := by
        rw [div_le_iff₀ hr]
        nlinarith [hs, hsL]
      have hfirst : C2 * s ^ 2 / r ≤ M * s := by
        calc
          C2 * s ^ 2 / r = C2 * (s ^ 2 / r) := by ring
          _ ≤ C2 * s := mul_le_mul_of_nonneg_left hsq hC2nonneg
          _ ≤ M * s := mul_le_mul_of_nonneg_right (le_max_left C2 (2 + C1)) hs
      exact (min_le_left _ _).trans hfirst
    · have hLs : r < s := lt_of_not_ge hsL
      have hleft : 2 * r + C1 * s ≤ M * s := by
        calc
          2 * r + C1 * s ≤ 2 * s + C1 * s := by linarith
          _ = (2 + C1) * s := by ring
          _ ≤ M * s := by
            have h2 : 2 + C1 ≤ M := le_max_right C2 (2 + C1)
            exact mul_le_mul_of_nonneg_right h2 hs
      exact (min_le_right _ _).trans hleft
  have hG_bound : ∀ r : ℝ, 0 < r → ∀ z : Vec d,
      |G r z| ≤ M ^ p * ‖z‖ ^ p := by
    intro r hr z
    have hnonneg := hmin_nonneg_r r hr z
    have h1 := Real.rpow_le_rpow hnonneg (hmin_le_M r hr z) hp0
    rw [abs_of_nonneg (Real.rpow_nonneg hnonneg _)]
    calc
      G r z ≤ (M * ‖z‖) ^ p := h1
      _ = M ^ p * ‖z‖ ^ p := Real.mul_rpow hM_nonneg (norm_nonneg z)
  have hG_meas : ∀ r : ℝ, Measurable (G r) := by
    intro r
    have hc1 : Continuous (fun z : Vec d => C2 * ‖z‖ ^ 2 / r) := by fun_prop
    have hc2 : Continuous (fun z : Vec d => 2 * r + C1 * ‖z‖) := by fun_prop
    have hmin := hc1.min hc2
    exact ((Real.continuous_rpow_const hp0).comp hmin).measurable
  have hg_int : Integrable (fun z : Vec d => M ^ p * ‖z‖ ^ p) ρ :=
    (integrable_norm_rpow_jumpLaw (R := R) (κ := κ) hp henergy).const_mul _
  have hG_lim : ∀ z : Vec d, Tendsto (fun r : ℝ => G r z) atTop (𝓝 0) := by
    intro z
    let s := ‖z‖
    have hfirst : Tendsto (fun r : ℝ => C2 * s ^ 2 / r) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have hpowlim : Tendsto (fun r : ℝ => (C2 * s ^ 2 / r) ^ p) atTop (𝓝 0) := by
      have hcont : Continuous (fun x : ℝ => x ^ p) := Real.continuous_rpow_const hp0
      have h := (hcont.tendsto (0 : ℝ)).comp hfirst
      simpa [Function.comp_def, Real.zero_rpow hp_pos.ne'] using h
    have hpos : ∀ᶠ r : ℝ in atTop, 0 < r := eventually_gt_atTop 0
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds hpowlim ?_ ?_
    · filter_upwards [hpos] with r hr
      exact Real.rpow_nonneg (hmin_nonneg_r r hr z) _
    · filter_upwards [hpos] with r hr
      have hle : min (C2 * s ^ 2 / r) (2 * r + C1 * s) ≤ C2 * s ^ 2 / r :=
        min_le_left _ _
      have hnn : 0 ≤ min (C2 * s ^ 2 / r) (2 * r + C1 * s) :=
        hmin_nonneg_r r hr z
      exact Real.rpow_le_rpow hnn hle hp0
  have hlim_major : Tendsto (fun r : ℝ =>
      ∫ z : Vec d, G r z ∂ρ) atTop (𝓝 0) :=
    integral_zero_limit hg_int hG_meas hG_bound hG_lim
  have hlim_seq : Tendsto (fun n => ∫ z : Vec d, G (Lseq n) z ∂ρ) atTop (𝓝 0) :=
    hlim_major.comp hL
  have hLpos : ∀ᶠ n in atTop, 0 < Lseq n :=
    hL.eventually (eventually_gt_atTop 0)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_seq
    (Eventually.of_forall fun n => integral_nonneg fun w =>
      Real.rpow_nonneg (abs_nonneg _) _) ?_
  filter_upwards [hLpos] with n hLn
  exact (remainderContribution_rpow_integral_le (R := R) (κ := κ) (u := u) hp
    henergy η hη hc h0 h1 c ha hLn hbal hC1nonneg hC2nonneg
    (fun z => hscaledAll (Lseq n) z hLn)).2

theorem sourceExpansionTerm_tendsto_seq {R : ProbabilityMeasure (CellSpace d)}
    {κ : CellRows d} [IsMarkovKernel κ] (u : CommonField R) (hd : 3 ≤ d)
    {p : ℝ} (hp : 1 ≤ p)
    (henergy : Integrable (edgeCost Subtype.val p)
      ((R : Measure (CellSpace d)) ⊗ₘ κ))
    (hsymm : (jumpLaw (R : Measure (CellSpace d)) κ Subtype.val).map Neg.neg =
      jumpLaw (R : Measure (CellSpace d)) κ Subtype.val)
    (η : Vec d → ℝ) (hη : ContDiff ℝ ∞ η) (hc : HasCompactSupport η)
    (h0 : ∀ x, 0 ≤ η x) (h1 : ∀ x, η x ≤ 1)
    (c : Vec d) {a : ℝ} (ha : 0 < a)
    (hbal : RowBalance (R : Measure (CellSpace d)) cellShift
      (cellUniform d) (cellKernel d) κ)
    (Lseq : ℕ → ℝ) (hL : Tendsto Lseq atTop atTop) :
    Tendsto (fun n => ∫ w : CellSpace d × Vec d,
      |sourceExpansionTerm κ η c a (Lseq n) w| ^ p ∂(fieldProb R))
      atTop (𝓝 0) := by
  let P := fieldProb R
  let Cp : ℝ := (2 : ℝ) ^ (p - 1)
  have hp0 : 0 ≤ p := le_trans zero_le_one hp
  have hCp_nonneg : 0 ≤ Cp := Real.rpow_nonneg (by norm_num) _
  have hfirst := firstOrderContribution_tendsto (R := R) (κ := κ) (u := u) hd
    hp henergy hsymm η hη hc c ha Lseq hL
  have hrem := remainderContribution_tendsto (R := R) (κ := κ) (u := u)
    hp henergy η hη hc h0 h1 c ha hbal Lseq hL
  let A : ℕ → ℝ := fun n => ∫ w : CellSpace d × Vec d,
    |firstOrderContribution κ η c a (Lseq n) w| ^ p ∂P
  let B : ℕ → ℝ := fun n => ∫ w : CellSpace d × Vec d,
    |remainderContribution κ η c a (Lseq n) w| ^ p ∂P
  have hsum_lim : Tendsto (fun n => Cp * (A n + B n)) atTop (𝓝 0) := by
    have h := (hfirst.add hrem).const_mul Cp
    simpa [A, B, mul_zero, add_zero] using h
  obtain ⟨C1, C2, hC1nonneg, hC2nonneg, _hderiv, hscaledAll⟩ :=
    abs_scaled_taylorRemainder_le hη hc h0 h1
  have hLpos : ∀ᶠ n in atTop, 0 < Lseq n :=
    hL.eventually (eventually_gt_atTop 0)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum_lim
    (Eventually.of_forall fun n => integral_nonneg fun w =>
      Real.rpow_nonneg (abs_nonneg _) _) ?_
  filter_upwards [hLpos] with n hLn
  have hsrc_int : Integrable (fun w : CellSpace d × Vec d =>
      |sourceExpansionTerm κ η c a (Lseq n) w| ^ p) P :=
    sourceExpansionTerm_rpow_integrable (R := R) (κ := κ) hη.continuous h0 h1 c
      ha hLn hp0
  have hrem_pair := remainderContribution_rpow_integral_le (R := R) (κ := κ)
    (u := u) hp henergy η hη hc h0 h1 c ha hLn hbal hC1nonneg hC2nonneg
    (fun z => hscaledAll (Lseq n) z hLn)
  have hrem_int : Integrable (fun w : CellSpace d × Vec d =>
      |remainderContribution κ η c a (Lseq n) w| ^ p) P := hrem_pair.1
  have hid := sourceExpansionTerm_ae_eq_parts (R := R) (κ := κ) (u := u) hp
    henergy η hη hc h0 h1 c ha hLn
  have hfirst_raw_ae := aestronglyMeasurable_firstOrderContribution (R := R)
    (κ := κ) (u := u) hp henergy η hη hc c ha hLn
  have hfirst_p_ae : AEStronglyMeasurable (fun w : CellSpace d × Vec d =>
      |firstOrderContribution κ η c a (Lseq n) w| ^ p) P :=
    ((Real.continuous_rpow_const hp0).comp continuous_abs).comp_aestronglyMeasurable
      hfirst_raw_ae
  have hfirst_int : Integrable (fun w : CellSpace d × Vec d =>
      |firstOrderContribution κ η c a (Lseq n) w| ^ p) P := by
    have hright_int : Integrable (fun w : CellSpace d × Vec d =>
        Cp * (|sourceExpansionTerm κ η c a (Lseq n) w| ^ p +
          |remainderContribution κ η c a (Lseq n) w| ^ p)) P :=
      (hsrc_int.add hrem_int).const_mul Cp
    refine Integrable.mono' hright_int hfirst_p_ae ?_
    filter_upwards [hid] with w hw
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    have hsub : firstOrderContribution κ η c a (Lseq n) w =
        sourceExpansionTerm κ η c a (Lseq n) w -
          remainderContribution κ η c a (Lseq n) w := by
      rw [hw]; ring
    rw [hsub]
    have h := abs_add_rpow_le hp
      (sourceExpansionTerm κ η c a (Lseq n) w)
      (-(remainderContribution κ η c a (Lseq n) w))
    simpa [Cp, sub_eq_add_neg] using h
  have hpoint : ∀ᵐ w : CellSpace d × Vec d ∂P,
      |sourceExpansionTerm κ η c a (Lseq n) w| ^ p ≤
        Cp * (|firstOrderContribution κ η c a (Lseq n) w| ^ p +
          |remainderContribution κ η c a (Lseq n) w| ^ p) := by
    filter_upwards [hid] with w hw
    rw [hw]
    simpa [Cp] using abs_add_rpow_le hp
      (firstOrderContribution κ η c a (Lseq n) w)
      (remainderContribution κ η c a (Lseq n) w)
  have hRHS_int : Integrable (fun w : CellSpace d × Vec d =>
      Cp * (|firstOrderContribution κ η c a (Lseq n) w| ^ p +
        |remainderContribution κ η c a (Lseq n) w| ^ p)) P :=
    (hfirst_int.add hrem_int).const_mul Cp
  have hle := integral_mono_ae hsrc_int hRHS_int hpoint
  have hRHS_eval : (∫ w : CellSpace d × Vec d,
      Cp * (|firstOrderContribution κ η c a (Lseq n) w| ^ p +
        |remainderContribution κ η c a (Lseq n) w| ^ p) ∂P) =
      Cp * (A n + B n) := by
    rw [integral_const_mul, integral_add hfirst_int hrem_int]
  simpa [hRHS_eval] using hle

theorem sourceExpansionTerm_tendsto {R : ProbabilityMeasure (CellSpace d)}
    {κ : CellRows d} [IsMarkovKernel κ] (u : CommonField R) (hd : 3 ≤ d)
    {p : ℝ} (hp : 1 ≤ p)
    (henergy : Integrable (edgeCost Subtype.val p)
      ((R : Measure (CellSpace d)) ⊗ₘ κ))
    (hsymm : (jumpLaw (R : Measure (CellSpace d)) κ Subtype.val).map Neg.neg =
      jumpLaw (R : Measure (CellSpace d)) κ Subtype.val)
    (η : Vec d → ℝ) (hη : ContDiff ℝ ∞ η) (hc : HasCompactSupport η)
    (h0 : ∀ x, 0 ≤ η x) (h1 : ∀ x, η x ≤ 1)
    (c : Vec d) {a : ℝ} (ha : 0 < a)
    (hbal : RowBalance (R : Measure (CellSpace d)) cellShift
      (cellUniform d) (cellKernel d) κ) :
    Tendsto (fun L : ℝ => ∫ w : CellSpace d × Vec d,
      |sourceExpansionTerm κ η c a L w| ^ p ∂(fieldProb R))
      atTop (𝓝 0) := by
  rw [tendsto_iff_seq_tendsto]
  intro Lseq hL
  simpa [Function.comp_def] using
    sourceExpansionTerm_tendsto_seq (R := R) (κ := κ) (u := u) hd hp henergy
      hsymm η hη hc h0 h1 c ha hbal Lseq hL

end
end SharpTorus
