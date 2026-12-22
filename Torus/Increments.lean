module

public import Torus.Brownian
public import Mathlib.MeasureTheory.Group.LIntegral
public import Torus.Compat

@[expose] public section

namespace SharpTorus

open Filter MeasureTheory ProbabilityTheory OMA.S_arxiv_2307_10325
open scoped NNReal ENNReal BigOperators Topology

noncomputable section

/-! ### Section 1: Product-measure Lebesgue integral and d-dimensional heat kernel -/

/-- Product Lebesgue integral of a factorized nonnegative function on a finite product. -/
lemma lintegral_pi_prod_fin :
    ∀ {d : ℕ} {α : Fin d → Type*} [∀ j, MeasurableSpace (α j)]
      (μ : ∀ j, Measure (α j)) [∀ j, SigmaFinite (μ j)]
      (f : ∀ j, α j → ℝ≥0∞), (∀ j, Measurable (f j)) →
      ∫⁻ x, (∏ j : Fin d, f j (x j)) ∂Measure.pi μ = ∏ j : Fin d, ∫⁻ y, f j y ∂μ j
  | 0, α, _, μ, _, _, _ => by
      simp only [Finset.univ_eq_empty, Finset.prod_empty, lintegral_const, one_mul]
      have h1 : (Set.univ : Set (∀ j : Fin 0, α j)) =
          Set.univ.pi (fun j : Fin 0 => (Set.univ : Set (α j))) := by
        ext x; simp
      rw [h1, Measure.pi_pi]
      simp
  | d + 1, α, _, μ, _, f, hf => by
      let e := MeasurableEquiv.piFinSuccAbove α 0
      have hmp := measurePreserving_piFinSuccAbove μ 0
      let g : α 0 × (∀ j : Fin d, α (Fin.succAbove 0 j)) → ℝ≥0∞ :=
        fun p => f 0 p.1 * ∏ j : Fin d, f (Fin.succAbove 0 j) (p.2 j)
      have hmeas : Measurable g := by
        refine ((hf 0).comp measurable_fst).mul ?_
        refine Finset.measurable_prod Finset.univ fun j _ => ?_
        exact (hf (Fin.succAbove 0 j)).comp ((measurable_pi_apply j).comp measurable_snd)
      have hcomp : ∀ x : ∀ j : Fin (d + 1), α j,
          (∏ j : Fin (d + 1), f j (x j)) = g (e x) := by
        intro x
        rw [Fin.prod_univ_succ]
        rfl
      simp_rw [hcomp]
      rw [hmp.lintegral_comp hmeas]
      have hprod_meas : Measurable (fun q : ∀ j : Fin d, α (Fin.succAbove 0 j) =>
          ∏ j : Fin d, f (Fin.succAbove 0 j) (q j)) :=
        Finset.measurable_prod Finset.univ fun j _ =>
          (hf (Fin.succAbove 0 j)).comp (measurable_pi_apply j)
      change ∫⁻ p : α 0 × (∀ j : Fin d, α (Fin.succAbove 0 j)),
          f 0 p.1 * (∏ j : Fin d, f (Fin.succAbove 0 j) (p.2 j))
          ∂(μ 0).prod (Measure.pi fun j : Fin d => μ (Fin.succAbove 0 j)) = _
      rw [lintegral_prod_mul (hf 0).aemeasurable hprod_meas.aemeasurable,
        lintegral_pi_prod_fin (fun j : Fin d => μ (Fin.succAbove 0 j))
          (fun j : Fin d => f (Fin.succAbove 0 j)) (fun j : Fin d => hf (Fin.succAbove 0 j)),
        Fin.prod_univ_succ]
      rfl

/-- The `d`-dimensional centered isotropic Gaussian measure with variance `v` per coordinate. -/
def heatMeasure (d : ℕ) (v : ℝ≥0) : Measure (Vec d) :=
  Measure.pi fun _ : Fin d => gaussianReal 0 v

instance isProbabilityMeasure_heatMeasure (d : ℕ) (v : ℝ≥0) :
    IsProbabilityMeasure (heatMeasure d v) := by
  unfold heatMeasure
  infer_instance

/-- The `d`-dimensional heat kernel density in `ℝ≥0∞`. -/
def heatKernelENNReal (d : ℕ) (v : ℝ≥0) (x : Vec d) : ℝ≥0∞ :=
  ∏ j : Fin d, gaussianPDF 0 v (x j)

/-- The `d`-dimensional heat kernel density in `ℝ`. -/
def heatKernelReal (d : ℕ) (v : ℝ≥0) (x : Vec d) : ℝ :=
  ∏ j : Fin d, gaussianPDFReal 0 v (x j)

lemma measurable_heatKernelENNReal (d : ℕ) (v : ℝ≥0) :
    Measurable (heatKernelENNReal d v) := by
  unfold heatKernelENNReal
  exact Finset.measurable_prod Finset.univ fun j _ =>
    (measurable_gaussianPDF 0 v).comp (measurable_pi_apply j)

lemma measurable_heatKernelReal (d : ℕ) (v : ℝ≥0) :
    Measurable (heatKernelReal d v) := by
  unfold heatKernelReal
  exact Finset.measurable_prod Finset.univ fun j _ =>
    (measurable_gaussianPDFReal 0 v).comp (measurable_pi_apply j)

lemma heatKernelReal_nonneg (d : ℕ) (v : ℝ≥0) (x : Vec d) :
    0 ≤ heatKernelReal d v x :=
  Finset.prod_nonneg fun j _ => gaussianPDFReal_nonneg 0 v (x j)

lemma heatKernelENNReal_eq_ofReal (d : ℕ) (v : ℝ≥0) (x : Vec d) :
    heatKernelENNReal d v x = ENNReal.ofReal (heatKernelReal d v x) := by
  unfold heatKernelENNReal heatKernelReal
  rw [ENNReal.ofReal_prod_of_nonneg fun j _ => gaussianPDFReal_nonneg 0 v (x j)]
  rfl

lemma heatKernelReal_symm (d : ℕ) (v : ℝ≥0) (x : Vec d) :
    heatKernelReal d v (-x) = heatKernelReal d v x := by
  unfold heatKernelReal
  refine Finset.prod_congr rfl fun j _ => ?_
  simp [gaussianPDFReal]

lemma heatKernelENNReal_symm (d : ℕ) (v : ℝ≥0) (x : Vec d) :
    heatKernelENNReal d v (-x) = heatKernelENNReal d v x := by
  rw [heatKernelENNReal_eq_ofReal, heatKernelReal_symm, ← heatKernelENNReal_eq_ofReal]

lemma heatKernelReal_eq_exp {d : ℕ} (v : ℝ≥0) (x : Vec d) :
    heatKernelReal d v x =
      ((Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹) ^ d *
        Real.exp (-(euclideanNorm x) ^ 2 / (2 * (v : ℝ))) := by
  unfold heatKernelReal
  simp_rw [gaussianPDFReal, sub_zero]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← Real.exp_sum]
  congr 2
  have hsum : ∑ j : Fin d, -(x j) ^ 2 / (2 * (v : ℝ)) =
      -(∑ j : Fin d, (x j) ^ 2) / (2 * (v : ℝ)) := by
    rw [← Finset.sum_div, Finset.sum_neg_distrib]
  rw [hsum]
  have hnn : 0 ≤ ∑ j : Fin d, (x j) ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg (x j)
  unfold euclideanNorm
  rw [Real.sq_sqrt hnn]

/-- For nonzero variance `v`, `heatMeasure d v` has Lebesgue density `heatKernelENNReal d v`. -/
lemma heatMeasure_eq_withDensity {d : ℕ} {v : ℝ≥0} (hv : v ≠ 0) :
    heatMeasure d v = (volume : Measure (Vec d)).withDensity (heatKernelENNReal d v) := by
  unfold heatMeasure
  refine Measure.pi_eq (μ := fun _ : Fin d => gaussianReal 0 v) fun s hs => ?_
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs)]
  have hvol : (volume : Measure (Vec d)) = Measure.pi (fun _ : Fin d => (volume : Measure ℝ)) :=
    volume_pi
  have hind : ∀ x : Vec d, (Set.univ.pi s).indicator (heatKernelENNReal d v) x =
      ∏ j : Fin d, (s j).indicator (gaussianPDF 0 v) (x j) := by
    intro x
    by_cases hx : x ∈ Set.univ.pi s
    · rw [Set.indicator_of_mem hx]
      unfold heatKernelENNReal
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [Set.indicator_of_mem (hx j (Set.mem_univ j))]
    · rw [Set.indicator_of_notMem hx]
      simp only [Set.mem_univ_pi, not_forall] at hx
      rcases hx with ⟨j₀, hj₀⟩
      symm
      exact Finset.prod_eq_zero (Finset.mem_univ j₀) (Set.indicator_of_notMem hj₀ (gaussianPDF 0 v))
  rw [← lintegral_indicator (MeasurableSet.univ_pi hs)]
  simp_rw [hind]
  rw [hvol, lintegral_pi_prod_fin (fun _ => (volume : Measure ℝ))
      (fun j => (s j).indicator (gaussianPDF 0 v))
      (fun j => (measurable_gaussianPDF 0 v).indicator (hs j))]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [lintegral_indicator (hs j), ← gaussianReal_apply 0 hv (s j)]

lemma heatMeasure_zero (d : ℕ) : heatMeasure d 0 = Measure.dirac 0 := by
  unfold heatMeasure
  simp_rw [gaussianReal_zero_var]
  refine Measure.pi_eq (μ := fun _ : Fin d => Measure.dirac (0 : ℝ)) fun s hs => ?_
  by_cases h0 : (0 : Vec d) ∈ Set.univ.pi s
  · rw [Measure.dirac_apply' _ (MeasurableSet.univ_pi hs), Set.indicator_of_mem h0]
    have hprod : ∏ j : Fin d, (Measure.dirac (0 : ℝ)) (s j) = 1 := by
      refine Finset.prod_eq_one fun j _ => ?_
      have hj : (0 : ℝ) ∈ s j := h0 j (Set.mem_univ j)
      rw [Measure.dirac_apply' _ (hs j), Set.indicator_of_mem hj]
      rfl
    exact hprod.symm
  · rw [Measure.dirac_apply' _ (MeasurableSet.univ_pi hs), Set.indicator_of_notMem h0]
    simp only [Set.mem_univ_pi, not_forall] at h0
    rcases h0 with ⟨j₀, hj₀⟩
    symm
    refine Finset.prod_eq_zero (Finset.mem_univ j₀) ?_
    rw [Measure.dirac_apply' _ (hs j₀), Set.indicator_of_notMem (show (0 : ℝ) ∉ s j₀ from hj₀)]

/-- Heat semigroup action on nonnegative measurable functions on `Vec d`. -/
def heatOp {d : ℕ} (v : ℝ≥0) (f : Vec d → ℝ≥0∞) (x : Vec d) : ℝ≥0∞ :=
  ∫⁻ z, f (x + z) ∂heatMeasure d v

lemma measurable_heatOp {d : ℕ} (v : ℝ≥0) {f : Vec d → ℝ≥0∞} (hf : Measurable f) :
    Measurable (heatOp v f) := by
  unfold heatOp
  have hadd : Measurable (fun p : Vec d × Vec d => f (p.1 + p.2)) :=
    hf.comp (measurable_fst.add measurable_snd)
  exact hadd.lintegral_prod_right'

lemma heatOp_zero {d : ℕ} {f : Vec d → ℝ≥0∞} (hf : Measurable f) (x : Vec d) :
    heatOp 0 f x = f x := by
  unfold heatOp
  have hfx : Measurable (fun z : Vec d => f (x + z)) := hf.comp (measurable_const.add measurable_id)
  rw [heatMeasure_zero, lintegral_dirac' _ hfx, add_zero]

lemma heatOp_eq_lintegral_kernel {d : ℕ} {v : ℝ≥0} (hv : v ≠ 0)
    {f : Vec d → ℝ≥0∞} (hf : Measurable f) (x : Vec d) :
    heatOp v f x = ∫⁻ y, f y * heatKernelENNReal d v (y - x) := by
  unfold heatOp
  have hfx : Measurable (fun z : Vec d => f (x + z)) := hf.comp (measurable_const.add measurable_id)
  rw [heatMeasure_eq_withDensity hv,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_heatKernelENNReal d v) hfx]
  have hshift := lintegral_add_left_eq_self (μ := (volume : Measure (Vec d)))
    (fun y => f y * heatKernelENNReal d v (y - x)) x
  rw [← hshift]
  refine lintegral_congr fun z => ?_
  simp only [Pi.mul_apply, add_sub_cancel_left, mul_comm]

/-! ### Section 2: Vector increment law and k-time independent increments -/

section VectorIncrements

variable {d : ℕ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  {W : Motion d Ω} {Y : ℕ → Ω → Vec d} {μ : Measure (Vec d)}

/-- The `d`-dimensional Brownian increment `W i · t - W i · s` has law `heatMeasure d (nnDist t s)`. -/
theorem vector_increment_law (hS : BrownianSample P W Y μ) (i : ℕ) (s t : ℝ≥0) :
    P.map (fun ω (j : Fin d) => W i j t ω - W i j s ω) = heatMeasure d (nnDist t.1 s.1) := by
  have hind := brownianSample_iIndepFun_coord_sub hS i s t
  have hmeas : ∀ j : Fin d, AEMeasurable (fun ω => W i j t ω - W i j s ω) P :=
    fun j => (brownianSample_aemeasurable_W_eval hS i j t).sub
      (brownianSample_aemeasurable_W_eval hS i j s)
  rw [hind.map_fun_eq_pi_map hmeas]
  unfold heatMeasure
  congr 1
  funext j
  exact ((hS.1 i j).toIsPreBrownianReal.hasLaw_sub t s).map_eq

lemma vector_increment_law_of_le (hS : BrownianSample P W Y μ) (i : ℕ)
    {s t : ℝ≥0} (hst : s ≤ t) :
    P.map (fun ω (j : Fin d) => W i j t ω - W i j s ω) = heatMeasure d (t - s) := by
  rw [vector_increment_law hS i s t]
  congr 1
  apply NNReal.eq
  rw [NNReal.coe_sub hst, coe_nnDist, Real.dist_eq]
  change |(t : ℝ) - (s : ℝ)| = (t : ℝ) - (s : ℝ)
  exact abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hst))

lemma vector_eval_law (hS : BrownianSample P W Y μ) (i : ℕ) (t : ℝ≥0) :
    P.map (fun ω (j : Fin d) => W i j t ω) = heatMeasure d t := by
  have hind := brownianSample_iIndepFun_coord_eval hS i t
  have hmeas : ∀ j : Fin d, AEMeasurable (fun ω => W i j t ω) P :=
    fun j => brownianSample_aemeasurable_W_eval hS i j t
  rw [hind.map_fun_eq_pi_map hmeas]
  unfold heatMeasure
  congr 1
  funext j
  exact ((hS.1 i j).toIsPreBrownianReal.hasLaw_eval t).map_eq

lemma lintegral_path_eval (hS : BrownianSample P W Y μ) (i : ℕ) (t : ℝ)
    {f : Vec d → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ω, f (path W Y i ω t) ∂P = ∫⁻ y, heatOp t.toNNReal f y ∂μ := by
  have : IsProbabilityMeasure P := brownianSample_isProbabilityMeasure hS
  have hY : AEMeasurable (Y i) P := (hS.2.2.2.1 i).1
  have hW : AEMeasurable (fun ω (j : Fin d) => W i j t.toNNReal ω) P :=
    AEMeasurable.of_eval fun j => brownianSample_aemeasurable_W_eval hS i j t.toNNReal
  have hind := brownianSample_indepFun_Y_W_eval hS i t.toNNReal
  have hmap : P.map (fun ω => (Y i ω, fun j : Fin d => W i j t.toNNReal ω)) =
      μ.prod (heatMeasure d t.toNNReal) := by
    rw [hind.map_prod_eq_prod_map_map hY hW, (hS.2.2.2.1 i).2, vector_eval_law hS i t.toNNReal]
  have hmeas_add : Measurable (fun p : Vec d × Vec d => f (p.1 + p.2)) :=
    hf.comp (measurable_fst.add measurable_snd)
  change ∫⁻ ω, (fun p : Vec d × Vec d => f (p.1 + p.2))
      (Y i ω, fun j : Fin d => W i j t.toNNReal ω) ∂P = _
  rw [← lintegral_map' hmeas_add.aemeasurable (hY.prodMk hW), hmap,
    lintegral_prod _ hmeas_add.aemeasurable]
  rfl

lemma lintegral_path_eval_density (hS : BrownianSample P W Y μ) (i : ℕ)
    {t : ℝ} (ht : 0 < t) {f : Vec d → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ω, f (path W Y i ω t) ∂P =
      ∫⁻ y, (∫⁻ x, f x * heatKernelENNReal d t.toNNReal (x - y)) ∂μ := by
  rw [lintegral_path_eval hS i t hf]
  refine lintegral_congr fun y => ?_
  have hne : t.toNNReal ≠ 0 := by
    intro h0
    have : t ≤ 0 := Real.toNNReal_eq_zero.mp h0
    linarith
  exact heatOp_eq_lintegral_kernel hne hf y

/-- Vector increments of path `i` along a monotone finite time grid `t : Fin (k + 1) → ℝ≥0`. -/
def vecIncr {d : ℕ} {Ω : Type} (W : Motion d Ω) (i : ℕ) {k : ℕ}
    (t : Fin (k + 1) → ℝ≥0) (m : Fin k) (ω : Ω) : Vec d :=
  fun j => W i j (t m.succ) ω - W i j (t m.castSucc) ω

lemma brownianSample_aemeasurable_vecIncr (hS : BrownianSample P W Y μ) (i : ℕ) {k : ℕ}
    (t : Fin (k + 1) → ℝ≥0) (m : Fin k) :
    AEMeasurable (vecIncr W i t m) P :=
  AEMeasurable.of_eval fun j =>
    (brownianSample_aemeasurable_W_eval hS i j (t m.succ)).sub
      (brownianSample_aemeasurable_W_eval hS i j (t m.castSucc))

/-- Along any monotone finite time grid, the `k` vector increments of `W i` are mutually
independent under `P`. -/
theorem brownianSample_iIndepFun_vecIncr (hS : BrownianSample P W Y μ) (i : ℕ) {k : ℕ}
    {t : Fin (k + 1) → ℝ≥0} (ht : Monotone t) :
    iIndepFun (vecIncr W i t) P := by
  have : IsProbabilityMeasure P := brownianSample_isProbabilityMeasure hS
  rcases dyadic_path_version hS with ⟨W', Y', hS', hW'_meas, _, _, hae⟩
  have hW'_eval : ∀ j (s : ℝ≥0), Measurable (W' i j s) := fun j s =>
    (hW'_meas i j).comp (measurable_const.prodMk measurable_id)
  let Δ : Fin d → Fin k → Ω → ℝ :=
    fun j m ω => W' i j (t m.succ) ω - W' i j (t m.castSucc) ω
  have hΔ_meas : ∀ j m, Measurable (Δ j m) :=
    fun j m => (hW'_eval j (t m.succ)).sub (hW'_eval j (t m.castSucc))
  have h1 : iIndepFun (fun (j : Fin d) (ω : Ω) (m : Fin k) => Δ j m ω) P :=
    (brownianSample_iIndepFun_coord hS' i).comp
      (fun (_ : Fin d) (f : ℝ≥0 → ℝ) (m : Fin k) => f (t m.succ) - f (t m.castSucc))
      (fun _ => Measurable.of_eval fun m : Fin k =>
        (measurable_pi_apply (t m.succ)).sub (measurable_pi_apply (t m.castSucc)))
  have h2 : ∀ j : Fin d, iIndepFun (Δ j) P :=
    fun j => (hS'.1 i j).toIsPreBrownianReal.hasIndepIncrements k t ht
  have hpair : iIndepFun (fun (p : Fin d × Fin k) ω => Δ p.1 p.2 ω) P :=
    iIndepFun_uncurry' hΔ_meas h1 h2
  have hswap : iIndepFun (fun (p : Fin k × Fin d) ω => Δ p.2 p.1 ω) P :=
    hpair.precomp Prod.swap_injective
  have _ : ∀ (m : Fin k) (j : Fin d), IsProbabilityMeasure (P.map (Δ j m)) :=
    fun m j => SharpTorus.isProbabilityMeasure_map (hΔ_meas j m).aemeasurable
  have hind_W' : iIndepFun (vecIncr W' i t) P := by
    change iIndepFun (fun (m : Fin k) (ω : Ω) (j : Fin d) => Δ j m ω) P
    rw [iIndepFun_iff_map_fun_eq_infinitePi_map (fun m => Measurable.of_eval fun j => hΔ_meas j m)]
    have hcur : ⇑(MeasurableEquiv.curry (Fin k) (Fin d) ℝ) ∘
        (fun ω (p : Fin k × Fin d) => Δ p.2 p.1 ω) =
        fun ω m j => Δ j m ω := rfl
    have hmeas_swap : Measurable (fun ω (p : Fin k × Fin d) => Δ p.2 p.1 ω) :=
      Measurable.of_eval fun p => hΔ_meas p.2 p.1
    have hmap_swap : P.map (fun ω (p : Fin k × Fin d) => Δ p.2 p.1 ω) =
        Measure.infinitePi (fun p : Fin k × Fin d => P.map (Δ p.2 p.1)) :=
      hswap.map_fun_eq_infinitePi_map (fun p => hΔ_meas p.2 p.1)
    change P.map (fun ω (m : Fin k) (j : Fin d) => Δ j m ω) =
      Measure.infinitePi (fun m : Fin k => P.map (fun ω (j : Fin d) => Δ j m ω))
    rw [← hcur, ← Measure.map_map (MeasurableEquiv.curry (Fin k) (Fin d) ℝ).measurable hmeas_swap,
      hmap_swap, Measure.infinitePi_map_curry (fun m j => P.map (Δ j m))]
    congr 1
    funext m
    have hm_coord : iIndepFun (fun j : Fin d => Δ j m) P :=
      hswap.precomp (g := fun j : Fin d => (m, j)) (fun _ _ h => (Prod.mk.inj h).2)
    exact (hm_coord.map_fun_eq_infinitePi_map (fun j => hΔ_meas j m)).symm
  refine hind_W'.congr fun m => ?_
  filter_upwards [hae] with ω hω
  funext j
  simp [vecIncr, hω.1]

lemma brownianSample_indepFun_Y_vecIncr (hS : BrownianSample P W Y μ) (i : ℕ) {k : ℕ}
    (t : Fin (k + 1) → ℝ≥0) :
    IndepFun (Y i) (fun ω (m : Fin k) => vecIncr W i t m ω) P := by
  have hψ : Measurable (fun (w : ℕ → Fin d → ℝ≥0 → ℝ) (m : Fin k) (j : Fin d) =>
      w i j (t m.succ) - w i j (t m.castSucc)) := by
    refine Measurable.of_eval fun m => Measurable.of_eval fun j => ?_
    have h1 : Measurable (fun (w : ℕ → Fin d → ℝ≥0 → ℝ) => w i j (t m.succ)) :=
      (measurable_pi_apply (t m.succ)).comp ((measurable_pi_apply j).comp (measurable_pi_apply i))
    have h2 : Measurable (fun (w : ℕ → Fin d → ℝ≥0 → ℝ) => w i j (t m.castSucc)) :=
      (measurable_pi_apply (t m.castSucc)).comp ((measurable_pi_apply j).comp (measurable_pi_apply i))
    exact h1.sub h2
  exact hS.2.2.2.2.2.comp (measurable_pi_apply i) hψ

/-- Joint distribution of `(Y i, vecIncr W i t)` along any monotone time grid. -/
theorem brownianSample_map_Y_vecIncr (hS : BrownianSample P W Y μ) (i : ℕ) {k : ℕ}
    {t : Fin (k + 1) → ℝ≥0} (ht : Monotone t) :
    P.map (fun ω => (Y i ω, fun m : Fin k => vecIncr W i t m ω)) =
      μ.prod (Measure.pi fun m : Fin k => heatMeasure d (t m.succ - t m.castSucc)) := by
  have : IsProbabilityMeasure P := brownianSample_isProbabilityMeasure hS
  have hY : AEMeasurable (Y i) P := (hS.2.2.2.1 i).1
  have hΔ : AEMeasurable (fun ω (m : Fin k) => vecIncr W i t m ω) P :=
    AEMeasurable.of_eval fun m => brownianSample_aemeasurable_vecIncr hS i t m
  rw [(brownianSample_indepFun_Y_vecIncr hS i t).map_prod_eq_prod_map_map hY hΔ,
    (hS.2.2.2.1 i).2,
    (brownianSample_iIndepFun_vecIncr hS i ht).map_fun_eq_pi_map
      (fun m => brownianSample_aemeasurable_vecIncr hS i t m)]
  congr 1
  congr 1
  funext m
  exact vector_increment_law_of_le hS i (ht (Fin.castSucc_le_succ m))

end VectorIncrements

/-! ### Section 3: Ordered k-time and two-time Markov integral formulas -/

/-- Recursive `k`-time iterated heat-semigroup integral starting at position `x` and time `t₀`. -/
def orderedChain {d : ℕ} :
    (k : ℕ) → ℝ≥0 → (Fin k → ℝ≥0) → (Fin k → Vec d → ℝ≥0∞) → Vec d → ℝ≥0∞
  | 0, _, _, _, _ => 1
  | k + 1, t₀, t, F, x =>
      heatOp (t 0 - t₀)
        (fun x₀ => F 0 x₀ * orderedChain k (t 0) (fun m => t m.succ) (fun m => F m.succ) x₀) x

lemma measurable_orderedChain {d : ℕ} :
    ∀ (k : ℕ) (t₀ : ℝ≥0) (t : Fin k → ℝ≥0) (F : Fin k → Vec d → ℝ≥0∞),
      (∀ m, Measurable (F m)) → Measurable (orderedChain k t₀ t F)
  | 0, _, _, _, _ => measurable_const
  | k + 1, t₀, t, F, hF => by
      change Measurable (heatOp (t 0 - t₀)
        (fun x₀ => F 0 x₀ * orderedChain k (t 0) (fun m => t m.succ) (fun m => F m.succ) x₀))
      exact measurable_heatOp (t 0 - t₀)
        ((hF 0).mul (measurable_orderedChain k (t 0) (fun m => t m.succ) (fun m => F m.succ)
          (fun m => hF m.succ)))

/-- Partial sums `x + ∑_{r ≤ m} z r` reconstructing positions from increments `z`. -/
def partialSum {d : ℕ} {k : ℕ} (x : Vec d) (z : Fin k → Vec d) (m : Fin k) : Vec d :=
  x + ∑ r ∈ Finset.univ.filter (fun r : Fin k => r ≤ m), z r

lemma partialSum_zero {d : ℕ} {k : ℕ} (x : Vec d) (z : Fin (k + 1) → Vec d) :
    partialSum x z 0 = x + z 0 := by
  unfold partialSum
  have hfilt : Finset.univ.filter (fun r : Fin (k + 1) => r ≤ 0) = {0} := by
    ext r
    simp
  rw [hfilt, Finset.sum_singleton]

lemma partialSum_succ {d : ℕ} {k : ℕ} (x : Vec d) (z : Fin (k + 1) → Vec d) (m : Fin k) :
    partialSum x z m.succ = partialSum (x + z 0) (fun r => z r.succ) m := by
  unfold partialSum
  rw [add_assoc]
  congr 1
  let s₀ : Finset (Fin (k + 1)) := Finset.univ.filter (fun r : Fin (k + 1) => r ≤ m.succ)
  let s₁ : Finset (Fin k) := Finset.univ.filter (fun r : Fin k => r ≤ m)
  have h0mem : (0 : Fin (k + 1)) ∈ s₀ := by
    simp [s₀]
  rw [← Finset.add_sum_erase s₀ z h0mem]
  congr 1
  symm
  refine Finset.sum_nbij Fin.succ ?_ ?_ ?_ ?_
  · intro r hr
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
    simp only [s₀, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨Fin.succ_ne_zero r, Fin.succ_le_succ_iff.mpr hr⟩
  · intro a _ b _ h
    exact Fin.succ_injective _ h
  · intro r hr
    simp only [Finset.mem_coe, s₀, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ,
      true_and] at hr
    rcases Fin.eq_succ_of_ne_zero hr.1 with ⟨r', rfl⟩
    refine ⟨r', ?_, rfl⟩
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
    exact Fin.succ_le_succ_iff.mp hr.2
  · intro _ _
    rfl

lemma measurable_partialSum {d : ℕ} {k : ℕ} (m : Fin k) :
    Measurable (fun p : Vec d × (Fin k → Vec d) => partialSum p.1 p.2 m) := by
  unfold partialSum
  refine measurable_fst.add ?_
  refine Finset.measurable_sum _ fun r _ => ?_
  exact (measurable_pi_apply r).comp measurable_snd

/-- Non-dependent `Fin.cons` helper for time grids `ℝ≥0`. -/
def consTime {k : ℕ} (t₀ : ℝ≥0) (t : Fin k → ℝ≥0) : Fin (k + 1) → ℝ≥0 :=
  Fin.cons (α := fun _ => ℝ≥0) t₀ t

/-- Pure product-measure Markov induction linking partial sums of Gaussian increments to
`orderedChain`. -/
lemma lintegral_pi_partialSum {d : ℕ} :
    ∀ (k : ℕ) (t₀ : ℝ≥0) (t : Fin k → ℝ≥0) (F : Fin k → Vec d → ℝ≥0∞),
      (∀ m, Measurable (F m)) →
      ∀ x : Vec d,
        ∫⁻ z, (∏ m : Fin k, F m (partialSum x z m))
          ∂Measure.pi (fun m : Fin k =>
            heatMeasure d (consTime t₀ t m.succ - consTime t₀ t m.castSucc)) =
          orderedChain k t₀ t F x
  | 0, _, _, _, _, _ => by
      simp only [orderedChain, Finset.univ_eq_empty, Finset.prod_empty, lintegral_const, one_mul]
      have h1 : (Set.univ : Set (Fin 0 → Vec d)) = Set.univ.pi (fun _ => Set.univ) := by
        ext z; simp
      rw [h1, Measure.pi_pi]
      simp
  | k + 1, t₀, t, F, hF, x => by
      let μs : Fin (k + 1) → Measure (Vec d) :=
        fun m => heatMeasure d (consTime t₀ t m.succ - consTime t₀ t m.castSucc)
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => Vec d) 0
      have hmp := measurePreserving_piFinSuccAbove μs 0
      let G : Vec d × (Fin k → Vec d) → ℝ≥0∞ := fun p =>
        F 0 (x + p.1) * ∏ m : Fin k, F m.succ (partialSum (x + p.1) p.2 m)
      have hG_meas : Measurable G := by
        refine ((hF 0).comp (measurable_const.add measurable_fst)).mul ?_
        refine Finset.measurable_prod Finset.univ fun m _ => ?_
        exact (hF m.succ).comp ((measurable_partialSum m).comp
          ((measurable_const.add measurable_fst).prodMk measurable_snd))
      have hcomp : ∀ z : Fin (k + 1) → Vec d,
          (∏ m : Fin (k + 1), F m (partialSum x z m)) = G (e z) := by
        intro z
        rw [Fin.prod_univ_succ, partialSum_zero]
        dsimp only [G, e, MeasurableEquiv.piFinSuccAbove_apply]
        congr 1
        refine Finset.prod_congr rfl fun m _ => ?_
        rw [partialSum_succ]
        rfl
      have hstep : ∀ m : Fin k,
          μs m.succ = heatMeasure d
            (consTime (t 0) (fun r => t r.succ) m.succ -
              consTime (t 0) (fun r => t r.succ) m.castSucc) := by
        intro m
        cases k with
        | zero => exact Fin.elim0 m
        | succ k' =>
            dsimp only [μs, consTime]
            cases m using Fin.cases with
            | zero => rfl
            | succ r => rfl
      simp_rw [hcomp]
      rw [hmp.lintegral_comp hG_meas, lintegral_prod _ hG_meas.aemeasurable]
      change ∫⁻ z₀, (∫⁻ zt, G (z₀, zt) ∂Measure.pi (fun m : Fin k => μs (Fin.succAbove 0 m)))
          ∂μs 0 =
        heatOp (t 0 - t₀)
          (fun x₀ => F 0 x₀ * orderedChain k (t 0) (fun m => t m.succ) (fun m => F m.succ) x₀) x
      unfold heatOp
      have hμ0 : μs 0 = heatMeasure d (t 0 - t₀) := by simp [μs, consTime]
      rw [hμ0]
      refine lintegral_congr fun z₀ => ?_
      have hpull : ∫⁻ zt, G (z₀, zt) ∂Measure.pi (fun m : Fin k => μs (Fin.succAbove 0 m)) =
          F 0 (x + z₀) *
            ∫⁻ zt, (∏ m : Fin k, F m.succ (partialSum (x + z₀) zt m))
              ∂Measure.pi (fun m : Fin k => μs (Fin.succAbove 0 m)) := by
        dsimp only [G]
        rw [lintegral_const_mul]
        refine Finset.measurable_prod Finset.univ fun m _ => ?_
        exact (hF m.succ).comp ((measurable_partialSum m).comp (measurable_const.prodMk measurable_id))
      rw [hpull]
      congr 1
      have hpi_eq : Measure.pi (fun m : Fin k => μs (Fin.succAbove 0 m)) =
          Measure.pi (fun m : Fin k =>
            heatMeasure d (consTime (t 0) (fun r => t r.succ) m.succ -
              consTime (t 0) (fun r => t r.succ) m.castSucc)) := by
        congr 1
        funext m
        simpa [Fin.succAbove_zero] using hstep m
      rw [hpi_eq]
      exact lintegral_pi_partialSum k (t 0) (fun r => t r.succ) (fun r => F r.succ)
        (fun r => hF r.succ) (x + z₀)

lemma telescope_vecIncr {d : ℕ} {Ω : Type} (W : Motion d Ω) (Y : ℕ → Ω → Vec d)
    (i : ℕ) {k : ℕ} (t : Fin k → ℝ≥0) (ω : Ω)
    (h0 : ∀ j : Fin d, W i j 0 ω = 0) (m : Fin k) :
    partialSum (Y i ω) (fun r => vecIncr W i (consTime 0 t) r ω) m =
      path W Y i ω (t m : ℝ) := by
  ext j
  simp only [partialSum, path, Real.toNNReal_coe, Pi.add_apply, Finset.sum_apply, vecIncr]
  congr 1
  have htel : ∀ n : ℕ, (hn : n < k) →
      ∑ r ∈ Finset.univ.filter (fun r : Fin k => r ≤ ⟨n, hn⟩),
        (W i j (consTime 0 t r.succ) ω - W i j (consTime 0 t r.castSucc) ω) =
        W i j (t ⟨n, hn⟩) ω := by
    intro n
    induction n with
    | zero =>
        intro hn
        have hfilt : Finset.univ.filter (fun r : Fin k => r ≤ ⟨0, hn⟩) = {⟨0, hn⟩} := by
          ext r
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff,
            Fin.le_def]
          omega
        rw [hfilt, Finset.sum_singleton]
        change W i j (t ⟨0, hn⟩) ω - W i j 0 ω = W i j (t ⟨0, hn⟩) ω
        rw [h0 j, sub_zero]
    | succ n ih =>
        intro hn
        have hn' : n < k := Nat.lt_of_succ_lt hn
        have hsplit : Finset.univ.filter (fun r : Fin k => r ≤ ⟨n + 1, hn⟩) =
            insert ⟨n + 1, hn⟩ (Finset.univ.filter (fun r : Fin k => r ≤ ⟨n, hn'⟩)) := by
          ext r
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff,
            Fin.le_def]
          omega
        have hnotmem : (⟨n + 1, hn⟩ : Fin k) ∉
            Finset.univ.filter (fun r : Fin k => r ≤ ⟨n, hn'⟩) := by
          simp [Fin.le_def]
        rw [hsplit, Finset.sum_insert hnotmem, ih hn']
        have hsucc : consTime 0 t (⟨n + 1, hn⟩ : Fin k).succ = t ⟨n + 1, hn⟩ := rfl
        have hcast : consTime 0 t (⟨n + 1, hn⟩ : Fin k).castSucc = t ⟨n, hn'⟩ := rfl
        rw [hsucc, hcast]
        ring
  exact htel m.1 m.2

lemma monotone_consTime_zero {k : ℕ} {t : Fin k → ℝ≥0} (ht : Monotone t) :
    Monotone (consTime 0 t) := by
  intro a b hab
  cases a using Fin.cases with
  | zero => simp [consTime]
  | succ a' =>
      cases b using Fin.cases with
      | zero => exact absurd hab (by simp)
      | succ b' =>
          simp only [consTime, Fin.cons_succ]
          exact ht (Fin.succ_le_succ_iff.mp hab)

section OrderedFormulas

variable {d : ℕ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  {W : Motion d Ω} {Y : ℕ → Ω → Vec d} {μ : Measure (Vec d)}

/-- Full ordered `k`-time expectation formula for free Brownian paths under `BrownianSample`. -/
theorem ordered_k_time_formula (hS : BrownianSample P W Y μ) (i : ℕ) {k : ℕ}
    {t : Fin k → ℝ≥0} (ht : Monotone t) {F : Fin k → Vec d → ℝ≥0∞}
    (hF : ∀ m, Measurable (F m)) :
    ∫⁻ ω, (∏ m : Fin k, F m (path W Y i ω (t m : ℝ))) ∂P =
      ∫⁻ y, orderedChain k 0 t F y ∂μ := by
  have : IsProbabilityMeasure P := brownianSample_isProbabilityMeasure hS
  have h0 : ∀ᵐ ω ∂P, ∀ j : Fin d, W i j 0 ω = 0 :=
    MeasureTheory.ae_all_iff.mpr fun j => (hS.1 i j).toIsPreBrownianReal.eval_zero_ae_eq_zero
  let Φ : Vec d × (Fin k → Vec d) → ℝ≥0∞ :=
    fun p => ∏ m : Fin k, F m (partialSum p.1 p.2 m)
  have hΦ_meas : Measurable Φ :=
    Finset.measurable_prod Finset.univ fun m _ => (hF m).comp (measurable_partialSum m)
  have hpair_meas : AEMeasurable
      (fun ω => (Y i ω, fun m : Fin k => vecIncr W i (consTime 0 t) m ω)) P :=
    (hS.2.2.2.1 i).1.prodMk
      (AEMeasurable.of_eval fun m => brownianSample_aemeasurable_vecIncr hS i (consTime 0 t) m)
  have hae : (fun ω => ∏ m : Fin k, F m (path W Y i ω (t m : ℝ))) =ᵐ[P]
      fun ω => Φ (Y i ω, fun m : Fin k => vecIncr W i (consTime 0 t) m ω) := by
    filter_upwards [h0] with ω hω
    dsimp [Φ]
    refine Finset.prod_congr rfl fun m _ => ?_
    rw [telescope_vecIncr W Y i t ω hω m]
  rw [lintegral_congr_ae hae,
    ← lintegral_map' hΦ_meas.aemeasurable hpair_meas,
    brownianSample_map_Y_vecIncr hS i (monotone_consTime_zero ht),
    lintegral_prod _ hΦ_meas.aemeasurable]
  refine lintegral_congr fun y => ?_
  exact lintegral_pi_partialSum k 0 t F hF y

/-- Ordered two-time formula in semigroup form for `0 ≤ s ≤ t`. -/
theorem ordered_two_time_heatOp (hS : BrownianSample P W Y μ) (i : ℕ)
    {s t : ℝ≥0} (hst : s ≤ t) {F₁ F₂ : Vec d → ℝ≥0∞}
    (hF₁ : Measurable F₁) (hF₂ : Measurable F₂) :
    ∫⁻ ω, F₁ (path W Y i ω (s : ℝ)) * F₂ (path W Y i ω (t : ℝ)) ∂P =
      ∫⁻ y, heatOp s (fun x₁ => F₁ x₁ * heatOp (t - s) F₂ x₁) y ∂μ := by
  let τ : Fin 2 → ℝ≥0 := ![s, t]
  have hτ : Monotone τ := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all [τ]
  let F : Fin 2 → Vec d → ℝ≥0∞ := ![F₁, F₂]
  have hF : ∀ m : Fin 2, Measurable (F m) := by
    intro m
    fin_cases m
    · exact hF₁
    · exact hF₂
  have h := ordered_k_time_formula hS i hτ hF
  simpa [τ, F, Fin.prod_univ_two, orderedChain, heatOp] using h

/-- Explicit two-time transition-density integral for `0 < s < t`. -/
theorem ordered_two_time_formula (hS : BrownianSample P W Y μ) (i : ℕ)
    {s t : ℝ≥0} (hs : 0 < s) (hst : s < t) {F₁ F₂ : Vec d → ℝ≥0∞}
    (hF₁ : Measurable F₁) (hF₂ : Measurable F₂) :
    ∫⁻ ω, F₁ (path W Y i ω (s : ℝ)) * F₂ (path W Y i ω (t : ℝ)) ∂P =
      ∫⁻ y, (∫⁻ x₁, F₁ x₁ *
        (∫⁻ x₂, F₂ x₂ * heatKernelENNReal d (t - s) (x₂ - x₁)) *
        heatKernelENNReal d s (x₁ - y)) ∂μ := by
  rw [ordered_two_time_heatOp hS i hst.le hF₁ hF₂]
  have hs0 : s ≠ 0 := hs.ne'
  have hts0 : t - s ≠ 0 := (tsub_pos_of_lt hst).ne'
  have hmul : Measurable (fun x₁ : Vec d => F₁ x₁ * heatOp (t - s) F₂ x₁) :=
    hF₁.mul (measurable_heatOp (t - s) hF₂)
  refine lintegral_congr fun y => ?_
  rw [heatOp_eq_lintegral_kernel hs0 hmul]
  refine lintegral_congr fun x₁ => ?_
  rw [heatOp_eq_lintegral_kernel hts0 hF₂]

end OrderedFormulas

/-! ### Section 4: Torus wraparound stationarity, first moment, and exact second moment -/

/-- Coordinatewise fractional-part projection `ℝ^d → [0, 1)^d`. -/
def wrapCube {d : ℕ} (x : Vec d) : Vec d :=
  fun j => Int.fract (x j)

lemma measurable_wrapCube (d : ℕ) : Measurable (wrapCube (d := d)) :=
  Measurable.of_eval fun j => measurable_fract.comp (measurable_pi_apply j)

lemma wrapCube_add_wrapCube {d : ℕ} (x z : Vec d) :
    wrapCube (wrapCube x + z) = wrapCube (x + z) := by
  funext j
  simp only [wrapCube, Pi.add_apply]
  have h1 : Int.fract (x j) + z j = (x j + z j) + (-(⌊x j⌋ : ℤ) : ℝ) := by
    rw [Int.fract]; ring
  rw [h1]
  simpa [Int.cast_neg] using Int.fract_add_intCast (x j + z j) (-⌊x j⌋)

lemma wrapCube_mem_fundamentalCube {d : ℕ} (x : Vec d) :
    wrapCube x ∈ fundamentalCube d := by
  intro j
  exact ⟨Int.fract_nonneg (x j), Int.fract_lt_one (x j)⟩

lemma measurableSet_fundamentalCube (d : ℕ) : MeasurableSet (fundamentalCube d) := by
  have heq : fundamentalCube d = Set.univ.pi (fun _ : Fin d => Set.Ico (0 : ℝ) 1) := by
    ext x
    simp [fundamentalCube, Set.mem_Ico]
  rw [heq]
  exact MeasurableSet.univ_pi fun _ => measurableSet_Ico

lemma volume_restrict_fundamentalCube (d : ℕ) :
    (volume : Measure (Vec d)).restrict (fundamentalCube d) =
      Measure.pi fun _ : Fin d => (volume : Measure ℝ).restrict (Set.Ico (0 : ℝ) 1) := by
  have heq : fundamentalCube d = Set.univ.pi (fun _ : Fin d => Set.Ico (0 : ℝ) 1) := by
    ext x
    simp [fundamentalCube, Set.mem_Ico]
  rw [heq, volume_pi, Measure.restrict_pi_pi]

lemma volume_fundamentalCube (d : ℕ) :
    (volume : Measure (Vec d)) (fundamentalCube d) = 1 := by
  have heq : fundamentalCube d = Set.univ.pi (fun _ : Fin d => Set.Ico (0 : ℝ) 1) := by
    ext x
    simp [fundamentalCube, Set.mem_Ico]
  rw [heq, volume_pi, Measure.pi_pi]
  simp [Real.volume_Ico]

/-- One-dimensional rotation `x ↦ Int.fract (x + c)` preserves Lebesgue measure on `[0, 1)`. -/
lemma measurePreserving_fract_add (c : ℝ) :
    MeasurePreserving (fun x : ℝ => Int.fract (x + c))
      ((volume : Measure ℝ).restrict (Set.Ico (0 : ℝ) 1))
      ((volume : Measure ℝ).restrict (Set.Ico (0 : ℝ) 1)) := by
  have hm : Measurable (fun x : ℝ => Int.fract (x + c)) :=
    measurable_fract.comp (measurable_id.add measurable_const)
  refine ⟨hm, ?_⟩
  ext s hs
  rw [Measure.map_apply hm hs, Measure.restrict_apply (hm hs), Measure.restrict_apply hs]
  let a : ℝ := Int.fract c
  have ha0 : 0 ≤ a := Int.fract_nonneg c
  have ha1 : a < 1 := Int.fract_lt_one c
  have hfract_shift : ∀ x : ℝ, Int.fract (x + c) = Int.fract (x + a) := by
    intro x
    have hc : x + c = (x + a) + (⌊c⌋ : ℝ) := by
      dsimp [a]; rw [Int.fract]; ring
    rw [hc, Int.fract_add_intCast]
  have hsplit : Set.Ico (0 : ℝ) 1 = Set.Ico (0 : ℝ) (1 - a) ∪ Set.Ico (1 - a) 1 := by
    ext x
    simp only [Set.mem_Ico, Set.mem_union]
    constructor
    · intro ⟨h0, h1⟩
      by_cases hx : x < 1 - a
      · exact Or.inl ⟨h0, hx⟩
      · exact Or.inr ⟨not_lt.mp hx, h1⟩
    · rintro (⟨h0, h1⟩ | ⟨h0, h1⟩) <;> constructor <;> linarith
  have hdisj : Disjoint (Set.Ico (0 : ℝ) (1 - a)) (Set.Ico (1 - a) 1) := by
    rw [Set.disjoint_left]
    intro x hx1 hx2
    linarith [hx1.2, hx2.1]
  have h1 : (fun x : ℝ => Int.fract (x + c)) ⁻¹' s ∩ Set.Ico (0 : ℝ) (1 - a) =
      (fun x : ℝ => x + a) ⁻¹' (s ∩ Set.Ico a 1) := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ico]
    constructor
    · intro ⟨hxs, hx0, hx1⟩
      rw [hfract_shift x, Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩] at hxs
      exact ⟨hxs, by linarith, by linarith⟩
    · intro ⟨hxs, hxa0, hxa1⟩
      have hx0 : 0 ≤ x := by linarith
      have hx1 : x < 1 - a := by linarith
      rw [hfract_shift x, Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩]
      exact ⟨hxs, hx0, hx1⟩
  have h2 : (fun x : ℝ => Int.fract (x + c)) ⁻¹' s ∩ Set.Ico (1 - a) 1 =
      (fun x : ℝ => x + (a - 1)) ⁻¹' (s ∩ Set.Ico (0 : ℝ) a) := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ico]
    constructor
    · intro ⟨hxs, hx0, hx1⟩
      have hfr : Int.fract (x + a) = x + (a - 1) := by
        have hEq : x + a = (x + (a - 1)) + ((1 : ℤ) : ℝ) := by push_cast; ring
        rw [hEq, Int.fract_add_intCast, Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩]
      rw [hfract_shift x, hfr] at hxs
      exact ⟨hxs, by linarith, by linarith⟩
    · intro ⟨hxs, hxa0, hxa1⟩
      have hx0 : 1 - a ≤ x := by linarith
      have hx1 : x < 1 := by linarith
      have hfr : Int.fract (x + a) = x + (a - 1) := by
        have hEq : x + a = (x + (a - 1)) + ((1 : ℤ) : ℝ) := by push_cast; ring
        rw [hEq, Int.fract_add_intCast, Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩]
      rw [hfract_shift x, hfr]
      exact ⟨hxs, hx0, hx1⟩
  have hsplit_s : s ∩ Set.Ico (0 : ℝ) 1 = (s ∩ Set.Ico a 1) ∪ (s ∩ Set.Ico (0 : ℝ) a) := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_Ico, Set.mem_union]
    constructor
    · intro ⟨hxs, hx0, hx1⟩
      by_cases hxa : x < a
      · exact Or.inr ⟨hxs, hx0, hxa⟩
      · exact Or.inl ⟨hxs, not_lt.mp hxa, hx1⟩
    · rintro (⟨hxs, h0, h1⟩ | ⟨hxs, h0, h1⟩) <;> exact ⟨hxs, by linarith, by linarith⟩
  have hdisj_s : Disjoint (s ∩ Set.Ico a 1) (s ∩ Set.Ico (0 : ℝ) a) := by
    rw [Set.disjoint_left]
    intro x hx1 hx2
    linarith [hx1.2.1, hx2.2.2]
  conv_lhs => rw [hsplit]
  rw [Set.inter_union_distrib_left,
    measure_union (hdisj.mono Set.inter_subset_right Set.inter_subset_right)
      ((hm hs).inter measurableSet_Ico),
    h1, h2, measure_preimage_add_right, measure_preimage_add_right,
    ← measure_union hdisj_s (hs.inter measurableSet_Ico), ← hsplit_s]

/-- Translation on the flat torus `x ↦ wrapCube (x + z)` preserves Lebesgue measure on
`fundamentalCube d`. -/
lemma measurePreserving_wrapCube_add {d : ℕ} (z : Vec d) :
    MeasurePreserving (fun x : Vec d => wrapCube (x + z))
      ((volume : Measure (Vec d)).restrict (fundamentalCube d))
      ((volume : Measure (Vec d)).restrict (fundamentalCube d)) := by
  have hm : Measurable (fun x : Vec d => wrapCube (x + z)) :=
    (measurable_wrapCube d).comp (measurable_id.add measurable_const)
  refine ⟨hm, ?_⟩
  rw [volume_restrict_fundamentalCube d]
  have hcomp : (fun x : Vec d => wrapCube (x + z)) =
      fun x (j : Fin d) => Int.fract (x j + z j) := rfl
  rw [hcomp]
  have h1 : ∀ j : Fin d,
      Measure.map (fun r : ℝ => Int.fract (r + z j))
        ((volume : Measure ℝ).restrict (Set.Ico (0 : ℝ) 1)) =
        (volume : Measure ℝ).restrict (Set.Ico (0 : ℝ) 1) :=
    fun j => (measurePreserving_fract_add (z j)).map_eq
  have hpi := Measure.pi_map_pi
    (μ := fun _ : Fin d => (volume : Measure ℝ).restrict (Set.Ico (0 : ℝ) 1))
    (f := fun (j : Fin d) (r : ℝ) => Int.fract (r + z j))
    (fun j => (measurable_fract.comp (measurable_id.add measurable_const)).aemeasurable)
  rw [hpi]
  congr 1
  funext j
  exact h1 j

section TorusMoments

variable {d : ℕ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  {W : Motion d Ω} {Y : ℕ → Ω → Vec d}

/-- Stationarity of torus Brownian motion started uniformly on `fundamentalCube d`:
for every time `t : ℝ`, `wrapCube (path W Y 0 ω t)` is uniform on `fundamentalCube d`. -/
theorem torus_position_law
    (hS : BrownianSample P W Y ((volume : Measure (Vec d)).restrict (fundamentalCube d)))
    (t : ℝ) :
    P.map (fun ω => wrapCube (path W Y 0 ω t)) =
      (volume : Measure (Vec d)).restrict (fundamentalCube d) := by
  ext s hs
  have hmeas_pt : AEMeasurable (fun ω => wrapCube (path W Y 0 ω t)) P :=
    (measurable_wrapCube d).comp_aemeasurable
      (AEMeasurable.of_eval fun j =>
        ((measurable_pi_apply j).comp_aemeasurable (hS.2.2.2.1 0).1).add
          (brownianSample_aemeasurable_W_eval hS 0 j t.toNNReal))
  have hind : Measurable (s.indicator (1 : Vec d → ℝ≥0∞)) := measurable_const.indicator hs
  have hcomp_meas : Measurable (fun x : Vec d => s.indicator (1 : Vec d → ℝ≥0∞) (wrapCube x)) :=
    hind.comp (measurable_wrapCube d)
  rw [← lintegral_indicator_one hs, lintegral_map' hind.aemeasurable hmeas_pt,
    lintegral_path_eval hS 0 t hcomp_meas]
  unfold heatOp
  have hmeas_prod : Measurable (fun p : Vec d × Vec d =>
      s.indicator (1 : Vec d → ℝ≥0∞) (wrapCube (p.1 + p.2))) :=
    hcomp_meas.comp (measurable_fst.add measurable_snd)
  rw [← lintegral_prod _ hmeas_prod.aemeasurable, lintegral_prod_symm' _ hmeas_prod]
  have hinner : ∀ z : Vec d,
      ∫⁻ y in fundamentalCube d, s.indicator (1 : Vec d → ℝ≥0∞) (wrapCube (y + z)) =
        (volume : Measure (Vec d)).restrict (fundamentalCube d) s := by
    intro z
    have hmp := measurePreserving_wrapCube_add z
    rw [← lintegral_indicator_one hs, ← hmp.lintegral_comp hind]
  simp_rw [hinner, lintegral_const, measure_univ, mul_one]

/-- Exact first moment of `torusOccupation` tested against any nonnegative measurable function. -/
theorem torus_first_moment
    (hS : BrownianSample P W Y ((volume : Measure (Vec d)).restrict (fundamentalCube d)))
    (T : ℝ) {f : Vec d → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ω, (∫⁻ x, f x ∂(torusOccupation W Y T ω)) ∂P =
      ENNReal.ofReal T * ∫⁻ x in fundamentalCube d, f x := by
  rw [brownianSample_lintegral_torusOccupation hS T hf]
  have hconst : ∀ t : ℝ,
      ∫⁻ ω, f (wrapCube (path W Y 0 ω t)) ∂P = ∫⁻ x in fundamentalCube d, f x := by
    intro t
    have hmeas_pt : AEMeasurable (fun ω => wrapCube (path W Y 0 ω t)) P :=
      (measurable_wrapCube d).comp_aemeasurable
        (AEMeasurable.of_eval fun j =>
          ((measurable_pi_apply j).comp_aemeasurable (hS.2.2.2.1 0).1).add
            (brownianSample_aemeasurable_W_eval hS 0 j t.toNNReal))
    rw [← lintegral_map' hf.aemeasurable hmeas_pt, torus_position_law hS t]
  have heq : (fun t : ℝ => ∫⁻ ω, f (fun j => Int.fract (path W Y 0 ω t j)) ∂P) =
      fun _ => ∫⁻ x in fundamentalCube d, f x := funext hconst
  rw [heq, lintegral_const, Measure.restrict_apply_univ, Real.volume_Icc, sub_zero, mul_comm]

/-- Exact first moment of `torusOccupation` on measurable sets. -/
theorem torus_first_moment_apply
    (hS : BrownianSample P W Y ((volume : Measure (Vec d)).restrict (fundamentalCube d)))
    (T : ℝ) {s : Set (Vec d)} (hs : MeasurableSet s) :
    ∫⁻ ω, torusOccupation W Y T ω s ∂P =
      ENNReal.ofReal T * (volume : Measure (Vec d)) (s ∩ fundamentalCube d) := by
  have hind : Measurable (s.indicator (1 : Vec d → ℝ≥0∞)) := measurable_const.indicator hs
  have h1 : ∀ ω, torusOccupation W Y T ω s =
      ∫⁻ x, s.indicator (1 : Vec d → ℝ≥0∞) x ∂(torusOccupation W Y T ω) := by
    intro ω
    rw [lintegral_indicator_one hs]
  simp_rw [h1]
  rw [torus_first_moment hS T hind, lintegral_indicator_one hs, Measure.restrict_apply hs]

/-- Deterministic total mass of `torusOccupation W Y T ω` on `fundamentalCube d` is `ENNReal.ofReal T`. -/
lemma torusOccupation_fundamentalCube
    {d : ℕ} {Ω : Type} [MeasurableSpace Ω]
    (W : Motion d Ω) (Y : ℕ → Ω → Vec d) (T : ℝ) (ω : Ω)
    (hcont : ∀ j : Fin d, Continuous (fun t : ℝ≥0 => W 0 j t ω)) :
    torusOccupation W Y T ω (fundamentalCube d) = ENNReal.ofReal T := by
  unfold torusOccupation
  have hm : Measurable (fun (t : ℝ) j => Int.fract (path W Y 0 ω t j)) :=
    Measurable.of_eval fun j =>
      measurable_fract.comp
        (measurable_const.add ((hcont j).measurable.comp continuous_real_toNNReal.measurable))
  rw [Measure.map_apply hm (measurableSet_fundamentalCube d)]
  have hpre : (fun (t : ℝ) j => Int.fract (path W Y 0 ω t j)) ⁻¹' fundamentalCube d = Set.univ := by
    ext t
    simp only [Set.mem_preimage, Set.mem_univ, iff_true]
    exact wrapCube_mem_fundamentalCube (path W Y 0 ω t)
  rw [hpre, Measure.restrict_apply_univ, Real.volume_Icc, sub_zero]

/-- Stationary ordered two-time formula on the flat torus for `0 ≤ s ≤ t`:
the expectation depends only on the time lag `t - s`. -/
theorem torus_two_time_formula
    (hS : BrownianSample P W Y ((volume : Measure (Vec d)).restrict (fundamentalCube d)))
    {s t : ℝ≥0} (hst : s ≤ t) {F₁ F₂ : Vec d → ℝ≥0∞}
    (hF₁ : Measurable F₁) (hF₂ : Measurable F₂) :
    ∫⁻ ω, F₁ (wrapCube (path W Y 0 ω (s : ℝ))) * F₂ (wrapCube (path W Y 0 ω (t : ℝ))) ∂P =
      ∫⁻ x in fundamentalCube d, F₁ x * heatOp (t - s) (F₂ ∘ wrapCube) x := by
  have h := ordered_two_time_heatOp hS 0 hst
    (hF₁.comp (measurable_wrapCube d)) (hF₂.comp (measurable_wrapCube d))
  dsimp only [Function.comp_apply] at h
  rw [h]
  let g : Vec d → ℝ≥0∞ := fun x => F₁ x * heatOp (t - s) (F₂ ∘ wrapCube) x
  have hg : Measurable g :=
    hF₁.mul (measurable_heatOp (t - s) (hF₂.comp (measurable_wrapCube d)))
  have hwrap : ∀ x : Vec d,
      F₁ (wrapCube x) * heatOp (t - s) (F₂ ∘ wrapCube) x = g (wrapCube x) := by
    intro x
    dsimp only [g, heatOp]
    congr 1
    refine lintegral_congr fun z => ?_
    simp only [Function.comp_apply, wrapCube_add_wrapCube]
  have houter : ∀ y : Vec d,
      heatOp s (fun x₁ => F₁ (wrapCube x₁) * heatOp (t - s) (F₂ ∘ wrapCube) x₁) y =
        ∫⁻ z, g (wrapCube (y + z)) ∂heatMeasure d s := by
    intro y
    unfold heatOp
    refine lintegral_congr fun z => ?_
    exact hwrap (y + z)
  simp_rw [houter]
  have hmeas_prod : Measurable (fun p : Vec d × Vec d => g (wrapCube (p.1 + p.2))) :=
    (hg.comp (measurable_wrapCube d)).comp (measurable_fst.add measurable_snd)
  rw [← lintegral_prod _ hmeas_prod.aemeasurable, lintegral_prod_symm' _ hmeas_prod]
  have hinner : ∀ z : Vec d,
      ∫⁻ y in fundamentalCube d, g (wrapCube (y + z)) = ∫⁻ x in fundamentalCube d, g x := by
    intro z
    exact (measurePreserving_wrapCube_add z).lintegral_comp hg
  simp_rw [hinner, lintegral_const, measure_univ, mul_one]
  rfl

/-- Exact second moment of `torusOccupation` tested against a nonnegative measurable function `f`,
recovering the exact symmetry factor of `2` over the time simplex `0 ≤ s ≤ t ≤ T`. -/
theorem torus_second_moment_formula
    (hS : BrownianSample P W Y ((volume : Measure (Vec d)).restrict (fundamentalCube d)))
    (T : ℝ) {f : Vec d → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ω, (∫⁻ x, f x ∂(torusOccupation W Y T ω)) ^ 2 ∂P =
      2 * ∫⁻ s in Set.Icc (0 : ℝ) T, ∫⁻ t in Set.Icc s T,
        ∫⁻ x in fundamentalCube d, f x * heatOp (t.toNNReal - s.toNNReal) (f ∘ wrapCube) x := by
  have : IsProbabilityMeasure P := brownianSample_isProbabilityMeasure hS
  let W' := dyadicMotionVersion hS
  let Y' := dyadicInitialVersion hS
  have hae := ae_dyadicVersion_eq hS
  have hpath_meas : Measurable (fun p : ℝ × Ω => wrapCube (path W' Y' 0 p.2 p.1)) :=
    (measurable_wrapCube d).comp (measurable_path_dyadicVersion hS 0)
  have hf_meas : Measurable (fun p : ℝ × Ω => f (wrapCube (path W' Y' 0 p.2 p.1))) :=
    hf.comp hpath_meas
  let μT : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) T)
  have hsq : ∫⁻ ω, (∫⁻ x, f x ∂(torusOccupation W Y T ω)) ^ 2 ∂P =
      ∫⁻ ω, (∫⁻ p : ℝ × ℝ,
        f (wrapCube (path W' Y' 0 ω p.1)) * f (wrapCube (path W' Y' 0 ω p.2)) ∂μT.prod μT) ∂P := by
    refine lintegral_congr_ae ?_
    filter_upwards [hae] with ω hω
    have hfun : (fun (t : ℝ) j => Int.fract (path W Y 0 ω t j)) =
        fun t => wrapCube (path W' Y' 0 ω t) := by
      funext t j
      simp [wrapCube, path, W', Y', hω.1, hω.2]
    have hω_meas : Measurable (fun t : ℝ => wrapCube (path W' Y' 0 ω t)) :=
      hpath_meas.comp (measurable_id.prodMk measurable_const)
    have hfw : Measurable (fun t : ℝ => f (wrapCube (path W' Y' 0 ω t))) := hf.comp hω_meas
    unfold torusOccupation
    rw [hfun, lintegral_map hf hω_meas, pow_two]
    exact (lintegral_prod_mul (μ := μT) (ν := μT) hfw.aemeasurable hfw.aemeasurable).symm
  have hjoint : Measurable (fun q : (ℝ × ℝ) × Ω =>
      f (wrapCube (path W' Y' 0 q.2 q.1.1)) * f (wrapCube (path W' Y' 0 q.2 q.1.2))) :=
    (hf_meas.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).mul
      (hf_meas.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
  rw [hsq, ← lintegral_prod_symm' (μ := μT.prod μT) (ν := P) _ hjoint,
    lintegral_prod _ hjoint.aemeasurable]
  let G : ℝ × ℝ → ℝ≥0∞ := fun p =>
    ∫⁻ ω, f (wrapCube (path W Y 0 ω p.1)) * f (wrapCube (path W Y 0 ω p.2)) ∂P
  have hG_eq : ∀ p : ℝ × ℝ,
      ∫⁻ ω, f (wrapCube (path W' Y' 0 ω p.1)) * f (wrapCube (path W' Y' 0 ω p.2)) ∂P = G p := by
    intro p
    refine lintegral_congr_ae ?_
    filter_upwards [hae] with ω hω
    have hp1 : path W' Y' 0 ω p.1 = path W Y 0 ω p.1 := by
      funext j; simp [path, W', Y', hω.1, hω.2]
    have hp2 : path W' Y' 0 ω p.2 = path W Y 0 ω p.2 := by
      funext j; simp [path, W', Y', hω.1, hω.2]
    rw [hp1, hp2]
  simp_rw [hG_eq]
  have hG_meas : Measurable G := by
    have heqG : G = fun p => ∫⁻ ω,
        f (wrapCube (path W' Y' 0 ω p.1)) * f (wrapCube (path W' Y' 0 ω p.2)) ∂P :=
      funext fun p => (hG_eq p).symm
    rw [heqG]
    exact hjoint.lintegral_prod_right'
  let U : Set (ℝ × ℝ) := {p | p.1 ≤ p.2}
  let L : Set (ℝ × ℝ) := {p | p.2 < p.1}
  have hU_meas : MeasurableSet U := measurableSet_le measurable_fst measurable_snd
  have hL_meas : MeasurableSet L := measurableSet_lt measurable_snd measurable_fst
  have hunion : U ∪ L = Set.univ := by
    ext p
    simp only [U, L, Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact le_or_gt p.1 p.2
  have hdisj : Disjoint U L := by
    rw [Set.disjoint_left]
    intro p hp1 hp2
    exact not_lt.mpr (show p.1 ≤ p.2 from hp1) (show p.2 < p.1 from hp2)
  rw [← setLIntegral_univ, ← hunion, lintegral_union hL_meas hdisj]
  have hswap_eq : ∫⁻ p in L, G p ∂μT.prod μT = ∫⁻ p in U, G p ∂μT.prod μT := by
    have hdiag : (μT.prod μT) {p : ℝ × ℝ | p.1 = p.2} = 0 := by
      have hmeas_diag : MeasurableSet {p : ℝ × ℝ | p.1 = p.2} :=
        measurableSet_eq_fun measurable_fst measurable_snd
      rw [Measure.prod_apply hmeas_diag]
      have hzero : ∀ s : ℝ, μT (Prod.mk s ⁻¹' {p : ℝ × ℝ | p.1 = p.2}) = 0 := by
        intro s
        have hsing : Prod.mk s ⁻¹' {p : ℝ × ℝ | p.1 = p.2} = {s} := by
          ext t; simp [eq_comm]
        rw [hsing, Measure.restrict_apply (measurableSet_singleton s)]
        exact measure_mono_null Set.inter_subset_left Real.volume_singleton
      simp_rw [hzero, lintegral_zero]
    have hsymm : ∀ p : ℝ × ℝ, G (Prod.swap p) = G p := by
      intro p
      dsimp only [G, Prod.swap]
      refine lintegral_congr fun ω => mul_comm _ _
    have hmp_swap := Measure.measurePreserving_swap (μ := μT) (ν := μT)
    let U' : Set (ℝ × ℝ) := {p | p.1 < p.2}
    have hU'_meas : MeasurableSet U' := measurableSet_lt measurable_fst measurable_snd
    have h1 : ∫⁻ p in L, G p ∂μT.prod μT = ∫⁻ p in U', G p ∂μT.prod μT := by
      rw [← lintegral_indicator hL_meas, ← lintegral_indicator hU'_meas,
        ← hmp_swap.lintegral_comp (hG_meas.indicator hU'_meas)]
      refine lintegral_congr fun p => ?_
      by_cases hp : p.2 < p.1
      · simp [L, U', hp, hsymm p]
      · simp [L, U', hp]
    rw [h1]
    refine setLIntegral_congr ?_
    have hdiff : U' =ᵐ[μT.prod μT] U := by
      refine Filter.Eventually.mono (compl_mem_ae_iff.mpr hdiag) ?_
      intro p hp
      have hne : p.1 ≠ p.2 := hp
      exact (⟨le_of_lt, fun hle => lt_of_le_of_ne hle hne⟩ : p.1 < p.2 ↔ p.1 ≤ p.2)
    exact hdiff
  rw [hswap_eq, ← two_mul]
  congr 1
  rw [← lintegral_indicator hU_meas, lintegral_prod _ (hG_meas.indicator hU_meas).aemeasurable]
  refine setLIntegral_congr_fun measurableSet_Icc fun s hs => ?_
  have hrestrict : ∀ t : ℝ, t ∈ Set.Icc (0 : ℝ) T →
      U.indicator G (s, t) =
        (Set.Ici s).indicator
          (fun t => ∫⁻ x in fundamentalCube d,
            f x * heatOp (t.toNNReal - s.toNNReal) (f ∘ wrapCube) x) t := by
    intro t ht
    by_cases hst : s ≤ t
    · rw [Set.indicator_of_mem (Set.mem_Ici.mpr hst), Set.indicator_of_mem (by simpa [U] using hst)]
      have hst_nn : s.toNNReal ≤ t.toNNReal := Real.toNNReal_le_toNNReal hst
      have hform := torus_two_time_formula hS hst_nn hf hf
      simpa [G, Real.coe_toNNReal s hs.1, Real.coe_toNNReal t ht.1] using hform
    · rw [Set.indicator_of_notMem (show t ∉ Set.Ici s from by simpa [Set.mem_Ici] using hst),
        Set.indicator_of_notMem (by simpa [U] using hst)]
  have h_eq1 : ∫⁻ t in Set.Icc (0 : ℝ) T, U.indicator G (s, t) =
      ∫⁻ t in Set.Icc (0 : ℝ) T, (Set.Ici s).indicator
        (fun t => ∫⁻ x in fundamentalCube d,
          f x * heatOp (t.toNNReal - s.toNNReal) (f ∘ wrapCube) x) t :=
    setLIntegral_congr_fun measurableSet_Icc hrestrict
  rw [h_eq1, lintegral_indicator measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici]
  have hinter : Set.Ici s ∩ Set.Icc (0 : ℝ) T = Set.Icc s T := by
    ext t
    simp only [Set.mem_inter_iff, Set.mem_Ici, Set.mem_Icc]
    constructor
    · intro ⟨h1, _, h3⟩; exact ⟨h1, h3⟩
    · intro ⟨h1, h2⟩; exact ⟨h1, le_trans hs.1 h1, h2⟩
  rw [hinter]

end TorusMoments

/-! ### Section 5: Brownian scaling of `ballOccupation` -/

section Scaling

variable {d : ℕ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  {W : Motion d Ω} {Y : ℕ → Ω → Vec d} {μ : Measure (Vec d)}

/-- Diffusive scaling `W_a(t) = a⁻¹ W(a² t)` of a `d`-dimensional Brownian motion. -/
def scaleMotion (a : ℝ) (W : Motion d Ω) : Motion d Ω :=
  fun i j t ω => a⁻¹ * W i j (Real.toNNReal (a ^ 2) * t) ω

lemma brownianSample_scaleMotion (hS : BrownianSample P W Y μ) {a : ℝ} (ha : 0 < a) :
    BrownianSample P (scaleMotion a W) (fun i => (fun x : Vec d => a⁻¹ • x) ∘ Y i)
      (μ.map (fun x : Vec d => a⁻¹ • x)) := by
  let c : ℝ≥0 := Real.toNNReal (a ^ 2)
  have hc_coe : (c : ℝ) = a ^ 2 := Real.coe_toNNReal (a ^ 2) (sq_nonneg a)
  have hc : c ≠ 0 := by
    intro h0
    have : (c : ℝ) = 0 := congrArg NNReal.toReal h0
    linarith [sq_pos_of_pos ha]
  have hsqrt : Real.sqrt (c : ℝ) = a := by
    rw [hc_coe, Real.sqrt_sq ha.le]
  have hsmul := brownianSample_smul hS hc
  have hW_eq : (fun i j t ω => (Real.sqrt (c : ℝ))⁻¹ * W i j (c * t) ω) = scaleMotion a W := by
    funext i j t ω
    rw [hsqrt]
    rfl
  rw [hW_eq] at hsmul
  exact brownianSample_map_initial hsmul (measurable_const_smul a⁻¹)

omit [MeasurableSpace Ω] in
/-- Deterministic scaling identity for a single Brownian path occupation measure under
space scaling `a` and time scaling `a²`. -/
lemma singleOccupation_scale {a : ℝ} (ha : 0 < a) (W : Motion d Ω) (Y : ℕ → Ω → Vec d)
    (i : ℕ) (ω : Ω)
    (hcont : ∀ j : Fin d, Continuous (fun t : ℝ≥0 => W i j t ω)) :
    Measure.map (path (scaleMotion a W) (fun k => (fun x : Vec d => a⁻¹ • x) ∘ Y k) i ω)
        (volume.restrict (Set.Ici (0 : ℝ))) =
      ENNReal.ofReal (a ^ 2)⁻¹ •
        Measure.map (fun x : Vec d => a⁻¹ • x)
          (Measure.map (path W Y i ω) (volume.restrict (Set.Ici (0 : ℝ)))) := by
  let c : ℝ := a ^ 2
  have hc_pos : 0 < c := sq_pos_of_pos ha
  have hmul_meas : Measurable (fun t : ℝ => c * t) := measurable_const.mul measurable_id
  have hpath_meas : Measurable (path W Y i ω) :=
    Measurable.of_eval fun j =>
      measurable_const.add ((hcont j).measurable.comp continuous_real_toNNReal.measurable)
  have hcomp : path (scaleMotion a W) (fun k => (fun x : Vec d => a⁻¹ • x) ∘ Y k) i ω =
      (fun x : Vec d => a⁻¹ • x) ∘ path W Y i ω ∘ fun t : ℝ => c * t := by
    funext t j
    simp only [Function.comp_apply, path, scaleMotion, Pi.smul_apply, smul_eq_mul, c]
    have hnn : Real.toNNReal (a ^ 2) * t.toNNReal = (a ^ 2 * t).toNNReal :=
      (Real.toNNReal_mul (sq_nonneg a)).symm
    rw [hnn, mul_add]
  have hvol : Measure.map (fun t : ℝ => c * t) (volume.restrict (Set.Ici (0 : ℝ))) =
      ENNReal.ofReal c⁻¹ • volume.restrict (Set.Ici (0 : ℝ)) := by
    ext s hs
    rw [Measure.map_apply hmul_meas hs,
      Measure.restrict_apply (hmul_meas hs),
      Measure.smul_apply, smul_eq_mul, Measure.restrict_apply hs]
    have hpre : (fun t : ℝ => c * t) ⁻¹' s ∩ Set.Ici (0 : ℝ) =
        (fun t : ℝ => c * t) ⁻¹' (s ∩ Set.Ici (0 : ℝ)) := by
      ext t
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ici]
      exact ⟨fun ⟨h1, h2⟩ => ⟨h1, mul_nonneg hc_pos.le h2⟩,
        fun ⟨h1, h2⟩ => ⟨h1, nonneg_of_mul_nonneg_right h2 hc_pos⟩⟩
    rw [hpre, Real.volume_preimage_mul_left hc_pos.ne', abs_of_pos (inv_pos.mpr hc_pos)]
  rw [hcomp, ← Measure.map_map (measurable_const_smul a⁻¹) (hpath_meas.comp hmul_meas),
    ← Measure.map_map hpath_meas hmul_meas,
    hvol, Measure.map_smul _ hpath_meas.aemeasurable, Measure.map_smul _ (measurable_const_smul a⁻¹).aemeasurable]

/-- Law-level Brownian scaling identity for `ballOccupation`: starting `n` independent Brownian
paths at `a • Y` produces the same occupation-measure law as scaling space by `a` and mass by
`a²`. -/
theorem ballOccupation_scale_law
    {Ω₁ Ω₂ : Type} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂}
    {W₁ : Motion d Ω₁} {W₂ : Motion d Ω₂}
    {Y₁ : ℕ → Ω₁ → Vec d} {Y₂ : ℕ → Ω₂ → Vec d}
    (hS₁ : BrownianSample P₁ W₁ Y₁ μ)
    {a : ℝ} (ha : 0 < a)
    (hS₂ : BrownianSample P₂ W₂ Y₂ (μ.map (fun x : Vec d => a • x)))
    (n : ℕ) :
    P₂.map (ballOccupation W₂ Y₂ n) =
      P₁.map (fun ω =>
        ENNReal.ofReal (a ^ 2) • Measure.map (fun x : Vec d => a • x) (ballOccupation W₁ Y₁ n ω)) := by
  have hS_sc := brownianSample_scaleMotion hS₂ ha
  have hmap_id : (μ.map (fun x : Vec d => a • x)).map (fun x : Vec d => a⁻¹ • x) = μ := by
    rw [Measure.map_map (measurable_const_smul a⁻¹) (measurable_const_smul a)]
    have hcomp : (fun x : Vec d => a⁻¹ • x) ∘ (fun x : Vec d => a • x) = id := by
      funext x
      simp [ha.ne']
    rw [hcomp, Measure.map_id]
  rw [hmap_id] at hS_sc
  have heq_law := brownianSample_map_ballOccupation_eq hS_sc hS₁ n
  have hscale_ae : ∀ᵐ ω ∂P₂,
      ballOccupation (scaleMotion a W₂) (fun k => (fun x : Vec d => a⁻¹ • x) ∘ Y₂ k) n ω =
        ENNReal.ofReal (a ^ 2)⁻¹ •
          Measure.map (fun x : Vec d => a⁻¹ • x) (ballOccupation W₂ Y₂ n ω) := by
    filter_upwards [brownianSample_ae_continuous_all hS₂] with ω hω
    unfold ballOccupation
    have hmap_sum : Measure.map (fun x : Vec d => a⁻¹ • x)
        (∑ i ∈ Finset.range n, Measure.map (path W₂ Y₂ i ω) (volume.restrict (Set.Ici (0 : ℝ)))) =
        ∑ i ∈ Finset.range n, Measure.map (fun x : Vec d => a⁻¹ • x)
          (Measure.map (path W₂ Y₂ i ω) (volume.restrict (Set.Ici (0 : ℝ)))) := by
      ext s hs
      rw [Measure.map_apply (measurable_const_smul a⁻¹) hs, Measure.finsetSum_apply,
        Measure.finsetSum_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Measure.map_apply (measurable_const_smul a⁻¹) hs]
    rw [hmap_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => singleOccupation_scale ha W₂ Y₂ i ω (hω i)
  let Φ : Measure (Vec d) → Measure (Vec d) :=
    fun ν => ENNReal.ofReal (a ^ 2) • Measure.map (fun x : Vec d => a • x) ν
  have hΦ_meas : Measurable Φ := by
    refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
    have heq : (fun ν : Measure (Vec d) => Φ ν s) =
        fun ν => ENNReal.ofReal (a ^ 2) * (Measure.map (fun x : Vec d => a • x) ν) s := by
      funext ν
      simp [Φ]
    rw [heq]
    exact measurable_const.mul ((Measure.measurable_coe hs).comp
      (Measure.measurable_map (fun x : Vec d => a • x) (measurable_const_smul a)))
  have hinv : ∀ ν : Measure (Vec d),
      Φ (ENNReal.ofReal (a ^ 2)⁻¹ • Measure.map (fun x : Vec d => a⁻¹ • x) ν) = ν := by
    intro ν
    dsimp [Φ]
    rw [Measure.map_smul _ (measurable_const_smul a).aemeasurable, Measure.map_map (measurable_const_smul a) (measurable_const_smul a⁻¹),
      smul_smul, ← ENNReal.ofReal_mul (sq_nonneg a), mul_inv_cancel₀ (sq_pos_of_pos ha).ne',
      ENNReal.ofReal_one, one_smul]
    have hcomp : (fun x : Vec d => a • x) ∘ (fun x : Vec d => a⁻¹ • x) = id := by
      funext x
      simp [ha.ne']
    rw [hcomp, Measure.map_id]
  have hleft : P₂.map (ballOccupation W₂ Y₂ n) =
      (P₂.map (ballOccupation (scaleMotion a W₂)
        (fun k => (fun x : Vec d => a⁻¹ • x) ∘ Y₂ k) n)).map Φ := by
    rw [AEMeasurable.map_map_of_aemeasurable hΦ_meas.aemeasurable
      (brownianSample_aemeasurable_ballOccupation hS_sc n)]
    refine Measure.map_congr ?_
    filter_upwards [hscale_ae] with ω hω
    simp only [Function.comp_apply, hω, hinv]
  rw [hleft, heq_law,
    AEMeasurable.map_map_of_aemeasurable hΦ_meas.aemeasurable
      (brownianSample_aemeasurable_ballOccupation hS₁ n)]
  rfl

end Scaling

end

end SharpTorus
