module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.Pi
public import Torus.LineCoupling
public import Torus.LineLift
public import Torus.Compat

@[expose] public section

namespace SharpTorus

open OMA.S_arxiv_2307_10325
open MeasureTheory

open scoped Interval ENNReal NNReal

noncomputable section

variable {α : Type*} [MeasurableSpace α] {ρ : Measure α} [IsFiniteMeasure ρ]

/-- Product measure on the parameter and the line segment. -/
def fiberBase (ρ : Measure α) (r : ℝ) : Measure (α × ℝ) :=
  ρ.prod (volume.restrict (Set.Icc 0 r))

/-- Parameter cumulative integral along the line: on `p = (x,t)`, this is
`∫_{[0,r]} 1_{s ≤ t} G(x,s) ds`. -/
def fiberCumulative (G : α × ℝ → ℝ) (r : ℝ) (p : α × ℝ) : ℝ :=
  ∫ s in Set.Icc 0 r, if s ≤ p.2 then G (p.1, s) else 0

/-- Total mass of the fiber density at `x`. -/
def fiberTotal (G : α × ℝ → ℝ) (r : ℝ) (x : α) : ℝ :=
  ∫ s in Set.Icc 0 r, G (x, s)

/-- Average line density of the fiber at `x`. -/
def fiberAverage (G : α × ℝ → ℝ) (r : ℝ) (x : α) : ℝ :=
  fiberTotal G r x / r

/-- The parameter-dependent cumulative line map.  Outside `[0,r]` it is set
to zero; on `[0,r]` it agrees with `lineMap (G x) r`. -/
def fiberLineMap (G : α × ℝ → ℝ) (r : ℝ) (p : α × ℝ) : ℝ :=
  if p.2 ∈ Set.Icc 0 r then
    max 0 (min r (r * fiberCumulative G r p / fiberTotal G r p.1))
  else 0

lemma fiberCumulative_measurable {G : α × ℝ → ℝ} (hG : Measurable G) (r : ℝ) :
    Measurable (fiberCumulative G r) := by
  have hH : Measurable (fun q : (α × ℝ) × ℝ =>
      if q.2 ≤ q.1.2 then G (q.1.1, q.2) else 0) := by
    apply Measurable.ite
    · exact measurableSet_le
        measurable_snd (measurable_snd.comp measurable_fst)
    · exact hG.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
    · exact measurable_const
  have hstrong : StronglyMeasurable (fun q : (α × ℝ) × ℝ =>
      if q.2 ≤ q.1.2 then G (q.1.1, q.2) else 0) :=
    hH.stronglyMeasurable
  have h := hstrong.integral_prod_right'
    (ν := volume.restrict (Set.Icc 0 r))
  unfold fiberCumulative
  exact h.measurable

lemma fiberTotal_measurable {G : α × ℝ → ℝ} (hG : Measurable G) (r : ℝ) :
    Measurable (fiberTotal G r) := by
  have hstrong : StronglyMeasurable G := hG.stronglyMeasurable
  have h := hstrong.integral_prod_right'
    (ν := volume.restrict (Set.Icc 0 r))
  unfold fiberTotal
  exact h.measurable

lemma fiberAverage_measurable {G : α × ℝ → ℝ} (hG : Measurable G) (r : ℝ) :
    Measurable (fiberAverage G r) := by
  unfold fiberAverage
  exact (fiberTotal_measurable hG r).div_const r

lemma fiberLineMap_measurable {G : α × ℝ → ℝ} (hG : Measurable G) (r : ℝ) :
    Measurable (fiberLineMap G r) := by
  have hF := fiberCumulative_measurable hG r
  have hT := fiberTotal_measurable hG r
  have hval : Measurable (fun p : α × ℝ =>
      max 0 (min r (r * fiberCumulative G r p / fiberTotal G r p.1))) := by
    have hdiv : Measurable (fun p : α × ℝ =>
        r * fiberCumulative G r p / fiberTotal G r p.1) :=
      (hF.const_mul r).div (hT.comp measurable_fst)
    exact measurable_const.max (measurable_const.min hdiv)
  have hcond : MeasurableSet {p : α × ℝ | p.2 ∈ Set.Icc 0 r} :=
    measurable_snd measurableSet_Icc
  unfold fiberLineMap
  exact hval.ite hcond measurable_const

omit [MeasurableSpace α] in
lemma fiberLineMap_eq_lineMap {G : α × ℝ → ℝ}
    {r t : ℝ} (ht0 : 0 ≤ t) (htr : t ≤ r) (x : α) :
    fiberLineMap G r (x, t) = lineMap (fun s => G (x, s)) r t := by
  have hcum : fiberCumulative G r (x, t) =
      lineCumulative (fun s => G (x, s)) t := by
    unfold fiberCumulative lineCumulative
    have hcongr : (∫ s in Set.Icc 0 r,
        (if s ≤ t then G (x, s) else 0)) =
        ∫ s in Set.Icc 0 r, (Set.Icc 0 t).indicator (fun s => G (x, s)) s := by
      apply setIntegral_congr_fun measurableSet_Icc
      intro s hs
      by_cases hst : s ≤ t
      · have hmem : s ∈ Set.Icc 0 t := ⟨hs.1, hst⟩
        simp [Set.indicator, hmem, hst]
      · have hnot : s ∉ Set.Icc 0 t := by
          intro h
          exact hst h.2
        simp [Set.indicator, hnot, hst]
    rw [hcongr, setIntegral_indicator measurableSet_Icc]
    have hinter : Set.Icc 0 r ∩ Set.Icc 0 t = Set.Icc 0 t := by
      ext s
      constructor
      · exact fun h => h.2
      · intro h
        exact ⟨⟨h.1, h.2.trans htr⟩, h⟩
    rw [hinter]
    exact (lineCumulative_eq_setIntegral ht0).symm
  have hr0 : 0 ≤ r := le_trans ht0 htr
  have htot : fiberTotal G r x = lineCumulative (fun s => G (x, s)) r := by
    unfold fiberTotal
    exact (lineCumulative_eq_setIntegral (g := fun s => G (x, s)) hr0).symm
  have hformula : fiberLineMap G r (x, t) = max 0 (min r
      (r * fiberCumulative G r (x, t) / fiberTotal G r x)) := by
    unfold fiberLineMap
    rw [if_pos (show t ∈ Set.Icc 0 r from ⟨ht0, htr⟩)]
  rw [hformula, hcum, htot]
  unfold lineMap
  rfl

/-- Source measure on the parameter-line product, with density `G`. -/
def fiberSource (G : α × ℝ → ℝ) (ρ : Measure α) (r : ℝ) : Measure (α × ℝ) :=
  (fiberBase ρ r).withDensity (fun p => ENNReal.ofReal (G p))

/-- Target measure with the fiber average density. -/
def fiberTarget (G : α × ℝ → ℝ) (ρ : Measure α) (r : ℝ) : Measure (α × ℝ) :=
  (fiberBase ρ r).withDensity
    (fun p => ENNReal.ofReal (fiberAverage G r p.1))

/-- Map on the parameter-line product replacing the line coordinate by its
fiber line map. -/
def fiberChangeMap (G : α × ℝ → ℝ) (r : ℝ) (p : α × ℝ) : α × ℝ :=
  (p.1, fiberLineMap G r p)

/-- The joint coupling map `p ↦ (p, fiberChangeMap p)`. -/
def fiberPointMap (G : α × ℝ → ℝ) (r : ℝ) (p : α × ℝ) :
    (α × ℝ) × (α × ℝ) :=
  (p, fiberChangeMap G r p)

/-- Joint coupling on the parameter-line product. -/
def fiberCoupling (G : α × ℝ → ℝ) (ρ : Measure α) (r : ℝ) :
    Measure ((α × ℝ) × (α × ℝ)) :=
  Measure.map (fiberPointMap G r) (fiberSource G ρ r)

lemma measurable_fiberChangeMap {G : α × ℝ → ℝ} (hG : Measurable G) (r : ℝ) :
    Measurable (fiberChangeMap G r) :=
  measurable_fst.prodMk (fiberLineMap_measurable hG r)

lemma measurable_fiberPointMap {G : α × ℝ → ℝ} (hG : Measurable G) (r : ℝ) :
    Measurable (fiberPointMap G r) :=
  measurable_id.prodMk (measurable_fiberChangeMap hG r)

omit [IsFiniteMeasure ρ] in
lemma fiberSource_isFiniteMeasure {G : α × ℝ → ℝ} {r : ℝ}
    (hG_nonneg : ∀ p, 0 ≤ G p)
    (hG_int : Integrable G (fiberBase ρ r)) :
    IsFiniteMeasure (fiberSource G ρ r) := by
  constructor
  unfold fiberSource
  rw [withDensity_apply _ MeasurableSet.univ]
  rw [show (∫⁻ p in Set.univ, ENNReal.ofReal (G p) ∂(fiberBase ρ r)) =
      ∫⁻ p, ENNReal.ofReal (G p) ∂(fiberBase ρ r) by simp]
  rw [← ofReal_integral_eq_lintegral_ofReal hG_int (ae_of_all _ hG_nonneg)]
  exact ENNReal.ofReal_lt_top

omit [IsFiniteMeasure ρ] in
lemma fiberCoupling_fst {G : α × ℝ → ℝ} (hG : Measurable G) (r : ℝ) :
    Measure.map Prod.fst (fiberCoupling G ρ r) = fiberSource G ρ r := by
  unfold fiberCoupling fiberPointMap
  change Measure.map Prod.fst (Measure.map
    (fun p : α × ℝ => (id p, fiberChangeMap G r p)) (fiberSource G ρ r)) =
      fiberSource G ρ r
  rw [Measure.map_map measurable_fst
    (measurable_id.prodMk (measurable_fiberChangeMap hG r))]
  have hcomp : (Prod.fst ∘ fun p : α × ℝ =>
      (id p, fiberChangeMap G r p)) = id := by
    funext p
    rfl
  rw [hcomp, Measure.map_id]

omit [IsFiniteMeasure ρ] in
lemma fiberCoupling_snd_map {G : α × ℝ → ℝ} (hG : Measurable G) (r : ℝ) :
    Measure.map Prod.snd (fiberCoupling G ρ r) =
      Measure.map (fiberChangeMap G r) (fiberSource G ρ r) := by
  unfold fiberCoupling fiberPointMap
  change Measure.map Prod.snd (Measure.map
    (fun p : α × ℝ => (id p, fiberChangeMap G r p)) (fiberSource G ρ r)) =
      Measure.map (fiberChangeMap G r) (fiberSource G ρ r)
  rw [Measure.map_map measurable_snd
    (measurable_id.prodMk (measurable_fiberChangeMap hG r))]
  rfl

lemma fiberTarget_prod {G : α × ℝ → ℝ} (hG : Measurable G) {r : ℝ} (hr : 0 < r)
    {A : Set α} {B : Set ℝ} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    fiberTarget G ρ r (A ×ˢ B) =
      ∫⁻ x in A, lineTarget (fun t => G (x, t)) r B ∂ρ := by
  unfold fiberTarget fiberBase
  have hmeas : Measurable (fun p : α × ℝ =>
      ENNReal.ofReal (fiberAverage G r p.1)) :=
    ENNReal.continuous_ofReal.measurable.comp
      ((fiberAverage_measurable hG r).comp measurable_fst)
  rw [withDensity_apply _ (hA.prod hB)]
  rw [setLIntegral_prod
    (f := fun p : α × ℝ => ENNReal.ofReal (fiberAverage G r p.1))
    (hf := hmeas.aemeasurable)]
  apply setLIntegral_congr_fun hA
  intro x hx
  dsimp only
  change ∫⁻ y in B, ENNReal.ofReal (fiberAverage G r x)
      ∂volume.restrict (Set.Icc 0 r) =
    lineTarget (fun t => G (x, t)) r B
  rw [setLIntegral_const, Measure.restrict_apply hB]
  have hfav : fiberAverage G r x =
      lineCumulative (fun t => G (x, t)) r / r := by
    unfold fiberAverage fiberTotal
    rw [← lineCumulative_eq_setIntegral hr.le]
  unfold lineTarget
  rw [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply hB, hfav]

lemma lineSource_fiberLineMap_preimage_eq_lineTarget
    {G : α × ℝ → ℝ} (hG : Measurable G)
    (hG_nonneg : ∀ p, 0 ≤ G p)
    (hG_fiber : ∀ x, Integrable (fun t => G (x, t)) volume)
    {r : ℝ} (hr : 0 < r) {B : Set ℝ} (hB : MeasurableSet B) (x : α) :
    lineSource (fun t => G (x, t)) r
        {t | fiberLineMap G r (x, t) ∈ B} =
      lineTarget (fun t => G (x, t)) r B := by
  have hgn : ∀ t, 0 ≤ G (x, t) := fun t => hG_nonneg (x, t)
  have hgf : Integrable (fun t => G (x, t)) volume := hG_fiber x
  have hfm : Measurable (fun t : ℝ => fiberLineMap G r (x, t)) :=
    (fiberLineMap_measurable hG r).comp
      (measurable_const.prodMk measurable_id)
  have hpre_meas : MeasurableSet {t : ℝ | fiberLineMap G r (x, t) ∈ B} :=
    hfm hB
  have hline_meas : MeasurableSet
      ((lineMap (fun t => G (x, t)) r) ⁻¹' B) :=
    (lineMap_measurable hgf r) hB
  have hinter : {t : ℝ | fiberLineMap G r (x, t) ∈ B} ∩
        Set.Icc 0 r =
      ((lineMap (fun t => G (x, t)) r) ⁻¹' B) ∩ Set.Icc 0 r := by
    ext t
    constructor
    · rintro ⟨htB, htIcc⟩
      refine ⟨?_, htIcc⟩
      have heq := fiberLineMap_eq_lineMap (G := G) (r := r) (t := t)
        (x := x) htIcc.1 htIcc.2
      change fiberLineMap G r (x, t) ∈ B at htB
      rw [heq] at htB
      simpa using htB
    · rintro ⟨htB, htIcc⟩
      refine ⟨?_, htIcc⟩
      have heq := fiberLineMap_eq_lineMap (G := G) (r := r) (t := t)
        (x := x) htIcc.1 htIcc.2
      change lineMap (fun s => G (x, s)) r t ∈ B at htB
      rw [← heq] at htB
      exact htB
  calc
    lineSource (fun t => G (x, t)) r
          {t | fiberLineMap G r (x, t) ∈ B}
        = ENNReal.ofReal
            (∫ t in {t : ℝ | fiberLineMap G r (x, t) ∈ B} ∩
              Set.Icc 0 r, G (x, t)) :=
          lineSource_apply hgn hgf hpre_meas
    _ = ENNReal.ofReal
          (∫ t in ((lineMap (fun t => G (x, t)) r) ⁻¹' B) ∩
            Set.Icc 0 r, G (x, t)) := by rw [hinter]
    _ = lineSource (fun t => G (x, t)) r
          ((lineMap (fun t => G (x, t)) r) ⁻¹' B) :=
          (lineSource_apply hgn hgf hline_meas).symm
    _ = Measure.map (lineMap (fun t => G (x, t)) r)
          (lineSource (fun t => G (x, t)) r) B := by
          rw [Measure.map_apply (lineMap_measurable hgf r) hB]
    _ = lineTarget (fun t => G (x, t)) r B := by
          rw [lineMap_pushforward_uniform hgn hgf hr]

omit [IsFiniteMeasure ρ] in
lemma fiberSource_fiber_preimage {G : α × ℝ → ℝ}
    (hG : Measurable G) (hG_nonneg : ∀ p, 0 ≤ G p)
    (hG_fiber : ∀ x, Integrable (fun t => G (x, t)) volume)
    {r : ℝ} (hr : 0 < r) {A : Set α} (hA : MeasurableSet A)
    {B : Set ℝ} (hB : MeasurableSet B) :
    fiberSource G ρ r {p : α × ℝ |
        p.1 ∈ A ∧ fiberLineMap G r p ∈ B} =
      ∫⁻ x in A, lineTarget (fun t => G (x, t)) r B ∂ρ := by
  classical
  let S : Set (α × ℝ) :=
    {p | p.1 ∈ A ∧ fiberLineMap G r p ∈ B}
  have hfm := fiberLineMap_measurable hG r
  have hS_meas : MeasurableSet S :=
    MeasurableSet.inter (measurable_fst hA) (hfm hB)
  unfold fiberSource fiberBase
  rw [withDensity_apply _ hS_meas]
  rw [← lintegral_indicator hS_meas]
  have hF_meas : Measurable (fun p : α × ℝ =>
      if p.1 ∈ A ∧ fiberLineMap G r p ∈ B then
        ENNReal.ofReal (G p) else 0) := by
    apply Measurable.ite
    · exact hS_meas
    · exact ENNReal.continuous_ofReal.measurable.comp hG
    · exact measurable_const
  have hF_ae : AEMeasurable (fun p : α × ℝ =>
      if p.1 ∈ A ∧ fiberLineMap G r p ∈ B then
        ENNReal.ofReal (G p) else 0)
      (ρ.prod (volume.restrict (Set.Icc 0 r))) :=
    hF_meas.aemeasurable
  have hpt : ∀ p : α × ℝ,
      Set.indicator S (fun p : α × ℝ => ENNReal.ofReal (G p)) p =
        (if p.1 ∈ A ∧ fiberLineMap G r p ∈ B then
          ENNReal.ofReal (G p) else 0) := by
    intro p
    by_cases hp : p ∈ S
    · have hcond : p.1 ∈ A ∧ fiberLineMap G r p ∈ B := hp
      rw [Set.indicator_of_mem hp, if_pos hcond]
    · have hcond : ¬ (p.1 ∈ A ∧ fiberLineMap G r p ∈ B) := by
        simpa [S] using hp
      rw [Set.indicator_of_notMem hp, if_neg hcond]
  rw [show (∫⁻ p, Set.indicator S (fun p : α × ℝ =>
        ENNReal.ofReal (G p)) p ∂(ρ.prod (volume.restrict (Set.Icc 0 r)))) =
      ∫⁻ p : α × ℝ,
        (if p.1 ∈ A ∧ fiberLineMap G r p ∈ B then
          ENNReal.ofReal (G p) else 0)
        ∂(ρ.prod (volume.restrict (Set.Icc 0 r))) by
    apply lintegral_congr_ae
    filter_upwards with p
    exact hpt p]
  rw [lintegral_prod _ hF_ae]
  rw [← lintegral_indicator hA]
  apply lintegral_congr_ae
  filter_upwards with x
  by_cases hx : x ∈ A
  · have hinner :
        (∫⁻ t : ℝ,
          (if x ∈ A ∧ fiberLineMap G r (x, t) ∈ B then
            ENNReal.ofReal (G (x, t)) else 0)
          ∂(volume.restrict (Set.Icc 0 r))) =
        lineTarget (fun t => G (x, t)) r B := by
      have hfmx : Measurable (fun t : ℝ => fiberLineMap G r (x, t)) :=
        (fiberLineMap_measurable hG r).comp
          (measurable_const.prodMk measurable_id)
      have hpre_meas : MeasurableSet
          {t : ℝ | fiberLineMap G r (x, t) ∈ B} :=
        hfmx hB
      have hcongr :
          (∫⁻ t : ℝ,
            (if x ∈ A ∧ fiberLineMap G r (x, t) ∈ B then
              ENNReal.ofReal (G (x, t)) else 0)
            ∂(volume.restrict (Set.Icc 0 r))) =
          ∫⁻ t in {t : ℝ | fiberLineMap G r (x, t) ∈ B},
            ENNReal.ofReal (G (x, t)) ∂(volume.restrict (Set.Icc 0 r)) := by
        rw [← lintegral_indicator hpre_meas]
        apply lintegral_congr_ae
        filter_upwards with t
        by_cases htB : fiberLineMap G r (x, t) ∈ B
        · rw [if_pos ⟨hx, htB⟩]
          simp [Set.indicator, htB]
        · rw [if_neg (fun h => htB h.2)]
          simp [Set.indicator, htB]
      rw [hcongr]
      have hsrc : lineSource (fun t => G (x, t)) r
          {t : ℝ | fiberLineMap G r (x, t) ∈ B} =
          ∫⁻ t in {t : ℝ | fiberLineMap G r (x, t) ∈ B},
            ENNReal.ofReal (G (x, t)) ∂(volume.restrict (Set.Icc 0 r)) := by
        unfold lineSource
        rw [restrict_withDensity measurableSet_Icc]
        rw [withDensity_apply _ hpre_meas]
      rw [← hsrc]
      exact lineSource_fiberLineMap_preimage_eq_lineTarget
        hG hG_nonneg hG_fiber hr hB x
    rw [Set.indicator_of_mem hx]
    exact hinner
  · rw [Set.indicator_of_notMem hx]
    simp [hx]

lemma fiberCoupling_snd {G : α × ℝ → ℝ} (hG : Measurable G)
    (hG_nonneg : ∀ p, 0 ≤ G p)
    (hG_fiber : ∀ x, Integrable (fun t => G (x, t)) volume)
    {r : ℝ} (hG_int : Integrable G (fiberBase ρ r)) (hr : 0 < r) :
    Measure.map Prod.snd (fiberCoupling G ρ r) = fiberTarget G ρ r := by
  have : IsFiniteMeasure (fiberSource G ρ r) :=
    fiberSource_isFiniteMeasure hG_nonneg hG_int
  have hmap := fiberCoupling_snd_map (ρ := ρ) hG r
  have hchg : Measurable (fiberChangeMap G r) :=
    measurable_fiberChangeMap hG r
  rw [hmap]
  apply Measure.ext_prod
  intro A B hA hB
  rw [Measure.map_apply hchg (hA.prod hB)]
  have hset : fiberChangeMap G r ⁻¹' (A ×ˢ B) =
      {p : α × ℝ | p.1 ∈ A ∧ fiberLineMap G r p ∈ B} := by
    ext p
    simp [fiberChangeMap]
  rw [hset]
  rw [fiberSource_fiber_preimage hG hG_nonneg hG_fiber hr hA hB]
  exact (fiberTarget_prod hG hr hA hB).symm

omit [MeasurableSpace α] in
lemma fiberLineMap_mem_Icc (G : α × ℝ → ℝ) (r : ℝ) (z : α × ℝ) (hr : 0 ≤ r) :
    fiberLineMap G r z ∈ Set.Icc 0 r := by
  unfold fiberLineMap
  split_ifs with hz
  · exact ⟨le_max_left _ _, max_le hr (min_le_left _ _)⟩
  · exact ⟨le_rfl, hr⟩

omit [MeasurableSpace α] in
lemma fiberLineMap_abs_sub_le (G : α × ℝ → ℝ) (r : ℝ) (z : α × ℝ)
    (hr : 0 ≤ r) (hz : z.2 ∈ Set.Icc 0 r) :
    |z.2 - fiberLineMap G r z| ≤ r := by
  have hmem := fiberLineMap_mem_Icc G r z hr
  rw [abs_sub_le_iff]
  constructor <;> linarith [hmem.1, hmem.2, hz.1, hz.2]

omit [IsFiniteMeasure ρ] in
lemma integral_fiberSource_eq (G : α × ℝ → ℝ) (hG : Measurable G)
    (hG_nonneg : ∀ z, 0 ≤ G z) (r : ℝ) (F : α × ℝ → ℝ) :
    ∫ z, F z ∂(fiberSource G ρ r) =
      ∫ z, F z * G z ∂(fiberBase ρ r) := by
  unfold fiberSource
  rw [integral_withDensity_eq_integral_toReal_smul₀
    (f := fun p => ENNReal.ofReal (G p))
    (f_meas := (ENNReal.continuous_ofReal.measurable.comp hG).aemeasurable)
    (hf_lt_top := ae_of_all _ fun z => ENNReal.ofReal_lt_top) (g := F)]
  apply integral_congr_ae
  filter_upwards with z
  have hg0 : 0 ≤ G z := hG_nonneg z
  simp [ENNReal.toReal_ofReal hg0, smul_eq_mul, mul_comm]

lemma fiberBase_eq_restrict (ρ : Measure α) [IsFiniteMeasure ρ] (r : ℝ) :
    fiberBase ρ r =
      (ρ.prod volume).restrict (Set.univ ×ˢ Set.Icc 0 r) := by
  unfold fiberBase
  rw [← Measure.prod_restrict (μ := ρ) (ν := volume)
    (s := Set.univ) (t := Set.Icc 0 r)]
  simp

lemma fiberCoupling_cost {G : α × ℝ → ℝ} (hG : Measurable G)
    (hG_nonneg : ∀ z, 0 ≤ G z) {r : ℝ} (hr : 0 < r)
    (hG_int : Integrable G (fiberBase ρ r)) {p : ℝ} (hp : 0 ≤ p) :
    ∫ z : (α × ℝ) × (α × ℝ), |z.1.2 - z.2.2| ^ p
        ∂(fiberCoupling G ρ r) =
      ∫ x, (∫ t in Set.Icc 0 r,
        |t - fiberLineMap G r (x, t)| ^ p * G (x, t) ∂volume) ∂ρ := by
  have hreal : Measurable (fun y : ℝ => |y| ^ p) :=
    ((Real.continuous_rpow_const hp).comp continuous_abs).measurable
  have hpoint_meas : Measurable (fiberPointMap G r) :=
    measurable_fiberPointMap hG r
  have hcost_meas : Measurable
      (fun z : (α × ℝ) × (α × ℝ) => |z.1.2 - z.2.2| ^ p) := by
    have hdiff : Measurable (fun z : (α × ℝ) × (α × ℝ) =>
        z.1.2 - z.2.2) :=
      (measurable_snd.comp measurable_fst).sub
        (measurable_snd.comp measurable_snd)
    exact hreal.comp hdiff
  unfold fiberCoupling
  have hint := integral_map (μ := fiberSource G ρ r)
    (φ := fiberPointMap G r) hpoint_meas.aemeasurable
    hcost_meas.aestronglyMeasurable
  rw [hint]
  have hfun : (fun z : α × ℝ =>
      |((fiberPointMap G r z).1).2 -
        ((fiberPointMap G r z).2).2| ^ p) =
      (fun z : α × ℝ => |z.2 - fiberLineMap G r z| ^ p) := by
    funext z
    simp [fiberPointMap, fiberChangeMap]
  rw [hfun]
  rw [integral_fiberSource_eq G hG hG_nonneg r
    (fun z : α × ℝ => |z.2 - fiberLineMap G r z| ^ p)]
  have hmeas_cost : Measurable (fun z : α × ℝ =>
      |z.2 - fiberLineMap G r z| ^ p * G z) :=
    ((hreal.comp (measurable_snd.sub (fiberLineMap_measurable hG r))).mul hG)
  have hae : ∀ᵐ z ∂(fiberBase ρ r), z.2 ∈ Set.Icc 0 r := by
    rw [fiberBase_eq_restrict]
    have hmeas_prod : MeasurableSet
        (Set.univ ×ˢ Set.Icc (0 : ℝ) r : Set (α × ℝ)) :=
      (MeasurableSet.univ : MeasurableSet (Set.univ : Set α)).prod measurableSet_Icc
    filter_upwards [ae_restrict_mem hmeas_prod] with z hz
    exact hz.2
  have hbound : ∀ᵐ z ∂(fiberBase ρ r),
      |z.2 - fiberLineMap G r z| ^ p * G z ≤ r ^ p * G z := by
    filter_upwards [hae] with z hz
    have hsub : |z.2 - fiberLineMap G r z| ≤ r :=
      fiberLineMap_abs_sub_le G r z hr.le hz
    have hpow : |z.2 - fiberLineMap G r z| ^ p ≤ r ^ p :=
      Real.rpow_le_rpow (abs_nonneg _) hsub hp
    exact mul_le_mul_of_nonneg_right hpow (hG_nonneg z)
  have hcost_int : Integrable
      (fun z : α × ℝ => |z.2 - fiberLineMap G r z| ^ p * G z)
      (fiberBase ρ r) :=
    Integrable.mono_nonneg (hG_int.const_mul (r ^ p))
      hmeas_cost.aestronglyMeasurable
      (ae_of_all _ fun z =>
        mul_nonneg (Real.rpow_nonneg (abs_nonneg _) p) (hG_nonneg z))
      hbound
  unfold fiberBase
  simpa using integral_prod
    (fun z : α × ℝ => |z.2 - fiberLineMap G r z| ^ p * G z)
    hcost_int

lemma fiberCoupling_cost_le_reference {G : α × ℝ → ℝ}
    (hG : Measurable G) (hG_nonneg : ∀ z, 0 ≤ G z)
    (hG_fiber : ∀ x, Integrable (fun t => G (x, t)) volume)
    {r b p : ℝ} (hr : 0 < r) (hb : 0 < b) (hp : 1 ≤ p)
    (hG_fiber_Lp : ∀ x, IntegrableOn
      (fun t => |G (x, t) - b| ^ p) (Set.Icc 0 r) volume)
    (hG_int : Integrable G (fiberBase ρ r))
    (hGLp : Integrable (fun z : α × ℝ => |G z - b| ^ p)
      (fiberBase ρ r)) :
    ∫ z : (α × ℝ) × (α × ℝ), |z.1.2 - z.2.2| ^ p
        ∂(fiberCoupling G ρ r) ≤
      2 ^ (2 * p - 1) * r ^ p * b ^ (1 - p) *
        ∫ z : α × ℝ, |G z - b| ^ p ∂(fiberBase ρ r) := by
  let C : ℝ := 2 ^ (2 * p - 1) * r ^ p * b ^ (1 - p)
  let target : α → ℝ := fun x =>
    ∫ t in Set.Icc 0 r, |G (x, t) - b| ^ p ∂volume
  have hpoint : ∀ x : α,
      (∫ t in Set.Icc 0 r,
        |t - fiberLineMap G r (x, t)| ^ p * G (x, t) ∂volume) ≤
        C * target x := by
    intro x
    have hcongr :
        (∫ t in Set.Icc 0 r,
          |t - fiberLineMap G r (x, t)| ^ p * G (x, t) ∂volume) =
        ∫ t in Set.Icc 0 r,
          |t - lineMap (fun s => G (x, s)) r t| ^ p *
            G (x, t) ∂volume := by
      apply setIntegral_congr_fun measurableSet_Icc
      intro t ht
      dsimp only
      rw [fiberLineMap_eq_lineMap (G := G) (r := r) (t := t)
        (x := x) ht.1 ht.2]
    have hcongr2 :
        (∫ t in Set.Icc 0 r,
          |t - lineMap (fun s => G (x, s)) r t| ^ p *
            G (x, t) ∂volume) =
        ∫ t in Set.Icc 0 r,
          |lineMap (fun s => G (x, s)) r t - t| ^ p *
            G (x, t) ∂volume := by
      apply setIntegral_congr_fun measurableSet_Icc
      intro t ht
      dsimp only
      rw [abs_sub_comm]
    rw [hcongr, hcongr2]
    have href := lineMap_scalar_reference_le
      (g := fun t => G (x, t)) (fun t => hG_nonneg (x, t))
      (hG_fiber x) hr hb hp (hG_fiber_Lp x)
    simpa [C, target] using href
  have hGLp' : Integrable (fun z : α × ℝ => |G z - b| ^ p)
      (ρ.prod (volume.restrict (Set.Icc 0 r))) := by
    simpa [fiberBase] using hGLp
  have htarget_int : Integrable target ρ := by
    have h := hGLp'.integral_prod_left
    simpa [target] using h
  have hRint : Integrable (fun x => C * target x) ρ :=
    htarget_int.const_mul C
  have hinner_nn : ∀ᵐ x ∂ρ, 0 ≤
      (∫ t in Set.Icc 0 r,
        |t - fiberLineMap G r (x, t)| ^ p * G (x, t) ∂volume) :=
    ae_of_all _ fun x =>
      integral_nonneg fun t =>
        mul_nonneg (Real.rpow_nonneg (abs_nonneg _) p) (hG_nonneg (x, t))
  have hmono :
      (∫ x, (∫ t in Set.Icc 0 r,
        |t - fiberLineMap G r (x, t)| ^ p * G (x, t) ∂volume) ∂ρ) ≤
      ∫ x, C * target x ∂ρ :=
    integral_mono_of_nonneg hinner_nn hRint (ae_of_all _ hpoint)
  have hFub : (∫ x, target x ∂ρ) =
      ∫ z : α × ℝ, |G z - b| ^ p ∂(fiberBase ρ r) := by
    have h := integral_prod (μ := ρ)
      (ν := volume.restrict (Set.Icc 0 r))
      (fun z : α × ℝ => |G z - b| ^ p) hGLp'
    simpa [fiberBase, target] using h.symm
  rw [fiberCoupling_cost hG hG_nonneg hr hG_int (le_trans zero_le_one hp)]
  calc
    (∫ x, (∫ t in Set.Icc 0 r,
        |t - fiberLineMap G r (x, t)| ^ p * G (x, t) ∂volume) ∂ρ)
        ≤ ∫ x, C * target x ∂ρ := hmono
    _ = C * ∫ x, target x ∂ρ := by rw [integral_const_mul]
    _ = C * ∫ z : α × ℝ, |G z - b| ^ p ∂(fiberBase ρ r) := by rw [hFub]
    _ = 2 ^ (2 * p - 1) * r ^ p * b ^ (1 - p) *
          ∫ z : α × ℝ, |G z - b| ^ p ∂(fiberBase ρ r) := by rfl

end

end SharpTorus
