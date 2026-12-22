module

public import Torus.Transport
public import Torus.LinePush
public import Torus.LineReference
public import Torus.Compat

@[expose] public section

namespace SharpTorus

open OMA.S_arxiv_2307_10325
open MeasureTheory

open scoped Interval ENNReal NNReal

noncomputable section

/-- The cumulative-map coupling on one line. -/
def lineCoupling (g : ℝ → ℝ) (r : ℝ) : Measure (ℝ × ℝ) :=
  Measure.map (fun t : ℝ => (t, lineMap g r t)) (lineSource g r)

lemma lineCoupling_fst {g : ℝ → ℝ} (hg : Integrable g volume) (r : ℝ) :
    Measure.map Prod.fst (lineCoupling g r) = lineSource g r := by
  unfold lineCoupling
  have hφ : Measurable (fun t : ℝ => (t, lineMap g r t)) :=
    measurable_id.prodMk (lineMap_measurable hg r)
  rw [Measure.map_map measurable_fst hφ]
  have hcomp : (Prod.fst ∘ fun t : ℝ => (t, lineMap g r t)) = id := by
    funext t
    rfl
  rw [hcomp, Measure.map_id]

lemma lineCoupling_snd {g : ℝ → ℝ} (hg_nonneg : ∀ x, 0 ≤ g x)
    (hg : Integrable g volume) {r : ℝ} (hr : 0 < r) :
    Measure.map Prod.snd (lineCoupling g r) = lineTarget g r := by
  unfold lineCoupling
  have hφ : Measurable (fun t : ℝ => (t, lineMap g r t)) :=
    measurable_id.prodMk (lineMap_measurable hg r)
  rw [Measure.map_map measurable_snd hφ]
  have hcomp : (Prod.snd ∘ fun t : ℝ => (t, lineMap g r t)) =
      lineMap g r := rfl
  rw [hcomp]
  exact lineMap_pushforward_uniform hg_nonneg hg hr

lemma lineCoupling_isFiniteMeasure {g : ℝ → ℝ} (hg : Integrable g volume)
    (r : ℝ) : IsFiniteMeasure (lineCoupling g r) := by
  constructor
  unfold lineCoupling
  have hφ : Measurable (fun t : ℝ => (t, lineMap g r t)) :=
    measurable_id.prodMk (lineMap_measurable hg r)
  rw [Measure.map_apply hφ MeasurableSet.univ]
  simpa using (lineSource_isFiniteMeasure hg r).measure_univ_lt_top

/-- Integral of a function against `lineSource` as a weighted set integral. -/
lemma integral_lineSource_eq_setIntegral {g : ℝ → ℝ}
    (hg_nonneg : ∀ x, 0 ≤ g x) (hg : Integrable g volume) (r : ℝ)
    (F : ℝ → ℝ) :
    ∫ t, F t ∂(lineSource g r) =
      ∫ t in Set.Icc 0 r, F t * g t := by
  unfold lineSource
  rw [setIntegral_withDensity_eq_setIntegral_toReal_smul₀]
  · apply setIntegral_congr_fun measurableSet_Icc
    intro t ht
    have hg0 : 0 ≤ g t := hg_nonneg t
    simp [ENNReal.toReal_ofReal hg0, smul_eq_mul, mul_comm]
  · exact (ENNReal.continuous_ofReal.measurable.comp_aemeasurable
      hg.integrableOn.aestronglyMeasurable.aemeasurable)
  · exact ae_of_all _ fun t => ENNReal.ofReal_lt_top
  · exact measurableSet_Icc

/-- The explicit line coupling has cost equal to the scalar displacement
integral over `[0,r]`. -/
lemma lineCoupling_cost {g : ℝ → ℝ} (hg_nonneg : ∀ x, 0 ≤ g x)
    (hg : Integrable g volume) {r p : ℝ} (hp : 0 ≤ p) :
    ∫ z : ℝ × ℝ, |z.1 - z.2| ^ p ∂(lineCoupling g r) =
      ∫ t in Set.Icc 0 r, |t - lineMap g r t| ^ p * g t := by
  unfold lineCoupling
  have hφ : Measurable (fun t : ℝ => (t, lineMap g r t)) :=
    measurable_id.prodMk (lineMap_measurable hg r)
  have hcont : Continuous (fun z : ℝ × ℝ => |z.1 - z.2| ^ p) := by
    have hsub : Continuous (fun z : ℝ × ℝ => z.1 - z.2) :=
      continuous_fst.sub continuous_snd
    exact (Real.continuous_rpow_const hp).comp (continuous_abs.comp hsub)
  have hint := integral_map (μ := lineSource g r)
    (φ := fun t : ℝ => (t, lineMap g r t)) hφ.aemeasurable
    hcont.measurable.aestronglyMeasurable
  rw [hint]
  have hfun : (fun x : ℝ => |(x, lineMap g r x).1 - (x, lineMap g r x).2| ^ p) =
      (fun x : ℝ => |x - lineMap g r x| ^ p) := rfl
  rw [hfun, integral_lineSource_eq_setIntegral hg_nonneg hg r
    (fun t : ℝ => |t - lineMap g r t| ^ p)]

/-- The explicit line coupling cost is bounded by the scalar reference
estimate of the auxiliary estimates §1. -/
lemma lineCoupling_cost_le_reference {g : ℝ → ℝ}
    (hg_nonneg : ∀ x, 0 ≤ g x) (hg : Integrable g volume)
    {r b p : ℝ} (hr : 0 < r) (hb : 0 < b) (hp : 1 ≤ p)
    (hLp : IntegrableOn (fun x => |g x - b| ^ p) (Set.Icc 0 r) volume) :
    ∫ z : ℝ × ℝ, |z.1 - z.2| ^ p ∂(lineCoupling g r) ≤
      2 ^ (2 * p - 1) * r ^ p * b ^ (1 - p) *
        ∫ x in Set.Icc 0 r, |g x - b| ^ p := by
  rw [lineCoupling_cost hg_nonneg hg (le_trans zero_le_one hp)]
  have h := lineMap_scalar_reference_le hg_nonneg hg hr hb hp hLp
  simpa [abs_sub_comm] using h

lemma line_continuous_euclideanNorm {d : ℕ} :
    Continuous (fun x : Vec d => euclideanNorm x) := by
  unfold euclideanNorm
  exact Real.continuous_sqrt.comp
    (continuous_finsetSum _ fun j _ => (continuous_apply j).pow 2)

/-- Coordinate embedding `ℝ = Vec 1`. -/
def lineVec (t : ℝ) : Vec 1 := fun _ => t

lemma measurable_lineVec : Measurable (lineVec : ℝ → Vec 1) := by
  exact measurable_pi_iff.mpr fun j => measurable_id

lemma lineVec_sub (a b : ℝ) :
    lineVec a - lineVec b = fun _ : Fin 1 => a - b := by
  funext j
  simp [lineVec]

lemma euclideanNorm_lineVec_sub (a b : ℝ) :
    euclideanNorm (lineVec a - lineVec b) = |a - b| := by
  unfold euclideanNorm
  rw [Fin.sum_univ_one, lineVec_sub]
  simp [Real.sqrt_sq_eq_abs]

/-- One-dimensional coupling pushed into `Vec 1`. -/
def lineCouplingVec (g : ℝ → ℝ) (r : ℝ) : Measure (Vec 1 × Vec 1) :=
  Measure.map (fun z : ℝ × ℝ => (lineVec z.1, lineVec z.2))
    (lineCoupling g r)

lemma lineCouplingVec_fst {g : ℝ → ℝ} (hg : Integrable g volume) (r : ℝ) :
    Measure.map Prod.fst (lineCouplingVec g r) =
      Measure.map lineVec (lineSource g r) := by
  unfold lineCouplingVec
  have hpair : Measurable (fun z : ℝ × ℝ => (lineVec z.1, lineVec z.2)) :=
    (measurable_lineVec.comp measurable_fst).prodMk
      (measurable_lineVec.comp measurable_snd)
  rw [Measure.map_map measurable_fst hpair]
  have hcomp : (Prod.fst ∘ fun z : ℝ × ℝ => (lineVec z.1, lineVec z.2)) =
      lineVec ∘ Prod.fst := rfl
  rw [hcomp]
  have hmap : Measure.map (lineVec ∘ Prod.fst) (lineCoupling g r) =
      Measure.map lineVec (Measure.map Prod.fst (lineCoupling g r)) := by
    rw [Measure.map_map measurable_lineVec measurable_fst]
  rw [hmap, lineCoupling_fst hg r]

lemma lineCouplingVec_snd {g : ℝ → ℝ} (hg_nonneg : ∀ x, 0 ≤ g x)
    (hg : Integrable g volume) {r : ℝ} (hr : 0 < r) :
    Measure.map Prod.snd (lineCouplingVec g r) =
      Measure.map lineVec (lineTarget g r) := by
  unfold lineCouplingVec
  have hpair : Measurable (fun z : ℝ × ℝ => (lineVec z.1, lineVec z.2)) :=
    (measurable_lineVec.comp measurable_fst).prodMk
      (measurable_lineVec.comp measurable_snd)
  rw [Measure.map_map measurable_snd hpair]
  have hcomp : (Prod.snd ∘ fun z : ℝ × ℝ => (lineVec z.1, lineVec z.2)) =
      lineVec ∘ Prod.snd := rfl
  rw [hcomp]
  have hmap : Measure.map (lineVec ∘ Prod.snd) (lineCoupling g r) =
      Measure.map lineVec (Measure.map Prod.snd (lineCoupling g r)) := by
    rw [Measure.map_map measurable_lineVec measurable_snd]
  rw [hmap, lineCoupling_snd hg_nonneg hg hr]

lemma lineCouplingVec_cost {g : ℝ → ℝ} {r p : ℝ} (hp : 0 ≤ p) :
    ∫ z : Vec 1 × Vec 1, euclideanNorm (z.1 - z.2) ^ p
        ∂(lineCouplingVec g r) =
      ∫ z : ℝ × ℝ, |z.1 - z.2| ^ p ∂(lineCoupling g r) := by
  unfold lineCouplingVec
  have hpair : Measurable (fun z : ℝ × ℝ => (lineVec z.1, lineVec z.2)) :=
    (measurable_lineVec.comp measurable_fst).prodMk
      (measurable_lineVec.comp measurable_snd)
  have hcont : Continuous (fun z : Vec 1 × Vec 1 =>
      euclideanNorm (z.1 - z.2) ^ p) := by
    have hnorm : Continuous (fun z : Vec 1 × Vec 1 =>
        euclideanNorm (z.1 - z.2)) :=
      line_continuous_euclideanNorm.comp (continuous_fst.sub continuous_snd)
    exact (Real.continuous_rpow_const hp).comp hnorm
  have hint := integral_map (μ := lineCoupling g r)
    (φ := fun z : ℝ × ℝ => (lineVec z.1, lineVec z.2)) hpair.aemeasurable
    hcont.measurable.aestronglyMeasurable
  rw [hint]
  apply integral_congr_ae
  filter_upwards with z
  simp [euclideanNorm_lineVec_sub]

/-- One-dimensional `transportCost` bridge for the coordinate step. -/
lemma transportCost_line_le_reference {g : ℝ → ℝ}
    (hg_nonneg : ∀ x, 0 ≤ g x) (hg : Integrable g volume)
    {r b p : ℝ} (hr : 0 < r) (hb : 0 < b) (hp : 1 ≤ p)
    (hLp : IntegrableOn (fun x => |g x - b| ^ p) (Set.Icc 0 r) volume) :
    transportCost p (fun x y : Vec 1 => euclideanNorm (x - y))
        (Measure.map lineVec (lineSource g r))
        (Measure.map lineVec (lineTarget g r))
      ≤ 2 ^ (2 * p - 1) * r ^ p * b ^ (1 - p) *
          ∫ x in Set.Icc 0 r, |g x - b| ^ p := by
  have hdist : ∀ x y : Vec 1, 0 ≤ euclideanNorm (x - y) :=
    fun x y => euclideanNorm_nonneg _
  have hle := transportCost_le_of_coupling (d := 1) p hdist
    (lineCouplingVec_fst hg r) (lineCouplingVec_snd hg_nonneg hg hr)
  refine le_trans hle ?_
  rw [lineCouplingVec_cost (g := g) (le_trans zero_le_one hp)]
  exact lineCoupling_cost_le_reference hg_nonneg hg hr hb hp hLp

end

end SharpTorus
