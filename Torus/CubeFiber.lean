module

public import Torus.Fibers
public import Torus.Transport
public import Torus.Compat

@[expose] public section

namespace SharpTorus

open OMA.S_arxiv_2307_10325
open MeasureTheory

open scoped Interval ENNReal NNReal

noncomputable section

variable {d : ℕ} {ρ : Measure (Vec d)} [IsFiniteMeasure ρ]

/-- Insert a line coordinate as coordinate `0` of `Vec (d+1)`. -/
def cubeInsert (d : ℕ) (z : Vec d × ℝ) : Vec (d+1) :=
  Fin.cons z.2 z.1

lemma cubeInsert_zero (z : Vec d × ℝ) :
    cubeInsert d z 0 = z.2 := by
  simp [cubeInsert]

lemma cubeInsert_succ (z : Vec d × ℝ) (i : Fin d) :
    cubeInsert d z i.succ = z.1 i := by
  simp [cubeInsert]

lemma continuous_cubeInsert (d : ℕ) : Continuous (cubeInsert d) := by
  unfold cubeInsert
  rw [continuous_pi_iff]
  intro j
  refine Fin.cases ?_ ?_ j
  · simpa using (continuous_snd : Continuous fun z : Vec d × ℝ => z.2)
  · intro i
    simpa [Function.comp_def] using (continuous_apply i).comp
      (continuous_fst : Continuous fun z : Vec d × ℝ => z.1)

lemma measurable_cubeInsert (d : ℕ) : Measurable (cubeInsert d) :=
  (continuous_cubeInsert d).measurable

/-- Perturbing only the inserted coordinate gives exact Euclidean cost. -/
lemma euclideanNorm_cubeInsert_sub {z w : Vec d × ℝ} (h : z.1 = w.1) :
    euclideanNorm (cubeInsert d z - cubeInsert d w) = |z.2 - w.2| := by
  unfold euclideanNorm
  rw [Fin.sum_univ_succ]
  have hzero : (cubeInsert d z - cubeInsert d w) 0 = z.2 - w.2 := by
    simp [cubeInsert]
  have hsucc : ∀ i : Fin d,
      (cubeInsert d z - cubeInsert d w) (i.succ) = 0 := by
    intro i
    simp [cubeInsert, h]
  simp [hzero, hsucc, Real.sqrt_sq_eq_abs]

/-- Cube source measure obtained by inserting the fiber coordinate. -/
def cubeFiberSource (G : Vec d × ℝ → ℝ) (ρ : Measure (Vec d)) (r : ℝ) :
    Measure (Vec (d+1)) :=
  Measure.map (cubeInsert d) (fiberSource G ρ r)

/-- Cube target measure obtained by inserting the fiber coordinate. -/
def cubeFiberTarget (G : Vec d × ℝ → ℝ) (ρ : Measure (Vec d)) (r : ℝ) :
    Measure (Vec (d+1)) :=
  Measure.map (cubeInsert d) (fiberTarget G ρ r)

/-- Coordinate map from the fiber product to a pair of `Vec (d+1)` points. -/
def cubeFiberPointMap (G : Vec d × ℝ → ℝ) (r : ℝ)
    (p : Vec d × ℝ) : Vec (d+1) × Vec (d+1) :=
  (cubeInsert d p, cubeInsert d (p.1, fiberLineMap G r p))

/-- Coupling on one coordinate of `Vec (d+1)`, directly from the fiber
source. -/
def cubeFiberCoupling (G : Vec d × ℝ → ℝ) (ρ : Measure (Vec d)) (r : ℝ) :
    Measure (Vec (d+1) × Vec (d+1)) :=
  Measure.map (cubeFiberPointMap G r) (fiberSource G ρ r)

lemma measurable_cubeFiberPointMap {G : Vec d × ℝ → ℝ} (hG : Measurable G)
    (r : ℝ) : Measurable (cubeFiberPointMap G r) := by
  unfold cubeFiberPointMap
  refine (measurable_cubeInsert d).prodMk ?_
  exact (measurable_cubeInsert d).comp
    (measurable_fst.prodMk (fiberLineMap_measurable hG r))

omit [IsFiniteMeasure ρ] in
lemma cubeFiberCoupling_fst {G : Vec d × ℝ → ℝ} (hG : Measurable G) (r : ℝ) :
    Measure.map Prod.fst (cubeFiberCoupling G ρ r) =
      cubeFiberSource G ρ r := by
  unfold cubeFiberCoupling cubeFiberSource
  rw [Measure.map_map measurable_fst (measurable_cubeFiberPointMap hG r)]
  have hcomp : (Prod.fst ∘ cubeFiberPointMap G r) =
      cubeInsert d := by
    funext p
    rfl
  rw [hcomp]

lemma cubeFiberCoupling_snd {G : Vec d × ℝ → ℝ} (hG : Measurable G)
    (hG_nonneg : ∀ z, 0 ≤ G z)
    (hG_fiber : ∀ x, Integrable (fun t => G (x, t)) volume)
    {r : ℝ} (hG_int : Integrable G (fiberBase ρ r)) (hr : 0 < r) :
    Measure.map Prod.snd (cubeFiberCoupling G ρ r) =
      cubeFiberTarget G ρ r := by
  unfold cubeFiberCoupling cubeFiberTarget
  rw [Measure.map_map measurable_snd (measurable_cubeFiberPointMap hG r)]
  have hcomp : (Prod.snd ∘ cubeFiberPointMap G r) =
      cubeInsert d ∘ fiberChangeMap G r := by
    funext p
    rfl
  rw [hcomp]
  rw [← Measure.map_map (measurable_cubeInsert d)
    (measurable_fiberChangeMap hG r)]
  have hinner : Measure.map (fiberChangeMap G r) (fiberSource G ρ r) =
      fiberTarget G ρ r := by
    rw [← fiberCoupling_snd_map (ρ := ρ) hG r]
    exact fiberCoupling_snd hG hG_nonneg hG_fiber hG_int hr
  rw [hinner]

omit [IsFiniteMeasure ρ] in
/-- The line cost on `fiberCoupling` is the same as the pulled-back cost on
the fiber source. -/
lemma fiberCoupling_lineCost_eq_source {G : Vec d × ℝ → ℝ}
    (hG : Measurable G) {r p : ℝ} (hp : 0 ≤ p) :
    ∫ z : (Vec d × ℝ) × (Vec d × ℝ),
        |z.1.2 - z.2.2| ^ p ∂(fiberCoupling G ρ r) =
      ∫ z : Vec d × ℝ,
        |z.2 - fiberLineMap G r z| ^ p ∂(fiberSource G ρ r) := by
  have hreal : Measurable (fun y : ℝ => |y| ^ p) :=
    ((Real.continuous_rpow_const hp).comp continuous_abs).measurable
  have hcost : Measurable (fun z : (Vec d × ℝ) × (Vec d × ℝ) =>
      |z.1.2 - z.2.2| ^ p) := by
    have hdiff : Measurable (fun z : (Vec d × ℝ) × (Vec d × ℝ) =>
        z.1.2 - z.2.2) :=
      (measurable_snd.comp measurable_fst).sub
        (measurable_snd.comp measurable_snd)
    exact hreal.comp hdiff
  unfold fiberCoupling
  rw [integral_map (μ := fiberSource G ρ r)
    (φ := fiberPointMap G r) (measurable_fiberPointMap hG r).aemeasurable
    hcost.aestronglyMeasurable]
  apply integral_congr_ae
  filter_upwards with z
  simp [fiberPointMap, fiberChangeMap]

/-- Exact Euclidean cost of the one-coordinate coupling, written as the
iterated fiber integral. -/
lemma cubeFiberCoupling_cost {G : Vec d × ℝ → ℝ} (hG : Measurable G)
    (hG_nonneg : ∀ z, 0 ≤ G z) {r : ℝ} (hr : 0 < r)
    (hG_int : Integrable G (fiberBase ρ r)) {p : ℝ} (hp : 0 ≤ p) :
    ∫ z : Vec (d+1) × Vec (d+1),
        euclideanNorm (z.1 - z.2) ^ p ∂(cubeFiberCoupling G ρ r) =
      ∫ x : Vec d, (∫ t in Set.Icc 0 r,
        |t - fiberLineMap G r (x, t)| ^ p * G (x, t) ∂volume) ∂ρ := by
  have hmeas_map := measurable_cubeFiberPointMap hG r
  have hcont_norm : Continuous (fun z : Vec (d+1) × Vec (d+1) =>
      euclideanNorm (z.1 - z.2)) :=
    (line_continuous_euclideanNorm (d := d+1)).comp
      (continuous_fst.sub continuous_snd)
  have hcost : Measurable (fun z : Vec (d+1) × Vec (d+1) =>
      euclideanNorm (z.1 - z.2) ^ p) :=
    ((Real.continuous_rpow_const hp).comp hcont_norm).measurable
  unfold cubeFiberCoupling
  rw [integral_map (μ := fiberSource G ρ r)
    (φ := cubeFiberPointMap G r) hmeas_map.aemeasurable
    hcost.aestronglyMeasurable]
  have hfun : (fun z : Vec d × ℝ =>
      euclideanNorm ((cubeFiberPointMap G r z).1 -
        (cubeFiberPointMap G r z).2) ^ p) =
      (fun z : Vec d × ℝ => |z.2 - fiberLineMap G r z| ^ p) := by
    funext z
    have h := euclideanNorm_cubeInsert_sub (z := z)
      (w := (z.1, fiberLineMap G r z)) rfl
    rw [show cubeFiberPointMap G r z =
      (cubeInsert d z, cubeInsert d (z.1, fiberLineMap G r z)) by rfl, h]
  rw [hfun]
  calc
    (∫ z : Vec d × ℝ, |z.2 - fiberLineMap G r z| ^ p
        ∂(fiberSource G ρ r))
        = ∫ z : (Vec d × ℝ) × (Vec d × ℝ),
            |z.1.2 - z.2.2| ^ p ∂(fiberCoupling G ρ r) :=
          (fiberCoupling_lineCost_eq_source (G := G) (ρ := ρ) hG hp).symm
    _ = ∫ x : Vec d, (∫ t in Set.Icc 0 r,
          |t - fiberLineMap G r (x, t)| ^ p * G (x, t) ∂volume) ∂ρ :=
          fiberCoupling_cost hG hG_nonneg hr hG_int hp

/-- `transportCost` inequality on one coordinate of `Vec (d+1)`. -/
lemma transportCost_cubeFiber_le_reference {G : Vec d × ℝ → ℝ}
    (hG : Measurable G) (hG_nonneg : ∀ z, 0 ≤ G z)
    (hG_fiber : ∀ x, Integrable (fun t => G (x, t)) volume)
    {r b p : ℝ} (hr : 0 < r) (hb : 0 < b) (hp : 1 ≤ p)
    (hG_fiber_Lp : ∀ x, IntegrableOn
      (fun t => |G (x, t) - b| ^ p) (Set.Icc 0 r) volume)
    (hG_int : Integrable G (fiberBase ρ r))
    (hGLp : Integrable (fun z : Vec d × ℝ => |G z - b| ^ p)
      (fiberBase ρ r)) :
    transportCost p (fun x y : Vec (d+1) => euclideanNorm (x - y))
        (cubeFiberSource G ρ r) (cubeFiberTarget G ρ r) ≤
      2 ^ (2 * p - 1) * r ^ p * b ^ (1 - p) *
        ∫ z : Vec d × ℝ, |G z - b| ^ p ∂(fiberBase ρ r) := by
  have hdist : ∀ x y : Vec (d+1), 0 ≤ euclideanNorm (x - y) :=
    fun x y => euclideanNorm_nonneg _
  have hle := transportCost_le_of_coupling (d := d+1) p hdist
    (cubeFiberCoupling_fst (ρ := ρ) hG r)
    (cubeFiberCoupling_snd hG hG_nonneg hG_fiber hG_int hr)
  refine le_trans hle ?_
  rw [cubeFiberCoupling_cost hG hG_nonneg hr hG_int (le_trans zero_le_one hp)]
  rw [← fiberCoupling_cost hG hG_nonneg hr hG_int (le_trans zero_le_one hp)]
  exact fiberCoupling_cost_le_reference hG hG_nonneg hG_fiber
    hr hb hp hG_fiber_Lp hG_int hGLp

end

end SharpTorus
