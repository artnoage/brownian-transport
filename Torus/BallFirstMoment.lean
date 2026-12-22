module

public import Torus.LocalMass
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Function.JacobianOneDim
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Torus.Compat

@[expose] public section

namespace SharpTorus

open Filter MeasureTheory ProbabilityTheory OMA.S_arxiv_2307_10325
open scoped NNReal ENNReal BigOperators Topology

noncomputable section

/-! ### Section 1: Householder reflections and orthogonal invariance of `heatMeasure d 1` -/

def dotVec {d : ℕ} (x y : Vec d) : ℝ :=
  ∑ j : Fin d, x j * y j

lemma dotVec_self {d : ℕ} (x : Vec d) :
    dotVec x x = (euclideanNorm x) ^ 2 := by
  rw [euclideanNorm_sq]
  unfold dotVec
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

lemma dotVec_comm {d : ℕ} (x y : Vec d) :
    dotVec x y = dotVec y x := by
  unfold dotVec
  refine Finset.sum_congr rfl fun j _ => mul_comm (x j) (y j)

lemma dotVec_add_left {d : ℕ} (x y z : Vec d) :
    dotVec (x + y) z = dotVec x z + dotVec y z := by
  unfold dotVec
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Pi.add_apply]
  ring

lemma dotVec_sub_left {d : ℕ} (x y z : Vec d) :
    dotVec (x - y) z = dotVec x z - dotVec y z := by
  unfold dotVec
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Pi.sub_apply]
  ring

lemma dotVec_sub_right {d : ℕ} (x y z : Vec d) :
    dotVec x (y - z) = dotVec x y - dotVec x z := by
  rw [dotVec_comm, dotVec_sub_left, dotVec_comm y x, dotVec_comm z x]

lemma dotVec_smul_left {d : ℕ} (c : ℝ) (x y : Vec d) :
    dotVec (c • x) y = c * dotVec x y := by
  unfold dotVec
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

lemma dotVec_smul_right {d : ℕ} (c : ℝ) (x y : Vec d) :
    dotVec x (c • y) = c * dotVec x y := by
  rw [dotVec_comm, dotVec_smul_left, dotVec_comm]

lemma euclideanNorm_smul {d : ℕ} (c : ℝ) (x : Vec d) :
    euclideanNorm (c • x) = |c| * euclideanNorm x := by
  unfold euclideanNorm
  have hsum : ∑ j : Fin d, ((c • x) j) ^ 2 = c ^ 2 * ∑ j : Fin d, (x j) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  rw [hsum, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

lemma euclideanNorm_sub_comm {d : ℕ} (x y : Vec d) :
    euclideanNorm (x - y) = euclideanNorm (y - x) := by
  unfold euclideanNorm
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Pi.sub_apply]
  ring

/-- Householder reflection across the hyperplane orthogonal to `u`. -/
def householderMap {d : ℕ} (u : Vec d) : Vec d →ₗ[ℝ] Vec d where
  toFun x := fun j => x j - (2 * dotVec x u) * u j
  map_add' x y := by
    funext j
    simp only [Pi.add_apply, dotVec_add_left]
    ring
  map_smul' c x := by
    funext j
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, dotVec_smul_left]
    ring

lemma householderMap_apply {d : ℕ} (u x : Vec d) (j : Fin d) :
    householderMap u x j = x j - (2 * dotVec x u) * u j := rfl

lemma householderMap_dot_self {d : ℕ} {u : Vec d} (hu : dotVec u u = 1) (x : Vec d) :
    dotVec (householderMap u x) u = -dotVec x u := by
  have hexp : ∀ j : Fin d,
      householderMap u x j * u j = x j * u j - 2 * dotVec x u * (u j * u j) := fun j => by
    rw [householderMap_apply]
    ring
  calc
    dotVec (householderMap u x) u = ∑ j : Fin d, householderMap u x j * u j := rfl
    _ = ∑ j : Fin d, (x j * u j - 2 * dotVec x u * (u j * u j)) :=
          Finset.sum_congr rfl fun j _ => hexp j
    _ = (∑ j : Fin d, x j * u j) - 2 * dotVec x u * ∑ j : Fin d, u j * u j := by
          rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    _ = dotVec x u - 2 * dotVec x u * dotVec u u := rfl
    _ = -dotVec x u := by rw [hu]; ring

lemma householderMap_involutive {d : ℕ} {u : Vec d} (hu : dotVec u u = 1) (x : Vec d) :
    householderMap u (householderMap u x) = x := by
  funext j
  rw [householderMap_apply, householderMap_dot_self hu, householderMap_apply]
  ring

lemma householderMap_comp_self {d : ℕ} {u : Vec d} (hu : dotVec u u = 1) :
    (householderMap u).comp (householderMap u) = LinearMap.id := by
  ext x j
  simp only [LinearMap.comp_apply, LinearMap.id_apply, householderMap_involutive hu]

lemma householderMap_det_sq {d : ℕ} {u : Vec d} (hu : dotVec u u = 1) :
    LinearMap.det (householderMap u) * LinearMap.det (householderMap u) = 1 := by
  rw [← LinearMap.det_comp, householderMap_comp_self hu, LinearMap.det_id]

lemma householderMap_norm {d : ℕ} {u : Vec d} (hu : dotVec u u = 1) (x : Vec d) :
    euclideanNorm (householderMap u x) = euclideanNorm x := by
  unfold euclideanNorm
  congr 1
  have hexp : ∀ j : Fin d,
      (householderMap u x j) ^ 2 =
        (x j) ^ 2 - 4 * dotVec x u * (x j * u j) +
          4 * (dotVec x u) ^ 2 * (u j * u j) := fun j => by
    rw [householderMap_apply]
    ring
  calc
    ∑ j : Fin d, (householderMap u x j) ^ 2
        = ∑ j : Fin d, ((x j) ^ 2 - 4 * dotVec x u * (x j * u j) +
            4 * (dotVec x u) ^ 2 * (u j * u j)) :=
          Finset.sum_congr rfl fun j _ => hexp j
    _ = (∑ j : Fin d, (x j) ^ 2) - 4 * dotVec x u * (∑ j : Fin d, x j * u j) +
          4 * (dotVec x u) ^ 2 * (∑ j : Fin d, u j * u j) := by
          rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ = (∑ j : Fin d, (x j) ^ 2) - 4 * dotVec x u * dotVec x u +
          4 * (dotVec x u) ^ 2 * dotVec u u := rfl
    _ = ∑ j : Fin d, (x j) ^ 2 := by rw [hu]; ring

lemma householderMap_continuous {d : ℕ} (u : Vec d) :
    Continuous (householderMap u) := by
  refine continuous_pi fun j => ?_
  have hdot : Continuous (fun x : Vec d => dotVec x u) := by
    unfold dotVec
    refine continuous_finsetSum Finset.univ fun i _ => ?_
    exact (continuous_apply i).mul continuous_const
  exact (continuous_apply j).sub ((continuous_const.mul hdot).mul continuous_const)

lemma householderMap_measurePreserving_volume {d : ℕ} {u : Vec d} (hu : dotVec u u = 1) :
    MeasurePreserving (householderMap u) (volume : Measure (Vec d)) (volume : Measure (Vec d)) := by
  have hdet_sq := householderMap_det_sq hu
  have hdet_ne : LinearMap.det (householderMap u) ≠ 0 := by
    intro h0
    simp [h0] at hdet_sq
  have habs_det : |LinearMap.det (householderMap u)| = 1 := by
    have hsq : |LinearMap.det (householderMap u)| ^ 2 = 1 := by
      rw [sq_abs, sq, hdet_sq]
    nlinarith [abs_nonneg (LinearMap.det (householderMap u))]
  refine ⟨(householderMap_continuous u).measurable, ?_⟩
  rw [Measure.map_linearMap_addHaar_pi_eq_smul_addHaar hdet_ne (volume : Measure (Vec d)),
    abs_inv, habs_det, inv_one, ENNReal.ofReal_one, one_smul]

lemma householderMap_measurePreserving_heatMeasure {d : ℕ} {u : Vec d} (hu : dotVec u u = 1) :
    MeasurePreserving (householderMap u) (heatMeasure d 1) (heatMeasure d 1) := by
  have hmeas : Measurable (householderMap u) := (householderMap_continuous u).measurable
  have hvol := householderMap_measurePreserving_volume hu
  have hkern : ∀ x : Vec d, heatKernelENNReal d 1 (householderMap u x) = heatKernelENNReal d 1 x := by
    intro x
    rw [heatKernelENNReal_eq_ofReal, heatKernelENNReal_eq_ofReal,
      heatKernelReal_eq_exp, heatKernelReal_eq_exp, householderMap_norm hu]
  refine ⟨hmeas, ?_⟩
  rw [heatMeasure_eq_withDensity one_ne_zero]
  refine Measure.ext fun s hs => ?_
  rw [Measure.map_apply hmeas hs, withDensity_apply _ (hmeas hs), withDensity_apply _ hs,
    ← lintegral_indicator (hmeas hs), ← lintegral_indicator hs]
  have hind : ∀ x : Vec d,
      (householderMap u ⁻¹' s).indicator (heatKernelENNReal d 1) x =
        s.indicator (heatKernelENNReal d 1) (householderMap u x) := fun x => by
    by_cases hx : householderMap u x ∈ s
    · simp [Set.mem_preimage, hx, hkern x]
    · simp [Set.mem_preimage, hx]
  simp_rw [hind]
  exact hvol.lintegral_comp ((measurable_heatKernelENNReal d 1).indicator hs)

/-- Any two vectors of equal Euclidean norm are mapped to each other by a linear isometry
preserving `heatMeasure d 1`. -/
lemma exists_orth_map_eq {d : ℕ} {y z : Vec d} (hnorm : euclideanNorm y = euclideanNorm z) :
    ∃ T : Vec d →ₗ[ℝ] Vec d,
      MeasurePreserving T (heatMeasure d 1) (heatMeasure d 1) ∧
      (∀ x : Vec d, euclideanNorm (T x) = euclideanNorm x) ∧
      T y = z := by
  by_cases hyz : y = z
  · subst hyz
    exact ⟨LinearMap.id, MeasurePreserving.id _, fun _ => rfl, rfl⟩
  · let w : Vec d := y - z
    have hw_ne : w ≠ 0 := sub_ne_zero.mpr hyz
    have hnw_pos : 0 < euclideanNorm w := euclideanNorm_pos_of_ne_zero hw_ne
    let u : Vec d := (euclideanNorm w)⁻¹ • w
    have hu : dotVec u u = 1 := by
      dsimp only [u]
      rw [dotVec_smul_left, dotVec_smul_right, dotVec_self]
      field_simp [hnw_pos.ne']
    have hdot_yw : 2 * dotVec y w = (euclideanNorm w) ^ 2 := by
      have hww : (euclideanNorm w) ^ 2 = dotVec y y - 2 * dotVec y z + dotVec z z := by
        rw [← dotVec_self w]
        dsimp only [w]
        rw [dotVec_sub_left, dotVec_sub_right, dotVec_sub_right, dotVec_comm z y]
        ring
      have hyz_sq : dotVec z z = dotVec y y := by
        rw [dotVec_self, dotVec_self, hnorm]
      have hsub : dotVec y w = dotVec y y - dotVec y z := by
        dsimp only [w]
        exact dotVec_sub_right y y z
      linarith
    refine ⟨householderMap u, householderMap_measurePreserving_heatMeasure hu,
      householderMap_norm hu, ?_⟩
    funext j
    rw [householderMap_apply]
    have hdot_yu : 2 * dotVec y u = euclideanNorm w := by
      dsimp only [u]
      rw [dotVec_smul_right]
      have hmul : 2 * ((euclideanNorm w)⁻¹ * dotVec y w) =
          (euclideanNorm w)⁻¹ * (2 * dotVec y w) := by ring
      rw [hmul, hdot_yw]
      field_simp [hnw_pos.ne']
    rw [hdot_yu]
    dsimp only [u, w]
    simp only [Pi.smul_apply, smul_eq_mul, Pi.sub_apply]
    have hcancel : euclideanNorm w * ((euclideanNorm w)⁻¹ * (y j - z j)) = y j - z j := by
      field_simp [hnw_pos.ne']
    linarith

/-- Radial projection onto the unit sphere (mapping `0` to `0`). -/
def unitProj {d : ℕ} (x : Vec d) : Vec d :=
  fun j => x j / euclideanNorm x

lemma measurable_unitProj (d : ℕ) : Measurable (unitProj (d := d)) := by
  refine Measurable.of_eval fun j => ?_
  exact (measurable_pi_apply j).div (measurable_euclideanNorm d)

lemma ballInitial_eq_map_unitProj (d : ℕ) :
    ballInitial d = Measure.map (unitProj (d := d)) (heatMeasure d 1) := rfl

instance isProbabilityMeasure_ballInitial (d : ℕ) :
    IsProbabilityMeasure (ballInitial d) := by
  rw [ballInitial_eq_map_unitProj]
  exact SharpTorus.isProbabilityMeasure_map (measurable_unitProj d).aemeasurable

lemma euclideanNorm_unitProj {d : ℕ} {x : Vec d} (hx : x ≠ 0) :
    euclideanNorm (unitProj x) = 1 := by
  have hpos : 0 < euclideanNorm x := euclideanNorm_pos_of_ne_zero hx
  have hsum : ∑ j : Fin d, (unitProj x j) ^ 2 = 1 := by
    unfold unitProj
    simp_rw [div_pow]
    rw [← Finset.sum_div, ← euclideanNorm_sq, div_self (pow_ne_zero 2 hpos.ne')]
  unfold euclideanNorm
  rw [hsum, Real.sqrt_one]

lemma unitProj_linear_orth {d : ℕ} (T : Vec d →ₗ[ℝ] Vec d)
    (hnorm : ∀ x : Vec d, euclideanNorm (T x) = euclideanNorm x) (x : Vec d) :
    unitProj (T x) = T (unitProj x) := by
  have hup : unitProj x = (euclideanNorm x)⁻¹ • x := by
    funext j
    simp [unitProj, div_eq_inv_mul]
  have hupT : unitProj (T x) = (euclideanNorm (T x))⁻¹ • T x := by
    funext j
    simp [unitProj, div_eq_inv_mul]
  rw [hupT, hup, hnorm x, map_smul]

lemma heatMeasure_singleton_zero {d : ℕ} (hd : 0 < d) :
    heatMeasure d 1 ({0} : Set (Vec d)) = 0 := by
  rw [heatMeasure_eq_withDensity one_ne_zero, withDensity_apply _ (measurableSet_singleton 0)]
  have hvol0 : (volume : Measure (Vec d)) ({0} : Set (Vec d)) = 0 := by
    have hpi : ({0} : Set (Vec d)) = Set.univ.pi (fun _ : Fin d => ({0} : Set ℝ)) := by
      ext x
      simp only [Set.mem_singleton_iff, Set.mem_univ_pi]
      constructor
      · intro hx j; simp [hx]
      · intro hx; funext j; exact hx j
    rw [hpi, volume_pi, Measure.pi_pi]
    refine Finset.prod_eq_zero (Finset.mem_univ (⟨0, hd⟩ : Fin d)) ?_
    simp
  exact setLIntegral_measure_zero _ _ hvol0

lemma heatMeasure_ae_ne_zero {d : ℕ} (hd : 0 < d) :
    ∀ᵐ x : Vec d ∂heatMeasure d 1, x ≠ 0 := by
  rw [ae_iff]
  have hset : {x : Vec d | ¬x ≠ 0} = ({0} : Set (Vec d)) := by
    ext x
    simp
  rw [hset]
  exact heatMeasure_singleton_zero hd

lemma ballInitial_ae_euclideanNorm_eq_one {d : ℕ} (hd : 0 < d) :
    ∀ᵐ x : Vec d ∂ballInitial d, euclideanNorm x = 1 := by
  rw [ballInitial_eq_map_unitProj, ae_map_iff (measurable_unitProj d).aemeasurable]
  · filter_upwards [heatMeasure_ae_ne_zero hd] with x hx
    exact euclideanNorm_unitProj hx
  · exact measurableSet_eq_fun (measurable_euclideanNorm d) measurable_const

/-- First standard basis vector in `Vec d`. -/
def e0Vec (d : ℕ) (hd : 0 < d) : Vec d :=
  fun j => if j = ⟨0, hd⟩ then 1 else 0

lemma euclideanNorm_e0Vec (d : ℕ) (hd : 0 < d) :
    euclideanNorm (e0Vec d hd) = 1 := by
  unfold euclideanNorm e0Vec
  have hsum : ∑ j : Fin d, (if j = (⟨0, hd⟩ : Fin d) then (1 : ℝ) else 0) ^ 2 = 1 := by
    have hite : ∀ j : Fin d,
        (if j = (⟨0, hd⟩ : Fin d) then (1 : ℝ) else 0) ^ 2 =
          if j = (⟨0, hd⟩ : Fin d) then 1 else 0 := fun j => by
      split_ifs <;> norm_num
    simp_rw [hite]
    simp
  rw [hsum, Real.sqrt_one]

lemma euclideanNorm_smul_e0Vec {d : ℕ} (hd : 0 < d) {r : ℝ} (hr : 0 ≤ r) :
    euclideanNorm (r • e0Vec d hd) = r := by
  rw [euclideanNorm_smul, abs_of_nonneg hr, euclideanNorm_e0Vec, mul_one]

lemma euclideanNorm_unitProj_sub_smul_e0Vec {d : ℕ} (hd : 0 < d) {x : Vec d} (hx : x ≠ 0)
    (r : ℝ) :
    (euclideanNorm (unitProj x - r • e0Vec d hd)) ^ 2 =
      1 - 2 * r * (x ⟨0, hd⟩ / euclideanNorm x) + r ^ 2 := by
  rw [← dotVec_self, dotVec_sub_left, dotVec_sub_right, dotVec_sub_right,
    dotVec_self, dotVec_self, euclideanNorm_unitProj hx,
    dotVec_comm (r • e0Vec d hd) (unitProj x),
    dotVec_smul_right, euclideanNorm_smul, euclideanNorm_e0Vec, mul_one, sq_abs]
  have hdot : dotVec (unitProj x) (e0Vec d hd) = x ⟨0, hd⟩ / euclideanNorm x := by
    unfold dotVec e0Vec unitProj
    have hite : ∀ j : Fin d,
        x j / euclideanNorm x * (if j = (⟨0, hd⟩ : Fin d) then (1 : ℝ) else 0) =
          if j = (⟨0, hd⟩ : Fin d) then x j / euclideanNorm x else 0 := fun j => by
      split_ifs <;> ring
    simp_rw [hite]
    simp
  rw [hdot]
  ring

/-- Rotational reduction of radial integrals on `ballInitial d` to the first coordinate axis. -/
lemma ballInitial_lintegral_radial_eq_axis {d : ℕ} (hd : 0 < d)
    {F : ℝ → ℝ≥0∞} (hF : Measurable F) (y : Vec d) :
    ∫⁻ s : Vec d, F (euclideanNorm (y - s)) ∂ballInitial d =
      ∫⁻ x : Vec d,
        F (Real.sqrt (1 - 2 * euclideanNorm y * (x ⟨0, hd⟩ / euclideanNorm x) +
          (euclideanNorm y) ^ 2)) ∂heatMeasure d 1 := by
  have hmeas_y : Measurable (fun s : Vec d => F (euclideanNorm (y - s))) :=
    hF.comp ((measurable_euclideanNorm d).comp (measurable_const.sub measurable_id))
  rw [ballInitial_eq_map_unitProj, lintegral_map hmeas_y (measurable_unitProj d)]
  let r : ℝ := euclideanNorm y
  let z : Vec d := r • e0Vec d hd
  have hnorm_yz : euclideanNorm y = euclideanNorm z := by
    dsimp only [z, r]
    rw [euclideanNorm_smul_e0Vec hd (heat_euclideanNorm_nonneg y)]
  rcases exists_orth_map_eq hnorm_yz with ⟨T, hmp, hTnorm, hTy⟩
  have hcongr1 : ∀ x : Vec d,
      F (euclideanNorm (y - unitProj x)) = F (euclideanNorm (unitProj (T x) - z)) := by
    intro x
    congr 1
    rw [euclideanNorm_sub_comm, ← hTnorm (unitProj x - y), map_sub,
      ← unitProj_linear_orth T hTnorm x, hTy]
  simp_rw [hcongr1]
  have hmeas_z : Measurable (fun u : Vec d => F (euclideanNorm (unitProj u - z))) :=
    hF.comp ((measurable_euclideanNorm d).comp ((measurable_unitProj d).sub measurable_const))
  rw [hmp.lintegral_comp hmeas_z]
  refine lintegral_congr_ae ?_
  filter_upwards [heatMeasure_ae_ne_zero hd] with x hx
  congr 1
  have hsq := euclideanNorm_unitProj_sub_smul_e0Vec hd hx r
  rw [← hsq, Real.sqrt_sq (heat_euclideanNorm_nonneg _)]

/-! ### Section 2: 1D Gaussian slice marginal density of `x 0 / euclideanNorm x` -/

/-- Normalization constant for the 1D coordinate-ratio marginal of `heatMeasure (d' + 1) 1`. -/
def sliceConst (d' : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal ((Real.sqrt (2 * Real.pi))⁻¹) *
    ∫⁻ v : Vec d', ENNReal.ofReal (euclideanNorm v) ∂heatMeasure d' 1

lemma lintegral_volume_real_scale {a : ℝ} (ha : 0 < a) {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ z : ℝ, g z ∂(volume : Measure ℝ) =
      ENNReal.ofReal a * ∫⁻ s : ℝ, g (a * s) ∂(volume : Measure ℝ) := by
  have hmap : Measure.map (a • ·) (volume : Measure ℝ) =
      ENNReal.ofReal (a⁻¹) • (volume : Measure ℝ) := by
    rw [Measure.map_addHaar_smul (volume : Measure ℝ) ha.ne']
    simp [Module.finrank_self, abs_of_pos (inv_pos.mpr ha)]
  have h1 : ∫⁻ s : ℝ, g (a * s) ∂(volume : Measure ℝ) =
      ENNReal.ofReal (a⁻¹) * ∫⁻ z : ℝ, g z ∂(volume : Measure ℝ) := by
    have hsmul : (fun s : ℝ => g (a * s)) = fun s : ℝ => g (a • s) := rfl
    rw [hsmul, ← lintegral_map hg (measurable_const_smul a), hmap, lintegral_smul_measure]
    rfl
  rw [h1, ← mul_assoc, ← ENNReal.ofReal_mul ha.le, mul_inv_cancel₀ ha.ne',
    ENNReal.ofReal_one, one_mul]

lemma lintegral_volume_vec_scale {d' : ℕ} {c : ℝ} (hc : 0 < c) {H : Vec d' → ℝ≥0∞}
    (hH : Measurable H) :
    ∫⁻ w : Vec d', H (c • w) ∂(volume : Measure (Vec d')) =
      ENNReal.ofReal ((c ^ d')⁻¹) * ∫⁻ v : Vec d', H v ∂(volume : Measure (Vec d')) := by
  have hfin : Module.finrank ℝ (Vec d') = d' := by
    simp [Vec]
  have hmap : Measure.map (c • ·) (volume : Measure (Vec d')) =
      ENNReal.ofReal ((c ^ d')⁻¹) • (volume : Measure (Vec d')) := by
    rw [Measure.map_addHaar_smul (volume : Measure (Vec d')) hc.ne', hfin,
      abs_of_pos (inv_pos.mpr (pow_pos hc d'))]
  rw [← lintegral_map hH (measurable_const_smul c), hmap, lintegral_smul_measure]
  rfl

lemma heatKernelENNReal_smul_sqrt_one_add_sq (d' : ℕ) (s : ℝ) (w : Vec d') :
    heatKernelENNReal d' 1 w * ENNReal.ofReal (Real.exp (-(euclideanNorm w) ^ 2 * s ^ 2 / 2)) =
      heatKernelENNReal d' 1 (Real.sqrt (1 + s ^ 2) • w) := by
  rw [heatKernelENNReal_eq_ofReal, heatKernelENNReal_eq_ofReal,
    ← ENNReal.ofReal_mul (heatKernelReal_nonneg d' 1 w)]
  congr 1
  rw [heatKernelReal_eq_exp, heatKernelReal_eq_exp, euclideanNorm_smul]
  have h1s : 0 ≤ 1 + s ^ 2 := by positivity
  have hsq : (|Real.sqrt (1 + s ^ 2)| * euclideanNorm w) ^ 2 =
      (1 + s ^ 2) * (euclideanNorm w) ^ 2 := by
    rw [mul_pow, sq_abs, Real.sq_sqrt h1s]
  rw [hsq, NNReal.coe_one, mul_one, mul_assoc, ← Real.exp_add]
  congr 2
  ring

/-- First-stage 1D marginal formula for `x 0 / euclideanNorm x` in the `s ∈ ℝ` parameterization. -/
lemma heatMeasure_lintegral_coord_div_norm_real {d' : ℕ} (hd' : 1 ≤ d')
    {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x : Vec (d' + 1), f (x 0 / euclideanNorm x) ∂heatMeasure (d' + 1) 1 =
      sliceConst d' * ∫⁻ s : ℝ,
        f (s / Real.sqrt (1 + s ^ 2)) *
          ENNReal.ofReal ((1 + s ^ 2) ^ (-(((d' + 1 : ℕ) : ℝ)) / 2)) ∂(volume : Measure ℝ) := by
  let e : Vec (d' + 1) ≃ᵐ ℝ × Vec d' :=
    MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d' + 1) => ℝ) 0
  have hmp : MeasurePreserving e (heatMeasure (d' + 1) 1)
      ((gaussianReal 0 1).prod (heatMeasure d' 1)) := by
    simpa only [heatMeasure, Fin.succAbove_zero] using
      measurePreserving_piFinSuccAbove (fun _ : Fin (d' + 1) => gaussianReal 0 1) 0
  let G : ℝ × Vec d' → ℝ≥0∞ :=
    fun p => f (p.1 / Real.sqrt (p.1 ^ 2 + (euclideanNorm p.2) ^ 2))
  have hG_meas : Measurable G := by
    refine hf.comp (measurable_fst.div (Real.continuous_sqrt.measurable.comp ?_))
    exact (measurable_fst.pow_const 2).add
      (((measurable_euclideanNorm d').comp measurable_snd).pow_const 2)
  have hcomp : ∀ x : Vec (d' + 1), f (x 0 / euclideanNorm x) = G (e x) := by
    intro x
    dsimp only [G, e]
    congr 2
    unfold euclideanNorm
    congr 1
    rw [Fin.sum_univ_succ]
    congr 1
    rw [Real.sq_sqrt (Finset.sum_nonneg fun j _ => sq_nonneg _)]
    rfl
  simp_rw [hcomp]
  rw [hmp.lintegral_comp hG_meas, lintegral_prod_symm _ hG_meas.aemeasurable]
  have hinner_w : ∀ w : Vec d', w ≠ 0 →
      (∫⁻ z : ℝ, G (z, w) ∂gaussianReal 0 1) =
        ENNReal.ofReal ((Real.sqrt (2 * Real.pi))⁻¹) * ENNReal.ofReal (euclideanNorm w) *
          ∫⁻ s : ℝ,
            ENNReal.ofReal (Real.exp (-(euclideanNorm w) ^ 2 * s ^ 2 / 2)) *
              f (s / Real.sqrt (1 + s ^ 2)) ∂(volume : Measure ℝ) := by
    intro w hw
    have hnw_pos : 0 < euclideanNorm w := euclideanNorm_pos_of_ne_zero hw
    have hGw_meas : Measurable (fun z : ℝ => G (z, w)) :=
      hG_meas.comp (measurable_id.prodMk measurable_const)
    rw [gaussianReal_of_var_ne_zero 0 one_ne_zero,
      lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF 0 1) hGw_meas]
    simp only [Pi.mul_apply]
    have hprod_meas : Measurable (fun z : ℝ => gaussianPDF 0 1 z * G (z, w)) :=
      (measurable_gaussianPDF 0 1).mul hGw_meas
    rw [lintegral_volume_real_scale hnw_pos hprod_meas]
    have hcongr_s : ∀ s : ℝ,
        gaussianPDF 0 1 (euclideanNorm w * s) * G (euclideanNorm w * s, w) =
          ENNReal.ofReal ((Real.sqrt (2 * Real.pi))⁻¹) *
            (ENNReal.ofReal (Real.exp (-(euclideanNorm w) ^ 2 * s ^ 2 / 2)) *
              f (s / Real.sqrt (1 + s ^ 2))) := by
      intro s
      have harg : (euclideanNorm w * s) /
          Real.sqrt ((euclideanNorm w * s) ^ 2 + (euclideanNorm w) ^ 2) =
            s / Real.sqrt (1 + s ^ 2) := by
        have hsum : (euclideanNorm w * s) ^ 2 + (euclideanNorm w) ^ 2 =
            (euclideanNorm w) ^ 2 * (1 + s ^ 2) := by ring
        rw [hsum, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hnw_pos.le,
          mul_div_mul_left _ _ hnw_pos.ne']
      have hpdf : gaussianPDF 0 1 (euclideanNorm w * s) =
          ENNReal.ofReal ((Real.sqrt (2 * Real.pi))⁻¹) *
            ENNReal.ofReal (Real.exp (-(euclideanNorm w) ^ 2 * s ^ 2 / 2)) := by
        unfold gaussianPDF gaussianPDFReal
        simp only [sub_zero, NNReal.coe_one, mul_one]
        rw [ENNReal.ofReal_mul (by positivity)]
        congr 2
        ring
      dsimp only [G]
      rw [harg, hpdf, mul_assoc]
    simp_rw [hcongr_s]
    rw [lintegral_const_mul _]
    · ring
    · refine (ENNReal.measurable_ofReal.comp ?_).mul
        (hf.comp (measurable_id.div (Real.continuous_sqrt.measurable.comp
          (measurable_const.add (measurable_id.pow_const 2)))))
      exact Real.continuous_exp.measurable.comp
        ((measurable_const.mul (measurable_id.pow_const 2)).div_const 2)
  have hd'_pos : 0 < d' := Nat.lt_of_lt_of_le Nat.zero_lt_one hd'
  have hcongr_w :
      ∫⁻ w : Vec d', (∫⁻ z : ℝ, G (z, w) ∂gaussianReal 0 1) ∂heatMeasure d' 1 =
        ∫⁻ w : Vec d',
          ENNReal.ofReal ((Real.sqrt (2 * Real.pi))⁻¹) * ENNReal.ofReal (euclideanNorm w) *
            ∫⁻ s : ℝ,
              ENNReal.ofReal (Real.exp (-(euclideanNorm w) ^ 2 * s ^ 2 / 2)) *
                f (s / Real.sqrt (1 + s ^ 2)) ∂(volume : Measure ℝ) ∂heatMeasure d' 1 := by
    refine lintegral_congr_ae ?_
    filter_upwards [heatMeasure_ae_ne_zero hd'_pos] with w hw
    exact hinner_w w hw
  rw [hcongr_w]
  have hmeas_inner : Measurable (fun p : Vec d' × ℝ =>
      heatKernelENNReal d' 1 p.1 * ENNReal.ofReal (euclideanNorm p.1) *
        (ENNReal.ofReal (Real.exp (-(euclideanNorm p.1) ^ 2 * p.2 ^ 2 / 2)) *
          f (p.2 / Real.sqrt (1 + p.2 ^ 2)))) := by
    have h1 : Measurable (fun p : Vec d' × ℝ => heatKernelENNReal d' 1 p.1) :=
      (measurable_heatKernelENNReal d' 1).comp measurable_fst
    have h2 : Measurable (fun p : Vec d' × ℝ => ENNReal.ofReal (euclideanNorm p.1)) :=
      ENNReal.measurable_ofReal.comp ((measurable_euclideanNorm d').comp measurable_fst)
    have h3 : Measurable (fun p : Vec d' × ℝ =>
        ENNReal.ofReal (Real.exp (-(euclideanNorm p.1) ^ 2 * p.2 ^ 2 / 2))) := by
      refine ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp ?_)
      have hsq1 : Measurable (fun p : Vec d' × ℝ => -((euclideanNorm p.1) ^ 2)) :=
        (((measurable_euclideanNorm d').comp measurable_fst).pow_const 2).neg
      exact (hsq1.mul (measurable_snd.pow_const 2)).div_const 2
    have h4 : Measurable (fun p : Vec d' × ℝ => f (p.2 / Real.sqrt (1 + p.2 ^ 2))) :=
      hf.comp (measurable_snd.div (Real.continuous_sqrt.measurable.comp
        (measurable_const.add (measurable_snd.pow_const 2))))
    exact (h1.mul h2).mul (h3.mul h4)
  have hmeas_w : Measurable (fun w : Vec d' =>
      ENNReal.ofReal ((Real.sqrt (2 * Real.pi))⁻¹) * ENNReal.ofReal (euclideanNorm w) *
        ∫⁻ s : ℝ,
          ENNReal.ofReal (Real.exp (-(euclideanNorm w) ^ 2 * s ^ 2 / 2)) *
            f (s / Real.sqrt (1 + s ^ 2)) ∂(volume : Measure ℝ)) := by
    have hinner2 : Measurable (fun p : Vec d' × ℝ =>
        ENNReal.ofReal (Real.exp (-(euclideanNorm p.1) ^ 2 * p.2 ^ 2 / 2)) *
          f (p.2 / Real.sqrt (1 + p.2 ^ 2))) := by
      refine (ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp ?_)).mul
        (hf.comp (measurable_snd.div (Real.continuous_sqrt.measurable.comp
          (measurable_const.add (measurable_snd.pow_const 2)))))
      exact ((((measurable_euclideanNorm d').comp measurable_fst).pow_const 2).neg.mul
        (measurable_snd.pow_const 2)).div_const 2
    exact (measurable_const.mul (ENNReal.measurable_ofReal.comp (measurable_euclideanNorm d'))).mul
      hinner2.lintegral_prod_right'
  rw [heatMeasure_eq_withDensity one_ne_zero,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_heatKernelENNReal d' 1) hmeas_w]
  simp only [Pi.mul_apply]
  have hpull : ∀ w : Vec d',
      heatKernelENNReal d' 1 w *
          (ENNReal.ofReal ((Real.sqrt (2 * Real.pi))⁻¹) * ENNReal.ofReal (euclideanNorm w) *
            ∫⁻ s : ℝ,
              ENNReal.ofReal (Real.exp (-(euclideanNorm w) ^ 2 * s ^ 2 / 2)) *
                f (s / Real.sqrt (1 + s ^ 2)) ∂(volume : Measure ℝ)) =
        ENNReal.ofReal ((Real.sqrt (2 * Real.pi))⁻¹) *
          ∫⁻ s : ℝ,
            heatKernelENNReal d' 1 w * ENNReal.ofReal (euclideanNorm w) *
              (ENNReal.ofReal (Real.exp (-(euclideanNorm w) ^ 2 * s ^ 2 / 2)) *
                f (s / Real.sqrt (1 + s ^ 2))) ∂(volume : Measure ℝ) := by
    intro w
    rw [lintegral_const_mul _]
    · ring
    · refine (ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp ?_)).mul
        (hf.comp (measurable_id.div (Real.continuous_sqrt.measurable.comp
          (measurable_const.add (measurable_id.pow_const 2)))))
      exact ((measurable_const.mul (measurable_id.pow_const 2)).div_const 2)
  simp_rw [hpull]
  rw [lintegral_const_mul _ hmeas_inner.lintegral_prod_right']
  rw [lintegral_lintegral_swap hmeas_inner.aemeasurable]
  have hswap_s : ∀ s : ℝ,
      (∫⁻ w : Vec d',
          heatKernelENNReal d' 1 w * ENNReal.ofReal (euclideanNorm w) *
            (ENNReal.ofReal (Real.exp (-(euclideanNorm w) ^ 2 * s ^ 2 / 2)) *
              f (s / Real.sqrt (1 + s ^ 2))) ∂(volume : Measure (Vec d'))) =
        (∫⁻ v : Vec d', ENNReal.ofReal (euclideanNorm v) ∂heatMeasure d' 1) *
          (f (s / Real.sqrt (1 + s ^ 2)) *
            ENNReal.ofReal ((1 + s ^ 2) ^ (-(((d' + 1 : ℕ) : ℝ)) / 2))) := by
    intro s
    let c : ℝ := Real.sqrt (1 + s ^ 2)
    have h1s_pos : (0 : ℝ) < 1 + s ^ 2 := by positivity
    have hc_pos : 0 < c := Real.sqrt_pos.mpr h1s_pos
    have hrew : ∀ w : Vec d',
        heatKernelENNReal d' 1 w * ENNReal.ofReal (euclideanNorm w) *
            (ENNReal.ofReal (Real.exp (-(euclideanNorm w) ^ 2 * s ^ 2 / 2)) *
              f (s / Real.sqrt (1 + s ^ 2))) =
          (f (s / Real.sqrt (1 + s ^ 2)) * ENNReal.ofReal c⁻¹) *
            (heatKernelENNReal d' 1 (c • w) * ENNReal.ofReal (euclideanNorm (c • w))) := by
      intro w
      have hnorm_cw : euclideanNorm w = c⁻¹ * euclideanNorm (c • w) := by
        rw [euclideanNorm_smul, abs_of_pos hc_pos]
        field_simp [hc_pos.ne']
      have hker := heatKernelENNReal_smul_sqrt_one_add_sq d' s w
      calc
        heatKernelENNReal d' 1 w * ENNReal.ofReal (euclideanNorm w) *
            (ENNReal.ofReal (Real.exp (-(euclideanNorm w) ^ 2 * s ^ 2 / 2)) *
              f (s / Real.sqrt (1 + s ^ 2)))
            = f (s / Real.sqrt (1 + s ^ 2)) * ENNReal.ofReal (euclideanNorm w) *
                (heatKernelENNReal d' 1 w *
                  ENNReal.ofReal (Real.exp (-(euclideanNorm w) ^ 2 * s ^ 2 / 2))) := by ring
        _ = f (s / Real.sqrt (1 + s ^ 2)) *
              (ENNReal.ofReal c⁻¹ * ENNReal.ofReal (euclideanNorm (c • w))) *
              heatKernelENNReal d' 1 (c • w) := by
              rw [hker, hnorm_cw, ENNReal.ofReal_mul (inv_nonneg.mpr hc_pos.le)]
        _ = (f (s / Real.sqrt (1 + s ^ 2)) * ENNReal.ofReal c⁻¹) *
              (heatKernelENNReal d' 1 (c • w) * ENNReal.ofReal (euclideanNorm (c • w))) := by
              ring
    simp_rw [hrew]
    let H : Vec d' → ℝ≥0∞ := fun v => heatKernelENNReal d' 1 v * ENNReal.ofReal (euclideanNorm v)
    have hH_meas : Measurable H :=
      (measurable_heatKernelENNReal d' 1).mul
        (ENNReal.measurable_ofReal.comp (measurable_euclideanNorm d'))
    have hH_cw_meas : Measurable (fun w : Vec d' => H (c • w)) :=
      hH_meas.comp (measurable_const_smul c)
    change (∫⁻ w : Vec d',
        (f (s / Real.sqrt (1 + s ^ 2)) * ENNReal.ofReal c⁻¹) * H (c • w)
        ∂(volume : Measure (Vec d'))) = _
    rw [lintegral_const_mul _ hH_cw_meas, lintegral_volume_vec_scale hc_pos hH_meas]
    have hH_int : ∫⁻ v : Vec d', H v ∂(volume : Measure (Vec d')) =
        ∫⁻ v : Vec d', ENNReal.ofReal (euclideanNorm v) ∂heatMeasure d' 1 := by
      have hmn : Measurable (fun v : Vec d' => ENNReal.ofReal (euclideanNorm v)) :=
        ENNReal.measurable_ofReal.comp (measurable_euclideanNorm d')
      rw [heatMeasure_eq_withDensity one_ne_zero,
        lintegral_withDensity_eq_lintegral_mul _ (measurable_heatKernelENNReal d' 1) hmn]
      rfl
    rw [hH_int]
    have hpow : ENNReal.ofReal c⁻¹ * ENNReal.ofReal ((c ^ d')⁻¹) =
        ENNReal.ofReal ((1 + s ^ 2) ^ (-(((d' + 1 : ℕ) : ℝ)) / 2)) := by
      rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hc_pos.le)]
      congr 1
      have h1 : c⁻¹ * (c ^ d')⁻¹ = (c⁻¹) ^ (d' + 1) := by
        rw [pow_succ', inv_pow]
      rw [h1]
      exact inv_sqrt_pow_eq_rpow h1s_pos (d' + 1)
    calc
      f (s / Real.sqrt (1 + s ^ 2)) * ENNReal.ofReal c⁻¹ *
          (ENNReal.ofReal ((c ^ d')⁻¹) *
            ∫⁻ v : Vec d', ENNReal.ofReal (euclideanNorm v) ∂heatMeasure d' 1)
          = (∫⁻ v : Vec d', ENNReal.ofReal (euclideanNorm v) ∂heatMeasure d' 1) *
              (f (s / Real.sqrt (1 + s ^ 2)) *
                (ENNReal.ofReal c⁻¹ * ENNReal.ofReal ((c ^ d')⁻¹))) := by ring
      _ = (∫⁻ v : Vec d', ENNReal.ofReal (euclideanNorm v) ∂heatMeasure d' 1) *
            (f (s / Real.sqrt (1 + s ^ 2)) *
              ENNReal.ofReal ((1 + s ^ 2) ^ (-(((d' + 1 : ℕ) : ℝ)) / 2))) := by
            rw [hpow]
  simp_rw [hswap_s]
  have hmeas_s : Measurable (fun s : ℝ =>
      f (s / Real.sqrt (1 + s ^ 2)) *
        ENNReal.ofReal ((1 + s ^ 2) ^ (-(((d' + 1 : ℕ) : ℝ)) / 2))) := by
    refine (hf.comp (measurable_id.div (Real.continuous_sqrt.measurable.comp
      (measurable_const.add (measurable_id.pow_const 2))))).mul ?_
    exact ENNReal.measurable_ofReal.comp
      ((measurable_const.add (measurable_id.pow_const 2)).pow_const _)
  rw [lintegral_const_mul _ hmeas_s, ← mul_assoc]
  rfl

/-- Smooth bijection `(-1, 1) → ℝ`, `u ↦ u / √(1 - u^2)`. -/
def tanProj (u : ℝ) : ℝ :=
  u / Real.sqrt (1 - u ^ 2)

/-- Inverse bijection `ℝ → (-1, 1)`, `s ↦ s / √(1 + s^2)`. -/
def invTanProj (s : ℝ) : ℝ :=
  s / Real.sqrt (1 + s ^ 2)

lemma one_sub_sq_pos_of_mem_Ioo {u : ℝ} (hu : u ∈ Set.Ioo (-1 : ℝ) 1) :
    0 < 1 - u ^ 2 := by
  have h1 : -1 < u := hu.1
  have h2 : u < 1 := hu.2
  nlinarith

lemma one_add_tanProj_sq {u : ℝ} (hu : u ∈ Set.Ioo (-1 : ℝ) 1) :
    1 + (tanProj u) ^ 2 = (1 - u ^ 2)⁻¹ := by
  have hpos : 0 < 1 - u ^ 2 := one_sub_sq_pos_of_mem_Ioo hu
  unfold tanProj
  rw [div_pow, Real.sq_sqrt hpos.le]
  field_simp [hpos.ne']
  ring

lemma invTanProj_tanProj {u : ℝ} (hu : u ∈ Set.Ioo (-1 : ℝ) 1) :
    invTanProj (tanProj u) = u := by
  have hpos : 0 < 1 - u ^ 2 := one_sub_sq_pos_of_mem_Ioo hu
  have hsqrt_pos : 0 < Real.sqrt (1 - u ^ 2) := Real.sqrt_pos.mpr hpos
  unfold invTanProj
  rw [one_add_tanProj_sq hu, Real.sqrt_inv]
  unfold tanProj
  field_simp [hsqrt_pos.ne']

lemma invTanProj_mem_Ioo (s : ℝ) :
    invTanProj s ∈ Set.Ioo (-1 : ℝ) 1 := by
  have h1s : 0 < 1 + s ^ 2 := by positivity
  have hsqrt_pos : 0 < Real.sqrt (1 + s ^ 2) := Real.sqrt_pos.mpr h1s
  have habs_lt : |s| < Real.sqrt (1 + s ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg s) (by linarith)
  have hlt1 : |invTanProj s| < 1 := by
    unfold invTanProj
    rw [abs_div, abs_of_pos hsqrt_pos, div_lt_one hsqrt_pos]
    exact habs_lt
  exact abs_lt.mp hlt1

lemma tanProj_invTanProj (s : ℝ) :
    tanProj (invTanProj s) = s := by
  have h1s : 0 < 1 + s ^ 2 := by positivity
  have hsqrt_pos : 0 < Real.sqrt (1 + s ^ 2) := Real.sqrt_pos.mpr h1s
  unfold tanProj invTanProj
  have h1sub : 1 - (s / Real.sqrt (1 + s ^ 2)) ^ 2 = (1 + s ^ 2)⁻¹ := by
    rw [div_pow, Real.sq_sqrt h1s.le]
    field_simp [h1s.ne']
    ring
  rw [h1sub, Real.sqrt_inv]
  field_simp [hsqrt_pos.ne']

lemma tanProj_image_Ioo :
    tanProj '' Set.Ioo (-1 : ℝ) 1 = Set.univ := by
  ext s
  simp only [Set.mem_image, Set.mem_univ, iff_true]
  exact ⟨invTanProj s, invTanProj_mem_Ioo s, tanProj_invTanProj s⟩

lemma tanProj_injOn :
    Set.InjOn tanProj (Set.Ioo (-1 : ℝ) 1) := by
  intro u₁ hu₁ u₂ hu₂ h
  rw [← invTanProj_tanProj hu₁, ← invTanProj_tanProj hu₂, h]

lemma hasDerivAt_tanProj {u : ℝ} (hu : u ∈ Set.Ioo (-1 : ℝ) 1) :
    HasDerivAt tanProj ((1 - u ^ 2) ^ (-(3 : ℝ) / 2)) u := by
  have hpos : 0 < 1 - u ^ 2 := one_sub_sq_pos_of_mem_Ioo hu
  have hsqrt_pos : 0 < Real.sqrt (1 - u ^ 2) := Real.sqrt_pos.mpr hpos
  have hbase : HasDerivAt (fun t : ℝ => 1 - t ^ 2) (-2 * u) u := by
    have hsq : HasDerivAt (fun t : ℝ => t ^ 2) (2 * u) u := by
      simpa using (hasDerivAt_pow 2 u)
    have h := (hasDerivAt_const u (1 : ℝ)).sub hsq
    rw [show (0 : ℝ) - 2 * u = -2 * u by ring] at h
    exact h
  have hsqrt : HasDerivAt (fun t : ℝ => Real.sqrt (1 - t ^ 2))
      ((-2 * u) / (2 * Real.sqrt (1 - u ^ 2))) u :=
    hbase.sqrt hpos.ne'
  have hdiv : HasDerivAt (fun t : ℝ => t / Real.sqrt (1 - t ^ 2))
      ((1 * Real.sqrt (1 - u ^ 2) - u * ((-2 * u) / (2 * Real.sqrt (1 - u ^ 2)))) /
        (Real.sqrt (1 - u ^ 2)) ^ 2) u :=
    (hasDerivAt_id u).div hsqrt hsqrt_pos.ne'
  have hval :
      (1 * Real.sqrt (1 - u ^ 2) - u * ((-2 * u) / (2 * Real.sqrt (1 - u ^ 2)))) /
        (Real.sqrt (1 - u ^ 2)) ^ 2 = (1 - u ^ 2) ^ (-(3 : ℝ) / 2) := by
    have hpow : (1 - u ^ 2) * Real.sqrt (1 - u ^ 2) = (1 - u ^ 2) ^ ((3 : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow]
      conv_lhs => arg 1; rw [← Real.rpow_one (1 - u ^ 2)]
      rw [← Real.rpow_add hpos]
      congr 1
      norm_num
    have hinv : ((1 - u ^ 2) * Real.sqrt (1 - u ^ 2))⁻¹ = (1 - u ^ 2) ^ (-(3 : ℝ) / 2) := by
      rw [hpow, ← Real.rpow_neg hpos.le]
      congr 1
      ring
    rw [← hinv, Real.sq_sqrt hpos.le]
    have h1 : 1 * Real.sqrt (1 - u ^ 2) - u * ((-2 * u) / (2 * Real.sqrt (1 - u ^ 2))) =
        1 / Real.sqrt (1 - u ^ 2) := by
      have hsq : Real.sqrt (1 - u ^ 2) * Real.sqrt (1 - u ^ 2) = 1 - u ^ 2 :=
        Real.mul_self_sqrt hpos.le
      rw [eq_div_iff hsqrt_pos.ne']
      calc
        (1 * Real.sqrt (1 - u ^ 2) - u * ((-2 * u) / (2 * Real.sqrt (1 - u ^ 2)))) *
            Real.sqrt (1 - u ^ 2)
            = Real.sqrt (1 - u ^ 2) * Real.sqrt (1 - u ^ 2) +
                u ^ 2 * (Real.sqrt (1 - u ^ 2) / Real.sqrt (1 - u ^ 2)) := by ring
        _ = (1 - u ^ 2) + u ^ 2 * 1 := by rw [hsq, div_self hsqrt_pos.ne']
        _ = 1 := by ring
    rw [h1, div_div, mul_comm (Real.sqrt (1 - u ^ 2)), one_div]
  unfold tanProj
  rw [← hval]
  exact hdiv

/-- Exact 1D marginal law of `x 0 / euclideanNorm x` under `heatMeasure (d' + 1) 1`:
for every measurable `f : ℝ → ℝ≥0∞`, its expectation equals
`sliceConst d' * ∫⁻ u in Ioo (-1) 1, f u * ENNReal.ofReal ((1 - u^2)^((d' - 2)/2))`. -/
theorem heatMeasure_lintegral_coord_div_norm {d' : ℕ} (hd' : 1 ≤ d')
    {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x : Vec (d' + 1), f (x 0 / euclideanNorm x) ∂heatMeasure (d' + 1) 1 =
      sliceConst d' * ∫⁻ u : ℝ in Set.Ioo (-1 : ℝ) 1,
        f u * ENNReal.ofReal ((1 - u ^ 2) ^ (((d' : ℝ) - 2) / 2)) := by
  rw [heatMeasure_lintegral_coord_div_norm_real hd' hf]
  congr 1
  rw [← setLIntegral_univ, ← tanProj_image_Ioo]
  rw [lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo
    (fun u hu => (hasDerivAt_tanProj hu).hasDerivWithinAt) tanProj_injOn]
  refine setLIntegral_congr_fun measurableSet_Ioo fun u hu => ?_
  have hpos : 0 < 1 - u ^ 2 := one_sub_sq_pos_of_mem_Ioo hu
  have hderiv_pos : 0 < (1 - u ^ 2) ^ (-(3 : ℝ) / 2) := Real.rpow_pos_of_pos hpos _
  rw [abs_of_pos hderiv_pos]
  have hinv_eq : tanProj u / Real.sqrt (1 + (tanProj u) ^ 2) = u := invTanProj_tanProj hu
  rw [hinv_eq, one_add_tanProj_sq hu]
  have hpow1 : ((1 - u ^ 2)⁻¹) ^ (-(((d' + 1 : ℕ) : ℝ)) / 2) =
      (1 - u ^ 2) ^ ((((d' + 1 : ℕ) : ℝ)) / 2) := by
    rw [Real.inv_rpow hpos.le, ← Real.rpow_neg hpos.le]
    congr 1
    ring
  rw [hpow1]
  have hcomb :
      ENNReal.ofReal ((1 - u ^ 2) ^ (-(3 : ℝ) / 2)) *
          (f u * ENNReal.ofReal ((1 - u ^ 2) ^ ((((d' + 1 : ℕ) : ℝ)) / 2))) =
        f u * ENNReal.ofReal ((1 - u ^ 2) ^ (((d' : ℝ) - 2) / 2)) := by
    calc
      ENNReal.ofReal ((1 - u ^ 2) ^ (-(3 : ℝ) / 2)) *
          (f u * ENNReal.ofReal ((1 - u ^ 2) ^ ((((d' + 1 : ℕ) : ℝ)) / 2)))
          = f u * (ENNReal.ofReal ((1 - u ^ 2) ^ (-(3 : ℝ) / 2)) *
              ENNReal.ofReal ((1 - u ^ 2) ^ ((((d' + 1 : ℕ) : ℝ)) / 2))) := by ring
      _ = f u * ENNReal.ofReal
            ((1 - u ^ 2) ^ (-(3 : ℝ) / 2) * (1 - u ^ 2) ^ ((((d' + 1 : ℕ) : ℝ)) / 2)) := by
            rw [← ENNReal.ofReal_mul hderiv_pos.le]
      _ = f u * ENNReal.ofReal ((1 - u ^ 2) ^ (((d' : ℝ) - 2) / 2)) := by
            rw [← Real.rpow_add hpos]
            congr 2
            push_cast
            ring
  exact hcomb

/-! ### Section 3: Exact C^1 chord substitution on `[-1, 1]` -/

def chordRad (r v : ℝ) : ℝ :=
  Real.sqrt (1 - r ^ 2 * (1 - v ^ 2))

def chordLen (r v : ℝ) : ℝ :=
  chordRad r v - r * v

def chordMap (r v : ℝ) : ℝ :=
  r + v * chordLen r v

lemma chordRad_arg_pos {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (v : ℝ) :
    0 < 1 - r ^ 2 * (1 - v ^ 2) := by
  have hr2 : r ^ 2 < 1 := by nlinarith
  have hrv : 0 ≤ r ^ 2 * v ^ 2 := by positivity
  nlinarith

lemma chordRad_pos {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (v : ℝ) :
    0 < chordRad r v :=
  Real.sqrt_pos.mpr (chordRad_arg_pos hr0 hr1 v)

lemma chordRad_sq {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (v : ℝ) :
    (chordRad r v) ^ 2 = 1 - r ^ 2 * (1 - v ^ 2) :=
  Real.sq_sqrt (chordRad_arg_pos hr0 hr1 v).le

lemma chordLen_pos {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (v : ℝ) :
    0 < chordLen r v := by
  have hS_pos : 0 < chordRad r v := chordRad_pos hr0 hr1 v
  have hS_sq : (chordRad r v) ^ 2 = 1 - r ^ 2 + r ^ 2 * v ^ 2 := by
    rw [chordRad_sq hr0 hr1 v]
    ring
  have hlt : (r * v) ^ 2 < (chordRad r v) ^ 2 := by
    have hr2 : r ^ 2 < 1 := by nlinarith
    nlinarith
  have habs : |r * v| < chordRad r v := by
    rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq hS_pos.le]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) hlt
  unfold chordLen
  linarith [(abs_lt.mp habs).2]

lemma chordMap_neg_one (r : ℝ) :
    chordMap r (-1) = -1 := by
  unfold chordMap chordLen chordRad
  norm_num

lemma chordMap_one (r : ℝ) :
    chordMap r 1 = 1 := by
  unfold chordMap chordLen chordRad
  norm_num

lemma chordMap_sq_sub {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (v : ℝ) :
    1 - 2 * r * chordMap r v + r ^ 2 = (chordLen r v) ^ 2 := by
  have hS_sq := chordRad_sq hr0 hr1 v
  unfold chordMap chordLen
  nlinarith

lemma chordMap_one_sub_sq {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (v : ℝ) :
    1 - (chordMap r v) ^ 2 = (chordLen r v) ^ 2 * (1 - v ^ 2) := by
  have hS_sq := chordRad_sq hr0 hr1 v
  unfold chordMap chordLen
  nlinarith

lemma chordMap_mem_Icc {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) {v : ℝ}
    (hv : v ∈ Set.Icc (-1 : ℝ) 1) :
    chordMap r v ∈ Set.Icc (-1 : ℝ) 1 := by
  have hv2 : 0 ≤ 1 - v ^ 2 := by
    have h1 := hv.1
    have h2 := hv.2
    nlinarith
  have hu2 : 0 ≤ 1 - (chordMap r v) ^ 2 := by
    rw [chordMap_one_sub_sq hr0 hr1 v]
    exact mul_nonneg (sq_nonneg _) hv2
  constructor <;> nlinarith

lemma hasDerivAt_chordMap {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (v : ℝ) :
    HasDerivAt (chordMap r) ((chordLen r v) ^ 2 / chordRad r v) v := by
  have harg_pos := chordRad_arg_pos hr0 hr1 v
  have hS_pos := chordRad_pos hr0 hr1 v
  have harg : HasDerivAt (fun t : ℝ => 1 - r ^ 2 * (1 - t ^ 2)) (2 * r ^ 2 * v) v := by
    have hsq : HasDerivAt (fun t : ℝ => t ^ 2) (2 * v) v := by
      simpa using hasDerivAt_pow 2 v
    have h1 : HasDerivAt (fun t : ℝ => 1 - t ^ 2) (-2 * v) v := by
      have h := (hasDerivAt_const v (1 : ℝ)).sub hsq
      rw [show (0 : ℝ) - 2 * v = -2 * v by ring] at h
      exact h
    have h2 : HasDerivAt (fun t : ℝ => r ^ 2 * (1 - t ^ 2)) (r ^ 2 * (-2 * v)) v :=
      h1.const_mul (r ^ 2)
    have h3 := (hasDerivAt_const v (1 : ℝ)).sub h2
    rw [show (0 : ℝ) - r ^ 2 * (-2 * v) = 2 * r ^ 2 * v by ring] at h3
    exact h3
  have hS : HasDerivAt (chordRad r) ((r ^ 2 * v) / chordRad r v) v := by
    have h := harg.sqrt harg_pos.ne'
    have hval : 2 * r ^ 2 * v / (2 * Real.sqrt (1 - r ^ 2 * (1 - v ^ 2))) =
        (r ^ 2 * v) / chordRad r v := by
      unfold chordRad
      field_simp [hS_pos.ne']
    rw [hval] at h
    exact h
  have hL : HasDerivAt (chordLen r) ((r ^ 2 * v) / chordRad r v - r) v := by
    have hr : HasDerivAt (fun t : ℝ => r * t) r v := by
      have h := (hasDerivAt_id v).const_mul r
      rw [mul_one] at h
      exact h
    exact hS.sub hr
  have hM : HasDerivAt (chordMap r)
      (0 + (1 * chordLen r v + v * ((r ^ 2 * v) / chordRad r v - r))) v :=
    (hasDerivAt_const v r).add ((hasDerivAt_id v).mul hL)
  have hval : 0 + (1 * chordLen r v + v * ((r ^ 2 * v) / chordRad r v - r)) =
      (chordLen r v) ^ 2 / chordRad r v := by
    unfold chordLen
    rw [eq_div_iff hS_pos.ne']
    calc
      (0 + (1 * (chordRad r v - r * v) + v * (r ^ 2 * v / chordRad r v - r))) * chordRad r v
          = (chordRad r v) ^ 2 - 2 * r * v * chordRad r v +
              r ^ 2 * v ^ 2 * (chordRad r v / chordRad r v) := by ring
      _ = (chordRad r v) ^ 2 - 2 * r * v * chordRad r v + r ^ 2 * v ^ 2 * 1 := by
            rw [div_self hS_pos.ne']
      _ = (chordRad r v - r * v) ^ 2 := by ring
  rw [hval] at hM
  exact hM

lemma continuous_chordRad {r : ℝ} : Continuous (chordRad r) := by
  unfold chordRad
  exact Real.continuous_sqrt.comp
    (continuous_const.sub (continuous_const.mul (continuous_const.sub (continuous_id.pow 2))))

lemma continuous_chordLen {r : ℝ} : Continuous (chordLen r) :=
  continuous_chordRad.sub (continuous_const.mul continuous_id)

lemma chordRad_neg (r v : ℝ) : chordRad r (-v) = chordRad r v := by
  unfold chordRad
  ring_nf

/-- Exact 1D interval-integral identity underlying Newton's shell theorem in arbitrary `d ≥ 3`. -/
theorem integral_chord_identity {d' : ℕ} (hd' : 2 ≤ d') {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    (∫ u in (-1 : ℝ)..1,
        (1 - 2 * r * u + r ^ 2) ^ (1 - (((d' + 1 : ℕ) : ℝ)) / 2) *
          (1 - u ^ 2) ^ (((d' : ℝ) - 2) / 2)) =
      ∫ v in (-1 : ℝ)..1, (1 - v ^ 2) ^ (((d' : ℝ) - 2) / 2) := by
  have hd'_real : (2 : ℝ) ≤ (d' : ℝ) := Nat.ofNat_le_cast.mpr hd'
  have halpha_nn : 0 ≤ ((d' : ℝ) - 2) / 2 := by linarith
  let g : ℝ → ℝ := fun u =>
    (1 - 2 * r * u + r ^ 2) ^ (1 - (((d' + 1 : ℕ) : ℝ)) / 2) *
      (1 - u ^ 2) ^ (((d' : ℝ) - 2) / 2)
  let f' : ℝ → ℝ := fun v => (chordLen r v) ^ 2 / chordRad r v
  have hf'_cont : ContinuousOn f' (Set.uIcc (-1 : ℝ) 1) := by
    refine ((continuous_chordLen.pow 2).div continuous_chordRad fun v =>
      (chordRad_pos hr0 hr1 v).ne').continuousOn
  have hg_cont : ContinuousOn g (chordMap r '' Set.uIcc (-1 : ℝ) 1) := by
    have hsub : chordMap r '' Set.uIcc (-1 : ℝ) 1 ⊆ Set.Icc (-1 : ℝ) 1 := by
      rintro _ ⟨v, hv, rfl⟩
      rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hv
      exact chordMap_mem_Icc hr0 hr1 hv
    refine ContinuousOn.mono ?_ hsub
    refine ContinuousOn.mul ?_ ?_
    · refine ((continuous_const.sub (continuous_const.mul continuous_id)).add
        continuous_const).continuousOn.rpow_const fun u hu => Or.inl ?_
      have hu1 : u ≤ 1 := hu.2
      have hpos : 0 < 1 - 2 * r * u + r ^ 2 := by nlinarith
      exact hpos.ne'
    · refine (continuous_const.sub (continuous_id.pow 2)).continuousOn.rpow_const
        fun _ _ => Or.inr halpha_nn
  have hsub_eq := intervalIntegral.integral_comp_mul_deriv'
    (a := (-1 : ℝ)) (b := 1) (f := chordMap r) (f' := f') (g := g)
    (fun v _ => hasDerivAt_chordMap hr0 hr1 v) hf'_cont hg_cont
  rw [chordMap_neg_one, chordMap_one] at hsub_eq
  rw [← hsub_eq]
  have hintegrand : ∀ v : ℝ, v ∈ Set.Icc (-1 : ℝ) 1 →
      (g ∘ chordMap r) v * f' v =
        (1 - v ^ 2) ^ (((d' : ℝ) - 2) / 2) -
          (r * v / chordRad r v) * (1 - v ^ 2) ^ (((d' : ℝ) - 2) / 2) := by
    intro v hv
    have hv2 : 0 ≤ 1 - v ^ 2 := by
      have h1 := hv.1
      have h2 := hv.2
      nlinarith
    have hL_pos : 0 < chordLen r v := chordLen_pos hr0 hr1 v
    have hS_pos : 0 < chordRad r v := chordRad_pos hr0 hr1 v
    dsimp only [Function.comp_apply, g, f']
    rw [chordMap_sq_sub hr0 hr1 v, chordMap_one_sub_sq hr0 hr1 v]
    rw [Real.mul_rpow (sq_nonneg _) hv2]
    have hpow1 : ((chordLen r v) ^ 2) ^ (1 - (((d' + 1 : ℕ) : ℝ)) / 2) =
        (chordLen r v) ^ (1 - (d' : ℝ)) := by
      rw [← Real.rpow_natCast (chordLen r v) 2, ← Real.rpow_mul hL_pos.le]
      congr 1
      push_cast
      ring
    have hpow2 : ((chordLen r v) ^ 2) ^ (((d' : ℝ) - 2) / 2) =
        (chordLen r v) ^ ((d' : ℝ) - 2) := by
      rw [← Real.rpow_natCast (chordLen r v) 2, ← Real.rpow_mul hL_pos.le]
      congr 1
      norm_num
      ring
    have hpow_comb :
        (chordLen r v) ^ (1 - (d' : ℝ)) * (chordLen r v) ^ ((d' : ℝ) - 2) *
            (chordLen r v) ^ 2 = chordLen r v := by
      rw [← Real.rpow_add hL_pos, ← Real.rpow_natCast (chordLen r v) 2,
        ← Real.rpow_add hL_pos]
      have hexp : 1 - (d' : ℝ) + ((d' : ℝ) - 2) + (2 : ℕ) = 1 := by
        push_cast
        ring
      rw [hexp, Real.rpow_one]
    rw [hpow1, hpow2]
    calc
      (chordLen r v) ^ (1 - (d' : ℝ)) *
          ((chordLen r v) ^ ((d' : ℝ) - 2) * (1 - v ^ 2) ^ (((d' : ℝ) - 2) / 2)) *
          ((chordLen r v) ^ 2 / chordRad r v)
          = ((chordLen r v) ^ (1 - (d' : ℝ)) * (chordLen r v) ^ ((d' : ℝ) - 2) *
              (chordLen r v) ^ 2) / chordRad r v * (1 - v ^ 2) ^ (((d' : ℝ) - 2) / 2) := by
              ring
      _ = (chordLen r v / chordRad r v) * (1 - v ^ 2) ^ (((d' : ℝ) - 2) / 2) := by
            rw [hpow_comb]
      _ = (1 - v ^ 2) ^ (((d' : ℝ) - 2) / 2) -
            (r * v / chordRad r v) * (1 - v ^ 2) ^ (((d' : ℝ) - 2) / 2) := by
            unfold chordLen
            rw [sub_div, div_self hS_pos.ne']
            ring
  have hcongr :
      (∫ v in (-1 : ℝ)..1, (g ∘ chordMap r) v * f' v) =
        ∫ v in (-1 : ℝ)..1,
          ((1 - v ^ 2) ^ (((d' : ℝ) - 2) / 2) -
            (r * v / chordRad r v) * (1 - v ^ 2) ^ (((d' : ℝ) - 2) / 2)) := by
    refine intervalIntegral.integral_congr fun v hv => ?_
    rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hv
    exact hintegrand v hv
  rw [hcongr]
  have hint1 : IntervalIntegrable (fun v : ℝ => (1 - v ^ 2) ^ (((d' : ℝ) - 2) / 2))
      volume (-1 : ℝ) 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    exact (continuous_const.sub (continuous_id.pow 2)).continuousOn.rpow_const
      fun _ _ => Or.inr halpha_nn
  have hint2 : IntervalIntegrable
      (fun v : ℝ => (r * v / chordRad r v) * (1 - v ^ 2) ^ (((d' : ℝ) - 2) / 2))
      volume (-1 : ℝ) 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    refine ContinuousOn.mul ?_ ?_
    · exact ((continuous_const.mul continuous_id).div continuous_chordRad fun v =>
        (chordRad_pos hr0 hr1 v).ne').continuousOn
    · exact (continuous_const.sub (continuous_id.pow 2)).continuousOn.rpow_const
        fun _ _ => Or.inr halpha_nn
  rw [intervalIntegral.integral_sub hint1 hint2]
  have hodd_zero :
      (∫ v in (-1 : ℝ)..1,
          (r * v / chordRad r v) * (1 - v ^ 2) ^ (((d' : ℝ) - 2) / 2)) = 0 := by
    let h : ℝ → ℝ := fun v => (r * v / chordRad r v) * (1 - v ^ 2) ^ (((d' : ℝ) - 2) / 2)
    have hcomp_neg : (∫ v in (-1 : ℝ)..1, h (-v)) = ∫ v in (-1 : ℝ)..1, h v := by
      have h0 := intervalIntegral.integral_comp_neg (a := (-1 : ℝ)) (b := 1) (f := h)
      simp only [neg_neg] at h0
      exact h0
    have hneg : ∀ v : ℝ, h (-v) = -h v := fun v => by
      dsimp only [h]
      rw [chordRad_neg, neg_sq]
      ring
    have h1 : (∫ v in (-1 : ℝ)..1, h (-v)) = -(∫ v in (-1 : ℝ)..1, h v) := by
      simp_rw [hneg]
      exact intervalIntegral.integral_neg
    linarith
  rw [hodd_zero, sub_zero]

/-- `ℝ≥0∞` Lebesgue integral form of `integral_chord_identity` on `Set.Ioo (-1) 1`. -/
lemma lintegral_Ioo_chord_identity {d' : ℕ} (hd' : 2 ≤ d') {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ∫⁻ u : ℝ in Set.Ioo (-1 : ℝ) 1,
        ENNReal.ofReal ((1 - 2 * r * u + r ^ 2) ^ (1 - (((d' + 1 : ℕ) : ℝ)) / 2)) *
        ENNReal.ofReal ((1 - u ^ 2) ^ (((d' : ℝ) - 2) / 2)) =
      ∫⁻ v : ℝ in Set.Ioo (-1 : ℝ) 1,
        ENNReal.ofReal ((1 - v ^ 2) ^ (((d' : ℝ) - 2) / 2)) := by
  have hd'_real : (2 : ℝ) ≤ (d' : ℝ) := Nat.ofNat_le_cast.mpr hd'
  have halpha_nn : 0 ≤ ((d' : ℝ) - 2) / 2 := by linarith
  let g : ℝ → ℝ := fun u =>
    (1 - 2 * r * u + r ^ 2) ^ (1 - (((d' + 1 : ℕ) : ℝ)) / 2) *
      (1 - u ^ 2) ^ (((d' : ℝ) - 2) / 2)
  let h : ℝ → ℝ := fun v => (1 - v ^ 2) ^ (((d' : ℝ) - 2) / 2)
  have hg_cont : ContinuousOn g (Set.Icc (-1 : ℝ) 1) := by
    refine ContinuousOn.mul ?_ ?_
    · refine ((continuous_const.sub (continuous_const.mul continuous_id)).add
        continuous_const).continuousOn.rpow_const fun u hu => Or.inl ?_
      have hu1 : u ≤ 1 := hu.2
      exact (by nlinarith : (0 : ℝ) < 1 - 2 * r * u + r ^ 2).ne'
    · exact (continuous_const.sub (continuous_id.pow 2)).continuousOn.rpow_const
        fun _ _ => Or.inr halpha_nn
  have hh_cont : ContinuousOn h (Set.Icc (-1 : ℝ) 1) :=
    (continuous_const.sub (continuous_id.pow 2)).continuousOn.rpow_const
      fun _ _ => Or.inr halpha_nn
  have hg_int : IntegrableOn g (Set.Ioc (-1 : ℝ) 1) :=
    hg_cont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hh_int : IntegrableOn h (Set.Ioc (-1 : ℝ) 1) :=
    hh_cont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hg_nn : 0 ≤ᵐ[volume.restrict (Set.Ioc (-1 : ℝ) 1)] g := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    have hu1 : u ≤ 1 := hu.2
    have hu_sq : 0 ≤ 1 - u ^ 2 := by nlinarith [hu.1, hu.2]
    have hq_pos : 0 < 1 - 2 * r * u + r ^ 2 := by nlinarith
    exact mul_nonneg (Real.rpow_nonneg hq_pos.le _) (Real.rpow_nonneg hu_sq _)
  have hh_nn : 0 ≤ᵐ[volume.restrict (Set.Ioc (-1 : ℝ) 1)] h := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
    have hv_sq : 0 ≤ 1 - v ^ 2 := by nlinarith [hv.1, hv.2]
    exact Real.rpow_nonneg hv_sq _
  have hreal_eq : (∫ u in Set.Ioc (-1 : ℝ) 1, g u) = ∫ v in Set.Ioc (-1 : ℝ) 1, h v := by
    rw [← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
      ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    exact integral_chord_identity hd' hr0 hr1
  have hIoc_eq :
      ∫⁻ u in Set.Ioc (-1 : ℝ) 1, ENNReal.ofReal (g u) =
        ∫⁻ v in Set.Ioc (-1 : ℝ) 1, ENNReal.ofReal (h v) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hg_int hg_nn,
      ← ofReal_integral_eq_lintegral_ofReal hh_int hh_nn, hreal_eq]
  have hIoo_eq :
      ∫⁻ u in Set.Ioo (-1 : ℝ) 1, ENNReal.ofReal (g u) =
        ∫⁻ v in Set.Ioo (-1 : ℝ) 1, ENNReal.ofReal (h v) := by
    rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    exact hIoc_eq
  rw [← hIoo_eq]
  refine setLIntegral_congr_fun measurableSet_Ioo fun u hu => ?_
  have hq_pos : 0 < 1 - 2 * r * u + r ^ 2 := by nlinarith [hu.1, hu.2]
  rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hq_pos.le _)]

/-! ### Section 4: Sphere equilibrium potential and exact ball first-moment normalization -/

lemma ballCapacity_pos {d : ℕ} (hd : 2 < d) : 0 < ballCapacity d := by
  unfold ballCapacity
  have hd_real : (2 : ℝ) < (d : ℝ) := Nat.ofNat_lt_cast.mpr hd
  have hhalf : 0 < (d : ℝ) / 2 - 1 := by linarith
  have hgam : 0 < Real.Gamma ((d : ℝ) / 2 - 1) := Real.Gamma_pos_of_pos hhalf
  have hpi : 0 < Real.pi := Real.pi_pos
  positivity

/-- Exact `ℝ≥0∞` time integral of the free heat kernel on `[0, ∞)` for `d > 2`, `z ≠ 0`. -/
lemma lintegral_Ici_heatKernelENNReal {d : ℕ} (hd : 2 < d) {z : Vec d} (hz : z ≠ 0) :
    ∫⁻ t : ℝ in Set.Ici (0 : ℝ), heatKernelENNReal d t.toNNReal z =
      ENNReal.ofReal ((ballCapacity d)⁻¹ * (euclideanNorm z) ^ (2 - (d : ℝ))) := by
  rw [← Measure.restrict_congr_set Ioi_ae_eq_Ici]
  have hint_eq := greenFunction_eq_ballCapacity_inv hd hz
  have hpos : 0 < (ballCapacity d)⁻¹ * (euclideanNorm z) ^ (2 - (d : ℝ)) := by
    have hcap := ballCapacity_pos hd
    have hnz := euclideanNorm_pos_of_ne_zero hz
    positivity
  have hint : IntegrableOn (fun t : ℝ => heatKernelReal d t.toNNReal z) (Set.Ioi (0 : ℝ)) := by
    by_contra hnot
    have h0 : (∫ t : ℝ in Set.Ioi (0 : ℝ), heatKernelReal d t.toNNReal z) = 0 :=
      integral_undef hnot
    rw [hint_eq] at h0
    exact hpos.ne' h0
  have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioi (0 : ℝ))]
      (fun t : ℝ => heatKernelReal d t.toNNReal z) :=
    Filter.Eventually.of_forall fun t => heatKernelReal_nonneg d t.toNNReal z
  have hconv : ∫⁻ t : ℝ in Set.Ioi (0 : ℝ), ENNReal.ofReal (heatKernelReal d t.toNNReal z) =
      ENNReal.ofReal (∫ t : ℝ in Set.Ioi (0 : ℝ), heatKernelReal d t.toNNReal z) :=
    (ofReal_integral_eq_lintegral_ofReal hint hnn).symm
  simp_rw [heatKernelENNReal_eq_ofReal]
  rw [hconv, hint_eq]

/-- Exact Newtonian potential on the equilibrium sphere law `ballInitial d`:
for `d ≥ 3` and every `y ∈ unitBall d`, `∫⁻ x, ‖y - x‖^(2 - d) d(ballInitial d) = 1`. -/
theorem ballInitial_lintegral_newtonian {d : ℕ} (hd : 3 ≤ d) {y : Vec d} (hy : y ∈ unitBall d) :
    ∫⁻ x : Vec d, ENNReal.ofReal ((euclideanNorm (y - x)) ^ (2 - (d : ℝ))) ∂ballInitial d = 1 := by
  obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
  have hd'2 : 2 ≤ d' := by omega
  have hd'1 : 1 ≤ d' := by omega
  have hd_pos : 0 < d' + 1 := Nat.succ_pos d'
  let F : ℝ → ℝ≥0∞ := fun a => ENNReal.ofReal (a ^ (2 - ((d' + 1 : ℕ) : ℝ)))
  have hF_meas : Measurable F :=
    ENNReal.measurable_ofReal.comp (measurable_id.pow_const _)
  change ∫⁻ x : Vec (d' + 1), F (euclideanNorm (y - x)) ∂ballInitial (d' + 1) = 1
  rw [ballInitial_lintegral_radial_eq_axis hd_pos hF_meas y]
  let r : ℝ := euclideanNorm y
  have hr0 : 0 ≤ r := heat_euclideanNorm_nonneg y
  have hr1 : r < 1 := hy
  let f : ℝ → ℝ≥0∞ := fun u =>
    ENNReal.ofReal ((1 - 2 * r * u + r ^ 2) ^ (1 - ((d' + 1 : ℕ) : ℝ) / 2))
  have hf_meas : Measurable f :=
    ENNReal.measurable_ofReal.comp
      ((((measurable_const.sub (measurable_const.mul measurable_id)).add
        measurable_const)).pow_const _)
  have hcongr_x :
      ∫⁻ x : Vec (d' + 1),
          F (Real.sqrt (1 - 2 * r * (x 0 / euclideanNorm x) + r ^ 2)) ∂heatMeasure (d' + 1) 1 =
        ∫⁻ x : Vec (d' + 1), f (x 0 / euclideanNorm x) ∂heatMeasure (d' + 1) 1 := by
    refine lintegral_congr_ae ?_
    filter_upwards [heatMeasure_ae_ne_zero hd_pos] with x hx
    have habs : |x 0 / euclideanNorm x| ≤ 1 := by
      have hpos : 0 < euclideanNorm x := euclideanNorm_pos_of_ne_zero hx
      rw [abs_div, abs_of_pos hpos, div_le_one hpos]
      exact abs_coord_le_euclideanNorm x 0
    have hq_nn : 0 ≤ 1 - 2 * r * (x 0 / euclideanNorm x) + r ^ 2 := by
      have hle : x 0 / euclideanNorm x ≤ 1 := (abs_le.mp habs).2
      nlinarith
    dsimp only [F, f]
    congr 1
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hq_nn]
    congr 1
    ring
  change ∫⁻ x : Vec (d' + 1),
      F (Real.sqrt (1 - 2 * r * (x 0 / euclideanNorm x) + r ^ 2)) ∂heatMeasure (d' + 1) 1 = 1
  rw [hcongr_x, heatMeasure_lintegral_coord_div_norm hd'1 hf_meas]
  dsimp only [f]
  rw [lintegral_Ioo_chord_identity hd'2 hr0 hr1]
  have h1 : sliceConst d' *
      ∫⁻ v : ℝ in Set.Ioo (-1 : ℝ) 1,
        (1 : ℝ≥0∞) * ENNReal.ofReal ((1 - v ^ 2) ^ (((d' : ℝ) - 2) / 2)) =
      ∫⁻ _x : Vec (d' + 1), (1 : ℝ≥0∞) ∂heatMeasure (d' + 1) 1 :=
    (heatMeasure_lintegral_coord_div_norm hd'1 (f := fun _ => (1 : ℝ≥0∞)) measurable_const).symm
  simp only [one_mul] at h1
  rw [h1, lintegral_const, measure_univ, mul_one]

/-- Exact equilibrium potential of the free heat kernel on `ballInitial d`:
for `d ≥ 3` and every `y ∈ unitBall d`,
`∫⁻ x, (∫⁻ t in Ici 0, heatKernelENNReal d t.toNNReal (y - x)) ∂ballInitial d = ENNReal.ofReal ((ballCapacity d)⁻¹)`. -/
theorem sphere_equilibrium_potential {d : ℕ} (hd : 3 ≤ d) {y : Vec d} (hy : y ∈ unitBall d) :
    ∫⁻ x : Vec d,
        (∫⁻ t : ℝ in Set.Ici (0 : ℝ), heatKernelENNReal d t.toNNReal (y - x))
        ∂ballInitial d =
      ENNReal.ofReal ((ballCapacity d)⁻¹) := by
  have hd2 : 2 < d := Nat.lt_of_lt_of_le (by norm_num) hd
  have hd_pos : 0 < d := Nat.lt_of_lt_of_le (by norm_num) hd
  have hcap_pos : 0 < ballCapacity d := ballCapacity_pos hd2
  have hcongr :
      ∫⁻ x : Vec d,
          (∫⁻ t : ℝ in Set.Ici (0 : ℝ), heatKernelENNReal d t.toNNReal (y - x))
          ∂ballInitial d =
        ∫⁻ x : Vec d,
          ENNReal.ofReal ((ballCapacity d)⁻¹) *
            ENNReal.ofReal ((euclideanNorm (y - x)) ^ (2 - (d : ℝ)))
          ∂ballInitial d := by
    refine lintegral_congr_ae ?_
    filter_upwards [ballInitial_ae_euclideanNorm_eq_one hd_pos] with x hx
    have hne : y - x ≠ 0 := by
      intro h0
      have hyx : y = x := sub_eq_zero.mp h0
      have hlt : euclideanNorm y < 1 := hy
      rw [hyx, hx] at hlt
      exact lt_irrefl 1 hlt
    rw [lintegral_Ici_heatKernelENNReal hd2 hne, ENNReal.ofReal_mul (inv_nonneg.mpr hcap_pos.le)]
  rw [hcongr]
  have hmeas_newt : Measurable (fun x : Vec d =>
      ENNReal.ofReal ((euclideanNorm (y - x)) ^ (2 - (d : ℝ)))) :=
    ENNReal.measurable_ofReal.comp
      (((measurable_euclideanNorm d).comp (measurable_const.sub measurable_id)).pow_const _)
  rw [lintegral_const_mul _ hmeas_newt, ballInitial_lintegral_newtonian hd hy, mul_one]

section BallFirstMoment

variable {d : ℕ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  {W : Motion d Ω} {Y : ℕ → Ω → Vec d}

/-- Exact first moment of a single Brownian path occupation measure restricted to `unitBall d`
against any nonnegative Borel test function `F`. -/
theorem singleOccupation_first_moment_lintegral (hd : 3 ≤ d)
    (hS : BrownianSample P W Y (ballInitial d)) (i : ℕ)
    {F : Vec d → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ ω,
        (∫⁻ y in unitBall d, F y ∂Measure.map (path W Y i ω) (volume.restrict (Set.Ici (0 : ℝ))))
        ∂P =
      ENNReal.ofReal ((ballCapacity d)⁻¹) * ∫⁻ y in unitBall d, F y ∂(volume : Measure (Vec d)) := by
  let G : Vec d → ℝ≥0∞ := (unitBall d).indicator F
  have hG_meas : Measurable G := hF.indicator (measurableSet_unitBall d)
  have h1 : ∀ ω,
      (∫⁻ y in unitBall d, F y ∂Measure.map (path W Y i ω) (volume.restrict (Set.Ici (0 : ℝ)))) =
        ∫⁻ y, G y ∂Measure.map (path W Y i ω) (volume.restrict (Set.Ici (0 : ℝ))) := fun ω =>
    (lintegral_indicator (measurableSet_unitBall d) F).symm
  simp_rw [h1]
  rw [brownianSample_lintegral_singleOccupation hS i hG_meas]
  have h2 : ∀ t : ℝ, ∫⁻ ω, G (path W Y i ω t) ∂P =
      ∫⁻ x, heatOp t.toNNReal G x ∂ballInitial d := fun t =>
    lintegral_path_eval hS i t hG_meas
  simp_rw [h2]
  rw [← Measure.restrict_congr_set Ioi_ae_eq_Ici]
  have hkern_eq : ∀ t : ℝ, t ∈ Set.Ioi (0 : ℝ) →
      (∫⁻ x, heatOp t.toNNReal G x ∂ballInitial d) =
        ∫⁻ x, (∫⁻ y, G y * heatKernelENNReal d t.toNNReal (y - x) ∂(volume : Measure (Vec d)))
          ∂ballInitial d := by
    intro t ht
    have ht_ne : t.toNNReal ≠ 0 := by
      intro h0
      have : t ≤ 0 := Real.toNNReal_eq_zero.mp h0
      linarith [Set.mem_Ioi.mp ht]
    refine lintegral_congr fun x => heatOp_eq_lintegral_kernel ht_ne hG_meas x
  rw [setLIntegral_congr_fun measurableSet_Ioi hkern_eq]
  have hjoint_meas : Measurable (fun p : (ℝ × Vec d) × Vec d =>
      G p.2 * heatKernelENNReal d p.1.1.toNNReal (p.2 - p.1.2)) := by
    refine (hG_meas.comp measurable_snd).mul ?_
    unfold heatKernelENNReal
    refine Finset.measurable_prod Finset.univ fun j _ => ?_
    have harg : Measurable (fun p : (ℝ × Vec d) × Vec d =>
        ((0 : ℝ), p.1.1.toNNReal, (p.2 - p.1.2) j)) :=
      measurable_const.prodMk
        ((continuous_real_toNNReal.measurable.comp (measurable_fst.comp measurable_fst)).prodMk
          ((measurable_pi_apply j).comp (measurable_snd.sub (measurable_snd.comp measurable_fst))))
    exact measurable_uncurry_gaussianPDF.comp harg
  have hmeas_tx : Measurable (fun q : ℝ × Vec d =>
      ∫⁻ y : Vec d, G y * heatKernelENNReal d q.1.toNNReal (y - q.2)
        ∂(volume : Measure (Vec d))) :=
    hjoint_meas.lintegral_prod_right'
  rw [← lintegral_prod (μ := volume.restrict (Set.Ioi (0 : ℝ))) (ν := ballInitial d) _
    hmeas_tx.aemeasurable]
  rw [← lintegral_prod (μ := (volume.restrict (Set.Ioi (0 : ℝ))).prod (ballInitial d))
    (ν := (volume : Measure (Vec d))) _ hjoint_meas.aemeasurable]
  rw [lintegral_prod_symm _ hjoint_meas.aemeasurable]
  have hy_eval : ∀ y : Vec d,
      (∫⁻ q : ℝ × Vec d, G y * heatKernelENNReal d q.1.toNNReal (y - q.2)
          ∂((volume.restrict (Set.Ioi (0 : ℝ))).prod (ballInitial d))) =
        ENNReal.ofReal ((ballCapacity d)⁻¹) * G y := by
    intro y
    have hmeas_q : Measurable (fun q : ℝ × Vec d =>
        heatKernelENNReal d q.1.toNNReal (y - q.2)) := by
      unfold heatKernelENNReal
      refine Finset.measurable_prod Finset.univ fun j _ => ?_
      have harg : Measurable (fun q : ℝ × Vec d => ((0 : ℝ), q.1.toNNReal, (y - q.2) j)) :=
        measurable_const.prodMk
          ((continuous_real_toNNReal.measurable.comp measurable_fst).prodMk
            ((measurable_pi_apply j).comp (measurable_const.sub measurable_snd)))
      exact measurable_uncurry_gaussianPDF.comp harg
    rw [lintegral_const_mul _ hmeas_q]
    by_cases hy : y ∈ unitBall d
    · rw [lintegral_prod_symm _ hmeas_q.aemeasurable]
      have hIoi : ∀ x : Vec d,
          (∫⁻ t : ℝ in Set.Ioi (0 : ℝ), heatKernelENNReal d t.toNNReal (y - x)) =
            ∫⁻ t : ℝ in Set.Ici (0 : ℝ), heatKernelENNReal d t.toNNReal (y - x) := fun x => by
        rw [Measure.restrict_congr_set Ioi_ae_eq_Ici]
      simp_rw [hIoi]
      rw [sphere_equilibrium_potential hd hy, mul_comm]
    · have hG0 : G y = 0 := Set.indicator_of_notMem hy F
      rw [hG0, zero_mul, mul_zero]
  simp_rw [hy_eval]
  rw [lintegral_const_mul _ hG_meas, lintegral_indicator (measurableSet_unitBall d) F]

/-- Exact first moment of `ballOccupation W Y n ω` restricted to `unitBall d` against any
nonnegative Borel test function `F`. -/
theorem ballOccupation_first_moment_lintegral (hd : 3 ≤ d)
    (hS : BrownianSample P W Y (ballInitial d)) (n : ℕ)
    {F : Vec d → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ ω, (∫⁻ y in unitBall d, F y ∂ballOccupation W Y n ω) ∂P =
      ENNReal.ofReal ((n : ℝ) / ballCapacity d) *
        ∫⁻ y in unitBall d, F y ∂(volume : Measure (Vec d)) := by
  have hd2 : 2 < d := Nat.lt_of_lt_of_le (by norm_num) hd
  have hcap_pos : 0 < ballCapacity d := ballCapacity_pos hd2
  have hsum : ∀ ω,
      (∫⁻ y in unitBall d, F y ∂ballOccupation W Y n ω) =
        ∑ i ∈ Finset.range n,
          ∫⁻ y in unitBall d, F y
            ∂Measure.map (path W Y i ω) (volume.restrict (Set.Ici (0 : ℝ))) := by
    intro ω
    rw [← lintegral_indicator (measurableSet_unitBall d) F]
    unfold ballOccupation
    rw [lintegral_finsetSum_measure]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact lintegral_indicator (measurableSet_unitBall d) F
  simp_rw [hsum]
  rw [lintegral_finsetSum']
  · simp_rw [singleOccupation_first_moment_lintegral hd hS _ hF]
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc]
    congr 1
    rw [← ENNReal.ofReal_natCast n, ← ENNReal.ofReal_mul (Nat.cast_nonneg n), div_eq_mul_inv]
  · intro i _
    have hind : Measurable ((unitBall d).indicator F) :=
      hF.indicator (measurableSet_unitBall d)
    have heq : (fun ω =>
        ∫⁻ y in unitBall d, F y
          ∂Measure.map (path W Y i ω) (volume.restrict (Set.Ici (0 : ℝ)))) =
        fun ω => ∫⁻ y, (unitBall d).indicator F y
          ∂Measure.map (path W Y i ω) (volume.restrict (Set.Ici (0 : ℝ))) := by
      funext ω
      exact (lintegral_indicator (measurableSet_unitBall d) F).symm
    rw [heq]
    exact (Measure.measurable_lintegral hind).comp_aemeasurable
      (brownianSample_aemeasurable_singleOccupation hS i)

/-- Exact first-moment normalization for `ballOccupation W Y n ω A` on any measurable
subset `A ⊆ unitBall d` (`d ≥ 3`). -/
theorem ballOccupation_first_moment_apply (hd : 3 ≤ d)
    (hS : BrownianSample P W Y (ballInitial d)) (n : ℕ)
    {A : Set (Vec d)} (hA : MeasurableSet A) (hAsub : A ⊆ unitBall d) :
    ∫⁻ ω, ballOccupation W Y n ω A ∂P =
      ENNReal.ofReal ((n : ℝ) / ballCapacity d) * volume A := by
  have h := ballOccupation_first_moment_lintegral hd hS n (F := A.indicator 1)
    (measurable_const.indicator hA)
  have hLHS : ∀ ω,
      (∫⁻ y in unitBall d, A.indicator (1 : Vec d → ℝ≥0∞) y ∂ballOccupation W Y n ω) =
        ballOccupation W Y n ω A := by
    intro ω
    rw [lintegral_indicator hA, Measure.restrict_restrict hA, Set.inter_eq_self_of_subset_left hAsub]
    simp only [Pi.one_apply, setLIntegral_one]
  have hRHS :
      (∫⁻ y in unitBall d, A.indicator (1 : Vec d → ℝ≥0∞) y ∂(volume : Measure (Vec d))) =
        volume A := by
    rw [lintegral_indicator hA, Measure.restrict_restrict hA, Set.inter_eq_self_of_subset_left hAsub]
    simp only [Pi.one_apply, setLIntegral_one]
  simp_rw [hLHS] at h
  rwa [hRHS] at h

/-- Exact first-moment normalization on `unitBall d`. -/
theorem ballOccupation_first_moment_unitBall (hd : 3 ≤ d)
    (hS : BrownianSample P W Y (ballInitial d)) (n : ℕ) :
    ∫⁻ ω, ballOccupation W Y n ω (unitBall d) ∂P =
      ENNReal.ofReal ((n : ℝ) / ballCapacity d) * volume (unitBall d) :=
  ballOccupation_first_moment_apply hd hS n (measurableSet_unitBall d) subset_rfl

/-- Exact real-valued Bochner expectation of `(ballOccupation W Y n ω A).toReal`
for any measurable `A ⊆ unitBall d`. -/
theorem ballOccupation_first_moment_toReal (hd : 3 ≤ d)
    (hS : BrownianSample P W Y (ballInitial d)) (n : ℕ)
    {A : Set (Vec d)} (hA : MeasurableSet A) (hAsub : A ⊆ unitBall d) :
    ∫ ω, (ballOccupation W Y n ω A).toReal ∂P =
      ((n : ℝ) / ballCapacity d) * (volume A).toReal := by
  have hd2 : 2 < d := Nat.lt_of_lt_of_le (by norm_num) hd
  have hcap_pos : 0 < ballCapacity d := ballCapacity_pos hd2
  have hvol_ne : (volume : Measure (Vec d)) A ≠ ⊤ :=
    ne_top_of_le_ne_top (volume_unitBall_ne_top d) (measure_mono hAsub)
  have hmeas : AEMeasurable (fun ω => ballOccupation W Y n ω A) P :=
    (Measure.measurable_coe hA).comp_aemeasurable
      (brownianSample_aemeasurable_ballOccupation hS n)
  have hfin : ∀ᵐ ω ∂P, ballOccupation W Y n ω A < ⊤ := by
    filter_upwards [ae_ballOccupation_apply_ne_top hd hS n hA hvol_ne] with ω hω
    exact lt_top_iff_ne_top.mpr hω
  rw [integral_toReal hmeas hfin, ballOccupation_first_moment_apply hd hS n hA hAsub,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (div_nonneg (Nat.cast_nonneg n) hcap_pos.le)]

/-- Exact real-valued Bochner expectation of `(ballOccupation W Y n ω (unitBall d)).toReal`. -/
theorem ballOccupation_first_moment_unitBall_toReal (hd : 3 ≤ d)
    (hS : BrownianSample P W Y (ballInitial d)) (n : ℕ) :
    ∫ ω, (ballOccupation W Y n ω (unitBall d)).toReal ∂P =
      ((n : ℝ) / ballCapacity d) * (volume (unitBall d)).toReal :=
  ballOccupation_first_moment_toReal hd hS n (measurableSet_unitBall d) subset_rfl

end BallFirstMoment

end

end SharpTorus
