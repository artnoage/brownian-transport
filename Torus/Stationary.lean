module

public import Torus.Charge
public import Torus.Limits
public import Torus.Compat

@[expose] public section

/-! The direct repair theorem for a fixed stationary mean measure. -/

namespace SharpTorus
open MeasureTheory Filter OMA.S_arxiv_2307_10325
open scoped ENNReal Topology
noncomputable section

variable {d : ℕ} {R p : ℝ} {Ω : Type*} [MeasurableSpace Ω]

/-- Stationarity enters the expected bound through this identity on nonnegative test functions. -/
def StationaryMean (P : Measure Ω) (π : Ω → Measure (Vec d × Vec d))
    (ρ : Measure (Vec d)) : Prop :=
  ∀ F : Vec d × Vec d → ℝ≥0∞, Measurable F →
    (∫⁻ ω, ∫⁻ u, F u ∂π ω ∂P) = ∫⁻ z, ∫⁻ x, F (x, x + z) ∂volume ∂ρ

def cubeMean (p : ℝ) (P : Measure Ω) (π : Ω → Measure (Vec d × Vec d)) (R : ℝ) : ℝ :=
  (∫ ω, uniformCost p euclid (box 0 R) (π ω).fst ∂P) / R ^ d

def lossFactor (d : ℕ) (p : ℝ) : ℝ := 2 * d * Real.sqrt d ^ p

theorem lossFactor_nonneg (d : ℕ) (p : ℝ) : 0 ≤ lossFactor d p := by
  unfold lossFactor
  positivity

theorem exit_volume_enlarged (hd : 1 ≤ d) (z : Vec d) (hR : 0 < R) :
    volume (exits z R) ≤
      ENNReal.ofReal (R ^ d * d * min 1 ((1 + euclideanNorm z) / R)) := by
  have hn := measure_ne_top_of_subset
    (show exits z R ⊆ box 0 R from fun _ h ↦ h.1) (box_volume_finite _ _)
  rw [← ENNReal.ofReal_toReal hn]
  apply ENNReal.ofReal_le_ofReal
  refine (exit_volume_le hd z hR).trans ?_
  have hdiv : euclideanNorm z / R ≤ (1 + euclideanNorm z) / R :=
    div_le_div_of_nonneg_right (by linarith) hR.le
  exact mul_le_mul_of_nonneg_left (min_le_min le_rfl hdiv) (by positivity)

theorem charge_bound (hd : 1 ≤ d) (z : Vec d) (hR : 0 < R) (p : ℝ) :
    (∫⁻ x : Vec d, edgeCharge (box 0 R) p (Real.sqrt d * R) (x, x + z)) ≤
      ENNReal.ofReal (R ^ d * (euclideanNorm z ^ p +
        lossFactor d p * crossing p (1 + euclideanNorm z) R)) := by
  have hneg := exit_volume_enlarged hd (-z) hR
  rw [euclideanNorm_neg] at hneg
  refine (charge_at_displacement z R p (Real.sqrt d * R)).trans
    ((add_le_add le_rfl (mul_le_mul_right (add_le_add (exit_volume_enlarged hd z hR)
      hneg) (ENNReal.ofReal ((Real.sqrt d * R) ^ p)))).trans ?_)
  rw [box_volume, ← ENNReal.ofReal_pow hR.le]
  have hz := euclideanNorm_nonneg z
  have hmin : 0 ≤ min 1 ((1 + euclideanNorm z) / R) := by positivity
  have hE := Real.rpow_nonneg hz p
  have hB := Real.rpow_nonneg (show 0 ≤ Real.sqrt d * R by positivity) p
  have hl : 0 ≤ R ^ d * d * min 1 ((1 + euclideanNorm z) / R) := by positivity
  rw [← ENNReal.ofReal_mul hE, ← ENNReal.ofReal_add hl hl, ← ENNReal.ofReal_mul hB,
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  unfold lossFactor crossing
  rw [Real.mul_rpow (Real.sqrt_nonneg _) hR.le]
  exact le_of_eq (congrArg ENNReal.ofReal (by ring))

/-- Adding a constant to the length sort is harmless even without a first moment. -/
theorem crossing_integrable (hp : 0 < p) (hp1 : p < 1)
    {ρ : Measure (Vec d)} [IsProbabilityMeasure ρ]
    (hi : Integrable (fun z ↦ euclideanNorm z ^ p) ρ) (hR : 0 < R) :
    Integrable (fun z ↦ crossing p (1 + euclideanNorm z) R) ρ := by
  refine ((integrable_const (1 : ℝ)).add hi).mono' ?_ (ae_of_all ρ fun z ↦ ?_)
  · unfold crossing
    exact (measurable_const.mul (measurable_const.min
      ((measurable_const.add continuous_euclideanNorm.measurable).div_const R))).aestronglyMeasurable
  · have hz := euclideanNorm_nonneg z
    have hz' := add_nonneg zero_le_one hz
    change ‖crossing p (1 + euclideanNorm z) R‖ ≤ 1 + euclideanNorm z ^ p
    rw [Real.norm_eq_abs, abs_of_nonneg (crossing_nonneg hz' hR)]
    refine (crossing_le hp.le hp1.le hz' hR).trans ?_
    simpa using Real.rpow_add_le_add_rpow (p := p) zero_le_one hz hp.le hp1.le

theorem stationary_cube_bound {P : Measure Ω} {π : Ω → Measure (Vec d × Vec d)}
    {ρ : Measure (Vec d)} [IsProbabilityMeasure ρ] (hm : StationaryMean P π ρ)
    (hd : 1 ≤ d) (hp : 0 < p) (hp1 : p < 1)
    (hi : Integrable (fun z ↦ euclideanNorm z ^ p) ρ)
    (hs : ∀ᵐ ω ∂P, (π ω).snd = volume)
    (hR : 0 < R) (hf : ∀ᵐ ω ∂P, (π ω).fst (box 0 R) ≠ ∞) :
    cubeMean p P π R ≤ (∫ z, euclideanNorm z ^ p ∂ρ) +
      lossFactor d p * ∫ z, crossing p (1 + euclideanNorm z) R ∂ρ := by
  let F := edgeCharge (box (0 : Vec d) R) p (Real.sqrt d * R)
  let g (z : Vec d) := R ^ d * (euclideanNorm z ^ p +
    lossFactor d p * crossing p (1 + euclideanNorm z) R)
  have hc := (crossing_integrable hp hp1 hi hR).const_mul (lossFactor d p)
  have hg : Integrable g ρ := (hi.add hc).const_mul _
  have hn (z : Vec d) : 0 ≤ g z := by
    have ha := euclideanNorm_nonneg z
    exact mul_nonneg (by positivity) (add_nonneg (Real.rpow_nonneg ha _)
      (mul_nonneg (lossFactor_nonneg _ _) (crossing_nonneg (by positivity) hR)))
  have hb : (∫ ω, uniformCost p euclid (box 0 R) (π ω).fst ∂P) ≤ ∫ z, g z ∂ρ := by
    apply (ENNReal.ofReal_le_ofReal_iff (integral_nonneg hn)).mp
    refine (ofReal_integral_le (fun ω ↦ uniformCost_nonneg p
      (fun x y ↦ euclideanNorm_nonneg (x - y)) (box 0 R) (π ω).fst)).trans ?_
    have htest := hm F (edgeCharge_measurable (box_measurable _ _) hp.le _)
    refine le_trans (b := ∫⁻ ω, ∫⁻ u, F u ∂π ω ∂P) (lintegral_mono_ae ?_) ?_
    · filter_upwards [hf, hs] with ω hfin hvol
      exact cube_cost_le_charge (π ω) hp hR hfin hvol
    · rw [htest, ofReal_integral_eq_lintegral_ofReal hg (ae_of_all ρ hn)]
      exact lintegral_mono fun z ↦ charge_bound hd z hR p
  unfold g at hb
  rw [integral_const_mul, integral_add hi hc, integral_const_mul, mul_comm] at hb
  exact (div_le_iff₀ (pow_pos hR d)).mpr hb

/-- The box comparison in the concave range follows from a stationary coupling and its moment.
There is no uniform integrability hypothesis on costs of the original finite-volume optimizers. -/
theorem directRepair_of_stationary {P : Measure Ω} {π : Ω → Measure (Vec d × Vec d)}
    {ρ : Measure (Vec d)} [IsProbabilityMeasure ρ] (hm : StationaryMean P π ρ)
    (hd : 1 ≤ d) (hp : 0 < p) (hp1 : p < 1)
    (hi : Integrable (fun z ↦ euclideanNorm z ^ p) ρ)
    (hs : ∀ᵐ ω ∂P, (π ω).snd = volume)
    (hf : ∀ R : ℝ, 0 < R → ∀ᵐ ω ∂P, (π ω).fst (box 0 R) ≠ ∞) :
    DirectRepair p (cubeMean p P π) (∫ z, euclideanNorm z ^ p ∂ρ) := by
  have hm' := continuous_euclideanNorm (d := d) |>.measurable
  refine ⟨ρ.map euclideanNorm, lossFactor d p, SharpTorus.isProbabilityMeasure_map
    hm'.aemeasurable, ?_, ?_⟩
  · apply (integrable_map_measure (by have := hp.le; fun_prop) hm'.aemeasurable).mpr
    simpa only [Function.comp_def, abs_of_nonneg (euclideanNorm_nonneg _)] using hi
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    rw [integral_map hm'.aemeasurable (by unfold crossing; fun_prop)]
    simp only [abs_of_nonneg (euclideanNorm_nonneg _)]
    exact stationary_cube_bound hm hd hp hp1 hi hs hR (hf R hR)

end
end SharpTorus
