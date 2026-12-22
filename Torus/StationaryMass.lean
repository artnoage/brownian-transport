module

public import Torus.Stationary
public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
public import Torus.Compat

@[expose] public section

/-! Local finiteness and the obstruction to a zero energy stationary plan. -/

namespace SharpTorus
open MeasureTheory Filter OMA.S_arxiv_2307_10325
open scoped ENNReal Topology

variable {d : ℕ} {p : ℝ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {π : Ω → Measure (Vec d × Vec d)} {ρ : Measure (Vec d)}

theorem StationaryMean.eval (hm : StationaryMean P π ρ) {s : Set (Vec d × Vec d)}
    (hs : MeasurableSet s) :
    (∫⁻ ω, π ω s ∂P) = ∫⁻ z, volume ((fun x ↦ (x, x + z)) ⁻¹' s) ∂ρ := by
  have hh := hm (s.indicator (fun _ ↦ 1)) (measurable_const.indicator hs)
  have he (z : Vec d) :
      (∫⁻ x, s.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x, x + z) ∂volume) =
        volume ((fun x ↦ (x, x + z)) ⁻¹' s) := by
    have hu : Measurable (fun x : Vec d ↦ (x, x + z)) := by fun_prop
    rw [← lintegral_map (measurable_const.indicator hs) hu]
    rw [lintegral_indicator_const hs, one_mul, Measure.map_apply hu hs]
  simp_rw [lintegral_indicator_const hs, one_mul, he] at hh
  exact hh

theorem StationaryMean.intensity [IsProbabilityMeasure ρ] (hm : StationaryMean P π ρ)
    {s : Set (Vec d)} (hs : MeasurableSet s) : (∫⁻ ω, (π ω).fst s ∂P) = volume s := by
  simp_rw [Measure.fst_apply hs]
  rw [hm.eval (measurable_fst hs)]
  change (∫⁻ _ : Vec d, volume s ∂ρ) = volume s
  simp

theorem StationaryMean.locally_finite [IsProbabilityMeasure ρ] (hm : StationaryMean P π ρ)
    (hπ : Measurable π) {s : Set (Vec d)} (hs : MeasurableSet s) (hv : volume s ≠ ∞) :
    ∀ᵐ ω ∂P, (π ω).fst s ≠ ∞ := by
  have he : Measurable (fun ω ↦ (π ω).fst s) := by
    simp_rw [Measure.fst_apply hs]
    exact (Measure.measurable_coe (measurable_fst hs)).comp hπ
  exact (ae_lt_top he (by rw [hm.intensity hs]; exact hv)).mono fun _ h ↦ h.ne

theorem zero_energy_zero_displacement (hp : 0 < p)
    (hi : Integrable (fun z ↦ euclideanNorm z ^ p) ρ)
    (hz : (∫ z, euclideanNorm z ^ p ∂ρ) = 0) : ∀ᵐ z ∂ρ, z = 0 := by
  have hnn : 0 ≤ (fun z : Vec d ↦ euclideanNorm z ^ p) :=
    fun z ↦ Real.rpow_nonneg (euclideanNorm_nonneg z) _
  filter_upwards [(integral_eq_zero_iff_of_nonneg hnn hi).mp hz] with z h
  have hzero := (Real.rpow_eq_zero (euclideanNorm_nonneg z) hp.ne').mp h
  funext i
  exact abs_nonpos_iff.mp ((coordinate_bound z i).trans hzero.le)

theorem StationaryMean.zero_energy_diagonal (hm : StationaryMean P π ρ)
    (hπ : Measurable π) (hp : 0 < p)
    (hi : Integrable (fun z ↦ euclideanNorm z ^ p) ρ)
    (hz : (∫ z, euclideanNorm z ^ p ∂ρ) = 0) :
    ∀ᵐ ω ∂P, (π ω).fst = (π ω).snd := by
  let s := {u : Vec d × Vec d | u.1 ≠ u.2}
  have hs : MeasurableSet s := (measurableSet_eq_fun measurable_fst measurable_snd).compl
  have ho : (∫⁻ ω, π ω s ∂P) = 0 := by
    rw [hm.eval hs]
    refine (lintegral_congr_ae (g := fun _ ↦ 0) ?_).trans (lintegral_zero)
    filter_upwards [zero_energy_zero_displacement hp hi hz] with z he
    simp [he, s, Set.preimage]
  have hme : Measurable (fun ω ↦ π ω s) := (Measure.measurable_coe hs).comp hπ
  filter_upwards [(lintegral_eq_zero_iff hme).mp ho] with ω hw
  exact Measure.map_congr (ae_iff.mpr hw)

/-- Nontriviality of the target alone rules out zero energy, with no second moment of z. -/
theorem StationaryMean.energy_pos (hm : StationaryMean P π ρ) (hπ : Measurable π)
    (hp : 0 < p) (hi : Integrable (fun z ↦ euclideanNorm z ^ p) ρ)
    (hs : ∀ᵐ ω ∂P, (π ω).snd = volume)
    (hn : ¬ ∀ᵐ ω ∂P, (π ω).fst = volume) :
    0 < ∫ z, euclideanNorm z ^ p ∂ρ := by
  have hnonneg : 0 ≤ ∫ z, euclideanNorm z ^ p ∂ρ :=
    integral_nonneg fun z ↦ Real.rpow_nonneg (euclideanNorm_nonneg z) _
  refine lt_of_le_of_ne hnonneg fun he ↦ hn ?_
  filter_upwards [hm.zero_energy_diagonal hπ hp hi he.symm, hs] with ω h1 h2 using h1.trans h2

theorem StationaryMean.cube_lower [IsProbabilityMeasure ρ] (hm : StationaryMean P π ρ)
    (hπ : Measurable π) (hd : 1 ≤ d) (hp : 0 < p) (hp1 : p < 1)
    (hi : Integrable (fun z ↦ euclideanNorm z ^ p) ρ)
    (hs : ∀ᵐ ω ∂P, (π ω).snd = volume) :
    DirectRepair p (cubeMean p P π) (∫ z, euclideanNorm z ^ p ∂ρ) :=
  directRepair_of_stationary hm hd hp hp1 hi hs
    (fun R _ ↦ hm.locally_finite hπ (box_measurable 0 R) (box_volume_finite 0 R))

end SharpTorus
