module

public import Torus.Transport
public import Mathlib.MeasureTheory.Measure.Sub
public import Torus.Compat

@[expose] public section

/-! Completing a finite subcoupling at a cost proportional to its missing mass. -/

namespace SharpTorus
open MeasureTheory OMA.S_arxiv_2307_10325
open scoped ENNReal

variable {d : ℕ} {S : Set (Vec d)} {μ ν : Measure (Vec d)}
  {π : Measure (Vec d × Vec d)} {dist : Vec d → Vec d → ℝ} {D p : ℝ}

/-- It is enough for the distance bound to hold on the common support. -/
theorem subplan_distance_bound (hs : MeasurableSet S)
    (hμ : ∀ᵐ x ∂μ, x ∈ S) (hν : ∀ᵐ x ∂ν, x ∈ S)
    (h₁ : π.fst ≤ μ) (h₂ : π.snd ≤ ν)
    (hb : ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ D) :
    ∀ᵐ z ∂π, dist z.1 z.2 ≤ D := by
  have hx : ∀ᵐ z ∂π, z.1 ∈ S :=
    (ae_map_iff measurable_fst.aemeasurable hs).mp (ae_mono h₁ hμ)
  have hy : ∀ᵐ z ∂π, z.2 ∈ S :=
    (ae_map_iff measurable_snd.aemeasurable hs).mp (ae_mono h₂ hν)
  filter_upwards [hx, hy] with z h1 h2 using hb z.1 h1 z.2 h2

theorem subplan_cost_integrable [IsFiniteMeasure π]
    (hd : ∀ x y, 0 ≤ dist x y) (hp : 0 ≤ p)
    (hm : Measurable (fun z : Vec d × Vec d ↦ dist z.1 z.2 ^ p))
    (hb : ∀ᵐ z ∂π, dist z.1 z.2 ≤ D) :
    Integrable (fun z ↦ dist z.1 z.2 ^ p) π := by
  refine (integrable_const (D ^ p)).mono' hm.aestronglyMeasurable ?_
  filter_upwards [hb] with z hz
  change ‖dist z.1 z.2 ^ p‖ ≤ D ^ p
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (hd _ _) _)]
  exact Real.rpow_le_rpow (hd _ _) hz hp

/-- Extends an arbitrary feasible subplan using only the two nonnegative deficits. -/
theorem residual_coupling [IsFiniteMeasure μ] [IsFiniteMeasure ν] [IsFiniteMeasure π]
    (heq : μ Set.univ = ν Set.univ) (h₁ : π.fst ≤ μ) (h₂ : π.snd ≤ ν) :
    ∃ ξ : Measure (Vec d × Vec d), IsFiniteMeasure ξ ∧
      ξ.fst ≤ μ ∧ ξ.snd ≤ ν ∧ (π + ξ).fst = μ ∧ (π + ξ).snd = ν ∧
      ξ Set.univ = μ Set.univ - π Set.univ := by
  have hr : (μ - π.fst) Set.univ = μ Set.univ - π Set.univ := by
    rw [Measure.sub_apply MeasurableSet.univ h₁, Measure.fst_apply MeasurableSet.univ]
    simp
  have hr' : (ν - π.snd) Set.univ = ν Set.univ - π Set.univ := by
    rw [Measure.sub_apply MeasurableSet.univ h₂, Measure.snd_apply MeasurableSet.univ]
    simp
  let : IsFiniteMeasure (μ - π.fst) := isFiniteMeasure_of_le μ Measure.sub_le
  let : IsFiniteMeasure (ν - π.snd) := isFiniteMeasure_of_le ν Measure.sub_le
  obtain ⟨ξ, hx, hy⟩ :=
    finite_prod_coupling_marginals (μ - π.fst) (ν - π.snd) (by rw [hr, hr', heq])
  change ξ.fst = _ at hx
  change ξ.snd = _ at hy
  have hmass : ξ Set.univ = (μ - π.fst) Set.univ := by
    rw [← hx, Measure.fst_apply MeasurableSet.univ]
    simp
  refine ⟨ξ, ⟨hmass.trans_lt (measure_lt_top _ _)⟩, hx.trans_le Measure.sub_le,
    hy.trans_le Measure.sub_le, ?_, ?_, hmass.trans hr⟩
  · rw [Measure.fst_add, hx, add_comm, Measure.sub_add_cancel_of_le h₁]
  · rw [Measure.snd_add, hy, add_comm, Measure.sub_add_cancel_of_le h₂]

/-- The extra cost is charged once, even when both marginals have deficits. -/
theorem transportCost_le_subplan [IsFiniteMeasure μ] [IsFiniteMeasure ν] [IsFiniteMeasure π]
    (heq : μ Set.univ = ν Set.univ) (h₁ : π.fst ≤ μ) (h₂ : π.snd ≤ ν)
    (hd : ∀ x y, 0 ≤ dist x y) (hp : 0 ≤ p)
    (hm : Measurable (fun z : Vec d × Vec d ↦ dist z.1 z.2 ^ p))
    (hs : MeasurableSet S) (hμ : ∀ᵐ x ∂μ, x ∈ S) (hν : ∀ᵐ x ∂ν, x ∈ S)
    (hb : ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ D) :
    transportCost p dist μ ν ≤ (∫ z, dist z.1 z.2 ^ p ∂π) +
      D ^ p * (μ Set.univ - π Set.univ).toReal := by
  obtain ⟨ξ, hfin, hx, hy, ha, hb', hmass⟩ := residual_coupling heq h₁ h₂
  have hi := subplan_cost_integrable hd hp hm (subplan_distance_bound hs hμ hν h₁ h₂ hb)
  have hξ := subplan_distance_bound hs hμ hν hx hy hb
  have hi' := subplan_cost_integrable hd hp hm hξ
  refine (transportCost_le_of_coupling p hd ha hb').trans ?_
  rw [integral_add_measure hi hi']
  apply add_le_add_right
  calc
    _ ≤ ∫ _ : Vec d × Vec d, D ^ p ∂ξ :=
      integral_mono_ae hi' (integrable_const _) (hξ.mono fun z hz ↦
        Real.rpow_le_rpow (hd _ _) hz hp)
    _ = _ := by rw [integral_const, measureReal_def, hmass, smul_eq_mul, mul_comm]

end SharpTorus
