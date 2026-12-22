module

public import Torus.AllTorus
public import Torus.WeightedBlock
public import Torus.Compat

@[expose] public section

/-! The two remaining estimates. The periodic tower has been proved
for all powers. The correction need only treat symmetric displacements. -/

namespace SharpTorus
open MeasureTheory ProbabilityTheory Filter OMA.S_arxiv_2307_10325 OMA.R_arxiv_2307_10325_R1
open scoped ENNReal NNReal Topology
noncomputable section

variable {d : ℕ} {R : ProbabilityMeasure (CellSpace d)} {p r : ℝ}

theorem CommonField.fieldCost_bound (u : CommonField R)
    (hd : 5 ≤ d) (hp : 1 ≤ p) (hr : 1 ≤ r) :
    fieldCost R p r ≤ fieldBlockConst d p := by
  have hr' := zero_lt_one.trans_le hr
  have hb := u.weighted_block hd hp hr' hr (v := 0) subset_rfl
    (continuous_const (y := (1 : ℝ))) zero_lt_one (fun _ _ ↦ le_rfl) (fun _ _ ↦ by norm_num)
  have he : weightMass (fun _ ↦ (1 : ℝ)) (box (0 : Vec d) r) = r ^ d := by
    simp [weightMass,box_real_volume _ hr'.le]
  rw [he] at hb
  have hf : ∀ z, weightedField (fun _ : Vec d ↦ (1 : ℝ)) z = fieldMeasure d z := by
    intro z
    have hg : (fun _ : Vec d ↦ ENNReal.ofReal (1 : ℝ)) = 1 := by funext _; simp
    rw [weightedField,hg,withDensity_one]
  simp_rw [weightedCost_one_eq_uniformCost,hf] at hb
  exact (div_le_iff₀ (pow_pos hr' d)).mpr hb

def CommonField.ball_upper_only (u : CommonField R) (p : ℝ) : Prop :=
  TowerUpper d p (u.model.profile p) atTop (root p ∘ ballPerVolume p
    (canonicalSampleMeasure d (ballInitial d)) (canonicalMotion d) (canonicalInitial d))

def RemainingEstimates : Prop :=
  ∀ (d : ℕ), 5 ≤ d → ∀ (p : ℝ), 1 ≤ p →
    ∃ (R : ProbabilityMeasure (CellSpace d)) (u : CommonField R),
      u.SymmetricCorrection p ∧ (((d : ℝ)-2)/2 ≤ p → u.ball_upper_only p)

theorem RemainingEstimates.higher (h : RemainingEstimates) : HigherPowers := by
  intro d hd p hp
  obtain ⟨R,u,hc,hu⟩ := h d hd p hp
  exact ⟨R,u,u.correction_of_symmetric (by omega) hc,fun hg ↦ ⟨hu hg,
    u.torus_large_power_upper hd hp (canonical_brownianSample d (phase d))⟩⟩

theorem full_goal_of_remaining (h : RemainingEstimates) : Goal ∧ H1 ∧ H2 ∧ H3 :=
  full_goal_of_higher_powers h.higher

end
end SharpTorus
