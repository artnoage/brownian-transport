module

public import Torus.Sublinear
public import Torus.Compat

@[expose] public section

/-! The remaining transport estimates and their exact parameter range.
Only the canonical Brownian samples are needed for the upper estimates.
The field in the statement exists and is unique by unique_common_field. -/

namespace SharpTorus
open MeasureTheory ProbabilityTheory Filter OMA.S_arxiv_2307_10325 OMA.R_arxiv_2307_10325_R1
open scoped ENNReal Topology
noncomputable section

variable {d : ℕ} {p : ℝ} {R : ProbabilityMeasure (CellSpace d)}

def CommonField.large_power_upper (u : CommonField R) (p : ℝ) : Prop :=
  TowerUpper d p (u.model.profile p) atTop (root p ∘ ballPerVolume p
    (canonicalSampleMeasure d (ballInitial d)) (canonicalMotion d) (canonicalInitial d)) ∧
  TowerUpper d p (u.model.profile p) atTop (root p ∘ torusPerVolume p
    (canonicalSampleMeasure d (phase d)) (canonicalMotion d) (canonicalInitial d))

theorem CommonField.upper_of_gap (u : CommonField R) (hd : Allowed d p) (hp : 0 < p)
    (hg : p < ((d : ℝ)-2)/2) : u.large_power_upper p :=
  ⟨u.ball_levels hd hp hg (canonical_brownianSample d (ballInitial d)),
   u.torus_levels hd hp hg (canonical_brownianSample d (phase d))⟩

theorem CommonField.limit_of_repair_and_upper (u : CommonField R) (hd : Allowed d p)
    (hp : 0 < p) (hc : u.model.Correction p) (hu : u.large_power_upper p) :
    CommonLimitAt d p := by
  let h := canonical_brownianSample d (ballInitial d)
  let ht := canonical_brownianSample d (phase d)
  exact u.limit_of_transport_estimates hd hp h ht (u.ball_observations hd.dim h) hc hu.1 hu.2

def HigherPowers : Prop :=
  ∀ (d : ℕ), 5 ≤ d → ∀ (p : ℝ), 1 ≤ p →
    ∃ (R : ProbabilityMeasure (CellSpace d)) (u : CommonField R),
      u.model.Correction p ∧ (((d : ℝ)-2)/2 ≤ p → u.large_power_upper p)

theorem HigherPowers.common (h : HigherPowers) (hd : Allowed d p) (hp : 0 < p) :
    CommonLimitAt d p := by
  by_cases hp' : p < 1
  · exact (sublinear_sharp_limit hd hp hp').common
  have hd' : 5 ≤ d := by
    rcases hd with ⟨he,hg⟩ | he
    · rcases he with rfl | rfl <;> norm_num at hg <;> linarith
    · exact he
  obtain ⟨R,u,hc,hu⟩ := h d hd' p (le_of_not_gt hp')
  refine u.limit_of_repair_and_upper hd hp hc ?_
  rcases lt_or_ge p (((d : ℝ)-2)/2) with hg | hg
  · exact u.upper_of_gap hd hp hg
  · exact hu hg

theorem full_goal_of_higher_powers (h : HigherPowers) : Goal ∧ H1 ∧ H2 ∧ H3 :=
  goal_and_r1_of_common_limits (fun _ _ hp hd ↦ h.common hd hp)

end
end SharpTorus
