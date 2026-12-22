module

public import Torus.LocalCorrection
public import Torus.Compat

@[expose] public section

/-! Blockwise rescaling of the unused weight. The mesh need not coincide
with the grid used in the two-scale repair theorem. -/

namespace SharpTorus
open MeasureTheory ProbabilityTheory Filter OMA.S_arxiv_2307_10325
open scoped ENNReal NNReal Topology
noncomputable section

variable {d n : ℕ} {r p : ℝ} {μ : Measure (Vec d)} {w : Vec d → ℝ}

def residualDensity (r : ℝ) (n : ℕ) (w : Vec d → ℝ) (μ : Measure (Vec d)) (x : Vec d) :=
  ∑ i : Fin d → Fin n, (subCube r n i).indicator
    (fun y ↦ weightedRatio w (subCube r n i) μ * w y) x

def residualCost (p r : ℝ) (n : ℕ) (w : Vec d → ℝ) (μ : Measure (Vec d)) :=
  (∑ i : Fin d → Fin n, weightedCost p euclid (subCube r n i) w μ) / r^d

def ratioError (p r : ℝ) (n : ℕ) (w : Vec d → ℝ) (μ : Measure (Vec d)) :=
  r^p * (∑ i : Fin d → Fin n, |weightedRatio w (subCube r n i) μ - 1|^p) / (n : ℝ)^d

theorem residualDensity_on (hr : 0 < r) (hn : 0 < n)
    {i : Fin d → Fin n} {x : Vec d} (hx : x ∈ subCube r n i) :
    residualDensity r n w μ x = weightedRatio w (subCube r n i) μ * w x := by
  unfold residualDensity
  rw [Finset.sum_eq_single i]
  · exact Set.indicator_of_mem hx _
  · intro j _ hj
    exact Set.indicator_of_notMem (Set.disjoint_right.mp (subCube_disjoint hr hn hj) hx) _
  · intro h
    exact (h (Finset.mem_univ _)).elim

theorem UnitWeight.ratio_nonneg (h : UnitWeight w) (S : Set (Vec d)) (μ : Measure (Vec d)) :
    0 ≤ weightedRatio w S μ := div_nonneg ENNReal.toReal_nonneg (integral_nonneg h.nonneg)

theorem UnitWeight.residual (h : UnitWeight w) (r : ℝ) (n : ℕ) (μ : Measure (Vec d)) :
    SourceDensity (residualDensity r n w μ) := by
  let a := fun i : Fin d → Fin n ↦ weightedRatio w (subCube r n i) μ
  have hp (i : Fin d → Fin n) (x : Vec d) :
      0 ≤ (subCube r n i).indicator (fun y ↦ a i * w y) x ∧
        (subCube r n i).indicator (fun y ↦ a i * w y) x ≤ a i := by
    have hi : 0 ≤ a i := h.ratio_nonneg _ _
    by_cases hx : x ∈ subCube r n i
    · rw [Set.indicator_of_mem hx]
      exact ⟨mul_nonneg hi (h.nonneg x),mul_le_of_le_one_right hi (h.le x)⟩
    · rw [Set.indicator_of_notMem hx]
      exact ⟨le_rfl,hi⟩
  have he (x : Vec d) : 0 ≤ residualDensity r n w μ x :=
    Finset.sum_nonneg fun i _ ↦ (hp i x).1
  refine ⟨⟨?_,∑ i, a i,fun x ↦ ?_⟩,he⟩
  · exact Finset.measurable_sum _ fun i _ ↦
      (measurable_const.mul h.meas).indicator (subCube_measurable _ _ _)
  · rw [abs_of_nonneg (he x)]
    exact Finset.sum_le_sum fun i _ ↦ (hp i x).2

theorem UnitWeight.residual_target (h : UnitWeight w) (hr : 0 < r) (hn : 0 < n)
    (i : Fin d → Fin n) (hp : 0 < weightMass w (subCube r n i))
    (hf : μ (subCube r n i) ≠ ∞) :
    weightedTarget (subCube r n i) w μ =
      boxDensity (subCubeCorner r n i) (r / (n : ℝ)) (residualDensity r n w μ) := by
  have he := weightedTarget_box_eq_boxDensity h.meas (fun x _ ↦ h.nonneg x)
    (h.density.integrableOn (subCubeCorner r n i) (r / (n : ℝ))) hp hf
  refine he.trans ?_
  unfold boxDensity
  refine withDensity_congr_ae ?_
  filter_upwards [ae_restrict_mem (subCube_measurable r n i)] with x hx
  exact congrArg ENNReal.ofReal (residualDensity_on hr hn hx).symm

theorem UnitWeight.residual_mass (h : UnitWeight w) (hr : 0 < r) (hn : 0 < n)
    (i : Fin d → Fin n) (hp : 0 < weightMass w (subCube r n i))
    (hf : μ (subCube r n i) ≠ ∞) :
    μ (subCube r n i) =
      boxDensity (subCubeCorner r n i) (r / (n : ℝ)) (residualDensity r n w μ) Set.univ := by
  rw [← h.residual_target hr hn i hp hf,weightedTarget,Measure.smul_apply,smul_eq_mul]
  have hw : (volume.restrict (subCube r n i)).withDensity
      (fun x ↦ ENNReal.ofReal (w x)) Set.univ = ENNReal.ofReal (weightMass w (subCube r n i)) :=
    h.density.mass _ _
  rw [hw,ENNReal.div_mul_cancel (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top]

end
end SharpTorus
