module

public import Torus.CutoffGrid
public import Torus.Compat

@[expose] public section

/-! The three limiting operations in the boundary comparison. -/

namespace SharpTorus
open MeasureTheory ProbabilityTheory Filter OMA.S_arxiv_2307_10325
open scoped ENNReal NNReal Topology ContDiff
noncomputable section

variable {d n k : ℕ} {R : ProbabilityMeasure (CellSpace d)} {r p δ L : ℝ}
  {π : CellSpace d × Vec d → Measure (Vec d × Vec d)} {ρ : Measure (Vec d)}

theorem continuous_costRoot (p : ℝ) : Continuous (root p) :=
  Real.continuous_rpow_const (inv_nonneg.mpr (le_trans zero_le_one (le_max_left _ _)))

theorem root_zero_cost (p : ℝ) : root p 0 = 0 :=
  Real.zero_rpow (inv_pos.mpr (zero_lt_one.trans_le (le_max_left 1 p))).ne'

def primaryLimit (d : ℕ) (p e δ : ℝ) := e + |fieldBlockConst d p| * unusedFraction d δ

theorem primaryLimit_tendsto (d : ℕ) (p e : ℝ) :
    Tendsto (fun δ ↦ root p (primaryLimit d p e δ)) (𝓝[>] 0) (𝓝 (root p e)) := by
  have ht := ((unusedFraction_limit d).const_mul |fieldBlockConst d p|).const_add e
  rw [mul_zero,add_zero] at ht
  exact ((continuous_costRoot p).tendsto e).comp ht

theorem sourcePrice_limit (d : ℕ) (hp : 0 < p) (L e : ℝ) :
    Tendsto (fun k : ℕ ↦ root p (sourcePrice d p L k e 0 0)) atTop (𝓝 0) := by
  have ht := (tendsto_rpow_atTop hp).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hs := (tendsto_const_nhds (x := L^p * e)).div_atTop ht
  have hc := hs.const_mul (twoScaleConst d p * splitFactor p)
  rw [mul_zero] at hc
  have he := ((continuous_costRoot p).tendsto _).comp hc
  rw [root_zero_cost] at he
  simpa only [sourcePrice,add_zero,Function.comp_def] using he

def CancellingCuts (R : ProbabilityMeasure (CellSpace d)) (p : ℝ)
    (π : CellSpace d × Vec d → Measure (Vec d × Vec d)) : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1/4 → ∀ k : ℕ, 0 < k →
    let F := fun r z ↦ blockDiscrepancy p r k (scaleCutoff (innerCutoff d δ) r) (π z)
    (∀ᶠ r in atTop, Integrable (F r) (fieldProb R)) ∧
      Tendsto (fun r ↦ ∫ z, F r z ∂fieldProb R) atTop (𝓝 0)

def comparisonBound (R : ProbabilityMeasure (CellSpace d)) (ρ : Measure (Vec d))
    (p δ L : ℝ) (n k : ℕ) (π : CellSpace d × Vec d → Measure (Vec d × Vec d)) (r : ℝ) :=
  root p (primaryLimit d p (planEnergy ρ p) δ + ∫ z, incomingCharge p δ r z ∂ρ) +
    root p (sourcePrice d p L k (planEnergy ρ p)
      (∫ z, blockDiscrepancy p r k (scaleCutoff (innerCutoff d δ) r) (π z) ∂fieldProb R)
      (residualRate d p n r) + (∫ z, thinCharge p r (fieldMeasure d z) ∂fieldProb R))

theorem CutPlan.comparison_limit (h : CutPlan R p π ρ) (u : CommonField R)
    (hd : 5 ≤ d) (hp : 0 < p) (hc : CancellingCuts R p π) (hδ : 0 < δ) (hu : δ < 1/4)
    (L : ℝ) (n : ℕ) (hk : 0 < k) :
    Tendsto (comparisonBound R ρ p δ L n k π) atTop
      (𝓝 (root p (primaryLimit d p (planEnergy ρ p) δ) +
        root p (sourcePrice d p L k (planEnergy ρ p) 0 0))) := by
  have h1 := (incomingCharge_limit hδ hp h.energy).const_add
    (primaryLimit d p (planEnergy ρ p) δ)
  rw [add_zero] at h1
  have h2 := (hc δ hδ hu k hk).2
  have h3 := residualRate_limit (n := n) hd hp
  have h4 := u.thin_limit (by omega) p
  have hg : Continuous (fun x : ℝ × ℝ ↦ sourcePrice d p L k (planEnergy ρ p) x.1 x.2) := by
    unfold sourcePrice
    fun_prop
  have ht := (((hg.tendsto (0,0)).comp (h2.prodMk_nhds h3)).add h4)
  simp only [add_zero] at ht
  exact (((continuous_costRoot p).tendsto _).comp h1).add
    (((continuous_costRoot p).tendsto _).comp ht)

end
end SharpTorus
