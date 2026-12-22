module

public import Torus.CutRepair
public import Torus.Compat

@[expose] public section

/-! Join the sharp main cost and the correction at the level of roots. -/

namespace SharpTorus
open MeasureTheory ProbabilityTheory Filter OMA.S_arxiv_2307_10325
open scoped ENNReal NNReal Topology
noncomputable section

variable {d k : ℕ} {r p L γ : ℝ} {μ : Measure (Vec d)} {s : Vec d → ℝ}

theorem box_vol_ne (d : ℕ) (hr : 0 < r) : volume (box (0 : Vec d) r) ≠ 0 := by
  rw [box_volume]
  exact pow_ne_zero _ (ENNReal.ofReal_pos.mpr hr).ne'

theorem density_triangle (hr : 0 < r) (hp : 0 < p) (hs : SourceDensity s)
    (hf : μ (box 0 r) ≠ ∞) (hm : (∫ x in box 0 r, s x) = (μ (box 0 r)).toReal) :
    root p (uniformCost p euclid (box 0 r) μ) ≤
      root p (transportCost p euclid (μ.restrict (box 0 r)) (boxDensity 0 r s)) +
      root p (uniformCost p euclid (box 0 r) (boxDensity 0 r s)) := by
  let Q : Set (Vec d) := box 0 r
  let ν := boxDensity (0 : Vec d) r s
  have he : ν Set.univ = μ Q := by unfold ν; rw [hs.mass,hm,ENNReal.ofReal_toReal hf]
  have hv : ν.restrict Q = ν := by
    unfold ν boxDensity Q
    rw [restrict_withDensity (box_measurable 0 r),Measure.restrict_restrict_of_subset le_rfl]
  have hq : ν Q = μ Q := by rw [← Measure.restrict_apply_univ,hv,he]
  have hw := uniformTarget_apply_univ (μ := μ) (box_vol_ne d hr) (box_volume_finite 0 r)
  have := hs.finite 0 r
  have : IsFiniteMeasure (μ.restrict Q) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.mpr hf⟩
  have : IsFiniteMeasure (uniformTarget μ Q) := ⟨hw.trans_lt (lt_top_iff_ne_top.mpr hf)⟩
  let N : ℝ≥0 := ⟨(μ.restrict Q).real Set.univ,ENNReal.toReal_nonneg⟩
  have ht := root_transportCost_triangle (p := p) (dist := euclid) (N := N)
    (μ := μ.restrict Q) (η := ν) (ν := uniformTarget μ Q)
    (isCompact_closedBox 0 r) hp euclid_continuous_pair euclid_nonneg_pair euclid_triangle_pair
    ((ae_restrict_mem (box_measurable 0 r)).mono fun _ hx ↦ box_subset_closedBox _ _ hx)
    ((ae_boxDensity 0 r s).mono fun _ hx ↦ box_subset_closedBox _ _ hx)
    ((uniformTarget_ae_support (box_measurable 0 r)).mono fun _ hx ↦ box_subset_closedBox _ _ hx)
    ((Measure.restrict_apply_univ _).trans he.symm) (he.trans hw.symm) le_rfl
  change _ ≤ _ + root p (transportCost p euclid (ν.restrict Q)
    ((ν Q / volume Q) • volume.restrict Q))
  rw [hv,hq]
  exact ht

def thinCharge (p r : ℝ) (μ : Measure (Vec d)) :=
  if (μ (box 0 r)).toReal < r^d / 2 then (Real.sqrt d * r)^p else 0

theorem thinCharge_nonneg (hr : 0 < r) : 0 ≤ thinCharge p r μ := by
  unfold thinCharge
  split <;> positivity

theorem thinCharge_bound (hr : 0 < r) (hp : 0 < p)
    (hf : μ (box 0 r) ≠ ∞) (hm : (μ (box 0 r)).toReal < r^d/2) :
    uniformCost p euclid (box 0 r) μ / r^d ≤ thinCharge p r μ := by
  rw [thinCharge,if_pos hm]
  have ht := uniformCost_local_diameter hf (box_measurable 0 r) (box_vol_ne d hr)
    (box_volume_finite 0 r) euclid_nonneg_pair hp (euclid_pow_measurable hp.le)
    (by positivity : 0 ≤ Real.sqrt d * r) (box_diameter _ hr.le)
  exact (div_le_iff₀ (pow_pos hr d)).mpr (ht.trans
    (mul_le_mul_of_nonneg_left (hm.le.trans (half_le_self (pow_nonneg hr.le d))) (by positivity)))

theorem root_triangle_div {a b c V : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hv : 0 ≤ V) (ht : root p a ≤ root p b + root p c) :
    root p (a / V) ≤ root p (b / V) + root p (c / V) := by
  unfold root at *
  rw [Real.div_rpow ha hv,Real.div_rpow hb hv,Real.div_rpow hc hv,← add_div]
  exact div_le_div_of_nonneg_right ht (Real.rpow_nonneg hv _)

theorem root_le_of_le {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    root p a ≤ root p b :=
  Real.rpow_le_rpow ha hab (inv_nonneg.mpr (le_trans zero_le_one (le_max_left _ _)))

end
end SharpTorus
