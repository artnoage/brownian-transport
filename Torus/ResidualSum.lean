module

public import Torus.ResidualGrid
public import Torus.Compat

@[expose] public section

/-! The grid provides a residual competitor and two explicit upper bounds. -/

namespace SharpTorus
open MeasureTheory ProbabilityTheory Filter OMA.S_arxiv_2307_10325
open scoped ENNReal NNReal Topology
noncomputable section

variable {d n : ℕ} {r p : ℝ} {μ : Measure (Vec d)} {w η : Vec d → ℝ}

theorem residual_grid_sum (hw : UnitWeight w) (hr : 0 < r) (hn : 0 < n) (hp : 0 < p)
    (ht : ∀ i : Fin d → Fin n, 0 < weightMass w (subCube r n i))
    (hf : ∀ i : Fin d → Fin n, μ (subCube r n i) ≠ ∞) :
    μ.restrict (box 0 r) Set.univ = boxDensity 0 r (residualDensity r n w μ) Set.univ ∧
    transportCost p euclid (μ.restrict (box 0 r)) (boxDensity 0 r (residualDensity r n w μ)) /
      r^d ≤ residualCost p r n w μ := by
  let f := residualDensity r n w μ
  let a := fun i : Fin d → Fin n ↦ μ.restrict (subCube r n i)
  let b := fun i : Fin d → Fin n ↦ boxDensity (subCubeCorner r n i) (r / (n : ℝ)) f
  have ha : μ.restrict (box 0 r) = ∑ i, a i := by
    rw [← subCube_iUnion_eq_box hr hn,Measure.restrict_iUnion (subCube_disjoint hr hn)
      (subCube_measurable r n),Measure.sum_fintype]
  have hb : boxDensity 0 r f = ∑ i, b i := boxDensity_eq_sum_subCube hr hn f
  have hm (i) : a i Set.univ = b i Set.univ :=
    (Measure.restrict_apply_univ _).trans (hw.residual_mass hr hn i (ht i) (hf i))
  have hi : ∀ i, IsFiniteMeasure (a i) := fun i ↦
    ⟨(Measure.restrict_apply_univ _).trans_lt (lt_top_iff_ne_top.mpr (hf i))⟩
  have hj : ∀ i, IsFiniteMeasure (b i) := fun i ↦ (hw.residual r n μ).finite _ _
  have hx (i : Fin d → Fin n) : subCube r n i ⊆ closedBox 0 r :=
    (subCube_subset_box hr hn i).trans (box_subset_closedBox _ _)
  have hc := transportCost_finset_sum_le (μ := a) (ν := b) (isCompact_closedBox 0 r) hp
    (fun i ↦ (ae_restrict_mem (subCube_measurable r n i)).mono fun _ h ↦ hx i h)
    (fun i ↦ (ae_boxDensity _ _ _).mono fun _ h ↦ hx i h) hm
  change _ = boxDensity 0 r f Set.univ ∧
    transportCost p euclid (μ.restrict (box 0 r)) (boxDensity 0 r f) / r^d ≤ _
  rw [ha,hb,Measure.finsetSum_apply,Measure.finsetSum_apply]
  refine ⟨Finset.sum_congr rfl fun i _ ↦ hm i,
    div_le_div_of_nonneg_right (hc.trans_eq ?_) (pow_nonneg hr.le _)⟩
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [weightedCost,hw.residual_target hr hn i (ht i) (hf i)]

theorem residual_ratio_sum (hw : UnitWeight w) (hr : 0 < r) (hn : 0 < n) (hp : 0 < p)
    (μ : Measure (Vec d)) :
    r^p * (∫ x in box 0 r, |residualDensity r n w μ x - w x|^p) / r^d ≤
      ratioError p r n w μ := by
  let a := fun i : Fin d → Fin n ↦ weightedRatio w (subCube r n i) μ
  have hi := (((hw.residual r n μ).sub hw.density.toBddTest).pow hp.le).integrableOn 0 r
  have ht := div_pos hr (Nat.cast_pos.mpr hn : 0 < (n : ℝ))
  have hh (i : Fin d → Fin n) :
      (∫ x in subCube r n i, |residualDensity r n w μ x - w x|^p) ≤
        (r / (n : ℝ))^d * |a i - 1|^p := by
    have hc : IntegrableOn (fun _ ↦ |a i - 1|^p) (subCube r n i) :=
      integrableOn_const (box_volume_finite _ _)
    refine (integral_mono_ae (hi.mono_set (subCube_subset_box hr hn i)) hc ?_).trans_eq ?_
    · filter_upwards [ae_restrict_mem (subCube_measurable r n i)] with x hx
      rw [residualDensity_on hr hn hx]
      change |a i * w x - w x| ^ p ≤ |a i - 1| ^ p
      rw [← sub_one_mul,abs_mul]
      exact Real.rpow_le_rpow (by positivity)
        (mul_le_of_le_one_right (abs_nonneg _) (hw.abs_le_one x)) hp.le
    · rw [setIntegral_const,subCube,box_real_volume _ ht.le,smul_eq_mul]
  rw [setIntegral_box_eq_sum_subCube hr hn hi]
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ hh i) (Real.rpow_nonneg hr.le _))
    (pow_nonneg hr.le d)).trans_eq ?_
  rw [← Finset.mul_sum,div_pow,ratioError]
  unfold a
  field_simp

theorem residual_match (hη : UnitWeight η) (hr : 0 < r) (hn : 0 < n) (hp : 0 < p)
    (ht : ∀ i : Fin d → Fin n, 0 < weightMass (unusedWeight η) (subCube r n i))
    (hf : ∀ i : Fin d → Fin n,
      μ.withDensity (fun x ↦ ENNReal.ofReal (unusedWeight η x)) (subCube r n i) ≠ ∞) :
    let w := unusedWeight η
    let m := μ.withDensity (fun x ↦ ENNReal.ofReal (w x))
    ResidualMatch p r η μ (residualCost p r n w m) (ratioError p r n w m) := by
  intro w m
  have hh := residual_grid_sum hη.unused hr hn hp ht hf
  exact ⟨residualDensity r n w m,hη.unused.residual r n m,hh.1,hh.2,
    residual_ratio_sum hη.unused hr hn hp m⟩

end
end SharpTorus
