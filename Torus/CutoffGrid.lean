module

public import Torus.CutoffMass
public import Torus.Compat

@[expose] public section

/-! A choice of the residual grid independent of the side of the cube. -/

namespace SharpTorus
open MeasureTheory ProbabilityTheory Filter OMA.S_arxiv_2307_10325
open scoped ENNReal NNReal Topology ContDiff
noncomputable section

variable {d n : ℕ} {δ r L : ℝ} {η w : Vec d → ℝ}

theorem cutoff_scale_lipschitz (hδ : 0 < δ) (d : ℕ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ r : ℝ, 0 < r → ∀ y x,
      r * |scaleCutoff (innerCutoff d δ) r y - scaleCutoff (innerCutoff d δ) r x| ≤
        L * euclideanNorm (x-y) := by
  obtain ⟨K,hK⟩ := ContDiff.lipschitzWith_of_hasCompactSupport
    (innerCutoff_compact d hδ) (innerCutoff_smooth d δ) (by simp)
  refine ⟨K,K.coe_nonneg,fun r hr y x ↦ ?_⟩
  have he := hK.norm_sub_le (r⁻¹ • x) (r⁻¹ • y)
  rw [Real.norm_eq_abs,abs_sub_comm,← smul_sub,norm_smul,Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hr)] at he
  refine (mul_le_mul_of_nonneg_left he hr.le).trans ?_
  rw [mul_left_comm,← mul_assoc r,mul_inv_cancel₀ hr.ne',one_mul]
  exact mul_le_mul_of_nonneg_left (norm_le_euclideanNorm _) K.coe_nonneg

theorem comparable_of_lipschitz (hr : 0 < r) (hn : 0 < n) (hL : 0 ≤ L)
    (hδ : 0 < δ) (hw : ∀ x, δ ≤ w x)
    (hl : ∀ y x, r * |w y - w x| ≤ L * euclideanNorm (x-y))
    (hsize : 3 * L * Real.sqrt d / δ < (n : ℝ)) :
    ComparableGrid r n w := by
  intro i
  let c := subCubeCorner r n i
  have ht := div_pos hr (Nat.cast_pos.mpr hn : 0 < (n : ℝ))
  have hmid : c ∈ subCube r n i :=
    mem_box.mpr fun _ ↦ ⟨le_rfl,lt_add_of_pos_right _ ht⟩
  have ha (x) (hx : x ∈ subCube r n i) : |w x - w c| ≤ δ/3 := by
    have hh := (hl x c).trans (mul_le_mul_of_nonneg_left
      (box_diameter c ht.le c hmid x hx) hL)
    have hc : L * Real.sqrt d / n ≤ δ/3 := by
      rw [div_le_iff₀ (Nat.cast_pos.mpr hn : 0 < (n : ℝ))]
      linarith [(div_lt_iff₀ hδ).mp hsize]
    apply le_of_mul_le_mul_left _ hr
    refine hh.trans (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hc hr.le))
    ring
  refine ⟨2 * w c / 3,by linarith [hw c],?_,?_⟩
  · intro x hx
    linarith [(abs_le.mp (ha x hx)).1,hw c]
  · intro x hx
    linarith [(abs_le.mp (ha x hx)).2,hw c]

theorem cutoff_grid (hδ : 0 < δ) (hu : δ < 1) (d : ℕ) :
    ∃ (L : ℝ) (n : ℕ), 0 ≤ L ∧ 0 < n ∧ ∀ r : ℝ, 0 < r →
      let f := scaleCutoff (innerCutoff d δ) r
      (∀ y x, r * |f y - f x| ≤ L * euclideanNorm (x-y)) ∧
      Continuous (unusedWeight f) ∧ ComparableGrid r n (unusedWeight f) := by
  obtain ⟨L,hL,hl⟩ := cutoff_scale_lipschitz hδ d
  obtain ⟨n,hn⟩ := exists_nat_gt (3 * L * Real.sqrt d / δ)
  have hn' : 0 < n := Nat.cast_pos.mp (lt_of_le_of_lt (by positivity) hn)
  refine ⟨L,n,hL,hn',?_⟩
  intro r hr f
  refine ⟨hl r hr,continuous_const.sub ((innerCutoff_smooth d δ).continuous.comp
    (show Continuous (fun x : Vec d ↦ r⁻¹ • x) by fun_prop)),
    comparable_of_lipschitz hr hn' hL hδ ?_ ?_ hn⟩
  · intro x
    change δ ≤ 1 - innerCutoff d δ (r⁻¹ • x)
    linarith [(innerCutoff_bounds hδ hu (r⁻¹ • x)).2]
  · intro y x
    have he : unusedWeight f y - unusedWeight f x = -(f y - f x) := by unfold unusedWeight; ring
    rw [he,abs_neg]
    exact hl r hr y x

end
end SharpTorus
