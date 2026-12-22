module

public import Torus.AverageCorrection
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Torus.Compat

@[expose] public section

/-! Explicit smooth interior cutoffs with height and clearance controlled by δ. -/

namespace SharpTorus
open MeasureTheory ProbabilityTheory Filter OMA.S_arxiv_2307_10325
open scoped ENNReal NNReal Topology ContDiff
noncomputable section

variable {d : ℕ} {δ r : ℝ}

def faceFactor (δ t : ℝ) :=
  Real.smoothTransition ((t-δ)/δ) * Real.smoothTransition ((1-δ-t)/δ)

def innerCutoff (d : ℕ) (δ : ℝ) (x : Vec d) :=
  (1-δ) * ∏ i : Fin d, faceFactor δ (x i)

def scaleCutoff (η : Vec d → ℝ) (r : ℝ) (x : Vec d) := η (r⁻¹ • x)

theorem faceFactor_nonneg (δ t : ℝ) : 0 ≤ faceFactor δ t :=
  mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)

theorem faceFactor_le (δ t : ℝ) : faceFactor δ t ≤ 1 :=
  (mul_le_of_le_one_right (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _)).trans
    (Real.smoothTransition.le_one _)

theorem innerCutoff_smooth (d : ℕ) (δ : ℝ) : ContDiff ℝ ∞ (innerCutoff d δ) := by
  refine contDiff_const.mul (contDiff_prod (f := fun i (x : Vec d) ↦ faceFactor δ (x i)) fun i _ ↦ ?_)
  have ha : ContDiff ℝ ∞ (fun x : Vec d ↦ x i) := contDiff_apply ℝ (fun _ : Fin d ↦ ℝ) i
  exact (Real.smoothTransition.contDiff.comp ((ha.sub contDiff_const).div_const δ)).mul
    (Real.smoothTransition.contDiff.comp ((contDiff_const.sub ha).div_const δ))

theorem innerCutoff_bounds (_hδ : 0 < δ) (hu : δ < 1) (x : Vec d) :
    0 ≤ innerCutoff d δ x ∧ innerCutoff d δ x ≤ 1-δ := by
  have hh : 0 ≤ 1-δ := sub_nonneg.mpr hu.le
  exact ⟨mul_nonneg hh (Finset.prod_nonneg fun _ _ ↦ faceFactor_nonneg _ _),
    mul_le_of_le_one_right hh (Finset.prod_le_one₀ (fun _ _ ↦ faceFactor_nonneg _ _)
      (fun _ _ ↦ faceFactor_le _ _))⟩

theorem innerCutoff_mem (hδ : 0 < δ) {x : Vec d} (hx : innerCutoff d δ x ≠ 0)
    (i : Fin d) : δ < x i ∧ x i < 1-δ := by
  have hi : faceFactor δ (x i) ≠ 0 := by
    intro he
    exact hx (by rw [innerCutoff,Finset.prod_eq_zero (Finset.mem_univ i) he,mul_zero])
  unfold faceFactor at hi
  constructor
  · by_contra! h
    exact hi (by rw [Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) hδ.le),zero_mul])
  · by_contra! h
    exact hi (by rw [Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) hδ.le),mul_zero])

theorem innerCutoff_compact (d : ℕ) (hδ : 0 < δ) : HasCompactSupport (innerCutoff d δ) := by
  apply HasCompactSupport.intro (isCompact_closedBox (0 : Vec d) 1)
  intro x hx
  by_contra he
  apply hx
  refine mem_closedBox.mpr fun i ↦ ?_
  have hi := innerCutoff_mem hδ he i
  simp only [Pi.zero_apply,zero_add]
  constructor <;> linarith

theorem scaledCutoff_unit (d : ℕ) (r : ℝ) (hδ : 0 < δ) (hu : δ < 1) :
    UnitWeight (scaleCutoff (innerCutoff d δ) r) := by
  refine ⟨(innerCutoff_smooth d δ).continuous.measurable.comp
    (show Measurable (fun x : Vec d ↦ r⁻¹ • x) by fun_prop),fun x ↦ (innerCutoff_bounds hδ hu (r⁻¹ • x)).1,fun x ↦ ?_⟩
  exact (innerCutoff_bounds hδ hu _).2.trans (sub_le_self _ hδ.le)

theorem scaledCutoff_mem (hr : 0 < r) (hδ : 0 < δ) {x : Vec d}
    (hx : scaleCutoff (innerCutoff d δ) r x ≠ 0) (i : Fin d) :
    δ*r < x i ∧ x i < r-δ*r := by
  have hi := innerCutoff_mem (x := r⁻¹ • x) hδ hx i
  simp only [Pi.smul_apply,smul_eq_mul,← div_eq_inv_mul] at hi
  exact ⟨(lt_div_iff₀ hr).mp hi.1,by linarith [(div_lt_iff₀ hr).mp hi.2]⟩

theorem scaledCutoff_interior (d : ℕ) (hr : 0 < r) (hδ : 0 < δ) (hu : δ < 1) :
    InteriorWeight r δ (scaleCutoff (innerCutoff d δ) r) := by
  refine ⟨scaledCutoff_unit d r hδ hu,?_,?_⟩
  · intro x hx
    by_contra he
    apply hx
    refine mem_box.mpr fun i ↦ ?_
    have hi := scaledCutoff_mem hr hδ he i
    simp only [Pi.zero_apply,zero_add]
    constructor <;> linarith [mul_pos hδ hr]
  · intro y hy x hx
    by_contra! he
    apply hx
    refine mem_box.mpr fun i ↦ ?_
    have hi := scaledCutoff_mem hr hδ hy i
    have hh := abs_lt.mp ((coordinate_bound (x-y) i).trans_lt he)
    simp only [Pi.zero_apply,zero_add,Pi.sub_apply] at hh ⊢
    constructor <;> linarith

end
end SharpTorus
