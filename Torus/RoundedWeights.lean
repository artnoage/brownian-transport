module

public import Torus.MeshWeights
public import Torus.GreenSeparation
public import Mathlib.MeasureTheory.Order.UpperLower
public import Torus.Compat

@[expose] public section

/-! Approximate a continuous weight on a fixed subbox from a mesh
of the enclosing box, losing no control of support. -/

namespace SharpTorus
open Finset MeasureTheory ProbabilityTheory Filter OMA.S_arxiv_2307_10325
open scoped ENNReal NNReal Topology
noncomputable section

variable {d n : ℕ} {r δ : ℝ} {S : Set (Vec d)} {w : Vec d → ℝ}

theorem box_frontier_zero (a : Vec d) (s : ℝ) : volume (frontier (box a s)) = 0 := by
  have h : (box a s).OrdConnected := by unfold box; infer_instance
  exact h.null_frontier

def meshSize (n : ℕ) := (1 : ℝ) / ((n : ℝ)+1)

theorem meshSize_pos (n : ℕ) : 0 < meshSize n := by unfold meshSize; positivity

theorem tendsto_meshSize : Tendsto meshSize atTop (𝓝 0) := by
  exact tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)

open Classical in
def meshIndex (D : BoxMesh d r δ) (S : Set (Vec d)) (w : Vec d → ℝ)
    (n : ℕ) (i : Fin D.size) : ℕ :=
  if D.cell i ⊆ S then ⌊((n : ℝ)+1) * w (D.point i)⌋₊ else 0

def roundedWeight (D : BoxMesh d r δ) (S : Set (Vec d)) (w : Vec d → ℝ) (n : ℕ) :=
  meshWeight D (meshIndex D S w n) (ENNReal.ofReal (meshSize n))

theorem meshWeight_at (D : BoxMesh d r δ) (c : Fin D.size → ℕ) (b : ℝ≥0∞)
    {i : Fin D.size} {x : Vec d} (hx : x ∈ D.cell i) : meshWeight D c b x = b * c i := by
  unfold meshWeight testSum massTests
  rw [sum_eq_single_of_mem i (mem_univ i),Set.indicator_of_mem hx,Pi.one_apply,mul_one]
  intro j _ hj
  rw [Set.indicator_of_notMem (Set.disjoint_left.mp (D.disj hj.symm) hx),mul_zero]

theorem meshWeight_outside (D : BoxMesh d r δ) (c : Fin D.size → ℕ) (b : ℝ≥0∞)
    {x : Vec d} (hx : x ∉ box 0 r) : meshWeight D c b x = 0 := by
  unfold meshWeight testSum massTests
  rw [sum_eq_zero,mul_zero]
  intro i _
  rw [Set.indicator_of_notMem (show x ∉ D.cell i from fun h ↦ hx (D.subset i h)),mul_zero]

theorem roundedWeight_value (D : BoxMesh d r δ) (n : ℕ) (w : Vec d → ℝ)
    {i : Fin D.size} {x : Vec d} (hx : x ∈ D.cell i) (hi : D.cell i ⊆ S) :
    roundedWeight D S w n x = ENNReal.ofReal
      (meshSize n * (⌊((n : ℝ)+1) * w (D.point i)⌋₊ : ℝ)) := by
  rw [roundedWeight,meshWeight_at _ _ _ hx,meshIndex,if_pos hi,
    ENNReal.ofReal_mul (meshSize_pos n).le,ENNReal.ofReal_natCast]

theorem roundedWeight_le (D : BoxMesh d r δ) (n : ℕ)
    (hw : ∀ x ∈ S, w x ∈ Set.Icc (0 : ℝ) 1) (x : Vec d) :
    roundedWeight D S w n x ≤ S.indicator 1 x := by
  by_cases hx : x ∈ box 0 r
  · rw [D.cover] at hx
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hx
    by_cases h : D.cell i ⊆ S
    · rw [roundedWeight_value D n w hi h,Set.indicator_of_mem (h hi),Pi.one_apply]
      have hv := hw _ (h (D.center i))
      apply ENNReal.ofReal_le_one.mpr
      refine (mul_le_mul_of_nonneg_left (Nat.floor_le
        (mul_nonneg (by positivity) hv.1)) (meshSize_pos n).le).trans ?_
      unfold meshSize
      rw [one_div,inv_mul_cancel_left₀ (by positivity)]
      exact hv.2
    · rw [roundedWeight,meshWeight_at _ _ _ hi,meshIndex,if_neg h,Nat.cast_zero,mul_zero]
      exact zero_le
  · rw [roundedWeight,meshWeight_outside _ _ _ hx]
    exact zero_le

theorem roundedWeight_outside (D : BoxMesh d r δ) (n : ℕ)
    (hw : ∀ x ∈ S, w x ∈ Set.Icc (0 : ℝ) 1) {x : Vec d} (hx : x ∉ S) :
    roundedWeight D S w n x = 0 :=
  nonpos_iff_eq_zero.mp ((roundedWeight_le D n hw x).trans_eq (Set.indicator_of_notMem hx _))

end
end SharpTorus
