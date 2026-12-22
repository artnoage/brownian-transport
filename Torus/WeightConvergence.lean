module

public import Torus.RoundedWeights
public import Torus.Compat

@[expose] public section

/-! Convergence of bounded mesh weights at all points off the frontier. -/

namespace SharpTorus
open Finset MeasureTheory ProbabilityTheory Filter OMA.S_arxiv_2307_10325
open scoped ENNReal NNReal Topology
noncomputable section

variable {d : ℕ} {r δ : ℝ} {S : Set (Vec d)} {w : Vec d → ℝ}

theorem BoxMesh.near_dist (D : BoxMesh d r δ) (i : Fin D.size)
    {x : Vec d} (hx : x ∈ D.cell i) : dist x (D.point i) ≤ δ := by
  rw [dist_eq_norm]
  exact (norm_le_euclideanNorm _).trans (D.near i x hx)

theorem tendsto_rounded_scalar {g : ℕ → ℝ} {a : ℝ} (hg : Tendsto g atTop (𝓝 a))
    (hn : ∀ᶠ n in atTop, 0 ≤ g n) :
    Tendsto (fun n ↦ meshSize n * (⌊((n : ℝ)+1) * g n⌋₊ : ℝ)) atTop (𝓝 a) := by
  have ht := hg.sub tendsto_meshSize
  rw [sub_zero] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' ht hg ?_ ?_
  · filter_upwards with n
    have h := mul_le_mul_of_nonneg_left (Nat.lt_floor_add_one (((n : ℝ)+1) * g n)).le
      (meshSize_pos n).le
    rw [mul_add,mul_one,← mul_assoc,show meshSize n * ((n : ℝ)+1) = 1 by
      unfold meshSize; field_simp,one_mul] at h
    exact sub_le_iff_le_add.mpr h
  · filter_upwards [hn] with n h
    refine (mul_le_mul_of_nonneg_left (Nat.floor_le (mul_nonneg (by positivity) h))
      (meshSize_pos n).le).trans_eq ?_
    unfold meshSize
    rw [one_div,inv_mul_cancel_left₀ (by positivity)]

def boxWeight (S : Set (Vec d)) (w : Vec d → ℝ) :=
  S.indicator (fun x ↦ ENNReal.ofReal (w x))

theorem tendsto_roundedWeight (D : ∀ n : ℕ, BoxMesh d r (meshSize n))
    (hS : S ⊆ box 0 r) (hc : Continuous w)
    (hw : ∀ x ∈ S, w x ∈ Set.Icc (0 : ℝ) 1) {x : Vec d} (hx : x ∉ frontier S) :
    Tendsto (fun n ↦ roundedWeight (D n) S w n x) atTop (𝓝 (boxWeight S w x)) := by
  by_cases h : x ∈ S
  · have hin : x ∈ interior S := by
      by_contra ht
      exact hx ⟨subset_closure h,ht⟩
    obtain ⟨ε,hε,he⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hin)
    have hmem (n : ℕ) : ∃ i, x ∈ (D n).cell i :=
      Set.mem_iUnion.mp ((D n).cover ▸ hS h)
    choose i hi using hmem
    have hs : ∀ᶠ n in atTop, (D n).cell (i n) ⊆ S := by
      filter_upwards [tendsto_meshSize.eventually (gt_mem_nhds (half_pos hε))] with n hn
      intro y hy
      apply he
      rw [Metric.mem_ball]
      have hxy := (D n).near_dist _ (hi n)
      rw [dist_comm] at hxy
      exact (dist_triangle _ _ _).trans_lt ((add_le_add ((D n).near_dist _ hy) hxy).trans_lt
        (by linarith))
    have ht : Tendsto (fun n ↦ (D n).point (i n)) atTop (𝓝 x) := by
      refine Metric.tendsto_nhds.mpr fun ε' hε' ↦ ?_
      filter_upwards [tendsto_meshSize.eventually (gt_mem_nhds hε')] with n hn
      rw [dist_comm]
      exact ((D n).near_dist _ (hi n)).trans_lt hn
    have hh := tendsto_rounded_scalar ((hc.tendsto x).comp ht)
      (hs.mono fun n hn ↦ (hw _ (hn ((D n).center _))).1)
    rw [boxWeight,Set.indicator_of_mem h]
    refine (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hh).congr' ?_
    filter_upwards [hs] with n hn
    exact (roundedWeight_value (D n) n w (hi n) hn).symm
  · rw [boxWeight,Set.indicator_of_notMem h]
    exact tendsto_const_nhds.congr (fun n ↦ (roundedWeight_outside (D n) n hw h).symm)

end
end SharpTorus
