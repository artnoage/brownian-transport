module

public import Torus.MixError
public import Mathlib.Analysis.Normed.Group.Int
public import Torus.Compat

@[expose] public section

/-! Far apart cell observations decorrelate. The first observable may
be unbounded as long as it is integrable. -/

namespace SharpTorus
open MeasureTheory ProbabilityTheory Filter OMA.S_arxiv_2307_10325
open scoped ENNReal Topology BoundedContinuousFunction
noncomputable section

variable {d : ℕ} {R : ProbabilityMeasure (CellSpace d)}

theorem tendsto_embedCell : Tendsto (embedCell (d := d)) cofinite (cocompact (Vec d)) := by
  refine tendsto_cocompact_of_tendsto_dist_comp_atTop 0 ?_
  rw [← cocompact_eq_cofinite (Grid d)]
  refine tendsto_atTop_mono (f := fun i : Grid d ↦ ‖i‖) ?_ tendsto_norm_cocompact_atTop
  intro i
  rw [dist_zero_right,pi_norm_le_iff_of_nonneg (norm_nonneg _)]
  intro j
  rw [← Int.norm_cast_real]
  exact norm_le_pi_norm (embedCell i) j

def CellMixing (R : ProbabilityMeasure (CellSpace d)) : Prop :=
  ∀ (f g : CellSpace d → ℝ), Integrable f (R : Measure (CellSpace d)) →
    Integrable g (R : Measure (CellSpace d)) → ∀ B : ℝ, 0 ≤ B → (∀ e, |g e| ≤ B) →
    Tendsto (fun j ↦ ∫ e, f e * g (cellShift j e) ∂(R : Measure (CellSpace d))) cofinite
      (𝓝 ((∫ e, f e ∂(R : Measure (CellSpace d))) * ∫ e, g e ∂(R : Measure (CellSpace d))))

theorem cell_shift_error (u : CommonField R)
    {g k : CellSpace d → ℝ} (hg : Integrable g (R : Measure (CellSpace d)))
    (hk : Integrable k (R : Measure (CellSpace d))) (j : Grid d) :
    (∫ e, |g (cellShift j e) - k (cellShift j e)| ∂(R : Measure (CellSpace d))) =
      ∫ e, |g e - k e| ∂(R : Measure (CellSpace d)) := by
  have hm := u.properties.invariant j
  have ht : AEStronglyMeasurable (fun e ↦ |g e - k e|)
      ((R : Measure (CellSpace d)).map (cellShift j)) := by
    rw [hm.map_eq]
    exact (hg.sub hk).abs.aestronglyMeasurable
  rw [← integral_map hm.measurable.aemeasurable ht,hm.map_eq]

theorem CommonField.cell_mixing_of_split (u : CommonField R) (hd : 3 ≤ d) (hs : GreenSplit d) :
    CellMixing R := by
  intro f g hf hg B hB hb
  let μ := (R : Measure (CellSpace d))
  have : (cofinite : Filter (Grid d)).IsCountablyGenerated := by
    rw [← cocompact_eq_cofinite (Grid d),← comap_dist_left_atTop_eq_cocompact (0 : Grid d)]
    infer_instance
  refine tendsto_iff_seq_tendsto.mpr ?_
  intro j hj
  refine Metric.tendsto_nhds.mpr ?_
  intro ε hε
  obtain ⟨m,a,G,H,h1,hH⟩ := cell_mean_approx hf (show 0 < (ε/6)/(B+1) by positivity)
  obtain ⟨n,a',G',K,h2,hK⟩ := cell_mean_approx hg (show 0 < (ε/6)/(‖H‖+1) by positivity)
  have he : (∫ e, |f e - H e| ∂μ) * B + ‖H‖ * (∫ e, |g e - K e| ∂μ) ≤ ε/6+ε/6 := by
    refine add_le_add ?_ ?_
    · exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one)
        (integral_nonneg (fun _ ↦ abs_nonneg _))).trans ((le_div_iff₀ (by positivity)).mp h1)
    · rw [mul_comm]
      exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one)
        (integral_nonneg (fun _ ↦ abs_nonneg _))).trans ((le_div_iff₀ (by positivity)).mp h2)
  have ha (e) : |H e| ≤ ‖H‖ := by simpa only [Real.norm_eq_abs] using H.norm_coe_le_norm e
  have hm := (pair_mean_error hf hg (H.integrable (μ := μ)) (K.integrable (μ := μ))
    (norm_nonneg _) hB hb ha).trans he
  have ht := u.finite_mix hd hs hH hK j (tendsto_embedCell.comp hj)
  filter_upwards [Metric.tendsto_nhds.mp ht (ε/3) (by positivity)] with t h
  have hi := u.properties.invariant (j t)
  have hx := pair_integral_error hf (hi.integrable_comp_of_integrable hg) (H.integrable (μ := μ))
    (hi.integrable_comp_of_integrable (K.integrable (μ := μ))) (fun e ↦ hb (cellShift (j t) e)) ha
  simp only [Function.comp_apply,cell_shift_error u hg (K.integrable (μ := μ))] at hx
  have hy := hx.trans he
  rw [← Real.dist_eq] at hy hm
  simp only [Function.comp_apply]
  rw [dist_comm] at hm
  have h2 := (dist_triangle _ _ _).trans_lt (add_lt_add_of_lt_of_le h hm)
  exact (dist_triangle _ _ _).trans_lt ((add_lt_add_of_le_of_lt hy h2).trans_le (by linarith))

end
end SharpTorus
