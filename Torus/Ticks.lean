module

public import Torus.SampleEdges
public import Torus.Compat

@[expose] public section

/-! A deterministic time grid. Its expected squared displacement estimate uses
only the one-dimensional increments of the given Brownian motion. -/

namespace SharpTorus
open MeasureTheory ProbabilityTheory Filter OMA.S_arxiv_2307_10325
open scoped ENNReal NNReal
noncomputable section

def tick (δ t : ℝ) : ℝ := (⌊t / δ⌋₊ : ℝ) * δ

theorem tick_measurable (δ : ℝ) : Measurable (tick δ) := by
  unfold tick
  fun_prop

theorem tick_properties {δ t : ℝ} (hδ : 0 < δ) (ht : 0 ≤ t) :
    0 ≤ tick δ t ∧ tick δ t ≤ t ∧ t - tick δ t ≤ δ := by
  unfold tick
  have ha := Nat.floor_le (div_nonneg ht hδ.le)
  have hb := Nat.lt_floor_add_one (t / δ)
  exact ⟨by positivity, (le_div_iff₀ hδ).mp ha, by linarith [(div_lt_iff₀ hδ).mp hb]⟩

theorem gaussian_square (v : ℝ≥0) :
    (∫⁻ x, ENNReal.ofReal (x ^ 2) ∂gaussianReal 0 v) = ENNReal.ofReal (v : ℝ) := by
  have hv := variance_fun_id_gaussianReal (μ := 0) (v := v)
  rw [variance_eq_integral measurable_id'.aemeasurable, integral_id_gaussianReal] at hv
  simp only [sub_zero] at hv
  have hi : Integrable (fun x : ℝ ↦ x ^ 2) (gaussianReal 0 v) :=
    (memLp_id_gaussianReal' 2 (by simp)).integrable_sq
  rw [← ofReal_integral_eq_lintegral_ofReal hi (.of_forall sq_nonneg), hv]

variable {d : ℕ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  {W : Motion d Ω} {Y : ℕ → Ω → Vec d} {μ : Measure (Vec d)}

theorem increment_square (hS : BrownianSample P W Y μ) (i : ℕ) {s t : ℝ}
    (hs : 0 ≤ s) (hst : s ≤ t) :
    (∫⁻ ω, ENNReal.ofReal (euclideanNorm (path W Y i ω t - path W Y i ω s) ^ 2) ∂P) =
      ENNReal.ofReal ((d : ℝ) * (t - s)) := by
  let X (j : Fin d) (ω : Ω) := W i j t.toNNReal ω - W i j s.toNNReal ω
  have he (ω : Ω) : euclideanNorm (path W Y i ω t - path W Y i ω s) ^ 2 =
      ∑ j : Fin d, X j ω ^ 2 := by
    unfold euclideanNorm
    rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    simp only [X, path, Pi.sub_apply, add_sub_add_left_eq_sub]
  have hX (j : Fin d) : AEMeasurable (X j) P :=
    (brownianSample_aemeasurable_W_eval hS i j _).sub
      (brownianSample_aemeasurable_W_eval hS i j _)
  have hev (j : Fin d) : (∫⁻ ω, ENNReal.ofReal (X j ω ^ 2) ∂P) = ENNReal.ofReal (t-s) := by
    have hl := (hS.1 i j).toIsPreBrownianReal.hasLaw_sub t.toNNReal s.toNNReal
    have hmap : P.map (X j) = _ := hl.map_eq
    have hm : Measurable (fun x : ℝ ↦ ENNReal.ofReal (x ^ 2)) := by fun_prop
    rw [← lintegral_map' hm.aemeasurable (hX j), hmap, gaussian_square, coe_nnDist]
    change ENNReal.ofReal (dist (t.toNNReal : ℝ) (s.toNNReal : ℝ)) = _
    rw [Real.coe_toNNReal _ (hs.trans hst), Real.coe_toNNReal _ hs,
      Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hst)]
  simp_rw [he, ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ sq_nonneg _)]
  rw [lintegral_finsetSum' _ (fun j _ ↦ ((hX j).pow_const 2).ennreal_ofReal)]
  simp only [hev, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]

end
end SharpTorus
