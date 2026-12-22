module

public import Torus.FinitePower
public import Torus.Compat

@[expose] public section

/-! Scale a finite heat chain one gap at a time. The factor L² in
each test exactly compensates the time change. -/

namespace SharpTorus
open MeasureTheory ProbabilityTheory Filter OMA.S_arxiv_2307_10325
open scoped ENNReal NNReal
noncomputable section

variable {d : ℕ} {V : Vec d → ℝ≥0∞} {L : ℝ}

theorem heatMeasure_scale (L s : ℝ) :
    (heatMeasure d s.toNNReal).map (fun z ↦ L • z) = heatMeasure d (L^2*s).toNNReal := by
  have he := Measure.pi_map_pi (μ := fun _ : Fin d ↦ gaussianReal 0 s.toNNReal)
    (f := fun (_ : Fin d) (t : ℝ) ↦ L*t)
    (fun _ ↦ (measurable_const.mul measurable_id).aemeasurable)
  refine he.trans ?_
  unfold heatMeasure
  congr 1
  funext j
  rw [gaussianReal_map_const_mul, mul_zero, Real.toNNReal_mul (sq_nonneg L)]
  congr 2
  exact (Real.toNNReal_of_nonneg (sq_nonneg L)).symm

theorem heatOp_scaleTest (hv : Measurable V) (L s : ℝ) (x : Vec d) :
    heatOp s.toNNReal (scaleTest L V) x =
      ENNReal.ofReal (L^2) * heatOp (L^2*s).toNNReal V (L • x) := by
  have hm : Measurable (fun z ↦ V (L • x + z)) := hv.comp (measurable_const.add measurable_id)
  unfold heatOp scaleTest
  rw [← heatMeasure_scale, lintegral_map hm (measurable_const_smul L),
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  simp only [smul_add]

theorem lintegral_Icc_dilate {r : ℝ} (hr : 0 < r) (T : ℝ) {f : ℝ → ℝ≥0∞}
    (hf : Measurable f) :
    (∫⁻ s in Set.Icc (0 : ℝ) T, ENNReal.ofReal r * f (r*s)) =
      ∫⁻ s in Set.Icc (0 : ℝ) (r*T), f s := by
  let G := (Set.Icc (0 : ℝ) (r*T)).indicator f
  have hG : Measurable G := hf.indicator measurableSet_Icc
  have he : (∫⁻ s in Set.Icc (0 : ℝ) T, f (r*s)) = ∫⁻ s : ℝ, G (r • s) := by
    rw [← lintegral_indicator measurableSet_Icc]
    refine lintegral_congr fun s ↦ ?_
    have h : r • s ∈ Set.Icc (0 : ℝ) (r*T) ↔ s ∈ Set.Icc (0 : ℝ) T := by
      rw [smul_eq_mul,Set.mem_Icc,Set.mem_Icc,mul_le_mul_iff_right₀ hr,
        mul_nonneg_iff_of_pos_left hr]
    unfold G
    by_cases hs : s ∈ Set.Icc (0 : ℝ) T
    · rw [Set.indicator_of_mem hs, Set.indicator_of_mem (h.mpr hs), smul_eq_mul]
    · rw [Set.indicator_of_notMem hs, Set.indicator_of_notMem (mt h.mp hs)]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, he,
    ← lintegral_map hG (measurable_const_smul r),
    Measure.map_addHaar_smul volume hr.ne', lintegral_smul_measure, smul_eq_mul,
    Module.finrank_self, pow_one, abs_of_pos (inv_pos.mpr hr), ENNReal.ofReal_inv_of_pos hr,
    ENNReal.mul_inv_cancel_left (ENNReal.ofReal_pos.mpr hr).ne' ENNReal.ofReal_ne_top]
  exact lintegral_indicator measurableSet_Icc f

theorem timeTail_scale (hl : 0 < L) (hv : Measurable V) (k : ℕ) (T : ℝ) (x : Vec d) :
    timeTail (scaleTest L V) k T x = timeTail V k (L^2*T) (L • x) := by
  induction k generalizing T x with
  | zero => rfl
  | succ k ih =>
    let G (s : ℝ) (y : Vec d) := V y * timeTail V k (L^2*T-s) y
    have hg : Measurable (Function.uncurry G) :=
      (hv.comp measurable_snd).mul ((measurable_timeTail hv k).comp
        ((measurable_const.sub measurable_fst).prodMk measurable_snd))
    have hm : Measurable (fun s : ℝ ↦ heatOp s.toNNReal (G s) (L • x)) :=
      measurable_heatOp_family (t := id) measurable_id measurable_const hg
    rw [timeTail, timeTail, ← lintegral_Icc_dilate (sq_pos_of_pos hl) T hm]
    refine setLIntegral_congr_fun measurableSet_Icc fun s _ ↦ ?_
    have hg' : Measurable (G (L^2*s)) := hg.comp measurable_prodMk_left
    rw [← heatOp_scaleTest hg']
    congr 1
    funext y
    simp only [G,scaleTest,ih,mul_sub,mul_assoc]

end
end SharpTorus
