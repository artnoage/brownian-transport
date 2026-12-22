module

public import Torus.OccupationPower
public import Torus.Compat

@[expose] public section

/-! Free heat chains with a time budget. Measurability in the remaining
time is needed each time a new observation is appended. -/

namespace SharpTorus
open MeasureTheory ProbabilityTheory Filter OMA.S_arxiv_2307_10325
open scoped ENNReal NNReal Topology
noncomputable section

variable {d : ℕ} {V : Vec d → ℝ≥0∞}

def timeTail (V : Vec d → ℝ≥0∞) : ℕ → ℝ → Vec d → ℝ≥0∞
  | 0, _, _ => 1
  | k+1, A, x => ∫⁻ s in Set.Icc (0 : ℝ) A,
      heatOp s.toNNReal (fun y ↦ V y * timeTail V k (A-s) y) x

theorem heatOp_ite_real (t : ℝ) (hv : Measurable V) (x : Vec d) :
    heatOp t.toNNReal V x =
      if 0 < t then ∫⁻ y, V y * heatKernelENNReal d t.toNNReal (y-x) else V x := by
  by_cases hz : 0 < t
  · rw [if_pos hz]
    exact heatOp_eq_lintegral_kernel (Real.toNNReal_pos.mpr hz).ne' hv x
  · rw [if_neg hz, Real.toNNReal_eq_zero.mpr (not_lt.mp hz), heatOp_zero hv x]

theorem measurable_heatKernel_family {Z : Type} [MeasurableSpace Z]
    {t : Z → ℝ} {x : Z → Vec d} {g : Z → Vec d → ℝ≥0∞}
    {K : ℝ × Vec d → ℝ≥0∞} (hK : Measurable K)
    (ht : Measurable t) (hx : Measurable x) (hg : Measurable (Function.uncurry g)) :
    Measurable (fun z ↦ ∫⁻ y, g z y * K (t z,y-x z)) := by
  have hz : Measurable (fun p : Z × Vec d ↦ (t p.1,p.2 - x p.1)) :=
    (ht.comp measurable_fst).prodMk (measurable_snd.sub (hx.comp measurable_fst))
  have hk : Measurable (fun p : Z × Vec d ↦
      g p.1 p.2 * K (t p.1,p.2 - x p.1)) := hg.mul (hK.comp hz)
  exact hk.lintegral_prod_right'

theorem measurable_heatOp_family {Z : Type} [MeasurableSpace Z]
    {t : Z → ℝ} {x : Z → Vec d} {g : Z → Vec d → ℝ≥0∞}
    (ht : Measurable t) (hx : Measurable x) (hg : Measurable (Function.uncurry g)) :
    Measurable (fun z ↦ heatOp (t z).toNNReal (g z) (x z)) := by
  have hm (z : Z) : Measurable (g z) := hg.comp (measurable_const (a := z) |>.prodMk measurable_id)
  have he (z : Z) := heatOp_ite_real (t z) (hm z) (x z)
  rw [funext he]
  exact Measurable.ite (ht measurableSet_Ioi) (measurable_heatKernel_family (heatDensity_measurable (d := d)) ht hx hg)
    (hg.comp (measurable_id.prodMk hx))

theorem measurable_timeTail (hv : Measurable V) (k : ℕ) :
    Measurable (Function.uncurry (timeTail V k)) := by
  induction k with
  | zero => exact measurable_const
  | succ k ih =>
    let Z := (ℝ × Vec d) × ℝ
    let B : Set Z := {z | z.2 ∈ Set.Icc 0 z.1.1}
    have hb : MeasurableSet B := (measurableSet_le measurable_const measurable_snd).inter
      (measurableSet_le measurable_snd (measurable_fst.comp measurable_fst))
    let g (z : Z) (y : Vec d) := V y * timeTail V k (z.1.1-z.2) y
    have hg : Measurable (Function.uncurry g) :=
      (hv.comp measurable_snd).mul (ih.comp
        ((((measurable_fst.comp measurable_fst).comp measurable_fst).sub
          (measurable_snd.comp measurable_fst)).prodMk measurable_snd))
    let f (z : Z) := heatOp z.2.toNNReal (g z) z.1.2
    have hf : Measurable f := measurable_heatOp_family measurable_snd
      (measurable_snd.comp measurable_fst) hg
    have he : Function.uncurry (timeTail V (k+1)) =
        fun u : ℝ × Vec d ↦ ∫⁻ s : ℝ, B.indicator f (u,s) := by
      funext u
      change timeTail V (k+1) u.1 u.2 = _
      rw [timeTail, ← lintegral_indicator measurableSet_Icc]
      refine lintegral_congr fun s ↦ ?_
      by_cases hs : s ∈ Set.Icc (0 : ℝ) u.1
      · rw [Set.indicator_of_mem hs, Set.indicator_of_mem (show (u,s) ∈ B from hs)]
      · rw [Set.indicator_of_notMem hs, Set.indicator_of_notMem (show (u,s) ∉ B from hs)]
    rw [he]
    exact (hf.indicator hb).lintegral_prod_right'

theorem measurable_timeTail_at (hv : Measurable V) (k : ℕ) (A : ℝ) :
    Measurable (timeTail V k A) := (measurable_timeTail hv k).comp measurable_prodMk_left

end
end SharpTorus
