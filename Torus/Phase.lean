module

public import Torus.Plan
public import Torus.StationaryMass
public import Torus.Compat

@[expose] public section

/-! Averaging the grid over a uniform phase gives a stationary mean on all of space. -/

namespace SharpTorus
open MeasureTheory ProbabilityTheory OMA.S_arxiv_2307_10325
open scoped ENNReal
noncomputable section

variable {E K : Type*} [MeasurableSpace E] [MeasurableSpace K] {d : ℕ}
  {a : K → Vec d} {P : Measure E} {τ : Grid d → E → E}
  {κ : Kernel E (K × Grid d × K)} [IsMarkovKernel κ]
  {F : Vec d × Vec d → ℝ≥0∞}

theorem measurable_pair_joint (ha : Measurable a) (i : Grid d) :
    Measurable (fun x : Vec d × K × Grid d × K ↦ pairAt a x.1 i x.2) := by
  have he : Measurable (embedCell (d := d)) := measurable_of_countable _
  unfold pairAt site
  fun_prop

theorem measurable_row_integral (ha : Measurable a) (hτ : ∀ i, Measurable (τ i))
    (hF : Measurable F) (i : Grid d) :
    Measurable (fun w : E × Vec d ↦ ∫⁻ m, F (pairAt a w.2 i m) ∂κ (τ i w.1)) := by
  let η : Kernel (E × Vec d) (K × Grid d × K) := κ.comap (fun w : E × Vec d ↦ τ i w.1) ((hτ i).comp measurable_fst)
  have hh : Measurable (fun x : (E × Vec d) × K × Grid d × K ↦ (x.1.2, x.2)) :=
    measurable_fst.snd.prodMk measurable_snd
  have h := (hF.comp (measurable_pair_joint ha i)).comp hh
  exact h.lintegral_kernel_prod_right' (κ := η)

theorem measurable_glued (ha : Measurable a) (hτ : ∀ i, Measurable (τ i)) :
    Measurable (glued a τ κ) := by
  refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
  unfold glued
  simp_rw [Measure.sum_apply _ hs]
  apply Measurable.tsum
  intro i
  have h := measurable_row_integral (κ := κ) ha hτ
    ((measurable_const (a := (1 : ℝ≥0∞))).indicator hs) i
  simp_rw [← lintegral_map (measurable_const.indicator hs) (measurable_pairAt ha _ i),
    lintegral_indicator_const hs, one_mul] at h
  exact h

variable [IsProbabilityMeasure P]

theorem average_row (ha : Measurable a) (hτ : ∀ i, MeasurePreserving (τ i) P P)
    (hF : Measurable F) (i : Grid d) :
    (∫⁻ w, ∫⁻ m, F (pairAt a w.2 i m) ∂κ (τ i w.1) ∂P.prod (phase d)) =
      ∫⁻ x, ∫⁻ t, F (pairAt a t i x.2) ∂phase d ∂(P ⊗ₘ κ) := by
  have h := measurable_row_integral (κ := κ) ha (fun i ↦ (hτ i).measurable) hF i
  rw [lintegral_prod_symm _ h.aemeasurable, lintegral_lintegral_swap (μ := P ⊗ₘ κ)]
  · refine lintegral_congr fun t ↦ ?_
    have hf : Measurable (fun m ↦ F (pairAt a t i m)) := hF.comp (measurable_pairAt ha t i)
    have hh : Measurable (fun x : E × K × Grid d × K ↦ F (pairAt a t i x.2)) :=
      hf.comp measurable_snd
    rw [Measure.lintegral_compProd hh]
    exact (hτ i).lintegral_comp (hf.lintegral_kernel (κ := κ))
  · exact (hF.comp (measurable_pair_joint ha i)).comp (measurable_snd.prodMk measurable_fst.snd)
      |>.aemeasurable

omit [MeasurableSpace K] in
theorem average_mark (m : K × Grid d × K) (hF : Measurable F) :
    (∑' i : Grid d, ∫⁻ t, F (pairAt a t i m) ∂phase d) =
      ∫⁻ x, F (x, x + jump a m) := by
  let v := embedCell m.2.1 + a m.2.2
  let g (x : Vec d) := F (x, x + jump a m)
  have hg : Measurable g := hF.comp (measurable_id.prodMk (measurable_id.add_const _))
  have he (i : Grid d) (t : Vec d) :
      F (pairAt a t i m) = g (v + (embedCell i + t)) := by
    unfold g
    congr 1
    unfold pairAt site jump v
    rw [embedCell_add]
    exact Prod.ext (by dsimp; abel) (by dsimp; abel)
  simp_rw [he]
  refine (grid_integral (fun x ↦ g (v + x)) (hg.comp (measurable_const.add measurable_id))).trans ?_
  exact (measurePreserving_add_left volume v).lintegral_comp hg

def jumpLaw (P : Measure E) (κ : Kernel E (K × Grid d × K)) (a : K → Vec d) :=
  (P ⊗ₘ κ).map (fun x ↦ jump a x.2)

theorem measurable_jump (ha : Measurable a) : Measurable (jump a) := by
  have he : Measurable (embedCell (d := d)) := measurable_of_countable _
  unfold jump
  fun_prop

theorem stationary_glued (ha : Measurable a) (hτ : ∀ i, MeasurePreserving (τ i) P P) :
    StationaryMean (P.prod (phase d)) (glued a τ κ) (jumpLaw P κ a) := by
  intro F hF
  unfold glued jumpLaw
  simp_rw [lintegral_sum_measure, lintegral_map hF (measurable_pairAt ha _ _)]
  rw [lintegral_tsum (fun i ↦
    (measurable_row_integral ha (fun j ↦ (hτ j).measurable) hF i).aemeasurable)]
  simp_rw [average_row ha hτ hF]
  have hj : Measurable (fun x : E × K × Grid d × K ↦ jump a x.2) :=
    (measurable_jump ha).comp measurable_snd
  rw [← lintegral_tsum, lintegral_map _ hj]
  · exact lintegral_congr fun x ↦ average_mark x.2 hF
  · have hm : Measurable (fun x : Vec d × Vec d ↦ F (x.2, x.2 + x.1)) :=
      hF.comp (measurable_snd.prodMk (measurable_snd.add measurable_fst))
    exact hm.lintegral_prod_right'
  · intro i
    have hh : Measurable (fun x : (E × K × Grid d × K) × Vec d ↦ (x.2, x.1.2)) :=
      measurable_snd.prodMk measurable_fst.snd
    have hm := (hF.comp (measurable_pair_joint ha i)).comp hh
    exact hm.lintegral_prod_right'.aemeasurable

end
end SharpTorus
