module

public import Torus.CutSource
public import Torus.Compat

@[expose] public section

/-! Control a spatially centered source by two errors, before and after
averaging on a grid. The arbitrary constant drops out of both estimates. -/

namespace SharpTorus
open MeasureTheory ProbabilityTheory Filter OMA.S_arxiv_2307_10325
open scoped ENNReal NNReal Topology
noncomputable section

variable {d k : ℕ} {r p b : ℝ} {s f g : Vec d → ℝ}

def splitFactor (p : ℝ) := (2 : ℝ)^p * (2 : ℝ)^(p-1)

theorem splitFactor_pos (p : ℝ) : 0 < splitFactor p := by unfold splitFactor; positivity

theorem bdd_blockAvg (r : ℝ) (k : ℕ) (f : Vec d → ℝ) : BddTest (blockAvg r k f) := by
  refine ⟨measurable_blockAvg _ _ _,∑ i : Fin d → Fin k, |subCubeAvg r k f i|,fun x ↦ ?_⟩
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  dsimp only [Set.indicator]
  split
  · exact le_rfl
  · rw [abs_zero]; exact abs_nonneg _

theorem BddTest.centered (hs : BddTest s) (hf : BddTest f) (hg : BddTest g)
    (hr : 0 < r) (hp : 1 ≤ p) (he : ∀ x ∈ box 0 r, s x - b = f x + g x) :
    (∫ x in box 0 r, |s x - (∫ y in box 0 r, s y)/r^d|^p) ≤
      splitFactor p * ((∫ x in box 0 r, |f x|^p) + ∫ x in box 0 r, |g x|^p) := by
  have hp0 := zero_le_one.trans hp
  have hi := ((hs.sub (BddTest.const d b)).pow hp0).integrableOn 0 r
  have hj := (hf.pow hp0).integrableOn 0 r
  have hk := (hg.pow hp0).integrableOn 0 r
  have hd := (box_deviation_rpow_le (b := b) hr hp (hs.integrableOn 0 r) hi).2
  refine hd.trans ?_
  rw [splitFactor,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [← integral_add hj hk,← integral_const_mul]
  refine integral_mono_ae hi ((hj.add hk).const_mul _) ?_
  filter_upwards [ae_restrict_mem (box_measurable 0 r)] with x hx
  change |s x - b|^p ≤ (2 : ℝ)^(p-1) * (|f x|^p + |g x|^p)
  rw [he x hx]
  exact abs_add_rpow_le hp _ _

theorem BddTest.block_sum (hf : BddTest f) (hg : BddTest g)
    (hr : 0 < r) (hk : 0 < k) (he : ∀ x ∈ box 0 r, s x - b = f x + g x)
    (x : Vec d) (hx : x ∈ box 0 r) :
    blockAvg r k s x - b = blockAvg r k f x + blockAvg r k g x := by
  obtain ⟨i,hi⟩ := Set.mem_iUnion.mp ((subCube_iUnion_eq_box hr hk).symm ▸ hx :
    x ∈ ⋃ i : Fin d → Fin k, subCube r k i)
  have ht := div_pos hr (Nat.cast_pos.mpr hk : 0 < (k : ℝ))
  have hs : (∫ y in subCube r k i, s y) =
      (∫ y in subCube r k i, (f y + g y) + b) :=
    setIntegral_congr_fun (subCube_measurable _ _ _) fun y hy ↦
      sub_eq_iff_eq_add.mp (he y (subCube_subset_box hr hk _ hy))
  rw [blockAvg_eq_on_subCube hr hk s hi,blockAvg_eq_on_subCube hr hk f hi,
    blockAvg_eq_on_subCube hr hk g hi]
  unfold subCubeAvg
  rw [hs]
  unfold subCube
  rw [integral_add ((hf.add hg).integrableOn _ _) ((BddTest.const d b).integrableOn _ _),
    integral_add (hf.integrableOn _ _) (hg.integrableOn _ _),setIntegral_const]
  rw [box_real_volume _ ht.le,smul_eq_mul,add_div,add_div,mul_comm _ b,
    mul_div_cancel_right₀ _ (pow_pos ht d).ne',add_sub_cancel_right]

theorem block_moment (hr : 0 < r) (hk : 0 < k) (hp : 0 ≤ p) (f : Vec d → ℝ) :
    (∫ x in box 0 r, |blockAvg r k f x|^p) =
      ∑ i : Fin d → Fin k, (r/(k : ℝ))^d * |subCubeAvg r k f i|^p := by
  have ht := div_pos hr (Nat.cast_pos.mpr hk : 0 < (k : ℝ))
  rw [setIntegral_box_eq_sum_subCube hr hk (((bdd_blockAvg r k f).pow hp).integrableOn 0 r)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [setIntegral_congr_fun (subCube_measurable r k i) (g := fun _ ↦ |subCubeAvg r k f i|^p)
    (fun x hx ↦ by rw [blockAvg_eq_on_subCube hr hk f hx]),setIntegral_const]
  unfold subCube
  rw [box_real_volume _ ht.le,smul_eq_mul]

theorem BddTest.block_le (hg : BddTest g) (hr : 0 < r) (hk : 0 < k) (hp : 1 ≤ p) :
    (∫ x in box 0 r, |blockAvg r k g x|^p) ≤ ∫ x in box 0 r, |g x|^p := by
  have hp0 := zero_le_one.trans hp
  have ht := div_pos hr (Nat.cast_pos.mpr hk : 0 < (k : ℝ))
  rw [block_moment hr hk hp0,
    setIntegral_box_eq_sum_subCube hr hk ((hg.pow hp0).integrableOn 0 r)]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hi := ((hg.sub (BddTest.const d 0)).pow hp0).integrableOn (subCubeCorner r k i) (r/(k : ℝ))
  simpa only [sub_zero,subCubeAvg,subCube] using
    box_average_sub_rpow_le (b := 0) ht hp (hg.integrableOn _ _) hi

theorem BddTest.centered_block (hs : BddTest s) (hf : BddTest f) (hg : BddTest g)
    (hr : 0 < r) (hk : 0 < k) (hp : 1 ≤ p) (he : ∀ x ∈ box 0 r, s x - b = f x + g x) :
    (∫ x in box 0 r, |blockAvg r k s x - (∫ y in box 0 r, s y)/r^d|^p) ≤
      splitFactor p * ((∫ x in box 0 r, |blockAvg r k f x|^p) + ∫ x in box 0 r, |g x|^p) := by
  rw [← blockAvg_integral_eq hr hk (hs.integrableOn 0 r)]
  exact ((bdd_blockAvg r k s).centered (bdd_blockAvg r k f) (bdd_blockAvg r k g) hr hp
    (hf.block_sum hg hr hk he)).trans (mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (hg.block_le hr hk hp)) (splitFactor_pos _).le)

end
end SharpTorus
