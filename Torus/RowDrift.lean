module

public import Torus.BlockCancel
public import Torus.CommonMixing
public import Torus.MirrorRows
public import Mathlib.Analysis.Convex.Integral
public import Torus.Compat

@[expose] public section

/-! Coordinate drifts of the conditional marked rows and cancellation of their
block averages.

Three routes were considered:
1. For each coordinate, apply Jensen to the conditional row `κ e`, use Fubini
   and the energy integrability for the row moments, obtain mean zero from the
   symmetric jump law, and invoke `BlockCancel.blockCancel` (adopted).
2. Truncate the integer jump at a large grid cutoff and pass to the limit
   using uniform `L^p` energy bounds (rejected: extra limit infrastructure).
3. Conditional expectation on the product law (equivalent, but its `L^p`
   representation is heavier than direct Jensen).
-/

namespace SharpTorus
open MeasureTheory ProbabilityTheory Filter OMA.S_arxiv_2307_10325
open scoped ENNReal NNReal Topology
noncomputable section

variable {d : ℕ} {R : ProbabilityMeasure (CellSpace d)} {κ : CellRows d}

/-- Coordinate `l` of the mean displacement of the conditional row `κ e`. -/
def rowDrift (κ : CellRows d) (l : Fin d) (e : CellSpace d) : ℝ :=
  ∫ m : CellEdge d, jump Subtype.val m l ∂κ e

lemma measurable_jump_coord (l : Fin d) :
    Measurable (fun m : CellEdge d => jump Subtype.val m l) :=
  (measurable_pi_apply l).comp (measurable_jump measurable_subtype_coe)

lemma measurable_jump_coord_prod (l : Fin d) :
    Measurable (fun x : CellSpace d × CellEdge d => jump Subtype.val x.2 l) :=
  (measurable_jump_coord l).comp measurable_snd

lemma convexOn_abs_rpow {p : ℝ} (hp : 1 ≤ p) :
    ConvexOn ℝ Set.univ (fun x : ℝ => |x| ^ p) := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b ha hb hab
  simp only [smul_eq_mul]
  have hpow0 : 0 ≤ p := le_trans zero_le_one hp
  have htri : |a * x + b * y| ≤ a * |x| + b * |y| := by
    calc
      |a * x + b * y| ≤ |a * x| + |b * y| := abs_add_le _ _
      _ = |a| * |x| + |b| * |y| := by rw [abs_mul, abs_mul]
      _ = a * |x| + b * |y| := by rw [abs_of_nonneg ha, abs_of_nonneg hb]
  have hrpow : |a * x + b * y| ^ p ≤ (a * |x| + b * |y|) ^ p :=
    Real.rpow_le_rpow (abs_nonneg _) htri hpow0
  have hmean : (a * |x| + b * |y|) ^ p ≤ a * |x| ^ p + b * |y| ^ p := by
    let w : Fin 2 → ℝ := fun i => if (i : ℕ) = 0 then a else b
    let z : Fin 2 → ℝ := fun i => if (i : ℕ) = 0 then |x| else |y|
    have hw0 : ∀ i ∈ (Finset.univ : Finset (Fin 2)), 0 ≤ w i := by
      intro i _
      dsimp [w]
      split_ifs
      · exact ha
      · exact hb
    have hw1 : (∑ i ∈ (Finset.univ : Finset (Fin 2)), w i) = 1 := by
      simp [w, Fin.sum_univ_two, hab]
    have hz : ∀ i ∈ (Finset.univ : Finset (Fin 2)), 0 ≤ z i := by
      intro i _
      dsimp [z]
      split_ifs
      · exact abs_nonneg x
      · exact abs_nonneg y
    have h := Real.rpow_arith_mean_le_arith_mean_rpow
      (Finset.univ : Finset (Fin 2)) w z hw0 hw1 hz hp
    have hL : (∑ i ∈ (Finset.univ : Finset (Fin 2)), w i * z i) =
        a * |x| + b * |y| := by
      simp [w, z, Fin.sum_univ_two, mul_comm]
    have hR : (∑ i ∈ (Finset.univ : Finset (Fin 2)), w i * z i ^ p) =
        a * |x| ^ p + b * |y| ^ p := by
      simp [w, z, Fin.sum_univ_two, mul_comm]
    simpa [hL, hR] using h
  exact hrpow.trans hmean

lemma measurable_rowDrift [IsMarkovKernel κ] (l : Fin d) :
    Measurable (rowDrift κ l) := by
  let f : CellSpace d → CellEdge d → ℝ := fun _e m => jump Subtype.val m l
  have hstrong : StronglyMeasurable (Function.uncurry f) := by
    have hmeas : Measurable (Function.uncurry f) :=
      (measurable_jump_coord (d := d) l).comp measurable_snd
    exact hmeas.stronglyMeasurable
  have hsm : StronglyMeasurable (fun e : CellSpace d =>
      ∫ m : CellEdge d, f e m ∂κ e) :=
    hstrong.integral_kernel_prod_right (κ := κ)
  change Measurable (fun e : CellSpace d => ∫ m : CellEdge d, jump Subtype.val m l ∂κ e)
  exact hsm.measurable

lemma abs_jump_coord_rpow_le_edgeCost {p : ℝ} (hp : 1 ≤ p)
    (x : CellSpace d × CellEdge d) (l : Fin d) :
    |jump Subtype.val x.2 l| ^ p ≤
      edgeCost Subtype.val p x := by
  have hpow0 : 0 ≤ p := le_trans zero_le_one hp
  have hc := coordinate_bound (jump Subtype.val (K := UnitCell d) (d := d) x.2) l
  unfold edgeCost
  exact Real.rpow_le_rpow (abs_nonneg _) hc hpow0

lemma integrable_jump_coord_rpow_prod [IsMarkovKernel κ] {p : ℝ} (hp : 1 ≤ p)
    (henergy : Integrable (edgeCost Subtype.val p)
      ((R : Measure (CellSpace d)) ⊗ₘ κ)) (l : Fin d) :
    Integrable (fun x : CellSpace d × CellEdge d =>
      |jump Subtype.val x.2 l| ^ p) ((R : Measure (CellSpace d)) ⊗ₘ κ) := by
  have hmeas : Measurable (fun x : CellSpace d × CellEdge d =>
      |jump Subtype.val x.2 l| ^ p) := by
    have hcont : Continuous (fun y : ℝ => |y| ^ p) :=
      (Real.continuous_rpow_const (le_trans zero_le_one hp)).comp continuous_abs
    exact hcont.measurable.comp (measurable_jump_coord_prod l)
  refine Integrable.mono' henergy hmeas.aestronglyMeasurable ?_
  filter_upwards with x
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
  exact abs_jump_coord_rpow_le_edgeCost hp x l

lemma le_one_add_rpow {x p : ℝ} (hx : 0 ≤ x) (hp : 1 ≤ p) :
    x ≤ 1 + x ^ p := by
  by_cases h1 : x ≤ 1
  · linarith [Real.rpow_nonneg hx p]
  · have hx1 : 1 ≤ x := le_of_not_ge h1
    have hpow : x ^ (1 : ℝ) ≤ x ^ p := Real.rpow_le_rpow_of_exponent_le hx1 hp
    have hpow' : x ≤ x ^ p := by simpa using hpow
    exact hpow'.trans (le_add_of_nonneg_left zero_le_one)

lemma integrable_jump_coord_prod [IsMarkovKernel κ] {p : ℝ} (hp : 1 ≤ p)
    (henergy : Integrable (edgeCost Subtype.val p)
      ((R : Measure (CellSpace d)) ⊗ₘ κ)) (l : Fin d) :
    Integrable (fun x : CellSpace d × CellEdge d => jump Subtype.val x.2 l)
      ((R : Measure (CellSpace d)) ⊗ₘ κ) := by
  have hbound : Integrable (fun x : CellSpace d × CellEdge d =>
      1 + edgeCost Subtype.val p x) ((R : Measure (CellSpace d)) ⊗ₘ κ) :=
    (integrable_const 1).add henergy
  refine Integrable.mono' hbound (measurable_jump_coord_prod l).aestronglyMeasurable ?_
  filter_upwards with x
  have hc := coordinate_bound (jump Subtype.val (K := UnitCell d) (d := d) x.2) l
  have hx0 : 0 ≤ euclideanNorm (jump Subtype.val (K := UnitCell d) (d := d) x.2) :=
    euclideanNorm_nonneg _
  have hle : euclideanNorm (jump Subtype.val (K := UnitCell d) (d := d) x.2) ≤
      1 + edgeCost Subtype.val p x := by
    unfold edgeCost
    exact le_one_add_rpow hx0 hp
  rw [Real.norm_eq_abs]
  exact hc.trans hle

lemma rowDrift_rpow_le_ae [IsMarkovKernel κ] {p : ℝ} (hp : 1 ≤ p)
    (henergy : Integrable (edgeCost Subtype.val p)
      ((R : Measure (CellSpace d)) ⊗ₘ κ)) (l : Fin d) :
    ∀ᵐ e ∂(R : Measure (CellSpace d)),
      |rowDrift κ l e| ^ p ≤
        ∫ m : CellEdge d, |jump Subtype.val m l| ^ p ∂κ e := by
  let μ := (R : Measure (CellSpace d))
  have hp0 : 0 ≤ p := le_trans zero_le_one hp
  have hH := integrable_jump_coord_rpow_prod (R := R) (κ := κ) hp henergy l
  have hJ := integrable_jump_coord_prod (R := R) (κ := κ) hp henergy l
  have hrow_H : ∀ᵐ e ∂μ, Integrable (fun m : CellEdge d =>
      |jump Subtype.val m l| ^ p) (κ e) := hH.ae_of_compProd
  have hrow_J : ∀ᵐ e ∂μ, Integrable (fun m : CellEdge d =>
      jump Subtype.val m l) (κ e) := hJ.ae_of_compProd
  filter_upwards [hrow_H, hrow_J] with e hHe hJe
  have hcont : ContinuousOn (fun x : ℝ => |x| ^ p) Set.univ :=
    ((Real.continuous_rpow_const hp0).comp continuous_abs).continuousOn
  have hgi : Integrable ((fun x : ℝ => |x| ^ p) ∘
      (fun m : CellEdge d => jump Subtype.val m l)) (κ e) := by
    simpa [Function.comp_def] using hHe
  have hmap := (convexOn_abs_rpow hp).map_integral_le hcont isClosed_univ
    (Eventually.of_forall fun _ : CellEdge d => Set.mem_univ _) hJe hgi
  simpa [rowDrift, Function.comp_def] using hmap

lemma rowDrift_rpow_integrable_and_integral_le [IsMarkovKernel κ] {p : ℝ} (hp : 1 ≤ p)
    (henergy : Integrable (edgeCost Subtype.val p)
      ((R : Measure (CellSpace d)) ⊗ₘ κ)) (l : Fin d) :
    Integrable (fun e => |rowDrift κ l e| ^ p) (R : Measure (CellSpace d)) ∧
      (∫ e, |rowDrift κ l e| ^ p ∂(R : Measure (CellSpace d))) ≤
        ∫ x, edgeCost Subtype.val p x ∂((R : Measure (CellSpace d)) ⊗ₘ κ) := by
  let μ := (R : Measure (CellSpace d))
  let H : CellSpace d × CellEdge d → ℝ := fun x =>
    |jump Subtype.val x.2 l| ^ p
  have hH : Integrable H (μ ⊗ₘ κ) :=
    integrable_jump_coord_rpow_prod (R := R) (κ := κ) hp henergy l
  let G : CellSpace d → ℝ := fun e => ∫ m : CellEdge d, H (e, m) ∂κ e
  have hG : Integrable G μ := hH.integral_compProd
  have hG_eq : (∫ e, G e ∂μ) = ∫ x, H x ∂(μ ⊗ₘ κ) :=
    (Measure.integral_compProd hH).symm
  have hle_ae := rowDrift_rpow_le_ae (R := R) (κ := κ) hp henergy l
  have hmeas : Measurable (fun e : CellSpace d => |rowDrift κ l e| ^ p) :=
    (Real.continuous_rpow_const (le_trans zero_le_one hp)).measurable.comp
      (measurable_rowDrift (d := d) (κ := κ) l).abs
  have hrow_int : Integrable (fun e : CellSpace d => |rowDrift κ l e| ^ p) μ := by
    refine Integrable.mono' hG hmeas.aestronglyMeasurable ?_
    filter_upwards [hle_ae] with e he
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    exact he
  have hle_int : (∫ e, |rowDrift κ l e| ^ p ∂μ) ≤ ∫ e, G e ∂μ := by
    refine integral_mono_ae hrow_int hG ?_
    filter_upwards [hle_ae] with e he
    exact he
  have hH_le : (∫ x, H x ∂(μ ⊗ₘ κ)) ≤
      ∫ x, edgeCost Subtype.val p x ∂(μ ⊗ₘ κ) := by
    refine integral_mono hH henergy fun x => ?_
    exact abs_jump_coord_rpow_le_edgeCost hp x l
  refine ⟨hrow_int, ?_⟩
  exact (hle_int.trans_eq hG_eq).trans hH_le

lemma integral_rowDrift_eq_zero [IsMarkovKernel κ] {p : ℝ} (hp : 1 ≤ p)
    (henergy : Integrable (edgeCost Subtype.val p)
      ((R : Measure (CellSpace d)) ⊗ₘ κ))
    (hsymm : (jumpLaw (R : Measure (CellSpace d)) κ Subtype.val).map Neg.neg =
      jumpLaw (R : Measure (CellSpace d)) κ Subtype.val) (l : Fin d) :
    (∫ e, rowDrift κ l e ∂(R : Measure (CellSpace d))) = 0 := by
  let μ := (R : Measure (CellSpace d))
  let law := jumpLaw μ κ Subtype.val
  have hJ : Integrable (fun x : CellSpace d × CellEdge d =>
      jump Subtype.val x.2 l) (μ ⊗ₘ κ) :=
    integrable_jump_coord_prod (R := R) (κ := κ) hp henergy l
  have hrow_eq : (∫ e, rowDrift κ l e ∂μ) =
      ∫ x, jump Subtype.val x.2 l ∂(μ ⊗ₘ κ) := by
    have h := Measure.integral_compProd hJ
    simpa [rowDrift] using h.symm
  have hφ : Measurable (fun x : CellSpace d × CellEdge d =>
      jump Subtype.val x.2) :=
    (measurable_jump (K := UnitCell d) (d := d) measurable_subtype_coe).comp measurable_snd
  have hcoord : Measurable (fun z : Vec d => z l) := measurable_pi_apply l
  have hlaw_int : (∫ z : Vec d, z l ∂law) =
      ∫ x, jump Subtype.val x.2 l ∂(μ ⊗ₘ κ) := by
    dsimp [law, jumpLaw]
    rw [integral_map hφ.aemeasurable hcoord.aestronglyMeasurable]
  have hmap_int : (∫ z : Vec d, z l ∂law.map Neg.neg) =
      ∫ z : Vec d, z l ∂law := by rw [hsymm]
  have hmap_comp : (∫ z : Vec d, z l ∂law.map Neg.neg) =
      ∫ z : Vec d, (-z) l ∂law := by
    rw [integral_map measurable_neg.aemeasurable hcoord.aestronglyMeasurable]
  have hneg_int : (∫ z : Vec d, (-z) l ∂law) =
      - ∫ z : Vec d, z l ∂law := by
    rw [← integral_neg]
    congr 1
  have hzero_law : (∫ z : Vec d, z l ∂law) = 0 := by
    have hneg_eq : (∫ z : Vec d, z l ∂law) = -(∫ z : Vec d, z l ∂law) := by
      rw [← hneg_int, ← hmap_comp, hsymm]
    linarith
  calc
    (∫ e, rowDrift κ l e ∂μ) = ∫ x, jump Subtype.val x.2 l ∂(μ ⊗ₘ κ) := hrow_eq
    _ = ∫ z : Vec d, z l ∂law := hlaw_int.symm
    _ = 0 := hzero_law

/-- Block-average cancellation for an actual marked coordinate drift under the
symmetric jump-law and finite energy hypotheses. -/
theorem rowDrift_blockCancel (u : CommonField R) (hd : 3 ≤ d) [IsMarkovKernel κ]
    {p : ℝ} (hp : 1 ≤ p)
    (henergy : Integrable (edgeCost Subtype.val p)
      ((R : Measure (CellSpace d)) ⊗ₘ κ))
    (hsymm : (jumpLaw (R : Measure (CellSpace d)) κ Subtype.val).map Neg.neg =
      jumpLaw (R : Measure (CellSpace d)) κ Subtype.val) (l : Fin d)
    (S : ℕ → Finset (Grid d))
    (hcard : Tendsto (fun n => (S n).card) atTop atTop) :
    Tendsto (fun n => ∫ e, |blockAverage (rowDrift κ l) (S n) e| ^ p
      ∂(R : Measure (CellSpace d))) atTop (𝓝 0) := by
  have hpow_int : Integrable (fun e => |rowDrift κ l e| ^ p)
      (R : Measure (CellSpace d)) :=
    (rowDrift_rpow_integrable_and_integral_le (R := R) (κ := κ) hp henergy l).1
  have hmean := integral_rowDrift_eq_zero (R := R) (κ := κ) hp henergy hsymm l
  exact blockCancel (u.mixing hd) u.properties.invariant hp
    (measurable_rowDrift (d := d) (κ := κ) l) hpow_int hmean S hcard

/-- The same cancellation stated directly with the mean-zero row and its
`L^p` energy bound, independent of `CommonField`. -/
theorem rowDrift_blockCancel_of
    (hmix : CellMixing R) (hs : ShiftInvariant (R : Measure (CellSpace d)))
    [IsMarkovKernel κ] {p : ℝ} (hp : 1 ≤ p) (l : Fin d)
    (hrow_int : Integrable (fun e => |rowDrift κ l e| ^ p)
      (R : Measure (CellSpace d)))
    (hrow_mean : (∫ e, rowDrift κ l e ∂(R : Measure (CellSpace d))) = 0)
    (S : ℕ → Finset (Grid d))
    (hcard : Tendsto (fun n => (S n).card) atTop atTop) :
    Tendsto (fun n => ∫ e, |blockAverage (rowDrift κ l) (S n) e| ^ p
      ∂(R : Measure (CellSpace d))) atTop (𝓝 0) :=
  blockCancel hmix hs hp (measurable_rowDrift (d := d) (κ := κ) l)
    hrow_int hrow_mean S hcard

end
end SharpTorus
