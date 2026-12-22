module

public import Torus.RowDrift
public import Torus.Plan
public import Torus.Phase
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.MeanInequalities
public import Torus.Compat

@[expose] public section

/-! Displacement cancellation in physical boxes on the marked glued plan.

Three routes were considered:
1. Decompose the target box into full cells (deterministic inner grid block)
   plus a boundary collar, use `rowDrift_blockCancel` for the full-cell part
   and the single-row absolute-drift moment for the collar (adopted).
2. Use `StationaryMean` to integrate the expected displacement cost against
   the explicit exit-volume bound in the collar (equivalent, but requires a
   separate stationary moment package).
3. Work with conditional displacement densities (unnecessary and not yet
   available).
-/

namespace SharpTorus
open MeasureTheory ProbabilityTheory Filter OMA.S_arxiv_2307_10325
open scoped ENNReal NNReal Topology
noncomputable section

variable {d : ℕ} {R : ProbabilityMeasure (CellSpace d)} {κ : CellRows d}

/-- Coordinate absolute row displacement: the row mean of the absolute
coordinate jump. It dominates every cut-cell contribution. -/
def rowAbsDrift (κ : CellRows d) (l : Fin d) (e : CellSpace d) : ℝ :=
  ∫ m : CellEdge d, |jump Subtype.val m l| ∂κ e

lemma measurable_jump_coord_abs (l : Fin d) :
    Measurable (fun m : CellEdge d => |jump Subtype.val m l|) :=
  continuous_abs.measurable.comp (measurable_jump_coord l)

lemma measurable_rowAbsDrift {d : ℕ} {κ : CellRows d} [IsMarkovKernel κ] (l : Fin d) :
    Measurable (rowAbsDrift κ l) := by
  let f : CellSpace d → CellEdge d → ℝ :=
    fun _e m => |jump Subtype.val m l|
  have hstrong : StronglyMeasurable (Function.uncurry f) := by
    have hmeas : Measurable (Function.uncurry f) :=
      (measurable_jump_coord_abs (d := d) l).comp measurable_snd
    exact hmeas.stronglyMeasurable
  have hsm : StronglyMeasurable (fun e : CellSpace d =>
      ∫ m : CellEdge d, f e m ∂κ e) :=
    hstrong.integral_kernel_prod_right (κ := κ)
  change Measurable (fun e : CellSpace d =>
    ∫ m : CellEdge d, |jump Subtype.val m l| ∂κ e)
  exact hsm.measurable

lemma rowAbsDrift_rpow_integrable_and_integral_le [IsMarkovKernel κ] {p : ℝ} (hp : 1 ≤ p)
    (henergy : Integrable (edgeCost Subtype.val p)
      ((R : Measure (CellSpace d)) ⊗ₘ κ)) (l : Fin d) :
    Integrable (fun e => |rowAbsDrift κ l e| ^ p) (R : Measure (CellSpace d)) ∧
      (∫ e, |rowAbsDrift κ l e| ^ p ∂(R : Measure (CellSpace d))) ≤
        ∫ x, edgeCost Subtype.val p x ∂((R : Measure (CellSpace d)) ⊗ₘ κ) := by
  let μ := (R : Measure (CellSpace d))
  let H : CellSpace d × CellEdge d → ℝ := fun x =>
    |jump Subtype.val x.2 l| ^ p
  have hp0 : 0 ≤ p := le_trans zero_le_one hp
  have hH : Integrable H (μ ⊗ₘ κ) :=
    integrable_jump_coord_rpow_prod (R := R) (κ := κ) hp henergy l
  have hJ : Integrable (fun x : CellSpace d × CellEdge d =>
      jump Subtype.val x.2 l) (μ ⊗ₘ κ) :=
    integrable_jump_coord_prod (R := R) (κ := κ) hp henergy l
  have hrow_H : ∀ᵐ e ∂μ, Integrable (fun m : CellEdge d => H (e, m)) (κ e) :=
    hH.ae_of_compProd
  have hrow_J : ∀ᵐ e ∂μ, Integrable (fun m : CellEdge d =>
      jump Subtype.val m l) (κ e) := hJ.ae_of_compProd
  have hjensen : ∀ᵐ e ∂μ, |rowAbsDrift κ l e| ^ p ≤
      ∫ m : CellEdge d, H (e, m) ∂κ e := by
    filter_upwards [hrow_H, hrow_J] with e hHe hJe
    have hcont : ContinuousOn (fun x : ℝ => |x| ^ p) Set.univ :=
      ((Real.continuous_rpow_const hp0).comp continuous_abs).continuousOn
    have hfi : Integrable (fun m : CellEdge d => |jump Subtype.val m l|) (κ e) :=
      hJe.abs
    have hgi : Integrable ((fun x : ℝ => |x| ^ p) ∘
        (fun m : CellEdge d => |jump Subtype.val m l|)) (κ e) := by
      simpa [Function.comp_def, abs_abs] using hHe
    have hmap := (convexOn_abs_rpow hp).map_integral_le hcont isClosed_univ
      (Eventually.of_forall fun _ : CellEdge d => Set.mem_univ _) hfi hgi
    simpa [rowAbsDrift, Function.comp_def, abs_abs] using hmap
  let G : CellSpace d → ℝ := fun e => ∫ m : CellEdge d, H (e, m) ∂κ e
  have hG : Integrable G μ := hH.integral_compProd
  have hG_eq : (∫ e, G e ∂μ) = ∫ x, H x ∂(μ ⊗ₘ κ) :=
    (Measure.integral_compProd hH).symm
  have hmeas : Measurable (fun e : CellSpace d => |rowAbsDrift κ l e| ^ p) :=
    (Real.continuous_rpow_const hp0).measurable.comp
      (measurable_rowAbsDrift (κ := κ) l).abs
  have hrow_int : Integrable (fun e : CellSpace d => |rowAbsDrift κ l e| ^ p) μ := by
    refine Integrable.mono' hG hmeas.aestronglyMeasurable ?_
    filter_upwards [hjensen] with e he
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    exact he
  have hle_int : (∫ e, |rowAbsDrift κ l e| ^ p ∂μ) ≤ ∫ e, G e ∂μ := by
    refine integral_mono_ae hrow_int hG ?_
    filter_upwards [hjensen] with e he
    exact he
  have hH_le : (∫ x, H x ∂(μ ⊗ₘ κ)) ≤
      ∫ x, edgeCost Subtype.val p x ∂(μ ⊗ₘ κ) := by
    refine integral_mono hH henergy fun x => ?_
    exact abs_jump_coord_rpow_le_edgeCost hp x l
  refine ⟨hrow_int, ?_⟩
  exact (hle_int.trans_eq hG_eq).trans hH_le

lemma rowAbsDrift_shift_rpow_integral (u : CommonField R) [IsMarkovKernel κ]
    {p : ℝ} (hp0 : 0 ≤ p) (l : Fin d) (i : Grid d) :
    (∫ e, |rowAbsDrift κ l (cellShift i e)| ^ p ∂(R : Measure (CellSpace d))) =
      ∫ e, |rowAbsDrift κ l e| ^ p ∂(R : Measure (CellSpace d)) := by
  have hmp := u.properties.invariant i
  have hmeas : AEStronglyMeasurable (fun e : CellSpace d =>
      |rowAbsDrift κ l e| ^ p) (R : Measure (CellSpace d)) :=
    ((Real.continuous_rpow_const hp0).measurable.comp
      (measurable_rowAbsDrift (κ := κ) l).abs).aestronglyMeasurable
  have hmeas' : AEStronglyMeasurable (fun e : CellSpace d =>
      |rowAbsDrift κ l e| ^ p) ((R : Measure (CellSpace d)).map (cellShift i)) := by
    rwa [hmp.map_eq]
  have h := integral_map (μ := (R : Measure (CellSpace d)))
    (φ := cellShift i) hmp.measurable.aemeasurable hmeas'
  rw [hmp.map_eq] at h
  exact h.symm

/-- Deterministic enclosing grid block of a physical box of side `r`. -/
def outerCells (c : Vec d) (r : ℝ) : Finset (Grid d) :=
  Fintype.piFinset fun j : Fin d =>
    Finset.Icc (Int.floor (c j) - 1) (Int.floor (c j) + (Nat.ceil r : ℤ))

/-- Deterministic inner block whose cells land inside the box for every phase. -/
def innerCells (c : Vec d) (r : ℝ) : Finset (Grid d) :=
  Fintype.piFinset fun j : Fin d =>
    Finset.Icc (Int.floor (c j) + 1)
      (Int.floor (c j) + (Nat.ceil r : ℤ) - 3)

/-- Outer block minus the guaranteed full-cell block. -/
def badCells (c : Vec d) (r : ℝ) : Finset (Grid d) :=
  outerCells c r \ innerCells c r

@[simp] lemma mem_outerCells {c : Vec d} {r : ℝ} {i : Grid d} :
    i ∈ outerCells c r ↔ ∀ j : Fin d,
      Int.floor (c j) - 1 ≤ i j ∧
        i j ≤ Int.floor (c j) + (Nat.ceil r : ℤ) := by
  simp [outerCells, Fintype.mem_piFinset, Finset.mem_Icc]

@[simp] lemma mem_innerCells {c : Vec d} {r : ℝ} {i : Grid d} :
    i ∈ innerCells c r ↔ ∀ j : Fin d,
      Int.floor (c j) + 1 ≤ i j ∧
        i j ≤ Int.floor (c j) + (Nat.ceil r : ℤ) - 3 := by
  simp [innerCells, Fintype.mem_piFinset, Finset.mem_Icc]

lemma innerCells_subset_outerCells (c : Vec d) (r : ℝ) :
    (innerCells c r : Set (Grid d)) ⊆ outerCells c r := by
  intro i hi
  change i ∈ innerCells c r at hi
  change i ∈ outerCells c r
  rw [mem_innerCells] at hi
  rw [mem_outerCells]
  intro j
  have hj := hi j
  omega

lemma card_outerCells (c : Vec d) (r : ℝ) :
    (outerCells c r).card = (Nat.ceil r + 2) ^ d := by
  rw [outerCells, Fintype.card_piFinset]
  have hterm : ∀ j : Fin d,
      (Finset.Icc (Int.floor (c j) - 1)
        (Int.floor (c j) + (Nat.ceil r : ℤ))).card = Nat.ceil r + 2 := by
    intro j
    rw [Int.card_Icc]
    have h : Int.floor (c j) + (Nat.ceil r : ℤ) + 1 - (Int.floor (c j) - 1) =
        ((Nat.ceil r + 2 : ℕ) : ℤ) := by push_cast; ring
    rw [h, Int.toNat_natCast]
  rw [Finset.prod_congr rfl fun j _ => hterm j]
  simp

lemma card_innerCells (c : Vec d) (r : ℝ) :
    (innerCells c r).card = (Nat.ceil r - 3) ^ d := by
  rw [innerCells, Fintype.card_piFinset]
  have hterm : ∀ j : Fin d,
      (Finset.Icc (Int.floor (c j) + 1)
        (Int.floor (c j) + (Nat.ceil r : ℤ) - 3)).card = Nat.ceil r - 3 := by
    intro j
    rw [Int.card_Icc]
    have h : Int.floor (c j) + (Nat.ceil r : ℤ) - 3 + 1 - (Int.floor (c j) + 1) =
        (Nat.ceil r : ℤ) - 3 := by ring
    rw [h]
    by_cases h3 : 3 ≤ Nat.ceil r
    · have hnonneg : 0 ≤ (Nat.ceil r : ℤ) - 3 := by omega
      have hcast := Int.toNat_of_nonneg hnonneg
      have hR : ((Nat.ceil r - 3 : ℕ) : ℤ) = (Nat.ceil r : ℤ) - 3 := by omega
      exact_mod_cast hcast.trans hR.symm
    · have hneg : (Nat.ceil r : ℤ) - 3 ≤ 0 := by omega
      have hcast := Int.toNat_of_nonpos hneg
      have hzero : Nat.ceil r - 3 = 0 := by omega
      rw [hzero]
      exact_mod_cast hcast
  rw [Finset.prod_congr rfl fun j _ => hterm j]
  simp

lemma site_mem_box_of_mem_innerCells {c : Vec d} {r : ℝ} {t : Vec d} {i : Grid d}
    {k : UnitCell d} (hi : i ∈ innerCells c r) (ht : t ∈ fundamentalCube d)
    (hr : 5 ≤ r) :
    site Subtype.val t i k ∈ box c r := by
  have hr0 : 0 ≤ r := by linarith
  have hNlt : ((Nat.ceil r : ℕ) : ℝ) < r + 1 := Nat.ceil_lt_add_one hr0
  rw [mem_box]
  intro j
  have hi' := (mem_innerCells.mp hi) j
  have hfloor := Int.floor_le (c j)
  have hceil := Int.lt_floor_add_one (c j)
  have htj := ht j
  have hkj := k.property j (Set.mem_univ _)
  have hlower : c j ≤ (site Subtype.val t i k) j := by
    simp only [site, embedCell, Pi.add_apply]
    have hiR : (Int.floor (c j) : ℝ) + 1 ≤ (i j : ℝ) := by exact_mod_cast hi'.1
    linarith [htj.1, hkj.1]
  have hupper : (site Subtype.val t i k) j < c j + r := by
    simp only [site, embedCell, Pi.add_apply]
    have hiR : (i j : ℝ) ≤ (Int.floor (c j) : ℝ) + (Nat.ceil r : ℤ) - 3 := by
      exact_mod_cast hi'.2
    have hNs : ((Nat.ceil r : ℤ) : ℝ) = (Nat.ceil r : ℕ) := by push_cast; rfl
    have htj' := htj.2
    have hkj' : (k.val j) ≤ 1 := hkj.2
    nlinarith [hfloor, hNlt, hiR, htj', hkj', hNs]
  exact ⟨hlower, hupper⟩

lemma mem_outerCells_of_site_mem_box {c : Vec d} {r : ℝ} {t : Vec d} {i : Grid d}
    {k : UnitCell d} (ht : t ∈ fundamentalCube d)
    (hy : site Subtype.val t i k ∈ box c r) :
    i ∈ outerCells c r := by
  rw [mem_outerCells]
  intro j
  have hyj := (mem_box.mp hy) j
  have htj := ht j
  have hkj := k.property j (Set.mem_univ _)
  have hfloor := Int.floor_le (c j)
  have hceil := Int.lt_floor_add_one (c j)
  have hNle : r ≤ (Nat.ceil r : ℝ) := Nat.le_ceil r
  simp only [site, embedCell, Pi.add_apply] at hyj
  constructor
  · have hreal : ((Int.floor (c j) - 2 : ℤ) : ℝ) < (i j : ℝ) := by
      push_cast
      linarith [hyj.1, htj.2, hkj.2, hfloor]
    have hint : Int.floor (c j) - 2 < i j := by exact_mod_cast hreal
    omega
  · have hreal : (i j : ℝ) <
        ((Int.floor (c j) + (Nat.ceil r : ℤ) + 1 : ℤ) : ℝ) := by
      push_cast
      nlinarith [hyj.2, htj.1, hkj.1, hceil, hNle]
    have hint : i j < Int.floor (c j) + (Nat.ceil r : ℤ) + 1 := by
      exact_mod_cast hreal
    omega

lemma card_piFinset_le_of_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : ι → Finset ℤ) (j : ι) {a A : ℕ}
    (hj : (S j).card ≤ a) (hA : ∀ k, (S k).card ≤ A) :
    (Fintype.piFinset S).card ≤ a * A ^ (Fintype.card ι - 1) := by
  rw [Fintype.card_piFinset, Fintype.prod_eq_mul_prod_compl j]
  have hrest : (∏ k ∈ ({j}ᶜ : Finset ι), (S k).card) ≤
      A ^ (Fintype.card ι - 1) := by
    have hle : (∏ k ∈ ({j}ᶜ : Finset ι), (S k).card) ≤
        ∏ _k ∈ ({j}ᶜ : Finset ι), A := by
      refine Finset.prod_le_prod ?_
      intro k _hk
      exact hA k
    calc
      (∏ k ∈ ({j}ᶜ : Finset ι), (S k).card) ≤ ∏ _k ∈ ({j}ᶜ : Finset ι), A := hle
      _ = A ^ (({j}ᶜ : Finset ι).card) := by simp
      _ = A ^ (Fintype.card ι - 1) := by
        congr 1
        rw [Finset.card_compl, Finset.card_singleton]
  exact Nat.mul_le_mul hj hrest

def badSlab (c : Vec d) (r : ℝ) (j : Fin d) : Finset (Grid d) :=
  Fintype.piFinset (Function.update
    (fun k : Fin d => Finset.Icc (Int.floor (c k) - 1)
      (Int.floor (c k) + (Nat.ceil r : ℤ))) j
    ((Finset.Icc (Int.floor (c j) - 1) (Int.floor (c j))) ∪
      Finset.Icc (Int.floor (c j) + (Nat.ceil r : ℤ) - 2)
        (Int.floor (c j) + (Nat.ceil r : ℤ))))

lemma card_badSlab_le (c : Vec d) (r : ℝ) (j : Fin d) (hN : 3 ≤ Nat.ceil r) :
    (badSlab c r j).card ≤ 5 * (Nat.ceil r + 2) ^ (d - 1) := by
  have hsmall : ((Finset.Icc (Int.floor (c j) - 1) (Int.floor (c j))) ∪
      Finset.Icc (Int.floor (c j) + (Nat.ceil r : ℤ) - 2)
        (Int.floor (c j) + (Nat.ceil r : ℤ))).card ≤ 5 := by
    refine (Finset.card_union_le _ _).trans ?_
    have h1 : (Finset.Icc (Int.floor (c j) - 1) (Int.floor (c j))).card = 2 := by
      rw [Int.card_Icc]
      have h : Int.floor (c j) + 1 - (Int.floor (c j) - 1) = ((2 : ℕ) : ℤ) := by
        push_cast; ring
      rw [h, Int.toNat_natCast]
    have h2 : (Finset.Icc (Int.floor (c j) + (Nat.ceil r : ℤ) - 2)
        (Int.floor (c j) + (Nat.ceil r : ℤ))).card = 3 := by
      rw [Int.card_Icc]
      have h : Int.floor (c j) + (Nat.ceil r : ℤ) + 1 -
          (Int.floor (c j) + (Nat.ceil r : ℤ) - 2) = ((3 : ℕ) : ℤ) := by
        push_cast; ring
      rw [h, Int.toNat_natCast]
    omega
  have hother : ∀ k : Fin d,
      ((Function.update (fun k : Fin d => Finset.Icc (Int.floor (c k) - 1)
        (Int.floor (c k) + (Nat.ceil r : ℤ))) j
        ((Finset.Icc (Int.floor (c j) - 1) (Int.floor (c j))) ∪
          Finset.Icc (Int.floor (c j) + (Nat.ceil r : ℤ) - 2)
            (Int.floor (c j) + (Nat.ceil r : ℤ)))) k).card ≤ Nat.ceil r + 2 := by
    intro k
    by_cases hk : k = j
    · rw [hk, Function.update_self]
      exact hsmall.trans (by omega)
    · rw [Function.update_of_ne hk, Int.card_Icc]
      have h : Int.floor (c k) + (Nat.ceil r : ℤ) + 1 - (Int.floor (c k) - 1) =
          ((Nat.ceil r + 2 : ℕ) : ℤ) := by push_cast; ring
      rw [h, Int.toNat_natCast]
  have h := card_piFinset_le_of_one
    (Function.update (fun k : Fin d => Finset.Icc (Int.floor (c k) - 1)
      (Int.floor (c k) + (Nat.ceil r : ℤ))) j
      ((Finset.Icc (Int.floor (c j) - 1) (Int.floor (c j))) ∪
        Finset.Icc (Int.floor (c j) + (Nat.ceil r : ℤ) - 2)
          (Int.floor (c j) + (Nat.ceil r : ℤ)))) j (a := 5) (A := Nat.ceil r + 2)
      (by
        rw [Function.update_self]
        exact hsmall)
      hother
  simpa [badSlab, Fintype.card_fin] using h

lemma badCells_subset_biUnion (c : Vec d) (r : ℝ) :
    (badCells c r : Set (Grid d)) ⊆
      (Finset.univ.biUnion fun j : Fin d => badSlab c r j : Set (Grid d)) := by
  intro i hi
  change i ∈ outerCells c r \ innerCells c r at hi
  rw [Finset.mem_sdiff] at hi
  obtain ⟨hout, hin⟩ := hi
  have hout' := (mem_outerCells.mp hout)
  by_contra hnot
  apply hin
  rw [mem_innerCells]
  intro j
  by_contra hj
  apply hnot
  rw [Finset.mem_coe, Finset.mem_biUnion]
  refine ⟨j, Finset.mem_univ j, ?_⟩
  rw [badSlab, Fintype.mem_piFinset]
  intro k
  by_cases hk : k = j
  · rw [hk, Function.update_self, Finset.mem_union]
    have hkout := hout' j
    by_cases hlow : Int.floor (c j) + 1 ≤ i j
    · right
      rw [Finset.mem_Icc]
      have hhigh : ¬ i j ≤ Int.floor (c j) + (Nat.ceil r : ℤ) - 3 := by
        intro hle
        exact hj ⟨hlow, hle⟩
      have : Int.floor (c j) + (Nat.ceil r : ℤ) - 2 ≤ i j := by omega
      exact ⟨this, hkout.2⟩
    · left
      rw [Finset.mem_Icc]
      have : i j ≤ Int.floor (c j) := by omega
      exact ⟨hkout.1, this⟩
  · rw [Function.update_of_ne hk]
    exact Finset.mem_Icc.mpr (hout' k)

lemma card_badCells_le (c : Vec d) (r : ℝ) (hN : 3 ≤ Nat.ceil r) :
    (badCells c r).card ≤ d * (5 * (Nat.ceil r + 2) ^ (d - 1)) := by
  have hsubf : badCells c r ⊆ Finset.univ.biUnion (fun j : Fin d => badSlab c r j) := by
    intro i hi
    exact badCells_subset_biUnion c r hi
  have hle : (badCells c r).card ≤
      ∑ j : Fin d, (badSlab c r j).card :=
    (Finset.card_le_card hsubf).trans (Finset.card_biUnion_le)
  have hsum : (∑ j : Fin d, (badSlab c r j).card) ≤
      ∑ _j : Fin d, (5 * (Nat.ceil r + 2) ^ (d - 1)) := by
    exact Finset.sum_le_sum fun j _ => card_badSlab_le c r j hN
  calc
    (badCells c r).card ≤ ∑ j : Fin d, (badSlab c r j).card := hle
    _ ≤ ∑ _j : Fin d, (5 * (Nat.ceil r + 2) ^ (d - 1)) := hsum
    _ = d * (5 * (Nat.ceil r + 2) ^ (d - 1)) := by simp

/-- Physical target box in the product `Vec d × Vec d`. -/
def targetBox (c : Vec d) (r : ℝ) : Set (Vec d × Vec d) :=
  {x | x.2 ∈ box c r}

lemma measurableSet_targetBox (c : Vec d) (r : ℝ) : MeasurableSet (targetBox c r) :=
  (box_measurable c r).preimage measurable_snd

def cellPairAt (t : Vec d) (i : Grid d) : CellEdge d → Vec d × Vec d :=
  pairAt (Subtype.val : UnitCell d → Vec d) t i

lemma pairAt_diff_coord (t : Vec d) (i : Grid d) (m : CellEdge d) (l : Fin d) :
    ((pairAt Subtype.val t i m).2 - (pairAt Subtype.val t i m).1) l =
      jump Subtype.val m l := by
  simp [pairAt, site, jump, embedCell]
  ring

lemma measurable_pairAt_subtype (t : Vec d) (i : Grid d) :
    Measurable (pairAt (d := d) (Subtype.val : UnitCell d → Vec d) t i) :=
  measurable_pairAt measurable_subtype_coe t i

lemma integrable_coord_cellPairAt_comp {e : CellSpace d} {t : Vec d} {i : Grid d} {l : Fin d}
    (hrow : Integrable (fun m : CellEdge d => jump Subtype.val m l) (κ e)) :
    Integrable (fun x : Vec d × Vec d => ((x.2 - x.1) l))
      ((κ e).map (cellPairAt t i)) := by
  have hf : Measurable (fun x : Vec d × Vec d => ((x.2 - x.1) l)) :=
    (measurable_pi_apply l).comp (measurable_snd.sub measurable_fst)
  refine (integrable_map_measure hf.aestronglyMeasurable
    (measurable_pairAt_subtype t i).aemeasurable).mpr ?_
  have hcomp : (fun x : CellEdge d => ((cellPairAt t i x).2 -
      (cellPairAt t i x).1) l) = (fun m : CellEdge d => jump Subtype.val m l) := by
    funext m
    exact pairAt_diff_coord t i m l
  change Integrable (fun x : CellEdge d => ((cellPairAt t i x).2 -
    (cellPairAt t i x).1) l) (κ e)
  rw [hcomp]
  exact hrow

lemma setIntegral_row_inner {c : Vec d} {r : ℝ} {t : Vec d} {e : CellSpace d}
    {i : Grid d} {l : Fin d} (hi : i ∈ innerCells c r)
    (ht : t ∈ fundamentalCube d) (hr : 5 ≤ r) :
    (∫ x in targetBox c r, ((x.2 - x.1) l)
        ∂((κ (cellShift i e)).map (cellPairAt t i))) =
      rowDrift κ l (cellShift i e) := by
  have hf : AEStronglyMeasurable (fun x : Vec d × Vec d => ((x.2 - x.1) l))
      ((κ (cellShift i e)).map (cellPairAt t i)) :=
    ((measurable_pi_apply l).comp (measurable_snd.sub measurable_fst)).aestronglyMeasurable
  rw [setIntegral_map (measurableSet_targetBox c r) hf
    (measurable_pairAt_subtype t i).aemeasurable]
  have hpre : (cellPairAt t i) ⁻¹' targetBox c r = Set.univ := by
    ext m
    constructor
    · intro _hm
      exact Set.mem_univ _
    · intro _hm
      exact site_mem_box_of_mem_innerCells hi ht hr
  rw [hpre, setIntegral_univ]
  have hcomp : (fun m : CellEdge d => ((cellPairAt t i m).2 -
      (cellPairAt t i m).1) l) = (fun m : CellEdge d => jump Subtype.val m l) := by
    funext m
    exact pairAt_diff_coord t i m l
  rw [hcomp]
  rfl

lemma abs_setIntegral_row_le_rowAbsDrift {c : Vec d} {r : ℝ} {t : Vec d}
    {e : CellSpace d} {i : Grid d} {l : Fin d}
    (hrow : Integrable (fun m : CellEdge d => jump Subtype.val m l) (κ e)) :
    |∫ x in targetBox c r, ((x.2 - x.1) l)
        ∂((κ e).map (cellPairAt t i))| ≤ rowAbsDrift κ l e := by
  have hf : AEStronglyMeasurable (fun x : Vec d × Vec d => ((x.2 - x.1) l))
      ((κ e).map (cellPairAt t i)) :=
    ((measurable_pi_apply l).comp (measurable_snd.sub measurable_fst)).aestronglyMeasurable
  rw [setIntegral_map (measurableSet_targetBox c r) hf
    (measurable_pairAt_subtype t i).aemeasurable]
  have hcomp : (fun m : CellEdge d => ((cellPairAt t i m).2 -
      (cellPairAt t i m).1) l) = (fun m : CellEdge d => jump Subtype.val m l) := by
    funext m
    exact pairAt_diff_coord t i m l
  rw [hcomp]
  have h1 : |∫ m in (cellPairAt t i) ⁻¹' targetBox c r,
        jump Subtype.val m l ∂κ e| ≤
      ∫ m in (cellPairAt t i) ⁻¹' targetBox c r,
        |jump Subtype.val m l| ∂κ e :=
    abs_integral_le_integral_abs
  have h2 : (∫ m in (cellPairAt t i) ⁻¹' targetBox c r,
        |jump Subtype.val m l| ∂κ e) ≤
      ∫ m : CellEdge d, |jump Subtype.val m l| ∂κ e :=
    setIntegral_le_integral hrow.abs (Eventually.of_forall fun _ => abs_nonneg _)
  exact h1.trans h2

lemma ae_integrable_jump_coord_all_shifts (u : CommonField R) [IsMarkovKernel κ]
    {p : ℝ} (hp : 1 ≤ p)
    (henergy : Integrable (edgeCost Subtype.val p)
      ((R : Measure (CellSpace d)) ⊗ₘ κ)) (l : Fin d) :
    ∀ᵐ e ∂(R : Measure (CellSpace d)), ∀ i : Grid d,
      Integrable (fun m : CellEdge d => jump Subtype.val m l)
        (κ (cellShift i e)) := by
  have hJ : Integrable (fun x : CellSpace d × CellEdge d =>
      jump Subtype.val x.2 l) ((R : Measure (CellSpace d)) ⊗ₘ κ) :=
    integrable_jump_coord_prod (R := R) (κ := κ) hp henergy l
  have h0 : ∀ᵐ e ∂(R : Measure (CellSpace d)),
      Integrable (fun m : CellEdge d => jump Subtype.val m l) (κ e) :=
    hJ.ae_of_compProd
  have hshift (i : Grid d) : ∀ᵐ e ∂(R : Measure (CellSpace d)),
      Integrable (fun m : CellEdge d => jump Subtype.val m l) (κ (cellShift i e)) :=
    (u.properties.invariant i).quasiMeasurePreserving.ae h0
  exact ae_all_iff.mpr hshift

lemma restrict_glued_eq_sum_outer (c : Vec d) (r : ℝ) {t : Vec d} {e : CellSpace d}
    (ht : t ∈ fundamentalCube d) :
    (glued Subtype.val cellShift κ (e, t)).restrict (targetBox c r) =
      ∑ i ∈ outerCells c r,
        ((κ (cellShift i e)).map (cellPairAt t i)).restrict (targetBox c r) := by
  have hmeasS := measurableSet_targetBox c r
  unfold glued
  rw [Measure.restrict_sum _ hmeasS]
  ext s hs
  rw [Measure.sum_apply _ hs, Measure.finsetSum_apply]
  change (∑' i : Grid d,
      (((κ (cellShift i e)).map (cellPairAt t i)).restrict (targetBox c r)) s) =
    ∑ i ∈ outerCells c r,
      (((κ (cellShift i e)).map (cellPairAt t i)).restrict (targetBox c r)) s
  have hzero : ∀ i ∉ outerCells c r,
      (((κ (cellShift i e)).map (cellPairAt t i)).restrict (targetBox c r)) s = 0 := by
    intro i hi
    have hpre : (cellPairAt t i) ⁻¹' targetBox c r = ∅ := by
      ext m
      simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
      intro hm
      change site Subtype.val t i m.1 ∈ box c r at hm
      exact hi (mem_outerCells_of_site_mem_box ht hm)
    have hmapzero : ((κ (cellShift i e)).map (cellPairAt t i)) (targetBox c r) = 0 := by
      have hmCell : Measurable (cellPairAt t i) := measurable_pairAt_subtype t i
      rw [Measure.map_apply hmCell hmeasS, hpre]
      simp
    rw [Measure.restrict_apply hs]
    exact measure_mono_null Set.inter_subset_right hmapzero
  rw [tsum_eq_sum hzero]

lemma integral_restrict_glued_eq_sum_outer (c : Vec d) (r : ℝ) {t : Vec d} {e : CellSpace d}
    {l : Fin d} (ht : t ∈ fundamentalCube d)
    (hrow : ∀ i : Grid d,
      Integrable (fun m : CellEdge d => jump Subtype.val m l) (κ (cellShift i e))) :
    (∫ x in targetBox c r, ((x.2 - x.1) l)
        ∂(glued Subtype.val cellShift κ (e, t))) =
      ∑ i ∈ outerCells c r,
        ∫ x in targetBox c r, ((x.2 - x.1) l)
          ∂((κ (cellShift i e)).map (cellPairAt t i)) := by
  rw [restrict_glued_eq_sum_outer (κ := κ) c r ht]
  rw [integral_finsetSum_measure]
  intro i _hi
  exact (integrable_coord_cellPairAt_comp (κ := κ) (e := cellShift i e) (t := t) (i := i)
    (l := l) (hrow i)).mono_measure Measure.restrict_le_self

/-- Normalized displacement integral of the marked glued plan restricted to the
target physical box `box c r`. -/
def boxDrift (κ : CellRows d) (l : Fin d) (c : Vec d) (r : ℝ)
    (w : CellSpace d × Vec d) : ℝ :=
  (r ^ d)⁻¹ * ∫ x in targetBox c r, ((x.2 - x.1) l)
    ∂(glued Subtype.val cellShift κ w)

lemma abs_boxDrift_le_of_rows {c : Vec d} {r : ℝ} {t : Vec d} {e : CellSpace d}
    {l : Fin d} (ht : t ∈ fundamentalCube d) (hr : 5 ≤ r)
    (hrow : ∀ i : Grid d,
      Integrable (fun m : CellEdge d => jump Subtype.val m l) (κ (cellShift i e))) :
    |boxDrift κ l c r (e, t)| ≤ (r ^ d)⁻¹ *
      (|∑ i ∈ innerCells c r, rowDrift κ l (cellShift i e)| +
        ∑ i ∈ badCells c r, rowAbsDrift κ l (cellShift i e)) := by
  have hr0 : 0 ≤ r := by linarith
  let O := outerCells c r
  let I := innerCells c r
  let B := badCells c r
  let rowInt : Grid d → ℝ := fun i =>
    ∫ x in targetBox c r, ((x.2 - x.1) l)
      ∂((κ (cellShift i e)).map (cellPairAt t i))
  have hint : (∫ x in targetBox c r, ((x.2 - x.1) l)
      ∂(glued Subtype.val cellShift κ (e, t))) = ∑ i ∈ O, rowInt i :=
    integral_restrict_glued_eq_sum_outer (κ := κ) c r ht hrow
  have hI_sub : I ⊆ O := by
    intro i hi
    exact innerCells_subset_outerCells c r hi
  have hsplit : (∑ i ∈ O, rowInt i) = ∑ i ∈ I, rowInt i + ∑ i ∈ B, rowInt i := by
    have h := Finset.sum_sdiff hI_sub (f := rowInt)
    rw [← h, add_comm]
    congr 1
  have hinner_eq : (∑ i ∈ I, rowInt i) =
      ∑ i ∈ I, rowDrift κ l (cellShift i e) := by
    refine Finset.sum_congr rfl fun i hi => ?_
    exact setIntegral_row_inner (κ := κ) (e := e) hi ht hr
  have hbad_abs : |∑ i ∈ B, rowInt i| ≤
      ∑ i ∈ B, rowAbsDrift κ l (cellShift i e) := by
    refine (Finset.abs_sum_le_sum_abs (f := rowInt) (s := B)).trans ?_
    refine Finset.sum_le_sum fun i _hi => ?_
    exact abs_setIntegral_row_le_rowAbsDrift (κ := κ) (e := cellShift i e)
      (t := t) (i := i) (hrow i)
  have hbox_eq : boxDrift κ l c r (e, t) =
      (r ^ d)⁻¹ * (∑ i ∈ I, rowInt i + ∑ i ∈ B, rowInt i) := by
    dsimp [boxDrift, targetBox] at *
    rw [hint, hsplit]
  rw [hbox_eq, abs_mul]
  have hcoef : |(r ^ d)⁻¹| = (r ^ d)⁻¹ := by
    rw [abs_of_nonneg (inv_nonneg.mpr (pow_nonneg hr0 d))]
  rw [hcoef]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (pow_nonneg hr0 d))
  rw [hinner_eq]
  calc
    |(∑ i ∈ I, rowDrift κ l (cellShift i e)) + ∑ i ∈ B, rowInt i|
        ≤ |∑ i ∈ I, rowDrift κ l (cellShift i e)| + |∑ i ∈ B, rowInt i| :=
      abs_add_le _ _
    _ ≤ |∑ i ∈ I, rowDrift κ l (cellShift i e)| +
        ∑ i ∈ B, rowAbsDrift κ l (cellShift i e) :=
      add_le_add le_rfl hbad_abs

/-- Coordinate displacement of one conditional row cut by the target box,
written as an integral over the row measure on `CellEdge d`. -/
def rowCutIntegral (κ : CellRows d) (l : Fin d) (c : Vec d) (r : ℝ) (i : Grid d)
    (w : CellSpace d × Vec d) : ℝ :=
  ∫ m : CellEdge d, jump Subtype.val m l *
    (box c r).indicator (fun _ : Vec d => (1 : ℝ))
      (site Subtype.val w.2 i m.1) ∂κ (cellShift i w.1)

lemma setIntegral_row_eq_cut {c : Vec d} {r : ℝ} {t : Vec d} {e : CellSpace d}
    {i : Grid d} {l : Fin d} :
    (∫ x in targetBox c r, ((x.2 - x.1) l)
        ∂((κ (cellShift i e)).map (cellPairAt t i))) =
      rowCutIntegral κ l c r i (e, t) := by
  have hs := measurableSet_targetBox c r
  have hf : AEStronglyMeasurable (fun x : Vec d × Vec d => ((x.2 - x.1) l))
      ((κ (cellShift i e)).map (cellPairAt t i)) :=
    ((measurable_pi_apply l).comp (measurable_snd.sub measurable_fst)).aestronglyMeasurable
  rw [setIntegral_map hs hf (measurable_pairAt_subtype t i).aemeasurable]
  have hpre : MeasurableSet ((cellPairAt t i) ⁻¹' targetBox c r) :=
    hs.preimage (measurable_pairAt_subtype t i)
  have hcomp : (fun m : CellEdge d => ((cellPairAt t i m).2 -
      (cellPairAt t i m).1) l) = (fun m : CellEdge d => jump Subtype.val m l) := by
    funext m
    exact pairAt_diff_coord t i m l
  rw [hcomp]
  rw [← integral_indicator (f := fun m : CellEdge d => jump Subtype.val m l) hpre]
  rw [rowCutIntegral]
  congr 1
  funext m
  simp only [Set.indicator, Set.mem_preimage]
  by_cases hm : cellPairAt t i m ∈ targetBox c r
  · have hm' : site Subtype.val t i m.1 ∈ box c r := hm
    simp [hm, hm', mul_one]
  · have hm' : site Subtype.val t i m.1 ∉ box c r := hm
    simp [hm, hm']

lemma measurable_rowCutIntegral [IsMarkovKernel κ] (c : Vec d) (r : ℝ) (l : Fin d)
    (i : Grid d) :
    Measurable (fun w : CellSpace d × Vec d => rowCutIntegral κ l c r i w) := by
  let g : (CellSpace d × Vec d) × CellEdge d → ℝ := fun p =>
    jump Subtype.val p.2 l *
      (box c r).indicator (fun _ : Vec d => (1 : ℝ))
        (site Subtype.val p.1.2 i p.2.1)
  have hg_meas : Measurable g := by
    have hj : Measurable (fun p : (CellSpace d × Vec d) × CellEdge d =>
        jump Subtype.val p.2 l) :=
      (measurable_jump_coord l).comp measurable_snd
    have hsite : Measurable (fun p : (CellSpace d × Vec d) × CellEdge d =>
        site Subtype.val p.1.2 i p.2.1) := by
      unfold site
      have hbase : Measurable (fun p : (CellSpace d × Vec d) × CellEdge d =>
          embedCell i + p.1.2) := measurable_const.add measurable_fst.snd
      have hk : Measurable (fun p : (CellSpace d × Vec d) × CellEdge d =>
          (p.2.1).val) := measurable_subtype_coe.comp measurable_snd.fst
      exact hbase.add hk
    have hind : Measurable (fun z : Vec d =>
        (box c r).indicator (fun _ : Vec d => (1 : ℝ)) z) :=
      measurable_const.indicator (box_measurable c r)
    exact hj.mul (hind.comp hsite)
  let η : Kernel (CellSpace d × Vec d) (CellEdge d) :=
    κ.comap (fun w : CellSpace d × Vec d => cellShift i w.1)
      ((continuous_cellShift i).measurable.comp measurable_fst)
  have hsm : StronglyMeasurable (fun w : CellSpace d × Vec d =>
      ∫ m : CellEdge d, g (w, m) ∂η w) :=
    hg_meas.stronglyMeasurable.integral_kernel_prod_right' (κ := η)
  have heq : (fun w : CellSpace d × Vec d => rowCutIntegral κ l c r i w) =
      (fun w : CellSpace d × Vec d => ∫ m : CellEdge d, g (w, m) ∂η w) := by
    funext w
    simp only [rowCutIntegral, g, η, Kernel.comap_apply]
  rw [heq]
  exact hsm.measurable

lemma boxDrift_ae_eq_sum_outer (u : CommonField R) [IsMarkovKernel κ]
    {p : ℝ} (hp : 1 ≤ p)
    (henergy : Integrable (edgeCost Subtype.val p)
      ((R : Measure (CellSpace d)) ⊗ₘ κ)) (l : Fin d)
    (c : Vec d) (r : ℝ) :
    (fun w : CellSpace d × Vec d => boxDrift κ l c r w) =ᵐ[
        (R : Measure (CellSpace d)).prod (phase d)]
      fun w : CellSpace d × Vec d =>
        (r ^ d)⁻¹ * ∑ i ∈ outerCells c r, rowCutIntegral κ l c r i w := by
  let P := (R : Measure (CellSpace d)).prod (phase d)
  have hphase : ∀ᵐ w : CellSpace d × Vec d ∂P, w.2 ∈ fundamentalCube d :=
    Measure.quasiMeasurePreserving_snd.ae
      (ae_restrict_mem (μ := volume) (measurableSet_fundamentalCube d))
  have hrowsR := ae_integrable_jump_coord_all_shifts (u := u) (κ := κ) hp henergy l
  have hrows : ∀ᵐ w : CellSpace d × Vec d ∂P, ∀ i : Grid d,
      Integrable (fun m : CellEdge d => jump Subtype.val m l)
        (κ (cellShift i w.1)) :=
    Measure.quasiMeasurePreserving_fst.ae hrowsR
  filter_upwards [hphase, hrows] with w hwphase hwrows
  rcases w with ⟨e, t⟩
  have hint := integral_restrict_glued_eq_sum_outer (κ := κ) c r hwphase hwrows
  have hint' : (∫ x in targetBox c r, ((x.2 - x.1) l)
      ∂(glued Subtype.val cellShift κ (e, t))) =
      ∑ i ∈ outerCells c r,
        ∫ x in targetBox c r, ((x.2 - x.1) l)
          ∂((κ (cellShift i e)).map (cellPairAt t i)) := by
    simpa [Prod.fst, Prod.snd] using hint
  change (r ^ d)⁻¹ * (∫ x in targetBox c r, ((x.2 - x.1) l)
      ∂(glued Subtype.val cellShift κ (e, t))) =
    (r ^ d)⁻¹ * ∑ i ∈ outerCells c r, rowCutIntegral κ l c r i (e, t)
  rw [hint']
  congr 1
  refine Finset.sum_congr rfl fun i _hi => ?_
  exact setIntegral_row_eq_cut (κ := κ) (e := e) (t := t) (i := i) (l := l)

lemma boxDrift_restrict_integrable_ae (u : CommonField R) [IsMarkovKernel κ]
    {p : ℝ} (hp : 1 ≤ p)
    (henergy : Integrable (edgeCost Subtype.val p)
      ((R : Measure (CellSpace d)) ⊗ₘ κ)) (l : Fin d)
    (c : Vec d) (r : ℝ) :
    ∀ᵐ w ∂((R : Measure (CellSpace d)).prod (phase d)),
      Integrable (fun x : Vec d × Vec d => ((x.2 - x.1) l))
        ((glued Subtype.val cellShift κ w).restrict (targetBox c r)) := by
  let P := (R : Measure (CellSpace d)).prod (phase d)
  have hphase : ∀ᵐ w : CellSpace d × Vec d ∂P, w.2 ∈ fundamentalCube d :=
    Measure.quasiMeasurePreserving_snd.ae
      (ae_restrict_mem (μ := volume) (measurableSet_fundamentalCube d))
  have hrowsR := ae_integrable_jump_coord_all_shifts (u := u) (κ := κ) hp henergy l
  have hrows : ∀ᵐ w : CellSpace d × Vec d ∂P, ∀ i : Grid d,
      Integrable (fun m : CellEdge d => jump Subtype.val m l)
        (κ (cellShift i w.1)) :=
    Measure.quasiMeasurePreserving_fst.ae hrowsR
  filter_upwards [hphase, hrows] with w hwphase hwrows
  rcases w with ⟨e, t⟩
  have hmeas_eq : (glued Subtype.val cellShift κ (e, t)).restrict (targetBox c r) =
      ∑ i ∈ outerCells c r,
        ((κ (cellShift i e)).map (cellPairAt t i)).restrict (targetBox c r) := by
    simpa [Prod.fst, Prod.snd] using
      restrict_glued_eq_sum_outer (κ := κ) c r hwphase
  rw [hmeas_eq]
  refine integrable_finsetSum_measure.mpr ?_
  intro i _hi
  exact (integrable_coord_cellPairAt_comp (κ := κ) (e := cellShift i e) (t := t)
    (i := i) (l := l) (hwrows i)).mono_measure Measure.restrict_le_self

lemma rowAbsDrift_nonneg [IsMarkovKernel κ] (l : Fin d) (e : CellSpace d) :
    0 ≤ rowAbsDrift κ l e :=
  integral_nonneg fun _m : CellEdge d => abs_nonneg _

lemma abs_sum_rpow_le_card {ι : Type*} (S : Finset ι) (f : ι → ℝ) {p : ℝ} (hp : 1 ≤ p) :
    |∑ i ∈ S, f i| ^ p ≤ (S.card : ℝ) ^ (p - 1) * ∑ i ∈ S, |f i| ^ p := by
  have hp0 : 0 ≤ p := le_trans zero_le_one hp
  have h1 : |∑ i ∈ S, f i| ≤ ∑ i ∈ S, |f i| :=
    Finset.abs_sum_le_sum_abs f S
  have h2 : |∑ i ∈ S, f i| ^ p ≤ (∑ i ∈ S, |f i|) ^ p :=
    Real.rpow_le_rpow (abs_nonneg _) h1 hp0
  have h3 := Real.rpow_sum_le_const_mul_sum_rpow (s := S) (f := f) hp
  exact h2.trans h3

lemma integrable_rowDrift_rpow_shift (u : CommonField R) [IsMarkovKernel κ]
    {p : ℝ} (hp : 1 ≤ p)
    (henergy : Integrable (edgeCost Subtype.val p)
      ((R : Measure (CellSpace d)) ⊗ₘ κ)) (l : Fin d) (i : Grid d) :
    Integrable (fun e => |rowDrift κ l (cellShift i e)| ^ p)
      (R : Measure (CellSpace d)) := by
  have h := (rowDrift_rpow_integrable_and_integral_le (R := R) (κ := κ) hp henergy l).1
  exact (u.properties.invariant i).integrable_comp_of_integrable h

lemma integrable_rowAbsDrift_rpow_shift (u : CommonField R) [IsMarkovKernel κ]
    {p : ℝ} (hp : 1 ≤ p)
    (henergy : Integrable (edgeCost Subtype.val p)
      ((R : Measure (CellSpace d)) ⊗ₘ κ)) (l : Fin d) (i : Grid d) :
    Integrable (fun e => |rowAbsDrift κ l (cellShift i e)| ^ p)
      (R : Measure (CellSpace d)) := by
  have h := (rowAbsDrift_rpow_integrable_and_integral_le (R := R) (κ := κ) hp henergy l).1
  exact (u.properties.invariant i).integrable_comp_of_integrable h

lemma aeStronglyMeasurable_boxDrift (u : CommonField R) [IsMarkovKernel κ]
    {p : ℝ} (hp : 1 ≤ p)
    (henergy : Integrable (edgeCost Subtype.val p)
      ((R : Measure (CellSpace d)) ⊗ₘ κ)) (l : Fin d)
    (c : Vec d) (r : ℝ) :
    AEStronglyMeasurable (fun w : CellSpace d × Vec d => boxDrift κ l c r w)
      ((R : Measure (CellSpace d)).prod (phase d)) := by
  let P := (R : Measure (CellSpace d)).prod (phase d)
  have hmeas : Measurable (fun w : CellSpace d × Vec d =>
      (r ^ d)⁻¹ * ∑ i ∈ outerCells c r, rowCutIntegral κ l c r i w) :=
    measurable_const.mul
      (Finset.measurable_sum _ fun i _ => measurable_rowCutIntegral c r l i)
  have heq := boxDrift_ae_eq_sum_outer (u := u) (κ := κ) (R := R) hp henergy l c r
  exact hmeas.aestronglyMeasurable.congr heq.symm

lemma boxDrift_rpow_bound_ae (u : CommonField R) [IsMarkovKernel κ]
    {p : ℝ} (hp : 1 ≤ p)
    (henergy : Integrable (edgeCost Subtype.val p)
      ((R : Measure (CellSpace d)) ⊗ₘ κ)) (l : Fin d)
    (c : Vec d) (r : ℝ) (hr : 5 ≤ r) :
    ∀ᵐ w ∂((R : Measure (CellSpace d)).prod (phase d)),
      |boxDrift κ l c r w| ^ p ≤
        (((r ^ d)⁻¹) ^ p * (2 : ℝ) ^ (p - 1)) *
          (((innerCells c r).card : ℝ) ^ (p - 1) *
              ∑ i ∈ innerCells c r,
                |rowDrift κ l (cellShift i w.1)| ^ p +
            ((badCells c r).card : ℝ) ^ (p - 1) *
              ∑ i ∈ badCells c r,
                |rowAbsDrift κ l (cellShift i w.1)| ^ p) := by
  let P := (R : Measure (CellSpace d)).prod (phase d)
  have hphase : ∀ᵐ w : CellSpace d × Vec d ∂P, w.2 ∈ fundamentalCube d :=
    Measure.quasiMeasurePreserving_snd.ae
      (ae_restrict_mem (μ := volume) (measurableSet_fundamentalCube d))
  have hrowsR := ae_integrable_jump_coord_all_shifts (u := u) (κ := κ) hp henergy l
  have hrows : ∀ᵐ w : CellSpace d × Vec d ∂P, ∀ i : Grid d,
      Integrable (fun m : CellEdge d => jump Subtype.val m l)
        (κ (cellShift i w.1)) :=
    Measure.quasiMeasurePreserving_fst.ae hrowsR
  have hp0 : 0 ≤ p := le_trans zero_le_one hp
  filter_upwards [hphase, hrows] with w hwphase hwrows
  rcases w with ⟨e, t⟩
  have hbase := abs_boxDrift_le_of_rows (κ := κ) (c := c) (r := r) (e := e) (t := t) (l := l)
    hwphase hr hwrows
  let A : ℝ := |∑ i ∈ innerCells c r, rowDrift κ l (cellShift i e)|
  let B : ℝ := ∑ i ∈ badCells c r, rowAbsDrift κ l (cellShift i e)
  have hA_nonneg : 0 ≤ A := abs_nonneg _
  have hB_nonneg : 0 ≤ B := Finset.sum_nonneg fun i _ => rowAbsDrift_nonneg l _
  have hr0 : 0 ≤ r := by linarith
  have hcoef_nonneg : 0 ≤ (r ^ d)⁻¹ := inv_nonneg.mpr (pow_nonneg hr0 d)
  have hbase' : |boxDrift κ l c r (e, t)| ≤ (r ^ d)⁻¹ * (A + B) := by
    simpa [A, B] using hbase
  have h1 : |boxDrift κ l c r (e, t)| ^ p ≤ ((r ^ d)⁻¹ * (A + B)) ^ p :=
    Real.rpow_le_rpow (abs_nonneg _) hbase' hp0
  have h2 : ((r ^ d)⁻¹ * (A + B)) ^ p = ((r ^ d)⁻¹) ^ p * (A + B) ^ p :=
    Real.mul_rpow hcoef_nonneg (add_nonneg hA_nonneg hB_nonneg)
  have h3 : (A + B) ^ p ≤ (2 : ℝ) ^ (p - 1) * (A ^ p + B ^ p) := by
    have h := abs_add_rpow_le hp A B
    simpa [abs_of_nonneg hA_nonneg, abs_of_nonneg (add_nonneg hA_nonneg hB_nonneg),
      abs_of_nonneg hB_nonneg] using h
  have h4 : A ^ p ≤ ((innerCells c r).card : ℝ) ^ (p - 1) *
      ∑ i ∈ innerCells c r, |rowDrift κ l (cellShift i e)| ^ p := by
    simpa [A] using abs_sum_rpow_le_card (innerCells c r)
      (fun i => rowDrift κ l (cellShift i e)) hp
  have h5 : B ^ p ≤ ((badCells c r).card : ℝ) ^ (p - 1) *
      ∑ i ∈ badCells c r, |rowAbsDrift κ l (cellShift i e)| ^ p := by
    have h := abs_sum_rpow_le_card (badCells c r)
      (fun i => rowAbsDrift κ l (cellShift i e)) hp
    simpa [B, abs_of_nonneg hB_nonneg] using h
  have hc0 : 0 ≤ ((r ^ d)⁻¹) ^ p := Real.rpow_nonneg hcoef_nonneg p
  have hc2 : 0 ≤ (2 : ℝ) ^ (p - 1) := Real.rpow_nonneg (by norm_num) _
  calc
    |boxDrift κ l c r (e, t)| ^ p
        ≤ ((r ^ d)⁻¹) ^ p * (A + B) ^ p := by rw [← h2]; exact h1
    _ ≤ ((r ^ d)⁻¹) ^ p * ((2 : ℝ) ^ (p - 1) * (A ^ p + B ^ p)) :=
      mul_le_mul_of_nonneg_left h3 hc0
    _ = (((r ^ d)⁻¹) ^ p * (2 : ℝ) ^ (p - 1)) * (A ^ p + B ^ p) := by ring
    _ ≤ (((r ^ d)⁻¹) ^ p * (2 : ℝ) ^ (p - 1)) *
          (((innerCells c r).card : ℝ) ^ (p - 1) *
              ∑ i ∈ innerCells c r, |rowDrift κ l (cellShift i e)| ^ p +
            ((badCells c r).card : ℝ) ^ (p - 1) *
              ∑ i ∈ badCells c r,
                |rowAbsDrift κ l (cellShift i e)| ^ p) := by
      refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hc0 hc2)
      exact add_le_add h4 h5

lemma integrable_boxDrift_bound (u : CommonField R) [IsMarkovKernel κ]
    {p : ℝ} (hp : 1 ≤ p)
    (henergy : Integrable (edgeCost Subtype.val p)
      ((R : Measure (CellSpace d)) ⊗ₘ κ)) (l : Fin d)
    (c : Vec d) (r : ℝ) :
    Integrable (fun w : CellSpace d × Vec d =>
      (((r ^ d)⁻¹) ^ p * (2 : ℝ) ^ (p - 1)) *
        (((innerCells c r).card : ℝ) ^ (p - 1) *
            ∑ i ∈ innerCells c r,
              |rowDrift κ l (cellShift i w.1)| ^ p +
          ((badCells c r).card : ℝ) ^ (p - 1) *
            ∑ i ∈ badCells c r,
              |rowAbsDrift κ l (cellShift i w.1)| ^ p))
      ((R : Measure (CellSpace d)).prod (phase d)) := by
  let μ := (R : Measure (CellSpace d))
  let g : CellSpace d → ℝ := fun e =>
    (((innerCells c r).card : ℝ) ^ (p - 1) *
        ∑ i ∈ innerCells c r, |rowDrift κ l (cellShift i e)| ^ p) +
      ((badCells c r).card : ℝ) ^ (p - 1) *
        ∑ i ∈ badCells c r, |rowAbsDrift κ l (cellShift i e)| ^ p
  have hI : Integrable (fun e : CellSpace d =>
      ((innerCells c r).card : ℝ) ^ (p - 1) *
        ∑ i ∈ innerCells c r, |rowDrift κ l (cellShift i e)| ^ p) μ :=
    Integrable.const_mul
      (integrable_finsetSum _ fun i _ => integrable_rowDrift_rpow_shift u hp henergy l i) _
  have hB : Integrable (fun e : CellSpace d =>
      ((badCells c r).card : ℝ) ^ (p - 1) *
        ∑ i ∈ badCells c r, |rowAbsDrift κ l (cellShift i e)| ^ p) μ :=
    Integrable.const_mul
      (integrable_finsetSum _ fun i _ => integrable_rowAbsDrift_rpow_shift u hp henergy l i) _
  have hg : Integrable g μ := hI.add hB
  have hg' : Integrable (fun w : CellSpace d × Vec d =>
      (((r ^ d)⁻¹) ^ p * (2 : ℝ) ^ (p - 1)) * g w.1)
      (μ.prod (phase d)) := by
    have h := (Integrable.const_mul hg (((r ^ d)⁻¹) ^ p * (2 : ℝ) ^ (p - 1)))
    exact h.comp_fst (phase d)
  simpa [g, mul_assoc] using hg'

lemma boxDrift_rpow_integrable (u : CommonField R) [IsMarkovKernel κ]
    {p : ℝ} (hp : 1 ≤ p)
    (henergy : Integrable (edgeCost Subtype.val p)
      ((R : Measure (CellSpace d)) ⊗ₘ κ)) (l : Fin d)
    (c : Vec d) (r : ℝ) (hr : 5 ≤ r) :
    Integrable (fun w : CellSpace d × Vec d => |boxDrift κ l c r w| ^ p)
      ((R : Measure (CellSpace d)).prod (phase d)) := by
  let P := (R : Measure (CellSpace d)).prod (phase d)
  have hmeas0 := aeStronglyMeasurable_boxDrift (u := u) (κ := κ) hp henergy l c r
  have hmeas : AEStronglyMeasurable
      (fun w : CellSpace d × Vec d => |boxDrift κ l c r w| ^ p) P :=
    ((Real.continuous_rpow_const (le_trans zero_le_one hp)).comp continuous_abs).comp_aestronglyMeasurable
      hmeas0
  have hbound := boxDrift_rpow_bound_ae (u := u) (κ := κ) hp henergy l c r hr
  have hint := integrable_boxDrift_bound (u := u) (κ := κ) hp henergy l c r
  refine Integrable.mono' hint hmeas ?_
  filter_upwards [hbound] with w hw
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
  exact hw

lemma innerCells_card_le_rpow (c : Vec d) {r : ℝ} (hr : 1 ≤ r) :
    ((innerCells c r).card : ℝ) ≤ (2 : ℝ) ^ d * r ^ d := by
  have hr0 : 0 ≤ r := by linarith
  rw [card_innerCells]
  by_cases h3 : 3 ≤ Nat.ceil r
  · have hbase : (Nat.ceil r - 3) ≤ Nat.ceil r := by omega
    have hpowNat : (Nat.ceil r - 3) ^ d ≤ (Nat.ceil r) ^ d :=
      Nat.pow_le_pow_left hbase d
    have hpowR : (((Nat.ceil r - 3) ^ d : ℕ) : ℝ) ≤ ((Nat.ceil r : ℕ) : ℝ) ^ d := by
      exact_mod_cast hpowNat
    have hNlt : ((Nat.ceil r : ℕ) : ℝ) < r + 1 := Nat.ceil_lt_add_one hr0
    have hNle : ((Nat.ceil r : ℕ) : ℝ) ≤ 2 * r := by linarith
    have hNpow : ((Nat.ceil r : ℕ) : ℝ) ^ d ≤ (2 * r) ^ d :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hNle d
    calc
      (((Nat.ceil r - 3) ^ d : ℕ) : ℝ) ≤ ((Nat.ceil r : ℕ) : ℝ) ^ d := hpowR
      _ ≤ (2 * r) ^ d := hNpow
      _ = (2 : ℝ) ^ d * r ^ d := by rw [mul_pow]
  · have hzero : Nat.ceil r - 3 = 0 := by omega
    by_cases hd0 : d = 0
    · subst d
      norm_num [hzero]
    · have h0 : (0 : ℕ) ^ d = 0 := zero_pow hd0
      rw [hzero]
      simp only [h0, Nat.cast_zero]
      positivity

lemma innerCells_card_pos {c : Vec d} {r : ℝ} (hr : 5 ≤ r) (_hd : 1 ≤ d) :
    0 < (innerCells c r).card := by
  have hceil4 : 4 ≤ Nat.ceil r := by
    have h : (4 : ℝ) ≤ Nat.ceil r := by
      have h1 : (4 : ℝ) ≤ r := by linarith
      exact h1.trans (Nat.le_ceil r)
    exact_mod_cast h
  rw [card_innerCells]
  have hbase : 1 ≤ Nat.ceil r - 3 := by omega
  exact Nat.pow_pos (Nat.lt_of_lt_of_le Nat.zero_lt_one hbase)

lemma innerCells_card_tendsto (c : ℕ → Vec d) {r : ℕ → ℝ}
    (hr : Tendsto r atTop atTop) (hd : 1 ≤ d) :
    Tendsto (fun n => (innerCells (c n) (r n)).card) atTop atTop := by
  have hNtop : Tendsto (fun n => Nat.ceil (r n)) atTop atTop := by
    refine tendsto_atTop.mpr ?_
    intro M
    filter_upwards [hr.eventually (eventually_ge_atTop ((M : ℝ) + 3))] with n hn
    have hle : (M : ℝ) + 3 ≤ (Nat.ceil (r n) : ℝ) := hn.trans (Nat.le_ceil (r n))
    have hle' : M + 3 ≤ Nat.ceil (r n) := by exact_mod_cast hle
    omega
  refine tendsto_atTop.mpr ?_
  intro M
  have hlarge : ∀ᶠ n in atTop, M + 4 ≤ Nat.ceil (r n) := by
    filter_upwards [hNtop.eventually (eventually_ge_atTop (M + 4))] with n hn
    exact hn
  filter_upwards [hlarge] with n hn
  rw [card_innerCells]
  have hbase : 1 ≤ Nat.ceil (r n) - 3 := by omega
  have hle : M ≤ (Nat.ceil (r n) - 3) ^ d := by
    have h1 : M ≤ Nat.ceil (r n) - 3 := by omega
    have hdpos : 0 < d := by omega
    have h2 : Nat.ceil (r n) - 3 ≤ (Nat.ceil (r n) - 3) ^ d := by
      exact Nat.le_self_pow (Nat.pos_iff_ne_zero.mp hdpos) (Nat.ceil (r n) - 3)
    exact h1.trans h2
  exact hle

lemma badCells_card_div_rpow_le (c : Vec d) {r : ℝ} (hr : 5 ≤ r) (hd : 1 ≤ d) :
    ((badCells c r).card : ℝ) / r ^ d ≤
      ((d : ℝ) * (5 * (4 : ℝ) ^ (d - 1))) / r := by
  have hr0 : 0 ≤ r := by linarith
  have hr1 : 1 ≤ r := by linarith
  have hN3 : 3 ≤ Nat.ceil r := by
    have h : (3 : ℝ) ≤ Nat.ceil r := by
      have h1 : (3 : ℝ) ≤ r := by linarith
      exact h1.trans (Nat.le_ceil r)
    exact_mod_cast h
  have hcardNat := card_badCells_le c r hN3
  have hcardR : ((badCells c r).card : ℝ) ≤
      (d : ℝ) * (5 * (((Nat.ceil r : ℕ) : ℝ) + 2) ^ (d - 1)) := by
    exact_mod_cast hcardNat
  have hNlt : ((Nat.ceil r : ℕ) : ℝ) < r + 1 := Nat.ceil_lt_add_one hr0
  have hNle : ((Nat.ceil r : ℕ) : ℝ) + 2 ≤ 4 * r := by linarith
  have hpow : (((Nat.ceil r : ℕ) : ℝ) + 2) ^ (d - 1) ≤ (4 * r) ^ (d - 1) :=
    pow_le_pow_left₀ (by positivity) hNle (d - 1)
  have hcard2 : ((badCells c r).card : ℝ) ≤
      ((d : ℝ) * (5 * (4 : ℝ) ^ (d - 1))) * r ^ (d - 1) := by
    refine hcardR.trans ?_
    have hbase_nonneg : 0 ≤ ((Nat.ceil r : ℕ) : ℝ) + 2 := by positivity
    have hd5_nonneg : 0 ≤ (d : ℝ) * 5 := by positivity
    have := mul_le_mul_of_nonneg_left hpow hd5_nonneg
    calc
      (d : ℝ) * (5 * (((Nat.ceil r : ℕ) : ℝ) + 2) ^ (d - 1))
          = ((d : ℝ) * 5) * (((Nat.ceil r : ℕ) : ℝ) + 2) ^ (d - 1) := by ring
      _ ≤ ((d : ℝ) * 5) * (4 * r) ^ (d - 1) := this
      _ = ((d : ℝ) * (5 * (4 : ℝ) ^ (d - 1))) * r ^ (d - 1) := by
        rw [mul_pow]
        ring
  rw [div_le_div_iff₀ (pow_pos (by linarith : 0 < r) d) (by linarith : 0 < r)]
  have hpow_succ : r ^ (d - 1) * r = r ^ d := by
    rw [← pow_succ, Nat.sub_add_cancel hd]
  calc
    ((badCells c r).card : ℝ) * r
        ≤ (((d : ℝ) * (5 * (4 : ℝ) ^ (d - 1))) * r ^ (d - 1)) * r :=
      mul_le_mul_of_nonneg_right hcard2 hr0
    _ = ((d : ℝ) * (5 * (4 : ℝ) ^ (d - 1))) * (r ^ (d - 1) * r) := by ring
    _ = ((d : ℝ) * (5 * (4 : ℝ) ^ (d - 1))) * r ^ d := by rw [hpow_succ]

lemma integral_prod_fst_eq {μ : Measure (CellSpace d)} [IsProbabilityMeasure μ]
    (g : CellSpace d → ℝ) (hg : Integrable g μ) :
    (∫ w : CellSpace d × Vec d, g w.1 ∂(μ.prod (phase d))) = ∫ e, g e ∂μ := by
  rw [MeasureTheory.integral_prod (f := fun w : CellSpace d × Vec d => g w.1)
    (hg.comp_fst (phase d))]
  simp only [integral_const, probReal_univ, one_smul]

lemma rpow_sub_one_mul {x : ℝ} (hx : 0 ≤ x) {p : ℝ} (hp : 1 ≤ p) :
    x ^ (p - 1) * x = x ^ p := by
  rcases eq_or_lt_of_le hx with h | h
  · rw [← h]
    by_cases hp1 : p = 1
    · subst p; norm_num
    · have hpm1 : p - 1 ≠ 0 := by intro h0; apply hp1; linarith [h0]
      have hpne : p ≠ 0 := by intro h0; subst p; linarith
      simp [Real.zero_rpow hpm1, Real.zero_rpow hpne]
  · calc
      x ^ (p - 1) * x = x ^ (p - 1) * x ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = x ^ ((p - 1) + 1) := by rw [← Real.rpow_add h]
      _ = x ^ p := by congr 1; ring

lemma boxDrift_rpow_le_terms_ae (u : CommonField R) [IsMarkovKernel κ]
    {p : ℝ} (hp : 1 ≤ p)
    (henergy : Integrable (edgeCost Subtype.val p)
      ((R : Measure (CellSpace d)) ⊗ₘ κ)) (l : Fin d)
    (c : Vec d) (r : ℝ) (hr : 5 ≤ r) :
    ∀ᵐ w ∂((R : Measure (CellSpace d)).prod (phase d)),
      |boxDrift κ l c r w| ^ p ≤ (2 : ℝ) ^ (p - 1) *
        (|(r ^ d)⁻¹ * ∑ i ∈ innerCells c r,
              rowDrift κ l (cellShift i w.1)| ^ p +
          |(r ^ d)⁻¹ * ∑ i ∈ badCells c r,
              rowAbsDrift κ l (cellShift i w.1)| ^ p) := by
  let P := (R : Measure (CellSpace d)).prod (phase d)
  have hphase : ∀ᵐ w : CellSpace d × Vec d ∂P, w.2 ∈ fundamentalCube d :=
    Measure.quasiMeasurePreserving_snd.ae
      (ae_restrict_mem (μ := volume) (measurableSet_fundamentalCube d))
  have hrowsR := ae_integrable_jump_coord_all_shifts (u := u) (κ := κ) hp henergy l
  have hrows : ∀ᵐ w : CellSpace d × Vec d ∂P, ∀ i : Grid d,
      Integrable (fun m : CellEdge d => jump Subtype.val m l)
        (κ (cellShift i w.1)) :=
    Measure.quasiMeasurePreserving_fst.ae hrowsR
  have hp0 : 0 ≤ p := le_trans zero_le_one hp
  filter_upwards [hphase, hrows] with w hwphase hwrows
  rcases w with ⟨e, t⟩
  have hbase := abs_boxDrift_le_of_rows (κ := κ) (c := c) (r := r) (e := e) (t := t)
    (l := l) hwphase hr hwrows
  let S : ℝ := ∑ i ∈ innerCells c r, rowDrift κ l (cellShift i e)
  let T : ℝ := ∑ i ∈ badCells c r, rowAbsDrift κ l (cellShift i e)
  have hT_nonneg : 0 ≤ T := Finset.sum_nonneg fun i _ => rowAbsDrift_nonneg l _
  have hr0 : 0 ≤ r := by linarith
  have hcoef_nonneg : 0 ≤ (r ^ d)⁻¹ := inv_nonneg.mpr (pow_nonneg hr0 d)
  have hbase' : |boxDrift κ l c r (e, t)| ≤
      |(r ^ d)⁻¹ * S| + |(r ^ d)⁻¹ * T| := by
    calc
      |boxDrift κ l c r (e, t)|
          ≤ (r ^ d)⁻¹ * (|S| + T) := by simpa [S, T] using hbase
      _ = (r ^ d)⁻¹ * |S| + (r ^ d)⁻¹ * T := by ring
      _ = |(r ^ d)⁻¹ * S| + |(r ^ d)⁻¹ * T| := by
        have hSabs : |(r ^ d)⁻¹ * S| = (r ^ d)⁻¹ * |S| := by
          rw [abs_mul, abs_of_nonneg hcoef_nonneg]
        have hTabs : |(r ^ d)⁻¹ * T| = (r ^ d)⁻¹ * T := by
          rw [abs_mul, abs_of_nonneg hcoef_nonneg, abs_of_nonneg hT_nonneg]
        rw [hSabs, hTabs]
  have h1 : |boxDrift κ l c r (e, t)| ^ p ≤
      (|(r ^ d)⁻¹ * S| + |(r ^ d)⁻¹ * T|) ^ p :=
    Real.rpow_le_rpow (abs_nonneg _) hbase' hp0
  have h2raw := abs_add_rpow_le hp |(r ^ d)⁻¹ * S| |(r ^ d)⁻¹ * T|
  have hA_nonneg : 0 ≤ |(r ^ d)⁻¹ * S| := abs_nonneg _
  have hB_nonneg : 0 ≤ |(r ^ d)⁻¹ * T| := abs_nonneg _
  have hsum_nonneg : 0 ≤ |(r ^ d)⁻¹ * S| + |(r ^ d)⁻¹ * T| :=
    add_nonneg hA_nonneg hB_nonneg
  have h3 : (|(r ^ d)⁻¹ * S| + |(r ^ d)⁻¹ * T|) ^ p ≤
      (2 : ℝ) ^ (p - 1) *
        (|(r ^ d)⁻¹ * S| ^ p + |(r ^ d)⁻¹ * T| ^ p) := by
    simpa only [abs_of_nonneg hsum_nonneg, abs_abs] using h2raw
  exact h1.trans (by simpa [S, T] using h3)

lemma inner_term_pointwise_le (f : CellSpace d → ℝ) (S : Finset (Grid d))
    {r C : ℝ} {p : ℝ} (hp0 : 0 ≤ p) (hrpos : 0 < r) (hcardpos : 0 < S.card)
    (hfactor_le : (S.card : ℝ) / r ^ d ≤ C) (e : CellSpace d) :
    |(r ^ d)⁻¹ * ∑ i ∈ S, f (cellShift i e)| ^ p ≤
      C ^ p * |blockAverage f S e| ^ p := by
  have hcardne : S.card ≠ 0 := Nat.pos_iff_ne_zero.mp hcardpos
  have hpowpos : 0 < r ^ d := pow_pos hrpos d
  have hfactor_nonneg : 0 ≤ (S.card : ℝ) / r ^ d := by positivity
  have hident : (r ^ d)⁻¹ * ∑ i ∈ S, f (cellShift i e) =
      (((S.card : ℝ) / r ^ d)) * blockAverage f S e := by
    unfold blockAverage
    field_simp [Nat.cast_ne_zero.mpr hcardne, hpowpos.ne']
  have hfactor_abs : |(S.card : ℝ) / r ^ d| = (S.card : ℝ) / r ^ d :=
    abs_of_nonneg hfactor_nonneg
  have hblock_nonneg : 0 ≤ |blockAverage f S e| ^ p :=
    Real.rpow_nonneg (abs_nonneg _) _
  rw [hident, abs_mul]
  rw [Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]
  have h1 : |(S.card : ℝ) / r ^ d| ^ p ≤ C ^ p := by
    rw [hfactor_abs]
    exact Real.rpow_le_rpow hfactor_nonneg hfactor_le hp0
  exact mul_le_mul_of_nonneg_right h1 hblock_nonneg

lemma inner_term_tendsto (u : CommonField R) (hd : 3 ≤ d) [IsMarkovKernel κ]
    {p : ℝ} (hp : 1 ≤ p)
    (henergy : Integrable (edgeCost Subtype.val p)
      ((R : Measure (CellSpace d)) ⊗ₘ κ))
    (hsymm : (jumpLaw (R : Measure (CellSpace d)) κ Subtype.val).map Neg.neg =
      jumpLaw (R : Measure (CellSpace d)) κ Subtype.val)
    (l : Fin d) (c : ℕ → Vec d) (r : ℕ → ℝ) (hr : Tendsto r atTop atTop) :
    Tendsto (fun n => ∫ e,
      |(r n ^ d)⁻¹ * ∑ i ∈ innerCells (c n) (r n),
        rowDrift κ l (cellShift i e)| ^ p ∂(R : Measure (CellSpace d)))
      atTop (𝓝 0) := by
  let μ := (R : Measure (CellSpace d))
  let S : ℕ → Finset (Grid d) := fun n => innerCells (c n) (r n)
  let f : CellSpace d → ℝ := rowDrift κ l
  let C : ℝ := (2 : ℝ) ^ d
  have hp0 : 0 ≤ p := le_trans zero_le_one hp
  have hd1 : 1 ≤ d := by omega
  have hcard : Tendsto (fun n => (S n).card) atTop atTop :=
    innerCells_card_tendsto c hr hd1
  have hbc := rowDrift_blockCancel (u := u) (κ := κ) hd hp henergy hsymm l S hcard
  have hupper_lim : Tendsto (fun n => C ^ p *
      ∫ e, |blockAverage f (S n) e| ^ p ∂μ) atTop (𝓝 0) := by
    have h := hbc.const_mul (C ^ p)
    simpa [mul_comm] using h
  have hm : Measurable f := measurable_rowDrift (d := d) (κ := κ) l
  have hfint : Integrable (fun e => |f e| ^ p) μ :=
    (rowDrift_rpow_integrable_and_integral_le (R := R) (κ := κ) hp henergy l).1
  have hr5 : ∀ᶠ n in atTop, 5 ≤ r n := hr.eventually (eventually_ge_atTop 5)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper_lim
    (Eventually.of_forall fun n => integral_nonneg fun e =>
      Real.rpow_nonneg (abs_nonneg _) _) ?_
  filter_upwards [hr5] with n hn
  have hrpos : 0 < r n := by linarith
  have hr1 : 1 ≤ r n := by linarith
  have hncard : 0 < (S n).card := innerCells_card_pos (c := c n) (r := r n) hn hd1
  have hncardne : (S n).card ≠ 0 := Nat.pos_iff_ne_zero.mp hncard
  have hcardRpos : 0 < ((S n).card : ℝ) := Nat.cast_pos.mpr hncard
  have hpowpos : 0 < (r n) ^ d := pow_pos hrpos d
  have hfactor_nonneg : 0 ≤ ((S n).card : ℝ) / (r n) ^ d := by positivity
  have hfactor_le : ((S n).card : ℝ) / (r n) ^ d ≤ C := by
    rw [div_le_iff₀ hpowpos]
    exact innerCells_card_le_rpow (c n) hr1
  have hmeas_left : AEStronglyMeasurable (fun e : CellSpace d =>
      |(r n ^ d)⁻¹ * ∑ i ∈ S n, f (cellShift i e)| ^ p) μ := by
    have hcont : Continuous (fun y : ℝ => |y| ^ p) :=
      (Real.continuous_rpow_const hp0).comp continuous_abs
    have hsum : Measurable (fun e : CellSpace d =>
        ∑ i ∈ S n, f (cellShift i e)) :=
      Finset.measurable_sum _ fun i _ =>
        hm.comp (continuous_cellShift i).measurable
    exact (hcont.measurable.comp (measurable_const.mul hsum)).aestronglyMeasurable
  have hblock_int : Integrable (fun e => |blockAverage f (S n) e| ^ p) μ :=
    integrable_abs_blockAverage_rpow_of_integrable u.properties.invariant hm hp
      hfint (S n) hncardne
  have hupper_int : Integrable (fun e => C ^ p *
      |blockAverage f (S n) e| ^ p) μ := hblock_int.const_mul _
  have hleft_int : Integrable (fun e : CellSpace d =>
      |(r n ^ d)⁻¹ * ∑ i ∈ S n, f (cellShift i e)| ^ p) μ := by
    refine Integrable.mono' hupper_int hmeas_left ?_
    filter_upwards with e
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    exact inner_term_pointwise_le f (S n) hp0 hrpos hncard hfactor_le e
  have hle : (∫ e : CellSpace d,
      |(r n ^ d)⁻¹ * ∑ i ∈ S n, f (cellShift i e)| ^ p ∂μ) ≤
      ∫ e : CellSpace d, C ^ p * |blockAverage f (S n) e| ^ p ∂μ :=
    integral_mono_ae hleft_int hupper_int (Eventually.of_forall fun e =>
      inner_term_pointwise_le f (S n) hp0 hrpos hncard hfactor_le e)
  simpa [integral_const_mul] using hle

lemma bad_term_integral_bound (u : CommonField R) [IsMarkovKernel κ]
    {p : ℝ} (hp : 1 ≤ p)
    (henergy : Integrable (edgeCost Subtype.val p)
      ((R : Measure (CellSpace d)) ⊗ₘ κ)) (l : Fin d)
    (c : Vec d) (r : ℝ) (hr : 5 ≤ r) (hd1 : 1 ≤ d) :
    (∫ e : CellSpace d,
      |(r ^ d)⁻¹ * ∑ i ∈ badCells c r,
        rowAbsDrift κ l (cellShift i e)| ^ p ∂(R : Measure (CellSpace d))) ≤
      ((((d : ℝ) * (5 * (4 : ℝ) ^ (d - 1))) / r) ^ p) *
        ∫ x, edgeCost Subtype.val p x ∂((R : Measure (CellSpace d)) ⊗ₘ κ) := by
  let μ := (R : Measure (CellSpace d))
  let B := badCells c r
  let E0 := ∫ x, edgeCost Subtype.val p x ∂(μ ⊗ₘ κ)
  let coeff : ℝ := ((r ^ d)⁻¹) ^ p * ((B.card : ℝ) ^ (p - 1))
  have hp0 : 0 ≤ p := le_trans zero_le_one hp
  have hr0 : 0 ≤ r := by linarith
  have hrpos : 0 < r := by linarith
  have hpowpos : 0 < r ^ d := pow_pos hrpos d
  have hcoef_nonneg : 0 ≤ (r ^ d)⁻¹ := inv_nonneg.mpr (pow_nonneg hr0 d)
  have hE0_nonneg : 0 ≤ E0 :=
    integral_nonneg fun x => edgeCost_nonneg _ p x
  have hrow_base : (∫ e, |rowAbsDrift κ l e| ^ p ∂μ) ≤ E0 :=
    (rowAbsDrift_rpow_integrable_and_integral_le (R := R) (κ := κ) hp henergy l).2
  have hshift_eq : ∀ i : Grid d,
      (∫ e, |rowAbsDrift κ l (cellShift i e)| ^ p ∂μ) =
        ∫ e, |rowAbsDrift κ l e| ^ p ∂μ :=
    fun i => rowAbsDrift_shift_rpow_integral (u := u) (κ := κ) hp0 l i
  have hsum_le : (∑ i ∈ B, ∫ e, |rowAbsDrift κ l (cellShift i e)| ^ p ∂μ) ≤
      (B.card : ℝ) * E0 := by
    calc
      (∑ i ∈ B, ∫ e, |rowAbsDrift κ l (cellShift i e)| ^ p ∂μ)
          = ∑ i ∈ B, ∫ e, |rowAbsDrift κ l e| ^ p ∂μ := by
        refine Finset.sum_congr rfl fun i _ => hshift_eq i
      _ ≤ ∑ _i ∈ B, E0 := Finset.sum_le_sum fun i _ => hrow_base
      _ = (B.card : ℝ) * E0 := by simp
  have hpoint : ∀ e : CellSpace d,
      |(r ^ d)⁻¹ * ∑ i ∈ B, rowAbsDrift κ l (cellShift i e)| ^ p ≤
        coeff * ∑ i ∈ B, |rowAbsDrift κ l (cellShift i e)| ^ p := by
    intro e
    have h1 : |(r ^ d)⁻¹ * ∑ i ∈ B, rowAbsDrift κ l (cellShift i e)| ^ p =
        |(r ^ d)⁻¹| ^ p *
          |∑ i ∈ B, rowAbsDrift κ l (cellShift i e)| ^ p := by
      rw [abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]
    have h2 : |(r ^ d)⁻¹| ^ p = ((r ^ d)⁻¹) ^ p := by
      rw [abs_of_nonneg hcoef_nonneg]
    have h3 := abs_sum_rpow_le_card B
      (fun i : Grid d => rowAbsDrift κ l (cellShift i e)) hp
    rw [h1, h2]
    calc
      ((r ^ d)⁻¹) ^ p * |∑ i ∈ B, rowAbsDrift κ l (cellShift i e)| ^ p
          ≤ ((r ^ d)⁻¹) ^ p *
            ((B.card : ℝ) ^ (p - 1) *
              ∑ i ∈ B, |rowAbsDrift κ l (cellShift i e)| ^ p) :=
        mul_le_mul_of_nonneg_left h3 (Real.rpow_nonneg hcoef_nonneg p)
      _ = coeff * ∑ i ∈ B, |rowAbsDrift κ l (cellShift i e)| ^ p := by
        dsimp [coeff]; ring
  have hmeas_left : AEStronglyMeasurable (fun e : CellSpace d =>
      |(r ^ d)⁻¹ * ∑ i ∈ B, rowAbsDrift κ l (cellShift i e)| ^ p) μ := by
    have hcont : Continuous (fun y : ℝ => |y| ^ p) :=
      (Real.continuous_rpow_const hp0).comp continuous_abs
    have hsum : Measurable (fun e : CellSpace d =>
        ∑ i ∈ B, rowAbsDrift κ l (cellShift i e)) :=
      Finset.measurable_sum _ fun i _ =>
        (measurable_rowAbsDrift (d := d) (κ := κ) l).comp
          (continuous_cellShift i).measurable
    exact (hcont.measurable.comp (measurable_const.mul hsum)).aestronglyMeasurable
  have hRHS_int : Integrable (fun e : CellSpace d =>
      coeff * ∑ i ∈ B, |rowAbsDrift κ l (cellShift i e)| ^ p) μ :=
    Integrable.const_mul
      (integrable_finsetSum _ fun i _ =>
        integrable_rowAbsDrift_rpow_shift (u := u) (κ := κ) hp henergy l i) coeff
  have hleft_int : Integrable (fun e : CellSpace d =>
      |(r ^ d)⁻¹ * ∑ i ∈ B, rowAbsDrift κ l (cellShift i e)| ^ p) μ := by
    refine Integrable.mono' hRHS_int hmeas_left ?_
    filter_upwards with e
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    exact hpoint e
  have hle1 : (∫ e : CellSpace d,
      |(r ^ d)⁻¹ * ∑ i ∈ B, rowAbsDrift κ l (cellShift i e)| ^ p ∂μ) ≤
      ∫ e : CellSpace d,
        coeff * ∑ i ∈ B, |rowAbsDrift κ l (cellShift i e)| ^ p ∂μ :=
    integral_mono_ae hleft_int hRHS_int (Eventually.of_forall hpoint)
  have hRHS_eval : (∫ e : CellSpace d,
        coeff * ∑ i ∈ B, |rowAbsDrift κ l (cellShift i e)| ^ p ∂μ) =
      coeff * ∑ i ∈ B, ∫ e, |rowAbsDrift κ l (cellShift i e)| ^ p ∂μ := by
    rw [integral_const_mul]
    congr 1
    exact integral_finsetSum _ (fun i _ =>
      integrable_rowAbsDrift_rpow_shift (u := u) (κ := κ) hp henergy l i)
  have hle2 : coeff * ∑ i ∈ B, ∫ e, |rowAbsDrift κ l (cellShift i e)| ^ p ∂μ ≤
      coeff * ((B.card : ℝ) * E0) :=
    mul_le_mul_of_nonneg_left hsum_le (by positivity)
  -- algebra: coeff * (B.card * E0) = ((r^d)⁻¹ * B.card)^p * E0
  have hcoeff_alg : coeff * ((B.card : ℝ) * E0) =
      (((r ^ d)⁻¹ * (B.card : ℝ)) ^ p) * E0 := by
    have hB_nonneg : 0 ≤ (B.card : ℝ) := Nat.cast_nonneg _
    have hpred := rpow_sub_one_mul hB_nonneg hp
    have hmul := Real.mul_rpow (z := p) hcoef_nonneg hB_nonneg
    -- hmul : (((r^d)⁻¹)^p * B.card^p) = ((r^d)⁻¹ * B.card)^p? check orientation
    calc
      coeff * ((B.card : ℝ) * E0)
          = (((r ^ d)⁻¹) ^ p * ((B.card : ℝ) ^ p)) * E0 := by
        dsimp [coeff]
        rw [← hpred]
        ring
      _ = (((r ^ d)⁻¹ * (B.card : ℝ)) ^ p) * E0 := by
        rw [← hmul]
  have hratio : ((r ^ d)⁻¹ * (B.card : ℝ)) ≤
      ((d : ℝ) * (5 * (4 : ℝ) ^ (d - 1))) / r := by
    have h := badCells_card_div_rpow_le (c := c) hr hd1
    have hB_div : (B.card : ℝ) / (r ^ d) = (r ^ d)⁻¹ * (B.card : ℝ) := by
      rw [div_eq_mul_inv, mul_comm]
    rwa [hB_div] at h
  have hratio_pow : (((r ^ d)⁻¹ * (B.card : ℝ)) ^ p) ≤
      ((((d : ℝ) * (5 * (4 : ℝ) ^ (d - 1))) / r) ^ p) := by
    refine Real.rpow_le_rpow ?_ hratio hp0
    exact mul_nonneg hcoef_nonneg (Nat.cast_nonneg _)
  calc
    (∫ e : CellSpace d,
      |(r ^ d)⁻¹ * ∑ i ∈ B, rowAbsDrift κ l (cellShift i e)| ^ p ∂μ)
        ≤ ∫ e : CellSpace d,
            coeff * ∑ i ∈ B, |rowAbsDrift κ l (cellShift i e)| ^ p ∂μ := hle1
    _ = coeff * ∑ i ∈ B, ∫ e, |rowAbsDrift κ l (cellShift i e)| ^ p ∂μ := hRHS_eval
    _ ≤ coeff * ((B.card : ℝ) * E0) := hle2
    _ = (((r ^ d)⁻¹ * (B.card : ℝ)) ^ p) * E0 := hcoeff_alg
    _ ≤ ((((d : ℝ) * (5 * (4 : ℝ) ^ (d - 1))) / r) ^ p) * E0 :=
      mul_le_mul_of_nonneg_right hratio_pow hE0_nonneg

lemma bad_term_tendsto (u : CommonField R) (hd : 3 ≤ d) [IsMarkovKernel κ]
    {p : ℝ} (hp : 1 ≤ p)
    (henergy : Integrable (edgeCost Subtype.val p)
      ((R : Measure (CellSpace d)) ⊗ₘ κ)) (l : Fin d)
    (c : ℕ → Vec d) (r : ℕ → ℝ) (hr : Tendsto r atTop atTop) :
    Tendsto (fun n => ∫ e : CellSpace d,
      |(r n ^ d)⁻¹ * ∑ i ∈ badCells (c n) (r n),
        rowAbsDrift κ l (cellShift i e)| ^ p ∂(R : Measure (CellSpace d)))
      atTop (𝓝 0) := by
  let μ := (R : Measure (CellSpace d))
  let C : ℝ := (d : ℝ) * (5 * (4 : ℝ) ^ (d - 1))
  let E0 : ℝ := ∫ x, edgeCost Subtype.val p x ∂(μ ⊗ₘ κ)
  have hd1 : 1 ≤ d := by omega
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hp0 : 0 ≤ p := hp_pos.le
  have hE0_nonneg : 0 ≤ E0 :=
    integral_nonneg fun x => edgeCost_nonneg _ p x
  have hC_nonneg : 0 ≤ C := by
    dsimp [C]
    positivity
  have hCdiv : Tendsto (fun n => C / r n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hr
  have hpowlim : Tendsto (fun n => (C / r n) ^ p) atTop (𝓝 0) := by
    have hcont : Continuous (fun x : ℝ => x ^ p) := Real.continuous_rpow_const hp0
    have h := (hcont.tendsto (0 : ℝ)).comp hCdiv
    simpa [Function.comp_def, Real.zero_rpow (ne_of_gt hp_pos)] using h
  have hupper_lim : Tendsto (fun n => (C / r n) ^ p * E0) atTop (𝓝 0) := by
    simpa using hpowlim.mul_const E0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper_lim
    (Eventually.of_forall fun n => integral_nonneg fun e =>
      Real.rpow_nonneg (abs_nonneg _) _) ?_
  filter_upwards [hr.eventually (eventually_ge_atTop (5 : ℝ))] with n hn
  simpa [C, E0, μ] using
    bad_term_integral_bound (u := u) (R := R) (κ := κ) hp henergy l (c n) (r n) hn hd1

lemma integrable_scaled_finset_sum_rpow {ι : Type*} (S : Finset ι)
    (g : ι → CellSpace d → ℝ) (c0 : ℝ) {p : ℝ} (hp : 1 ≤ p)
    (hgm : ∀ i ∈ S, Measurable (g i))
    (hgi : ∀ i ∈ S, Integrable (fun e => |g i e| ^ p)
      (R : Measure (CellSpace d))) :
    Integrable (fun e : CellSpace d => |c0 * ∑ i ∈ S, g i e| ^ p)
      (R : Measure (CellSpace d)) := by
  let μ := (R : Measure (CellSpace d))
  have hp0 : 0 ≤ p := le_trans zero_le_one hp
  have hmeas : Measurable (fun e : CellSpace d =>
      |c0 * ∑ i ∈ S, g i e| ^ p) := by
    have hcont : Continuous (fun y : ℝ => |y| ^ p) :=
      (Real.continuous_rpow_const hp0).comp continuous_abs
    have hsum : Measurable (fun e : CellSpace d => ∑ i ∈ S, g i e) :=
      Finset.measurable_sum S hgm
    exact hcont.measurable.comp (measurable_const.mul hsum)
  have hsum_int : Integrable (fun e : CellSpace d =>
      |c0| ^ p * ((S.card : ℝ) ^ (p - 1) *
        ∑ i ∈ S, |g i e| ^ p)) μ := by
    refine Integrable.const_mul ?_ (|c0| ^ p)
    refine Integrable.const_mul ?_ ((S.card : ℝ) ^ (p - 1))
    exact integrable_finsetSum S hgi
  refine Integrable.mono' hsum_int hmeas.aestronglyMeasurable ?_
  filter_upwards with e
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
  have h1 : |c0 * ∑ i ∈ S, g i e| ^ p =
      |c0| ^ p * |∑ i ∈ S, g i e| ^ p := by
    rw [abs_mul, Real.mul_rpow (z := p) (abs_nonneg _) (abs_nonneg _)]
  rw [h1]
  have h2 := abs_sum_rpow_le_card S (fun i => g i e) hp
  calc
    |c0| ^ p * |∑ i ∈ S, g i e| ^ p
        ≤ |c0| ^ p * ((S.card : ℝ) ^ (p - 1) *
            ∑ i ∈ S, |g i e| ^ p) :=
      mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg (abs_nonneg _) p)

theorem boxDrift_tendsto (u : CommonField R) (hd : 3 ≤ d) [IsMarkovKernel κ]
    {p : ℝ} (hp : 1 ≤ p)
    (henergy : Integrable (edgeCost Subtype.val p)
      ((R : Measure (CellSpace d)) ⊗ₘ κ))
    (hsymm : (jumpLaw (R : Measure (CellSpace d)) κ Subtype.val).map Neg.neg =
      jumpLaw (R : Measure (CellSpace d)) κ Subtype.val)
    (l : Fin d) (c : ℕ → Vec d) (r : ℕ → ℝ) (hr : Tendsto r atTop atTop) :
    Tendsto (fun n => ∫ w : CellSpace d × Vec d,
      |boxDrift κ l (c n) (r n) w| ^ p
        ∂((R : Measure (CellSpace d)).prod (phase d))) atTop (𝓝 0) := by
  let μ := (R : Measure (CellSpace d))
  let P := μ.prod (phase d)
  let Cpow : ℝ := (2 : ℝ) ^ (p - 1)
  let A : ℕ → ℝ := fun n => ∫ e : CellSpace d,
    |(r n ^ d)⁻¹ * ∑ i ∈ innerCells (c n) (r n),
      rowDrift κ l (cellShift i e)| ^ p ∂μ
  let B : ℕ → ℝ := fun n => ∫ e : CellSpace d,
    |(r n ^ d)⁻¹ * ∑ i ∈ badCells (c n) (r n),
      rowAbsDrift κ l (cellShift i e)| ^ p ∂μ
  have hp0 : 0 ≤ p := le_trans zero_le_one hp
  have hA := inner_term_tendsto (u := u) (κ := κ) hd hp henergy hsymm l c r hr
  have hB := bad_term_tendsto (u := u) (κ := κ) hd hp henergy l c r hr
  have hupper_lim : Tendsto (fun n => Cpow * (A n + B n)) atTop (𝓝 0) := by
    have h := (hA.add hB).const_mul Cpow
    simpa only [A, B, mul_zero, add_zero] using h
  have hr5 : ∀ᶠ n in atTop, 5 ≤ r n := hr.eventually (eventually_ge_atTop 5)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper_lim
    (Eventually.of_forall fun n => integral_nonneg fun w =>
      Real.rpow_nonneg (abs_nonneg _) _) ?_
  filter_upwards [hr5] with n hn
  let gI : CellSpace d → ℝ := fun e =>
    |(r n ^ d)⁻¹ * ∑ i ∈ innerCells (c n) (r n),
      rowDrift κ l (cellShift i e)| ^ p
  let gB : CellSpace d → ℝ := fun e =>
    |(r n ^ d)⁻¹ * ∑ i ∈ badCells (c n) (r n),
      rowAbsDrift κ l (cellShift i e)| ^ p
  let g : CellSpace d → ℝ := fun e => Cpow * (gI e + gB e)
  have hmeas_rowDrift : ∀ i : Grid d, Measurable
      (fun e : CellSpace d => rowDrift κ l (cellShift i e)) :=
    fun i => (measurable_rowDrift (d := d) (κ := κ) l).comp
      (continuous_cellShift i).measurable
  have hmeas_rowAbs : ∀ i : Grid d, Measurable
      (fun e : CellSpace d => rowAbsDrift κ l (cellShift i e)) :=
    fun i => (measurable_rowAbsDrift (d := d) (κ := κ) l).comp
      (continuous_cellShift i).measurable
  have hI_int : Integrable gI μ := by
    dsimp [gI]
    exact integrable_scaled_finset_sum_rpow (R := R)
      (innerCells (c n) (r n)) (fun i e => rowDrift κ l (cellShift i e))
      ((r n ^ d)⁻¹) hp (fun i _ => hmeas_rowDrift i)
      (fun i _ => integrable_rowDrift_rpow_shift (u := u) (κ := κ) hp henergy l i)
  have hB_int : Integrable gB μ := by
    dsimp [gB]
    exact integrable_scaled_finset_sum_rpow (R := R)
      (badCells (c n) (r n)) (fun i e => rowAbsDrift κ l (cellShift i e))
      ((r n ^ d)⁻¹) hp (fun i _ => hmeas_rowAbs i)
      (fun i _ => integrable_rowAbsDrift_rpow_shift (u := u) (κ := κ) hp henergy l i)
  have hg_int : Integrable g μ := (hI_int.add hB_int).const_mul Cpow
  have hg_eval : (∫ e : CellSpace d, g e ∂μ) = Cpow * (A n + B n) := by
    dsimp [g, Cpow, A, B]
    rw [integral_const_mul, integral_add hI_int hB_int]
  have hF_int : Integrable (fun w : CellSpace d × Vec d => g w.1) P :=
    hg_int.comp_fst (phase d)
  have hF_eval : (∫ w : CellSpace d × Vec d, g w.1 ∂P) = Cpow * (A n + B n) := by
    rw [integral_prod_fst_eq (μ := μ) g hg_int]
    exact hg_eval
  have hbound_ae := boxDrift_rpow_le_terms_ae (u := u) (κ := κ) hp henergy l
    (c n) (r n) hn
  have hleft_int : Integrable (fun w : CellSpace d × Vec d =>
      |boxDrift κ l (c n) (r n) w| ^ p) P :=
    boxDrift_rpow_integrable (u := u) (κ := κ) hp henergy l (c n) (r n) hn
  have hle := integral_mono_ae hleft_int hF_int hbound_ae
  have hle' : (∫ w : CellSpace d × Vec d,
      |boxDrift κ l (c n) (r n) w| ^ p ∂P) ≤ Cpow * (A n + B n) := by
    calc
      (∫ w : CellSpace d × Vec d, |boxDrift κ l (c n) (r n) w| ^ p ∂P)
          ≤ ∫ w : CellSpace d × Vec d, g w.1 ∂P := hle
      _ = Cpow * (A n + B n) := hF_eval
  simpa [Cpow] using hle'

/-- Alias with the `L^p` suffix used in the request. -/
theorem boxDrift_tendsto_Lp (u : CommonField R) (hd : 3 ≤ d) [IsMarkovKernel κ]
    {p : ℝ} (hp : 1 ≤ p)
    (henergy : Integrable (edgeCost Subtype.val p)
      ((R : Measure (CellSpace d)) ⊗ₘ κ))
    (hsymm : (jumpLaw (R : Measure (CellSpace d)) κ Subtype.val).map Neg.neg =
      jumpLaw (R : Measure (CellSpace d)) κ Subtype.val)
    (l : Fin d) (c : ℕ → Vec d) (r : ℕ → ℝ) (hr : Tendsto r atTop atTop) :
    Tendsto (fun n => ∫ w : CellSpace d × Vec d,
      |boxDrift κ l (c n) (r n) w| ^ p
        ∂((R : Measure (CellSpace d)).prod (phase d))) atTop (𝓝 0) :=
  boxDrift_tendsto u hd hp henergy hsymm l c r hr

end
end SharpTorus
