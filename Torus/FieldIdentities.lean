module

public import Torus.LocalMeasurements
public import Torus.CommonLocal
public import Torus.Compat

@[expose] public section

namespace SharpTorus

open Filter MeasureTheory ProbabilityTheory TopologicalSpace OMA.S_arxiv_2307_10325
open scoped NNReal ENNReal BigOperators Topology BoundedContinuousFunction

noncomputable section

/-! ### Section 1: Axis-box mesh existence and `cellUniform`-null frontiers -/

/-- Construct a `BoxMesh d r δ` whose cells are half-open axis-parallel boxes `box v s`. -/
theorem exists_box_mesh_boxes (d : ℕ) {r δ : ℝ} (hr : 0 < r) (hδ : 0 < δ) :
    ∃ D : BoxMesh d r δ, ∀ i : Fin D.size, ∃ (v : Vec d) (s : ℝ), D.cell i = box v s := by
  have ht : Tendsto (fun n : ℕ => Real.sqrt d * (r / (n : ℝ))) atTop (𝓝 0) := by
    have H : Tendsto (fun n : ℕ => r / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    simpa only [mul_zero] using H.const_mul (Real.sqrt d)
  obtain ⟨n, hs, hn⟩ := ((ht.eventually (gt_mem_nhds hδ)).and (eventually_gt_atTop 0)).exists
  let s : ℝ := r / (n : ℝ)
  have h : 0 < s := div_pos hr (by positivity)
  have he : (n : ℝ) * s = r := mul_div_cancel₀ _ (by positivity)
  let I := Fin d → Fin n
  let v (i : I) (j : Fin d) : ℝ := ((i j).val : ℝ) * s
  have hc (i : I) : v i ∈ box (v i) s :=
    mem_box.mpr fun _ => ⟨le_rfl, lt_add_of_pos_right _ h⟩
  have sub (i : I) : box (v i) s ⊆ box (0 : Vec d) r := by
    intro x hx
    refine mem_box.mpr fun j => ?_
    obtain ⟨ha, hb⟩ := mem_box.mp hx j
    have hi : ((i j).val : ℝ) + 1 ≤ n := by exact_mod_cast (i j).isLt
    simp only [Pi.zero_apply, zero_add]
    refine ⟨le_trans (show 0 ≤ v i j from mul_nonneg (by positivity) h.le) ha, hb.trans_le ?_⟩
    simpa only [v, add_mul, one_mul, he] using mul_le_mul_of_nonneg_right hi h.le
  have index (x : Vec d) (i : I) (hx : x ∈ box (v i) s) (j : Fin d) :
      ⌊x j / s⌋₊ = (i j).val := by
    obtain ⟨ha, hb⟩ := mem_box.mp hx j
    have hx' : 0 ≤ x j := (show 0 ≤ v i j from mul_nonneg (by positivity) h.le).trans ha
    rw [Nat.floor_eq_iff (div_nonneg hx' h.le), le_div_iff₀ h, div_lt_iff₀ h, add_mul, one_mul]
    exact ⟨ha, hb⟩
  let e : Fin (Fintype.card I) ≃ I := (Fintype.equivFin I).symm
  let D : BoxMesh d r δ :=
    ⟨Fintype.card I, fun i => box (v (e i)) s, fun i => v (e i),
      fun _ => box_measurable _ _,
      by
        intro i j hij
        apply Set.disjoint_left.mpr
        intro x hi hj
        apply hij
        apply e.injective
        funext l
        exact Fin.ext ((index x _ hi l).symm.trans (index x _ hj l)),
      by
        apply Set.Subset.antisymm _ (Set.iUnion_subset fun _ => sub _)
        intro x hx
        have hx' (j : Fin d) : 0 ≤ x j ∧ x j < r := by simpa using mem_box.mp hx j
        have hn' (j : Fin d) : ⌊x j / s⌋₊ < n := by
          have hh : x j / s < (n : ℝ) := (div_lt_iff₀ h).mpr (by rw [he]; exact (hx' j).2)
          exact_mod_cast (Nat.floor_le (div_nonneg (hx' j).1 h.le)).trans_lt hh
        let i : I := fun j => ⟨⌊x j / s⌋₊, hn' j⟩
        refine Set.mem_iUnion.mpr ⟨e.symm i, ?_⟩
        rw [e.apply_symm_apply]
        refine mem_box.mpr fun j => ?_
        have hl := (le_div_iff₀ h).mp (Nat.floor_le (div_nonneg (hx' j).1 h.le))
        have hu := (div_lt_iff₀ h).mp (Nat.lt_floor_add_one (x j / s))
        rw [add_mul, one_mul] at hu
        exact ⟨hl, hu⟩,
      fun _ => hc _,
      fun i x hx => (box_diameter _ h.le x hx _ (hc _)).trans (le_of_lt hs)⟩
  exact ⟨D, fun i => ⟨v (e i), s, rfl⟩⟩

lemma phase_hyperplane_eq_zero {d : ℕ} (l : Fin d) (c : ℝ) :
    phase d {x : Vec d | x l = c} = 0 := by
  have hm : MeasurableSet {x : Vec d | x l = c} :=
    measurableSet_eq_fun (measurable_pi_apply l) measurable_const
  rw [phase, Measure.restrict_apply hm]
  have hinter : {x : Vec d | x l = c} ∩ fundamentalCube d =
      Set.univ.pi (fun m : Fin d => if m = l then Set.Ico (0 : ℝ) 1 ∩ {c} else Set.Ico (0 : ℝ) 1) := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, fundamentalCube, Set.mem_univ_pi]
    constructor
    · rintro ⟨hxl, hx⟩ m
      by_cases hml : m = l
      · subst hml
        simp only [↓reduceIte, Set.mem_inter_iff, Set.mem_Ico, Set.mem_singleton_iff]
        exact ⟨hx m, hxl⟩
      · simp [hml, hx m]
    · intro h
      refine ⟨?_, fun m => ?_⟩
      · have hl := h l
        simp only [↓reduceIte, Set.mem_inter_iff, Set.mem_singleton_iff] at hl
        exact hl.2
      · have hm' := h m
        by_cases hml : m = l
        · subst hml
          simp only [↓reduceIte, Set.mem_inter_iff] at hm'
          exact hm'.1
        · simpa [hml] using hm'
  rw [hinter, volume_pi, Measure.pi_pi]
  refine Finset.prod_eq_zero (Finset.mem_univ l) ?_
  simp only [↓reduceIte]
  exact measure_mono_null Set.inter_subset_right Real.volume_singleton

lemma cellUniform_frontier_site_preimage_box {d : ℕ} (t : Vec d) (j : Grid d)
    (v : Vec d) (s : ℝ) :
    cellUniform d (frontier ((site (Subtype.val : UnitCell d → Vec d) t j) ⁻¹' box v s)) = 0 := by
  let w : Vec d := v - embedCell j - t
  have hpre : (site (Subtype.val : UnitCell d → Vec d) t j) ⁻¹' box v s =
      (Subtype.val : UnitCell d → Vec d) ⁻¹' box w s := by
    ext k
    simp only [Set.mem_preimage, site, mem_box, Pi.add_apply, Pi.sub_apply, w]
    exact forall_congr' fun l => ⟨fun h => ⟨by linarith, by linarith⟩,
      fun h => ⟨by linarith, by linarith⟩⟩
  rw [hpre]
  let O : Set (Vec d) := Set.univ.pi fun l : Fin d => Set.Ioo (w l) (w l + s)
  let K : Set (Vec d) := Set.univ.pi fun l : Fin d => Set.Icc (w l) (w l + s)
  have hO_open : IsOpen O := isOpen_set_pi Set.finite_univ fun _ _ => isOpen_Ioo
  have hK_closed : IsClosed K := isClosed_set_pi fun _ _ => isClosed_Icc
  have hO_sub : O ⊆ box w s := fun x hx => mem_box.mpr fun l =>
    ⟨(hx l (Set.mem_univ l)).1.le, (hx l (Set.mem_univ l)).2⟩
  have hK_sup : box w s ⊆ K := fun x hx l _ =>
    ⟨(mem_box.mp hx l).1, (mem_box.mp hx l).2.le⟩
  have hcl : closure ((Subtype.val : UnitCell d → Vec d) ⁻¹' box w s) ⊆ Subtype.val ⁻¹' K :=
    closure_minimal (Set.preimage_mono hK_sup) (hK_closed.preimage continuous_subtypeVal)
  have hint : (Subtype.val : UnitCell d → Vec d) ⁻¹' O ⊆
      interior ((Subtype.val : UnitCell d → Vec d) ⁻¹' box w s) :=
    interior_maximal (Set.preimage_mono hO_sub) (hO_open.preimage continuous_subtypeVal)
  have hfr_sub : frontier ((Subtype.val : UnitCell d → Vec d) ⁻¹' box w s) ⊆
      (Subtype.val : UnitCell d → Vec d) ⁻¹'
        ⋃ l : Fin d, ({x : Vec d | x l = w l} ∪ {x : Vec d | x l = w l + s}) := by
    intro k hk
    have hkK : k.val ∈ K := hcl hk.1
    have hkO : k.val ∉ O := fun h => hk.2 (hint h)
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_union, Set.mem_ofPred_eq]
    by_contra hall
    push Not at hall
    apply hkO
    intro l _
    have h1 := hkK l (Set.mem_univ l)
    exact ⟨lt_of_le_of_ne h1.1 (Ne.symm (hall l).1), lt_of_le_of_ne h1.2 (hall l).2⟩
  refine measure_mono_null hfr_sub ?_
  have hH_meas : MeasurableSet
      (⋃ l : Fin d, ({x : Vec d | x l = w l} ∪ {x : Vec d | x l = w l + s})) :=
    MeasurableSet.iUnion fun l =>
      (measurableSet_eq_fun (measurable_pi_apply l) measurable_const).union
        (measurableSet_eq_fun (measurable_pi_apply l) measurable_const)
  rw [← Measure.map_apply measurable_subtype_coe hH_meas, cellUniform_map d]
  refine measure_iUnion_null fun l => ?_
  exact measure_union_null (phase_hyperplane_eq_zero l (w l))
    (phase_hyperplane_eq_zero l (w l + s))

/-! ### Section 2: Finite grid support of `assembled` on `box 0 r` and measurability -/

/-- Finite grid box covering all cells whose shifted copy meets `box 0 r` for any
`t ∈ fundamentalCube d`. -/
def activeCells (d : ℕ) (r : ℝ) : Finset (Grid d) :=
  Fintype.piFinset fun _ : Fin d => Finset.Icc (-2 : ℤ) ((Nat.ceil r : ℤ) + 1)

lemma mem_activeCells_iff {d : ℕ} {r : ℝ} {j : Grid d} :
    j ∈ activeCells d r ↔ ∀ l : Fin d, (-2 : ℤ) ≤ j l ∧ j l ≤ (Nat.ceil r : ℤ) + 1 := by
  simp only [activeCells, Fintype.mem_piFinset, Finset.mem_Icc]

lemma site_preimage_eq_empty_of_not_mem_activeCells {d : ℕ} {r : ℝ} {t : Vec d}
    (ht : t ∈ fundamentalCube d) {A : Set (Vec d)} (hA : A ⊆ box (0 : Vec d) r)
    {j : Grid d} (hj : j ∉ activeCells d r) :
    (site (Subtype.val : UnitCell d → Vec d) t j) ⁻¹' A = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  intro k hk
  have hmem := mem_box.mp (hA hk)
  apply hj
  rw [mem_activeCells_iff]
  intro l
  have htl := ht l
  have hkl := k.property l (Set.mem_univ l)
  have hml := hmem l
  simp only [site, embedCell, Pi.add_apply, Pi.zero_apply, zero_add] at hml
  have hceil : r ≤ (Nat.ceil r : ℝ) := Nat.le_ceil r
  constructor
  · have hgt : (-2 : ℝ) < (j l : ℝ) := by linarith [htl.2, hkl.2, hml.1]
    exact_mod_cast hgt.le
  · have hlt : (j l : ℝ) < (Nat.ceil r : ℝ) := by linarith [htl.1, hkl.1, hml.2, hceil]
    have hle : (j l : ℝ) ≤ ((Nat.ceil r : ℤ) + 1 : ℤ) := by push_cast; linarith
    exact_mod_cast hle

lemma assembled_apply_eq_finsetSum {d : ℕ} {r : ℝ} {t : Vec d} (ht : t ∈ fundamentalCube d)
    {A : Set (Vec d)} (hA_meas : MeasurableSet A) (hA_sub : A ⊆ box (0 : Vec d) r)
    (e : CellSpace d) :
    assembled (Subtype.val : UnitCell d → Vec d) cellShift (cellKernel d) (e, t) A =
      ∑ j ∈ activeCells d r,
        decodeCell (e j) ((site (Subtype.val : UnitCell d → Vec d) t j) ⁻¹' A) := by
  unfold assembled
  rw [Measure.sum_apply _ hA_meas]
  have hterm : ∀ j : Grid d,
      (cellKernel d (cellShift j e)).map (site (Subtype.val : UnitCell d → Vec d) t j) A =
        decodeCell (e j) ((site (Subtype.val : UnitCell d → Vec d) t j) ⁻¹' A) := fun j => by
    rw [Measure.map_apply (measurable_site measurable_subtype_coe t j) hA_meas]
    change decodeCell (cellShift j e 0) _ = _
    simp [cellShift]
  simp_rw [hterm]
  refine tsum_eq_sum fun j hj => ?_
  rw [site_preimage_eq_empty_of_not_mem_activeCells ht hA_sub hj, measure_empty]

lemma assembled_cellMass_eq_finsetSum {d m : ℕ} {r : ℝ} {t : Vec d} (ht : t ∈ fundamentalCube d)
    {A : Fin m → Set (Vec d)} (hA_meas : ∀ i, MeasurableSet (A i))
    (hA_sub : ∀ i, A i ⊆ box (0 : Vec d) r) (e : CellSpace d) (i : Fin m) :
    cellMass (assembled (Subtype.val : UnitCell d → Vec d) cellShift (cellKernel d) (e, t)) A i =
      ∑ j ∈ activeCells d r,
        (decodeCell (e j) ((site (Subtype.val : UnitCell d → Vec d) t j) ⁻¹' A i)).toReal := by
  unfold cellMass
  rw [assembled_apply_eq_finsetSum ht (hA_meas i) (hA_sub i) e, ENNReal.toReal_sum]
  intro j _
  exact measure_ne_top (decodeCell (e j)) _

lemma measurable_assembled_apply {d : ℕ} {A : Set (Vec d)} (hA : MeasurableSet A) :
    Measurable (fun w : CellSpace d × Vec d =>
      assembled (Subtype.val : UnitCell d → Vec d) cellShift (cellKernel d) w A) := by
  let κ (j : Grid d) : Kernel (CellSpace d × Vec d) (UnitCell d) :=
    (cellKernel d).comap (fun p : CellSpace d × Vec d => cellShift j p.1)
      ((continuous_cellShift j).measurable.comp measurable_fst)
  have hrew : (fun w : CellSpace d × Vec d =>
      assembled (Subtype.val : UnitCell d → Vec d) cellShift (cellKernel d) w A) =
      fun w => ∑' j : Grid d,
        ∫⁻ k : UnitCell d, A.indicator (1 : Vec d → ℝ≥0∞) (embedCell j + w.2 + k.val)
          ∂(κ j w) := by
    funext w
    unfold assembled
    rw [Measure.sum_apply _ hA]
    refine tsum_congr fun j => ?_
    rw [Measure.map_apply (measurable_site measurable_subtype_coe w.2 j) hA]
    change (κ j w) ((site (Subtype.val : UnitCell d → Vec d) w.2 j) ⁻¹' A) = _
    rw [← lintegral_indicator_one
        (hA.preimage (measurable_site measurable_subtype_coe w.2 j))]
    refine lintegral_congr fun k => ?_
    by_cases hk : embedCell j + w.2 + k.val ∈ A <;> simp [site, hk]
  rw [hrew]
  refine Measurable.tsum fun j => ?_
  have : IsSFiniteKernel (κ j) := by dsimp only [κ]; infer_instance
  let g : (CellSpace d × Vec d) × UnitCell d → ℝ≥0∞ := fun p =>
    A.indicator (1 : Vec d → ℝ≥0∞) (embedCell j + p.1.2 + p.2.val)
  have hg : Measurable g :=
    (measurable_const.indicator hA).comp
      ((measurable_const.add (measurable_snd.comp measurable_fst)).add
        (measurable_subtype_coe.comp measurable_snd))
  exact hg.lintegral_kernel_prod_right

lemma measurable_assembled_cellMass {d m : ℕ} {A : Fin m → Set (Vec d)}
    (hA : ∀ i, MeasurableSet (A i)) :
    Measurable (fun w : CellSpace d × Vec d =>
      cellMass (assembled (Subtype.val : UnitCell d → Vec d) cellShift (cellKernel d) w) A) :=
  Measurable.of_eval fun i => (measurable_assembled_apply (hA i)).ennreal_toReal

/-! ### Section 3: Unit cell intensity of `torusFieldLaw` and interior non-wrapping identity -/

theorem torusFieldLaw_unitCellIntensity {d n : ℕ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {W : Motion d Ω} {Y : ℕ → Ω → Vec d}
    (hd : 3 ≤ d) (h : BrownianSample P W Y (phase d)) (hn : 0 < n) :
    UnitCellIntensity (torusFieldLaw h n) := by
  intro j B hB
  have hshift := (torusFieldLaw_invariant h hn) j
  have hm : Measurable (fun e : CellSpace d => decodeCell (e 0) B) :=
    (Measure.measurable_coe hB).comp (measurable_decodeCell.comp (measurable_pi_apply (0 : Grid d)))
  have h0 : (∫⁻ e, decodeCell (e 0) B ∂(torusFieldLaw h n : Measure (CellSpace d))) =
      cellUniform d B := by
    have hcomp : ((torusFieldLaw h n : Measure (CellSpace d)) ⊗ₘ cellKernel d).snd B =
        ∫⁻ e, decodeCell (e 0) B ∂(torusFieldLaw h n : Measure (CellSpace d)) := by
      rw [Measure.snd_apply hB, Measure.compProd_apply (measurable_snd hB)]
      rfl
    rw [← hcomp, torusFieldLaw_target_snd hd h hn]
  have hcomp_shift : (∫⁻ e, decodeCell (e j) B ∂(torusFieldLaw h n : Measure (CellSpace d))) =
      ∫⁻ e, decodeCell (cellShift j e 0) B ∂(torusFieldLaw h n : Measure (CellSpace d)) := by
    refine lintegral_congr fun e => ?_
    simp [cellShift]
  rw [hcomp_shift, hshift.lintegral_comp hm, h0]

/-- Open unit cube `(0, 1)^d`, which has full `phase d` measure `1`. -/
def openUnitCube (d : ℕ) : Set (Vec d) :=
  Set.univ.pi fun _ : Fin d => Set.Ioo (0 : ℝ) 1

lemma ae_mem_openUnitCube (d : ℕ) : ∀ᵐ x : Vec d ∂phase d, x ∈ openUnitCube d := by
  have hsub : fundamentalCube d \ openUnitCube d ⊆ ⋃ l : Fin d, {x : Vec d | x l = 0} := by
    intro x hx
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
    by_contra hall
    push Not at hall
    apply hx.2
    intro l _
    have hxl := hx.1 l
    exact ⟨lt_of_le_of_ne hxl.1 (Ne.symm (hall l)), hxl.2⟩
  have hnull : phase d (openUnitCube d)ᶜ = 0 := by
    have h1 : phase d (fundamentalCube d \ openUnitCube d) = 0 :=
      measure_mono_null hsub (measure_iUnion_null fun l => phase_hyperplane_eq_zero l 0)
    have h2 : phase d (openUnitCube d)ᶜ = phase d (fundamentalCube d \ openUnitCube d) := by
      have hm_open : MeasurableSet (openUnitCube d) :=
        MeasurableSet.univ_pi fun _ => measurableSet_Ioo
      simp only [phase]
      rw [Measure.restrict_apply hm_open.compl,
        Measure.restrict_apply ((measurableSet_fundamentalCube d).diff hm_open)]
      congr 1
      ext x
      simp [and_comm]
    rw [h2, h1]
  exact ae_iff.mpr hnull

/-- When the random origin cell `i₀ = label (n • x)` stays well inside `[0, n)^d`, there is no
periodic wrapping on `box 0 r`, and `assembled` at `(atOrigin n (torusField h n) (ω, x), t)` agrees
identically with the shifted `blowUp n (torusOccupation ...)` on every measurable `A ⊆ box 0 r`. -/
lemma assembled_atOrigin_eq_torusOccupation {d n : ℕ} {r : ℝ} {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} {W : Motion d Ω} {Y : ℕ → Ω → Vec d}
    (hd : 3 ≤ d) (h : BrownianSample P W Y (phase d)) (hn : 0 < n) (_hr : 0 < r)
    {t x : Vec d} (ht : t ∈ fundamentalCube d)
    (hx_lo : ∀ l : Fin d, (2 : ℤ) ≤ label ((n : ℝ) • x) l)
    (hx_hi : ∀ l : Fin d, label ((n : ℝ) • x) l + (Nat.ceil r : ℤ) + 3 ≤ (n : ℤ))
    {A : Set (Vec d)} (hA_meas : MeasurableSet A) (hA_sub : A ⊆ box (0 : Vec d) r) :
    box (embedCell (label ((n : ℝ) • x)) - t) r ⊆ box (0 : Vec d) (n : ℝ) ∧
    ∀ᵐ ω ∂P,
      assembled (Subtype.val : UnitCell d → Vec d) cellShift (cellKernel d)
          (atOrigin n (torusField h n) (ω, x), t) A =
        blowUp (n : ℝ) (torusOccupation W Y (gridTime d n) ω)
          ((fun y : Vec d => -(embedCell (label ((n : ℝ) • x)) - t) + y) ⁻¹' A) := by
  let i₀ : Grid d := label ((n : ℝ) • x)
  let u : Vec d := embedCell i₀ - t
  have hceil : r ≤ (Nat.ceil r : ℝ) := Nat.le_ceil r
  have hbox_sub : box u r ⊆ box (0 : Vec d) (n : ℝ) := by
    intro y hy
    refine mem_box.mpr fun l => ?_
    have hyl := mem_box.mp hy l
    have htl := ht l
    have hlo : (2 : ℝ) ≤ (i₀ l : ℝ) := by dsimp only [i₀]; exact_mod_cast hx_lo l
    have hhi : (i₀ l : ℝ) + (Nat.ceil r : ℝ) + 3 ≤ (n : ℝ) := by
      dsimp only [i₀]; exact_mod_cast hx_hi l
    simp only [u, embedCell, Pi.sub_apply, Pi.zero_apply, zero_add] at hyl ⊢
    exact ⟨by linarith, by linarith⟩
  refine ⟨hbox_sub, ?_⟩
  let S : Set (Vec d) := (fun y : Vec d => -u + y) ⁻¹' A
  have hS_meas : MeasurableSet S := hA_meas.preimage (measurable_const.add measurable_id)
  have hS_sub_box : S ⊆ box u r := by
    intro y hy
    have h1 := mem_box.mp (hA_sub hy)
    refine mem_box.mpr fun l => ?_
    have hl := h1 l
    simp only [Pi.add_apply, Pi.neg_apply, Pi.zero_apply, zero_add] at hl
    exact ⟨by linarith, by linarith⟩
  have hS_sub_n : S ⊆ box (0 : Vec d) (n : ℝ) := hS_sub_box.trans hbox_sub
  filter_upwards [torusWindow_apply hd h hn hS_meas hS_sub_n] with ω hω
  rw [← hω, assembled_apply_eq_finsetSum ht hA_meas hA_sub]
  have hres : ∀ j ∈ activeCells d r, residue n (j + i₀) = j + i₀ := by
    intro j hj
    rw [mem_activeCells_iff] at hj
    ext l
    have hjl := hj l
    have hlo : (2 : ℤ) ≤ i₀ l := hx_lo l
    have hhi : i₀ l + (Nat.ceil r : ℤ) + 3 ≤ (n : ℤ) := hx_hi l
    change (j l + i₀ l) % (n : ℤ) = j l + i₀ l
    exact Int.emod_eq_of_lt (by omega) (by omega)
  have hterm : ∀ j ∈ activeCells d r,
      decodeCell (atOrigin n (torusField h n) (ω, x) j)
          ((site (Subtype.val : UnitCell d → Vec d) t j) ⁻¹' A) =
        torusWindow h n ω (box (embedCell (j + i₀)) 1 ∩ S) := by
    intro j hj
    have hcode : atOrigin n (torusField h n) (ω, x) j =
        testCode (cellPart (torusWindow h n ω) (j + i₀)) := by
      change repeatField n (torusField h n ω) (j + i₀) = _
      rw [repeatField, hres j hj]
      rfl
    rw [hcode, decodeCell_code, cellPart,
      Measure.map_apply (measurable_place.comp measurable_frac)
        (hA_meas.preimage (measurable_site measurable_subtype_coe t j)),
      Measure.restrict_apply ((hA_meas.preimage (measurable_site measurable_subtype_coe t j)).preimage
        (measurable_place.comp measurable_frac))]
    congr 1
    ext y
    simp only [Set.mem_inter_iff, Set.mem_preimage, Function.comp_apply, site, S]
    constructor
    · rintro ⟨hyA, hyB⟩
      refine ⟨hyB, ?_⟩
      have hlab : label y = j + i₀ := (grid_partition y (j + i₀)).mp hyB
      have hval : (place (frac y)).val = frac y := place_val (frac_mem y)
      rw [hval] at hyA
      have heq : -u + y = embedCell j + t + frac y := by
        ext l
        have hfl : (⌊y l⌋ : ℝ) = (j l : ℝ) + (i₀ l : ℝ) := by
          have := congrArg (fun g : Grid d => (g l : ℝ)) hlab
          simpa [label, Pi.add_apply] using this
        simp only [u, embedCell, frac, Pi.add_apply, Pi.neg_apply, Pi.sub_apply, Int.fract]
        linarith
      rwa [heq]
    · rintro ⟨hyB, hyS⟩
      refine ⟨?_, hyB⟩
      have hlab : label y = j + i₀ := (grid_partition y (j + i₀)).mp hyB
      have hval : (place (frac y)).val = frac y := place_val (frac_mem y)
      rw [hval]
      have heq : embedCell j + t + frac y = -u + y := by
        ext l
        have hfl : (⌊y l⌋ : ℝ) = (j l : ℝ) + (i₀ l : ℝ) := by
          have := congrArg (fun g : Grid d => (g l : ℝ)) hlab
          simpa [label, Pi.add_apply] using this
        simp only [u, embedCell, frac, Pi.add_apply, Pi.neg_apply, Pi.sub_apply, Int.fract]
        linarith
      rwa [heq]
  rw [Finset.sum_congr rfl hterm]
  have hdisj : Set.PairwiseDisjoint (activeCells d r : Set (Grid d))
      (fun j => box (embedCell (j + i₀)) 1 ∩ S) := by
    intro j₁ _ j₂ _ hne
    refine Set.disjoint_left.mpr fun y hy1 hy2 => hne ?_
    have h1 := (grid_partition y (j₁ + i₀)).mp hy1.1
    have h2 := (grid_partition y (j₂ + i₀)).mp hy2.1
    exact add_right_cancel (h1.symm.trans h2)
  rw [← measure_biUnion_finset hdisj fun j _ => (box_measurable _ _).inter hS_meas]
  congr 1
  ext y
  simp only [Set.mem_iUnion, Set.mem_inter_iff, exists_prop]
  constructor
  · rintro ⟨_, _, _, hyS⟩
    exact hyS
  · intro hyS
    have hyB : y ∈ box u r := hS_sub_box hyS
    let j : Grid d := label y - i₀
    refine ⟨j, ?_, ?_, hyS⟩
    · rw [mem_activeCells_iff]
      intro l
      have hyl := mem_box.mp hyB l
      have htl := ht l
      simp only [u, embedCell, Pi.sub_apply] at hyl
      have hfl_ge : (i₀ l : ℝ) - 1 < y l := by linarith [htl.2, hyl.1]
      have hfl_lt : y l < (i₀ l : ℝ) + (Nat.ceil r : ℝ) := by linarith [htl.1, hyl.2, hceil]
      have h1 : i₀ l - 1 ≤ ⌊y l⌋ := by
        have : ((i₀ l - 1 : ℤ) : ℝ) ≤ y l := by push_cast; linarith
        exact Int.le_floor.mpr this
      have h2 : ⌊y l⌋ ≤ i₀ l + (Nat.ceil r : ℤ) := by
        have : ⌊y l⌋ < i₀ l + (Nat.ceil r : ℤ) + 1 := by
          refine Int.floor_lt.mpr ?_
          push_cast; linarith
        omega
      change (-2 : ℤ) ≤ ⌊y l⌋ - i₀ l ∧ ⌊y l⌋ - i₀ l ≤ (Nat.ceil r : ℤ) + 1
      omega
    · rw [grid_partition]
      simp [j]
      rfl

/-! ### Section 4: Identifying the fixed-phase and joint `(R × phase d)` mass laws -/

/-- For any axis-box mesh `D : BoxMesh d r δ` and any weak limit `R` of `torusFieldLaw h ∘ a`
along `a m → ∞`, the finite mass law of `assembled ... (·, t)` on `D.cell` under `R` equals the
unique `Q_D` satisfying `IsWindowLimit (massTests D.cell) Q_D`, for every `t ∈ fundamentalCube d`. -/
theorem field_slice_mass_law_eq {d : ℕ} {r δ : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {W : Motion d Ω} {Y : ℕ → Ω → Vec d}
    (hd : 3 ≤ d) (hr : 0 < r) (h : BrownianSample P W Y (phase d))
    {a : ℕ → ℕ} (ha_pos : ∀ m, 0 < a m) (ha_top : Tendsto a atTop atTop)
    {R : ProbabilityMeasure (CellSpace d)}
    (ht_lim : Tendsto (torusFieldLaw h ∘ a) atTop (𝓝 R))
    (hR_valid : ∀ᵐ e ∂(R : Measure (CellSpace d)),
      ∀ j : Grid d, e j ∈ Set.range (cellCode (X := UnitCell d)))
    (hR_int : UnitCellIntensity R)
    (D : BoxMesh d r δ) (hD_boxes : ∀ i : Fin D.size, ∃ (v : Vec d) (s : ℝ), D.cell i = box v s)
    {Q_D : ProbabilityMeasure (Fin D.size → ℝ)} (hQD : IsWindowLimit (massTests D.cell) Q_D)
    {t : Vec d} (ht : t ∈ fundamentalCube d) :
    (R : Measure (CellSpace d)).map
        (fun e => cellMass (assembled (Subtype.val : UnitCell d → Vec d) cellShift (cellKernel d)
          (e, t)) D.cell) =
      (Q_D : Measure (Fin D.size → ℝ)) := by
  let J := activeCells d r
  let I := Fin D.size × {j : Grid d // j ∈ J}
  let eFin : Fin (Fintype.card I) ≃ I := (Fintype.equivFin I).symm
  let jIdx : Fin (Fintype.card I) → Grid d := fun idx => (eFin idx).2.val
  let BIdx : Fin (Fintype.card I) → Set (UnitCell d) := fun idx =>
    (site (Subtype.val : UnitCell d → Vec d) t (eFin idx).2.val) ⁻¹' D.cell (eFin idx).1
  have hB_meas : ∀ idx, MeasurableSet (BIdx idx) := fun idx =>
    (D.meas (eFin idx).1).preimage (measurable_site measurable_subtype_coe t _)
  have hB_front : ∀ idx, cellUniform d (frontier (BIdx idx)) = 0 := fun idx => by
    obtain ⟨v, s, hvs⟩ := hD_boxes (eFin idx).1
    dsimp only [BIdx]
    rw [hvs]
    exact cellUniform_frontier_site_preimage_box t _ v s
  have hloc := localMeasurements_tendsto (d := d) jIdx hB_meas hB_front ht_lim
    (fun m => torusFieldLaw_valid h (a m)) hR_valid
    (fun m => torusFieldLaw_unitCellIntensity hd h (ha_pos m)) hR_int
  let sumMap : (Fin (Fintype.card I) → ℝ) → (Fin D.size → ℝ) := fun z i =>
    ∑ j : {j : Grid d // j ∈ J}, z (eFin.symm (i, j))
  have hsum_cont : Continuous sumMap :=
    continuous_pi fun i => continuous_finsetSum _ fun j _ => continuous_apply (eFin.symm (i, j))
  let cellMap : CellSpace d → Fin D.size → ℝ := fun e =>
    cellMass (assembled (Subtype.val : UnitCell d → Vec d) cellShift (cellKernel d) (e, t)) D.cell
  have hcell_eq : ∀ e : CellSpace d, cellMap e = sumMap (localMassVector jIdx BIdx e) := by
    intro e
    funext i
    dsimp only [cellMap, sumMap, localMassVector]
    rw [assembled_cellMass_eq_finsetSum ht D.meas D.subset e i, ← Finset.sum_coe_sort J]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [jIdx, BIdx, eFin.apply_symm_apply]
  have hcell_meas : Measurable cellMap := by
    rw [funext hcell_eq]
    exact hsum_cont.measurable.comp (measurable_localMassVector jIdx hB_meas)
  have : IsProbabilityMeasure ((R : Measure (CellSpace d)).map cellMap) :=
    SharpTorus.isProbabilityMeasure_map hcell_meas.aemeasurable
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun F => ?_
  -- Step 1: Limit from `localMeasurements_tendsto` is `∫ F ∂(R.map cellMap)`.
  let F' : (Fin (Fintype.card I) → ℝ) →ᵇ ℝ := F.compContinuous ⟨sumMap, hsum_cont⟩
  have hlim_R : Tendsto (fun m =>
      ∫ e, F (cellMap e) ∂(torusFieldLaw h (a m) : Measure (CellSpace d))) atTop
      (𝓝 (∫ z, F z ∂((R : Measure (CellSpace d)).map cellMap))) := by
    have h1 := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hloc F'
    have hR_rew : (∫ z, F' z ∂(R.map (localMassVector jIdx BIdx) :
        Measure (Fin (Fintype.card I) → ℝ))) =
        ∫ z, F z ∂((R : Measure (CellSpace d)).map cellMap) := by
      rw [ProbabilityMeasure.toMeasure_map,
        integral_map (measurable_localMassVector jIdx hB_meas).aemeasurable
          F'.continuous.aestronglyMeasurable,
        integral_map hcell_meas.aemeasurable F.continuous.aestronglyMeasurable]
      refine integral_congr_ae (Eventually.of_forall fun e => ?_)
      dsimp only [F', BoundedContinuousFunction.compContinuous_apply, ContinuousMap.coe_mk]
      rw [hcell_eq e]
    rw [hR_rew] at h1
    refine h1.congr fun m => ?_
    rw [ProbabilityMeasure.toMeasure_map,
      integral_map (measurable_localMassVector jIdx hB_meas).aemeasurable
        F'.continuous.aestronglyMeasurable]
    refine integral_congr_ae (Eventually.of_forall fun e => ?_)
    dsimp only [F', BoundedContinuousFunction.compContinuous_apply, ContinuousMap.coe_mk]
    rw [hcell_eq e]
  -- Step 2: Limit via conditioning on the random origin `x ∈ (0, 1)^d` + `torus_window_law` is `∫ F ∂Q_D`.
  have hlim_Q : Tendsto (fun m =>
      ∫ e, F (cellMap e) ∂(torusFieldLaw h (a m) : Measure (CellSpace d))) atTop
      (𝓝 (∫ z, F z ∂(Q_D : Measure (Fin D.size → ℝ)))) := by
    have hrew_m : ∀ m : ℕ,
        (∫ e, F (cellMap e) ∂(torusFieldLaw h (a m) : Measure (CellSpace d))) =
          ∫ x : Vec d, (∫ ω : Ω, F (cellMap (atOrigin (a m) (torusField h (a m)) (ω, x))) ∂P)
            ∂phase d := by
      intro m
      have hor := measurable_atOrigin (measurable_torusField h (a m)) (a m)
      have hFcell_m : Measurable (fun e : CellSpace d => F (cellMap e)) :=
        F.continuous.measurable.comp hcell_meas
      have hint_prod : Integrable (fun w : Ω × Vec d =>
          F (cellMap (atOrigin (a m) (torusField h (a m)) w))) (P.prod (phase d)) := by
        refine Integrable.of_bound (hFcell_m.comp hor).aestronglyMeasurable ‖F‖ ?_
        exact Eventually.of_forall fun w => F.norm_coe_le_norm _
      change (∫ e, F (cellMap e) ∂((P.prod (phase d)).map (atOrigin (a m) (torusField h (a m))))) = _
      rw [integral_map hor.aemeasurable hFcell_m.aestronglyMeasurable,
        integral_prod_symm _ hint_prod]
    simp_rw [hrew_m]
    have hconst_int : (∫ _x : Vec d, (∫ z, F z ∂(Q_D : Measure (Fin D.size → ℝ))) ∂phase d) =
        ∫ z, F z ∂(Q_D : Measure (Fin D.size → ℝ)) := by
      rw [integral_const, probReal_univ, one_smul]
    rw [← hconst_int]
    refine tendsto_integral_of_dominated_convergence (fun _ => ‖F‖) ?_
      (integrable_const ‖F‖) ?_ ?_
    · intro m
      have hor := measurable_atOrigin (measurable_torusField h (a m)) (a m)
      have hsm : StronglyMeasurable (fun w : Ω × Vec d =>
          F (cellMap (atOrigin (a m) (torusField h (a m)) w))) :=
        (F.continuous.measurable.comp (hcell_meas.comp hor)).stronglyMeasurable
      exact hsm.integral_prod_left.aestronglyMeasurable
    · intro m
      refine Eventually.of_forall fun x => ?_
      calc
        ‖∫ ω : Ω, F (cellMap (atOrigin (a m) (torusField h (a m)) (ω, x))) ∂P‖
            ≤ ∫ ω : Ω, ‖F (cellMap (atOrigin (a m) (torusField h (a m)) (ω, x)))‖ ∂P :=
              norm_integral_le_integral_norm _
        _ ≤ ∫ _ω : Ω, ‖F‖ ∂P := by
              refine integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
                (integrable_const ‖F‖) (Eventually.of_forall fun ω => F.norm_coe_le_norm _)
        _ = ‖F‖ := by rw [integral_const, probReal_univ, one_smul]
    · filter_upwards [ae_mem_openUnitCube d] with x hx
      have hcoord : ∀ l : Fin d,
          ∀ᶠ m in atTop, (2 : ℤ) ≤ label ((a m : ℝ) • x) l ∧
            label ((a m : ℝ) • x) l + (Nat.ceil r : ℤ) + 3 ≤ (a m : ℤ) := by
        intro l
        have hxl_pos : 0 < x l := (hx l (Set.mem_univ l)).1
        have hxl_lt1 : x l < 1 := (hx l (Set.mem_univ l)).2
        have h1x_pos : 0 < 1 - x l := sub_pos.mpr hxl_lt1
        have ha_real : Tendsto (fun m => (a m : ℝ)) atTop atTop :=
          tendsto_natCast_atTop_atTop.comp ha_top
        have hlo_ev : ∀ᶠ m in atTop, (2 : ℝ) ≤ (a m : ℝ) * x l :=
          (ha_real.atTop_mul_const hxl_pos).eventually (eventually_ge_atTop (2 : ℝ))
        have hhi_ev : ∀ᶠ m in atTop, ((Nat.ceil r : ℝ) + 3) ≤ (a m : ℝ) * (1 - x l) :=
          (ha_real.atTop_mul_const h1x_pos).eventually
            (eventually_ge_atTop ((Nat.ceil r : ℝ) + 3))
        filter_upwards [hlo_ev, hhi_ev] with m hlo hhi
        constructor
        · change (2 : ℤ) ≤ ⌊(a m : ℝ) * x l⌋
          exact Int.le_floor.mpr (by exact_mod_cast hlo)
        · have hfl : (⌊(a m : ℝ) * x l⌋ : ℝ) ≤ (a m : ℝ) * x l := Int.floor_le _
          have hle : (⌊(a m : ℝ) * x l⌋ : ℝ) + (Nat.ceil r : ℝ) + 3 ≤ (a m : ℝ) := by linarith
          change ⌊(a m : ℝ) * x l⌋ + (Nat.ceil r : ℤ) + 3 ≤ (a m : ℤ)
          exact_mod_cast hle
      obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp (eventually_all.mpr hcoord)
      let N' : ℕ → ℕ := fun k => a (k + M₀)
      let u' : ℕ → Vec d := fun k => embedCell (label ((N' k : ℝ) • x)) - t
      have hN'_top : Tendsto N' atTop atTop := ha_top.comp (tendsto_add_atTop_nat M₀)
      have hN'_pos : ∀ k, 0 < N' k := fun k => ha_pos (k + M₀)
      have hsub_u' : ∀ k, box (u' k) r ⊆ box (0 : Vec d) (N' k : ℝ) := fun k => by
        have hk := hM₀ (k + M₀) (Nat.le_add_left M₀ k)
        exact (assembled_atOrigin_eq_torusOccupation hd h (hN'_pos k) hr ht
          (fun l => (hk l).1) (fun l => (hk l).2) (box_measurable 0 r) le_rfl).1
      have hFb : ∀ i y, massTests D.cell i y ≤ (1 : ℝ≥0∞) * (box (0 : Vec d) r).indicator 1 y := by
        intro i y
        by_cases hy : y ∈ D.cell i
        · simp only [massTests, Set.indicator_of_mem hy, Set.indicator_of_mem (D.subset i hy),
            Pi.one_apply, one_mul, le_rfl]
        · simp [massTests, hy]
      have hFmeas : ∀ i, Measurable (massTests D.cell i) :=
        fun i => measurable_const.indicator (D.meas i)
      obtain ⟨Q', hQ', hweak⟩ := torus_window_law hd h hr (by simp : (1 : ℝ≥0∞) ≠ ∞)
        hFmeas hFb hN'_top hN'_pos hsub_u'
      have hW : WindowTests (massTests D.cell) :=
        windowTests_of_boxBound (by simp : (1 : ℝ≥0∞) ≠ ∞) hFmeas hFb
      rw [hQ'.unique hQD hd hW] at hweak
      have hlim_shift : Tendsto (fun k =>
          ∫ ω : Ω, F (torusVector W Y (massTests D.cell) (N' k) (u' k) ω) ∂P) atTop
          (𝓝 (∫ z, F z ∂(Q_D : Measure (Fin D.size → ℝ)))) := by
        have h1 := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hweak F
        refine h1.congr fun k => ?_
        exact integral_map (aemeasurable_torusVector h hFmeas (N' k) (u' k))
          F.continuous.aestronglyMeasurable
      rw [← tendsto_add_atTop_iff_nat M₀]
      refine hlim_shift.congr fun k => ?_
      have hk := hM₀ (k + M₀) (Nat.le_add_left M₀ k)
      have hae_i : ∀ i : Fin D.size, ∀ᵐ ω ∂P,
          assembled (Subtype.val : UnitCell d → Vec d) cellShift (cellKernel d)
              (atOrigin (N' k) (torusField h (N' k)) (ω, x), t) (D.cell i) =
            blowUp (N' k : ℝ) (torusOccupation W Y (gridTime d (N' k)) ω)
              (D.atCorner (u' k) i) := fun i =>
        (assembled_atOrigin_eq_torusOccupation hd h (hN'_pos k) hr ht
          (fun l => (hk l).1) (fun l => (hk l).2) (D.meas i) (D.subset i)).2
      refine integral_congr_ae ?_
      filter_upwards [ae_all_iff.mpr hae_i] with ω hω
      congr 1
      rw [← torusCellMass_eq_torusVector D W Y (N' k) (u' k) ω]
      funext i
      dsimp only [cellMap, cellMass]
      exact (congrArg ENNReal.toReal (hω i)).symm
  exact tendsto_nhds_unique hlim_R hlim_Q

/-- Full joint `(R × phase d)` mass law identification and `MassMoments` for any axis-box mesh `D`. -/
theorem field_massMoments_of_boxes {d : ℕ} {r δ : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {W : Motion d Ω} {Y : ℕ → Ω → Vec d}
    (hd : 3 ≤ d) (hr : 0 < r) (h : BrownianSample P W Y (phase d))
    {a : ℕ → ℕ} (ha_pos : ∀ m, 0 < a m) (ha_top : Tendsto a atTop atTop)
    {R : ProbabilityMeasure (CellSpace d)}
    (ht_lim : Tendsto (torusFieldLaw h ∘ a) atTop (𝓝 R))
    (hR_valid : ∀ᵐ e ∂(R : Measure (CellSpace d)),
      ∀ j : Grid d, e j ∈ Set.range (cellCode (X := UnitCell d)))
    (hR_int : UnitCellIntensity R)
    (D : BoxMesh d r δ) (hD_boxes : ∀ i : Fin D.size, ∃ (v : Vec d) (s : ℝ), D.cell i = box v s) :
    MassMoments ((R : Measure (CellSpace d)).prod (phase d))
      (assembled (Subtype.val : UnitCell d → Vec d) cellShift (cellKernel d)) D.cell := by
  obtain ⟨Q_D, hQD, _⟩ := exists_unique_mass_law hd hr D.meas D.subset
  let f : CellSpace d × Vec d → Fin D.size → ℝ := fun w =>
    cellMass (assembled (Subtype.val : UnitCell d → Vec d) cellShift (cellKernel d) w) D.cell
  have hf_meas : Measurable f := measurable_assembled_cellMass D.meas
  have hmap_eq : ((R : Measure (CellSpace d)).prod (phase d)).map f =
      (Q_D : Measure (Fin D.size → ℝ)) := by
    ext S hS
    have hind_m : Measurable ((f ⁻¹' S).indicator (1 : CellSpace d × Vec d → ℝ≥0∞)) :=
      measurable_const.indicator (hS.preimage hf_meas)
    rw [Measure.map_apply hf_meas hS,
      ← lintegral_indicator_one (hS.preimage hf_meas),
      lintegral_prod_symm _ hind_m.aemeasurable]
    have hslice : ∀ t ∈ fundamentalCube d,
        (∫⁻ e : CellSpace d, (f ⁻¹' S).indicator (1 : CellSpace d × Vec d → ℝ≥0∞) (e, t)
            ∂(R : Measure (CellSpace d))) = (Q_D : Measure (Fin D.size → ℝ)) S := by
      intro t ht
      have hft_meas : Measurable (fun e : CellSpace d => f (e, t)) :=
        hf_meas.comp (measurable_id.prodMk measurable_const)
      have hpt : ∀ e : CellSpace d,
          (f ⁻¹' S).indicator (1 : CellSpace d × Vec d → ℝ≥0∞) (e, t) =
            ((fun e => f (e, t)) ⁻¹' S).indicator (1 : CellSpace d → ℝ≥0∞) e := by
        intro e
        by_cases he : f (e, t) ∈ S <;> simp [he]
      simp_rw [hpt]
      rw [lintegral_indicator_one (hS.preimage hft_meas),
        ← Measure.map_apply hft_meas hS,
        field_slice_mass_law_eq hd hr h ha_pos ha_top ht_lim hR_valid hR_int D hD_boxes hQD ht]
    have hae : ∀ᵐ t : Vec d ∂phase d,
        (∫⁻ e : CellSpace d, (f ⁻¹' S).indicator (1 : CellSpace d × Vec d → ℝ≥0∞) (e, t)
            ∂(R : Measure (CellSpace d))) = (Q_D : Measure (Fin D.size → ℝ)) S := by
      filter_upwards [ae_restrict_mem (measurableSet_fundamentalCube d)] with t ht
      exact hslice t ht
    rw [lintegral_congr_ae hae, lintegral_const, measure_univ, mul_one]
  intro c k
  have hg := ((continuous_natLinComb c).pow k).aestronglyMeasurable
    (μ := ((R : Measure (CellSpace d)).prod (phase d)).map f)
  have hQ_ck := hQD.2 c k
  rw [← hmap_eq] at hQ_ck
  exact ⟨(integrable_map_measure hg hf_meas.aemeasurable).mp hQ_ck.1,
    (integral_map hf_meas.aemeasurable hg).symm.trans hQ_ck.2⟩

/-- Every selected torus field `s : SelectedField p h R` satisfies `s.model.FineMassIdentities`. -/
theorem SelectedField.fineMassIdentities {d : ℕ} {p : ℝ} {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {W : Motion d Ω} {Y : ℕ → Ω → Vec d}
    {h : BrownianSample P W Y (phase d)} {R : ProbabilityMeasure (CellSpace d)}
    (s : SelectedField p h R) (hd : 3 ≤ d) :
    s.model.FineMassIdentities := by
  obtain ⟨a, ha_pos, ha_top, ht_lim, _, _⟩ := s.witness
  intro q hq δ hδ
  obtain ⟨D, hD_boxes⟩ := exists_box_mesh_boxes d hq hδ
  exact ⟨D, field_massMoments_of_boxes hd hq h ha_pos ha_top ht_lim
    s.properties.valid s.intensity D hD_boxes⟩

/-! ### Section 5: Unconditional sublinear `H3`, lower comparison, and torus convergence -/

/-- Unconditional sublinear lower comparison `limsup ballSeq ≤ liminf torusSeq` for all
`Allowed d p` with `0 < p < 1` and all Brownian samples. -/
theorem unconditional_sublinear_lower_comparison {d : ℕ} {p : ℝ}
    (hd : Allowed d p) (hp : 0 < p) (hp' : p < 1)
    {Ω Ξ : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {P : Measure Ω} {W : Motion d Ω} {Y : ℕ → Ω → Vec d}
    {Q : Measure Ξ} {V : Motion d Ξ} {X : ℕ → Ξ → Vec d}
    (hs : BrownianSample P W Y (ballInitial d))
    (ht : BrownianSample Q V X (phase d)) :
    limsup (ballSeq p P W Y) atTop ≤ liminf (torusSeq p Q V X) atTop := by
  have : IsProbabilityMeasure Q := brownianSample_isProbabilityMeasure ht
  obtain ⟨R, s⟩ := exists_selected_field hd hp hp' ht
  exact s.lower_of_mass_moments hd hp hp' hs (s.fineMassIdentities hd.dim)

/-- Unconditional sublinear `H3` across all Brownian samples for all `Allowed d p` with `0 < p < 1`
(covering 100% of `d = 3, 4` and all `0 < p < 1` for `d ≥ 5`). -/
theorem unconditional_sublinear_h3 {d : ℕ} {p : ℝ}
    (hd : Allowed d p) (hp : 0 < p) (hp' : p < 1)
    {A : Type} [MeasurableSpace A] {L : Measure A} {U U' : Motion d A}
    {Z Z' : ℕ → A → Vec d}
    (hB : BrownianSample L U Z (ballInitial d))
    (hQ : BrownianSample L U' Z' (phase d))
    {a b : ℝ} (hab : a < b) (hb : ∀ᶠ n in atTop, b < ballSeq p L U Z n) :
    ∀ᶠ T in atTop, a < torusSeq p L U' Z' T := by
  have : IsProbabilityMeasure L := brownianSample_isProbabilityMeasure hQ
  obtain ⟨R, s⟩ := exists_selected_field hd hp hp' hQ
  exact s.h3_of_mass_moments hd hp hp' (s.fineMassIdentities hd.dim) hB hQ hab hb

/-- Unconditional sublinear torus Wasserstein convergence to a positive limit `c > 0` across all
torus Brownian samples for all `Allowed d p` with `0 < p < 1`. -/
theorem unconditional_sublinear_torus_convergence {d : ℕ} {p : ℝ}
    (hd : Allowed d p) (hp : 0 < p) (hp' : p < 1) :
    ∃ c : ℝ, 0 < c ∧
      ∀ {A : Type} [MeasurableSpace A] {L : Measure A} {U : Motion d A} {Z : ℕ → A → Vec d},
        BrownianSample L U Z (phase d) → Tendsto (torusSeq p L U Z) atTop (𝓝 c) := by
  let hcan := canonical_brownianSample d (phase d)
  have : IsProbabilityMeasure (canonicalSampleMeasure d (phase d)) :=
    brownianSample_isProbabilityMeasure hcan
  obtain ⟨R, s⟩ := exists_selected_field hd hp hp' hcan
  obtain ⟨hc_pos, hc_lim⟩ := s.torus_of_field_moments hd hp hp' (s.fineMassIdentities hd.dim)
  refine ⟨limsup (s.model.profile p) atTop, hc_pos, ?_⟩
  intro A _ L U Z hA
  rw [torus_cost_sequence_unique hp hA hcan]
  exact hc_lim

/-- Remaining reduction of the full sublinear (`0 < p < 1`) common-limit conjecture solely to
`BallObservations s.model P W Y` for one selected field `s`. -/
theorem SelectedField.common_of_ball_observations {d : ℕ} {p : ℝ}
    {Ω Ξ : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {P : Measure Ω} {W : Motion d Ω} {Y : ℕ → Ω → Vec d}
    {Q : Measure Ξ} [IsProbabilityMeasure Q] {V : Motion d Ξ} {X : ℕ → Ξ → Vec d}
    {h : BrownianSample Q V X (phase d)} {R : ProbabilityMeasure (CellSpace d)}
    (s : SelectedField p h R) (hd : Allowed d p) (hp : 0 < p) (hp' : p < 1)
    (hs : BrownianSample P W Y (ballInitial d))
    (hb : BallObservations s.model P W Y) :
    ∃ c : ℝ, 0 < c ∧
      (∀ {A : Type} [MeasurableSpace A] {L : Measure A} {U : Motion d A} {Z : ℕ → A → Vec d},
        BrownianSample L U Z (ballInitial d) → Tendsto (ballSeq p L U Z) atTop (𝓝 c)) ∧
      (∀ {A : Type} [MeasurableSpace A] {L : Measure A} {U : Motion d A} {Z : ℕ → A → Vec d},
        BrownianSample L U Z (phase d) → Tendsto (torusSeq p L U Z) atTop (𝓝 c)) :=
  s.common_of_field_moments hd hp hp' hs (s.fineMassIdentities hd.dim) hb

end

end SharpTorus
