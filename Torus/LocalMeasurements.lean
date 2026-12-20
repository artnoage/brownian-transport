import Torus.CellIntensity

/-!
# Recovering finite local mass laws from a weak field limit

Routes ranked before formalizing the weak-convergence recovery:

1. **Valid-cap continuous inverse + relative Portmanteau (adopted).**  For a
   finite list of cells and measurable `B i` with `cellUniform`-null frontier,
   the set `E` of valid codes whose decoded cell measures assign zero mass to
   each frontier is a full-measure set for every law with valid codes and unit
   cell intensity.  On each bounded-mass cap of valid codes, `decodeCell` is
   the continuous inverse of the compact-to-Hausdorff code map, so on `E` the
   mass vector map is continuous.  Relative Portmanteau on `E` then gives weak
   convergence of the joint mass laws.
2. **Tietze sandwich on mass caps.**  Extend the continuous functions on caps
   to the whole compact code space and control the complements by the first
   intensity moment.  This is longer and needs an additional Tietze layer for
   every bounded continuous test.
3. **Normalized finite-measure Portmanteau.**  Use `FiniteMeasure.normalize`
   on non-zero cell measures together with the mass coordinate.  This proves
   the same evaluation continuity but is heavier than the closed-open squeeze
   used in Route 1.
-/

namespace SharpTorus
open MeasureTheory ProbabilityTheory Filter TopologicalSpace
open scoped ENNReal NNReal Topology

noncomputable section

variable {d : ℕ}

/-- The finite-measure version of `decodeCell`. -/
def decodeCellFinite (z : CellCode (UnitCell d)) : FiniteMeasure (UnitCell d) :=
  ⟨decodeCell z, decodeCell_finite z⟩

lemma decodeCellFinite_val (z : CellCode (UnitCell d)) :
    ((decodeCellFinite z : FiniteMeasure (UnitCell d)) : Measure (UnitCell d)) =
      decodeCell z := rfl

/-- Joint vector of real cell masses on a finite list of cells and measurable
subsets of the unit cell. -/
def localMassVector {k : ℕ} (j : Fin k → Grid d)
    (B : Fin k → Set (UnitCell d)) (e : CellSpace d) : Fin k → ℝ :=
  fun i => (decodeCell (e (j i)) (B i)).toReal

lemma measurable_localMassVector {k : ℕ} (j : Fin k → Grid d)
    {B : Fin k → Set (UnitCell d)} (hB : ∀ i, MeasurableSet (B i)) :
    Measurable (localMassVector (d := d) j B) := by
  unfold localMassVector
  refine measurable_pi_lambda _ fun i => ?_
  have hm : Measurable (fun e : CellSpace d => decodeCell (e (j i)) (B i)) :=
    (Measure.measurable_coe (hB i)).comp
      (measurable_decodeCell.comp (measurable_pi_apply (j i)))
  exact hm.ennreal_toReal

/-- Unit cell intensity of a field law. -/
def UnitCellIntensity (Q : ProbabilityMeasure (CellSpace d)) : Prop :=
  ∀ j : Grid d, ∀ B : Set (UnitCell d), MeasurableSet B →
    (∫⁻ e, decodeCell (e j) B ∂(Q : Measure (CellSpace d))) = cellUniform d B

lemma cellCode_decodeCellFinite (z : CellCode (UnitCell d))
    (hz : z ∈ Set.range (cellCode (X := UnitCell d))) :
    cellCode (decodeCellFinite z) = z := by
  rcases hz with ⟨μ, rfl⟩
  have hdec : decodeCellFinite (cellCode μ) = μ := by
    apply FiniteMeasure.toMeasure_injective
    change decodeCell (cellCode μ) = (μ : Measure (UnitCell d))
    exact decodeCell_code (μ : Measure (UnitCell d))
  rw [hdec]

lemma continuousOn_decodeCellFinite_cap (N : ℝ≥0) :
    ContinuousOn (fun z : CellCode (UnitCell d) => decodeCellFinite z)
      (cellCode '' {μ : FiniteMeasure (UnitCell d) | μ.mass ≤ N}) := by
  let C : Set (FiniteMeasure (UnitCell d)) := {μ | μ.mass ≤ N}
  have hCcompact : IsCompact C :=
    isCompact_setOfPred_finiteMeasure_le_of_compactSpace (UnitCell d) N
  let _ : CompactSpace C := isCompact_iff_compactSpace.mp hCcompact
  let K : Set (CellCode (UnitCell d)) := cellCode '' C
  let f : C → CellCode (UnitCell d) := fun μ => cellCode (μ : FiniteMeasure (UnitCell d))
  have hfcont : Continuous f :=
    continuous_testCode.comp continuous_subtype_val
  have hfinj : Function.Injective f := by
    intro μ ν h
    apply Subtype.ext
    exact FiniteMeasure.toMeasure_injective (testCode_injective h)
  have hemb : Topology.IsEmbedding f := (hfcont.isClosedEmbedding hfinj).isEmbedding
  let e : C ≃ₜ Set.range f := hemb.toHomeomorph
  have hKrange : K = Set.range f := by
    ext z
    constructor
    · rintro ⟨μ, hμ, rfl⟩
      exact ⟨⟨μ, hμ⟩, rfl⟩
    · rintro ⟨μ, rfl⟩
      exact ⟨μ.val, μ.property, rfl⟩
  change ContinuousOn (fun z : CellCode (UnitCell d) => decodeCellFinite z) K
  rw [hKrange, continuousOn_iff_continuous_domRestrict]
  let g : Set.range f → FiniteMeasure (UnitCell d) :=
    fun z => (e.symm z).val
  have hg_cont : Continuous g :=
    continuous_subtype_val.comp e.symm.continuous
  have hg_eq : (Set.range f).domRestrict
      (fun z : CellCode (UnitCell d) => decodeCellFinite z) = g := by
    funext z
    obtain ⟨μ, hμ⟩ := z.property
    have hmu : z.val = f μ := hμ.symm
    have hz : z = e μ := by
      apply Subtype.ext
      simpa [e, f] using hmu
    have hsymm : e.symm z = μ := by
      rw [hz, Homeomorph.symm_apply_apply]
    have hdec : decodeCellFinite z.val = μ.val := by
      apply FiniteMeasure.toMeasure_injective
      change decodeCell z.val = (μ : Measure (UnitCell d))
      rw [hmu]
      change decodeCell (cellCode (μ : FiniteMeasure (UnitCell d))) = (μ : Measure (UnitCell d))
      exact decodeCell_code (μ : Measure (UnitCell d))
    dsimp [g, Set.domRestrict]
    change decodeCellFinite z.val = (e.symm z).val
    rw [hdec]
    exact congrArg Subtype.val hsymm.symm
  rw [hg_eq]
  exact hg_cont


lemma finiteMeasure_apply_eq_mass_mul_normalize {X : Type} [MeasurableSpace X]
    [Nonempty X] (ν : FiniteMeasure X) (B : Set X) :
    (ν : Measure X) B = (ν.mass : ℝ≥0∞) * (ν.normalize : Measure X) B := by
  have h := congrArg (fun r : ℝ≥0 => (r : ℝ≥0∞)) (ν.self_eq_mass_mul_normalize B)
  rw [ENNReal.coe_mul] at h
  simpa only [FiniteMeasure.ennreal_coeFn_eq_coeFn_toMeasure,
    ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure] using h

lemma continuous_finiteMeasure_univ {X : Type} [TopologicalSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] :
    Continuous (fun ν : FiniteMeasure X => (ν : Measure X) Set.univ) := by
  have hfun : (fun ν : FiniteMeasure X => (ν : Measure X) Set.univ) =
      fun ν : FiniteMeasure X => (ν.mass : ℝ≥0∞) := by
    funext ν
    exact (FiniteMeasure.ennreal_mass (μ := ν)).symm
  rw [hfun]
  exact ENNReal.continuous_coe.comp (FiniteMeasure.continuous_mass (Ω := X))

lemma continuous_finiteMeasure_mass_coe {X : Type} [TopologicalSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] :
    Continuous (fun ν : FiniteMeasure X => (ν.mass : ℝ≥0∞)) := by
  have hfun : (fun ν : FiniteMeasure X => (ν.mass : ℝ≥0∞)) =
      ENNReal.ofNNReal ∘ fun ν : FiniteMeasure X => ν.mass := rfl
  rw [hfun]
  exact ENNReal.continuous_coe.comp (FiniteMeasure.continuous_mass (Ω := X))

lemma continuousAt_finiteMeasure_apply {X : Type} [MetricSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    [CompactSpace X] [Nonempty X] {B : Set X}
    {μ : FiniteMeasure X} (hfront : (μ : Measure X) (frontier B) = 0) :
    ContinuousAt (fun ν : FiniteMeasure X => (ν : Measure X) B) μ := by
  by_cases hzero : μ = 0
  · subst hzero
    change Tendsto (fun ν : FiniteMeasure X => (ν : Measure X) B)
      (𝓝 (0 : FiniteMeasure X)) (𝓝 (((0 : FiniteMeasure X) : Measure X) B))
    have hbound : ∀ᶠ ν in 𝓝 (0 : FiniteMeasure X),
        (fun ν : FiniteMeasure X => (ν : Measure X) B) ν ≤
          (fun ν : FiniteMeasure X => (ν : Measure X) Set.univ) ν :=
      Eventually.of_forall fun ν => measure_mono (Set.subset_univ B)
    have hmass : Tendsto (fun ν : FiniteMeasure X => (ν : Measure X) Set.univ)
        (𝓝 (0 : FiniteMeasure X)) (𝓝 (0 : ℝ≥0∞)) := by
      have h := (continuous_finiteMeasure_univ (X := X)).tendsto (0 : FiniteMeasure X)
      simpa using h
    have hlim : Tendsto (fun ν : FiniteMeasure X => (ν : Measure X) B)
        (𝓝 (0 : FiniteMeasure X)) (𝓝 (0 : ℝ≥0∞)) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hmass
        (Eventually.of_forall fun ν => by simp) hbound
    simpa using hlim
  · change Tendsto (fun ν : FiniteMeasure X => (ν : Measure X) B) (𝓝 μ)
      (𝓝 ((μ : Measure X) B))
    have hmasslim : Tendsto
        (fun ν : FiniteMeasure X => (ν.mass : ℝ≥0∞)) (𝓝 μ) (𝓝 (μ.mass : ℝ≥0∞)) := by
      exact (continuous_finiteMeasure_mass_coe (X := X)).tendsto μ
    have hnormlim : Tendsto (fun ν : FiniteMeasure X => ν.normalize)
        (𝓝 μ) (𝓝 μ.normalize) :=
      FiniteMeasure.tendsto_normalize_of_tendsto (μ := μ)
        (μs := fun ν : FiniteMeasure X => ν) tendsto_id hzero
    have hnormfront : (μ.normalize : Measure X) (frontier B) = 0 := by
      have h := finiteMeasure_apply_eq_mass_mul_normalize μ (frontier B)
      rw [hfront] at h
      have hmass_ne : (μ.mass : ℝ≥0∞) ≠ 0 := by
        have h0 : μ.mass ≠ 0 := (FiniteMeasure.mass_nonzero_iff μ).mpr hzero
        exact ENNReal.coe_ne_zero.mpr h0
      exact (mul_eq_zero.mp h.symm).resolve_left hmass_ne
    have hprob := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto'
      (μ := μ.normalize) (μs := fun ν : FiniteMeasure X => ν.normalize)
      hnormlim hnormfront
    have hEq : (fun ν : FiniteMeasure X => (ν : Measure X) B) =
        fun ν : FiniteMeasure X => (ν.mass : ℝ≥0∞) * (ν.normalize : Measure X) B := by
      funext ν
      exact finiteMeasure_apply_eq_mass_mul_normalize ν B
    rw [hEq]
    have hmul := ENNReal.Tendsto.mul hmasslim
      (Or.inl (by
        have h0 : μ.mass ≠ 0 := (FiniteMeasure.mass_nonzero_iff μ).mpr hzero
        exact ENNReal.coe_ne_zero.mpr h0))
      hprob (Or.inr (by simp))
    have hμeq := finiteMeasure_apply_eq_mass_mul_normalize μ B
    simpa [hμeq] using hmul


lemma continuousOn_decodeCell_apply_cap (N : ℝ≥0)
    {B : Set (UnitCell d)} (_hB : MeasurableSet B) :
    ContinuousOn (fun z : CellCode (UnitCell d) => (decodeCell z B).toReal)
      ((cellCode '' {μ : FiniteMeasure (UnitCell d) | μ.mass ≤ N}) ∩
        {z | decodeCell z (frontier B) = 0}) := by
  intro z hz
  let K : Set (CellCode (UnitCell d)) :=
    cellCode '' {μ : FiniteMeasure (UnitCell d) | μ.mass ≤ N}
  have hzK : z ∈ K := hz.1
  have hzF : decodeCell z (frontier B) = 0 := hz.2
  have hdec : ContinuousWithinAt (fun z : CellCode (UnitCell d) => decodeCellFinite z) K z :=
    (continuousOn_decodeCellFinite_cap N).continuousWithinAt hzK
  have hfrontμ : ((decodeCellFinite z : FiniteMeasure (UnitCell d)) : Measure (UnitCell d))
      (frontier B) = 0 := by
    simpa [decodeCellFinite] using hzF
  have heval : ContinuousAt
      (fun ν : FiniteMeasure (UnitCell d) => (ν : Measure (UnitCell d)) B)
      (decodeCellFinite z) :=
    continuousAt_finiteMeasure_apply (X := UnitCell d) (B := B) hfrontμ
  have hevalT : Tendsto
      (fun ν : FiniteMeasure (UnitCell d) => (ν : Measure (UnitCell d)) B)
      (𝓝 (decodeCellFinite z))
      (𝓝 (((decodeCellFinite z : FiniteMeasure (UnitCell d)) :
        Measure (UnitCell d)) B)) := heval
  have hcomp : Tendsto
      (fun w : CellCode (UnitCell d) =>
        (decodeCellFinite w : Measure (UnitCell d)) B) (𝓝[K] z)
      (𝓝 (((decodeCellFinite z : FiniteMeasure (UnitCell d)) :
        Measure (UnitCell d)) B)) :=
    hevalT.comp (show Tendsto (fun w : CellCode (UnitCell d) => decodeCellFinite w)
      (𝓝[K] z) (𝓝 (decodeCellFinite z)) from hdec)
  have hto : Tendsto (fun x : ℝ≥0∞ => x.toReal)
      (𝓝 (((decodeCellFinite z : FiniteMeasure (UnitCell d)) :
        Measure (UnitCell d)) B))
      (𝓝 ((((decodeCellFinite z : FiniteMeasure (UnitCell d)) :
        Measure (UnitCell d)) B).toReal)) :=
    ENNReal.continuousAt_toReal (measure_lt_top (decodeCell z) B).ne
  have hreal : ContinuousWithinAt
      (fun w : CellCode (UnitCell d) => (decodeCell w B).toReal) K z := by
    change Tendsto (fun w : CellCode (UnitCell d) => (decodeCell w B).toReal)
      (𝓝[K] z) (𝓝 ((decodeCell z B).toReal))
    have h := hto.comp hcomp
    simpa [decodeCellFinite, Function.comp_def] using h
  exact hreal.mono Set.inter_subset_left

lemma ennreal_mass_decodeCellFinite_eq_cellMassCoord {j : Grid d} {e : CellSpace d}
    (h : e j ∈ Set.range (cellCode (X := UnitCell d))) :
    ((decodeCellFinite (e j)).mass : ℝ≥0∞) = cellMassCoord (d := d) j e := by
  unfold cellMassCoord
  have h1 : e j ∅ 0 = decodeCell (e j) Set.univ :=
    (decodeCell_univ_eq_code_empty_zero h).symm
  have h2 : ((decodeCellFinite (e j)).mass : ℝ≥0∞) =
      decodeCell (e j) Set.univ := by
    rw [FiniteMeasure.ennreal_mass]
    rfl
  exact h2.trans h1.symm

def localMassGood {k : ℕ} (j : Fin k → Grid d)
    (B : Fin k → Set (UnitCell d)) : Set (CellSpace d) :=
  {e | ∀ i : Fin k,
    e (j i) ∈ Set.range (cellCode (X := UnitCell d)) ∧
      decodeCell (e (j i)) (frontier (B i)) = 0}

lemma continuousOn_localMassVector {k : ℕ} (j : Fin k → Grid d)
    {B : Fin k → Set (UnitCell d)} (hB : ∀ i, MeasurableSet (B i)) :
    ContinuousOn (localMassVector (d := d) j B) (localMassGood j B) := by
  refine continuousOn_pi.2 fun i => ?_
  intro e he
  let z0 : CellCode (UnitCell d) := e (j i)
  let μ0 : FiniteMeasure (UnitCell d) := decodeCellFinite z0
  let N : ℝ≥0 := μ0.mass + 1
  let K : Set (CellCode (UnitCell d)) :=
    cellCode '' {μ : FiniteMeasure (UnitCell d) | μ.mass ≤ N}
  let Z : Set (CellCode (UnitCell d)) :=
    {z | decodeCell z (frontier (B i)) = 0}
  let D : Set (CellCode (UnitCell d)) := K ∩ Z
  have hvalid0 : z0 ∈ Set.range (cellCode (X := UnitCell d)) := (he i).1
  have hfront0 : z0 ∈ Z := (he i).2
  have hz0K : z0 ∈ K := by
    refine ⟨μ0, ?_, ?_⟩
    · dsimp [N]
      exact le_add_right (le_refl μ0.mass)
    · exact cellCode_decodeCellFinite z0 hvalid0
  have hz0D : z0 ∈ D := ⟨hz0K, hfront0⟩
  have hproj : Tendsto (fun w : CellSpace d => w (j i))
      (𝓝[localMassGood j B] e) (𝓝[D] z0) := by
    rw [tendsto_nhdsWithin_iff]
    constructor
    · exact ((continuous_apply (j i)).tendsto e).mono_left nhdsWithin_le_nhds
    · have hne : cellMassCoord (d := d) (j i) e < (N : ℝ≥0∞) := by
        rw [← ennreal_mass_decodeCellFinite_eq_cellMassCoord (j := j i) hvalid0]
        dsimp [N, μ0]
        exact ENNReal.coe_lt_coe.mpr (lt_add_of_pos_right _ (by norm_num))
      have hmemcap : ∀ᶠ w in 𝓝[localMassGood j B] e,
          cellMassCoord (d := d) (j i) w < (N : ℝ≥0∞) :=
        mem_nhdsWithin_of_mem_nhds
          ((isOpen_lt (continuous_cellMassCoord (d := d) (j i)) continuous_const).mem_nhds hne)
      filter_upwards [hmemcap, self_mem_nhdsWithin] with w hwN hwE
      refine ⟨?_, (hwE i).2⟩
      have hvalidw : w (j i) ∈ Set.range (cellCode (X := UnitCell d)) := (hwE i).1
      refine ⟨decodeCellFinite (w (j i)), ?_, ?_⟩
      · change (decodeCellFinite (w (j i))).mass ≤ N
        rw [← ENNReal.coe_le_coe]
        rw [ennreal_mass_decodeCellFinite_eq_cellMassCoord (j := j i) hvalidw]
        exact le_of_lt hwN
      · exact cellCode_decodeCellFinite (w (j i)) hvalidw
  have hg : ContinuousWithinAt
      (fun z : CellCode (UnitCell d) => (decodeCell z (B i)).toReal) D z0 :=
    (continuousOn_decodeCell_apply_cap (d := d) N (hB i)).continuousWithinAt hz0D
  change Tendsto (fun w : CellSpace d => (decodeCell (w (j i)) (B i)).toReal)
    (𝓝[localMassGood j B] e) (𝓝 ((decodeCell (e (j i)) (B i)).toReal))
  have hgT : Tendsto (fun z : CellCode (UnitCell d) => (decodeCell z (B i)).toReal)
      (𝓝[D] z0) (𝓝 ((decodeCell z0 (B i)).toReal)) := hg
  have hcomp := hgT.comp hproj
  simpa [z0, Function.comp_def] using hcomp

lemma ae_mem_localMassGood {k : ℕ} (j : Fin k → Grid d)
    {B : Fin k → Set (UnitCell d)}
    (hfront : ∀ i, cellUniform d (frontier (B i)) = 0)
    {Q : ProbabilityMeasure (CellSpace d)}
    (hvalid : ∀ᵐ e ∂(Q : Measure (CellSpace d)),
      ∀ j : Grid d, e j ∈ Set.range (cellCode (X := UnitCell d)))
    (hint : UnitCellIntensity Q) :
    ∀ᵐ e ∂(Q : Measure (CellSpace d)), e ∈ localMassGood j B := by
  have hv : ∀ᵐ e ∂(Q : Measure (CellSpace d)),
      ∀ i : Fin k, e (j i) ∈ Set.range (cellCode (X := UnitCell d)) :=
    hvalid.mono fun e he i => he (j i)
  have hf : ∀ᵐ e ∂(Q : Measure (CellSpace d)),
      ∀ i : Fin k, decodeCell (e (j i)) (frontier (B i)) = 0 := by
    rw [ae_all_iff]
    intro i
    have hmeas : Measurable (fun e : CellSpace d =>
        decodeCell (e (j i)) (frontier (B i))) :=
      (Measure.measurable_coe (isClosed_frontier.measurableSet)).comp
        (measurable_decodeCell.comp (measurable_pi_apply (j i)))
    have hlint : (∫⁻ e, decodeCell (e (j i)) (frontier (B i))
        ∂(Q : Measure (CellSpace d))) = 0 := by
      rw [hint (j i) (frontier (B i)) isClosed_frontier.measurableSet, hfront i]
    exact (lintegral_eq_zero_iff hmeas).mp hlint
  filter_upwards [hv, hf] with e hev hef
  intro i
  exact ⟨hev i, hef i⟩

theorem localMeasurements_tendsto {k : ℕ} (j : Fin k → Grid d)
    {B : Fin k → Set (UnitCell d)} (hB : ∀ i, MeasurableSet (B i))
    (hfront : ∀ i, cellUniform d (frontier (B i)) = 0)
    {Q : ℕ → ProbabilityMeasure (CellSpace d)}
    {R : ProbabilityMeasure (CellSpace d)}
    (hQ : Tendsto Q atTop (𝓝 R))
    (hQvalid : ∀ n, ∀ᵐ e ∂(Q n : Measure (CellSpace d)),
      ∀ j : Grid d, e j ∈ Set.range (cellCode (X := UnitCell d)))
    (hRvalid : ∀ᵐ e ∂(R : Measure (CellSpace d)),
      ∀ j : Grid d, e j ∈ Set.range (cellCode (X := UnitCell d)))
    (hQint : ∀ n, UnitCellIntensity (Q n))
    (hRint : UnitCellIntensity R) :
    Tendsto (fun n => (Q n).map
        (measurable_localMassVector (d := d) j hB).aemeasurable) atTop
      (𝓝 (R.map (measurable_localMassVector (d := d) j hB).aemeasurable)) := by
  let F : CellSpace d → Fin k → ℝ := localMassVector j B
  have hFmeas : Measurable F := measurable_localMassVector j hB
  refine MeasureTheory.tendsto_of_forall_isOpen_le_liminf_nat'
    (μ := R.map hFmeas.aemeasurable) (μs := fun n => (Q n).map hFmeas.aemeasurable) ?_
  intro G hG
  rcases continuousOn_iff'.mp (continuousOn_localMassVector (d := d) j hB) G hG with
    ⟨U, hUopen, hUeq⟩
  have hlimU := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hQ hUopen
  have hQpre : ∀ n,
      ((Q n).map hFmeas.aemeasurable : Measure (Fin k → ℝ)) G =
        (Q n : Measure (CellSpace d)) U := by
    intro n
    rw [ProbabilityMeasure.map_apply' (Q n) hFmeas.aemeasurable hG.measurableSet]
    have hzero : (Q n : Measure (CellSpace d)) (localMassGood j B)ᶜ = 0 := by
      have hae := ae_mem_localMassGood j hfront (hQvalid n) (hQint n)
      have h := ae_iff.mp hae
      change (Q n : Measure (CellSpace d)) {a : CellSpace d | a ∉ localMassGood j B} = 0
      exact h
    calc
      (Q n : Measure (CellSpace d)) (localMassVector j B ⁻¹' G)
          = (Q n : Measure (CellSpace d))
              ((localMassVector j B ⁻¹' G) ∩ localMassGood j B) :=
            (measure_inter_conull hzero).symm
      _ = (Q n : Measure (CellSpace d)) (U ∩ localMassGood j B) := by rw [hUeq]
      _ = (Q n : Measure (CellSpace d)) U := measure_inter_conull hzero
  have hRpre :
      ((R.map hFmeas.aemeasurable : ProbabilityMeasure (Fin k → ℝ)) :
        Measure (Fin k → ℝ)) G =
        (R : Measure (CellSpace d)) U := by
    rw [ProbabilityMeasure.map_apply' R hFmeas.aemeasurable hG.measurableSet]
    have hzero : (R : Measure (CellSpace d)) (localMassGood j B)ᶜ = 0 := by
      have hae := ae_mem_localMassGood j hfront hRvalid hRint
      have h := ae_iff.mp hae
      change (R : Measure (CellSpace d)) {a : CellSpace d | a ∉ localMassGood j B} = 0
      exact h
    calc
      (R : Measure (CellSpace d)) (localMassVector j B ⁻¹' G)
          = (R : Measure (CellSpace d))
              ((localMassVector j B ⁻¹' G) ∩ localMassGood j B) :=
            (measure_inter_conull hzero).symm
      _ = (R : Measure (CellSpace d)) (U ∩ localMassGood j B) := by rw [hUeq]
      _ = (R : Measure (CellSpace d)) U := measure_inter_conull hzero
  rw [hRpre]
  have hfun : (fun n => (((Q n).map hFmeas.aemeasurable :
      ProbabilityMeasure (Fin k → ℝ)) : Measure (Fin k → ℝ)) G) =
      fun n => (Q n : Measure (CellSpace d)) U := by
    funext n
    exact hQpre n
  rw [hfun]
  exact hlimU

end
end SharpTorus
