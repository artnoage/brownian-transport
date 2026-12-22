module

public import Torus.FieldLimit
public import Torus.Compat

@[expose] public section

/-!
# Recovering the uniform origin cell when the assembled measure is volume

Routes ranked before the formal proof:

1. **Zero-cell domination and unit intensity (adopted).**  From the
   assumption that `assembled` is volume almost surely, look at the `i = 0`
   summand `(decodeCell (e 0)).map (fun k ↦ t + k.val)` of `assembled`.
   It is bounded by `volume`; translating by `-t` and restricting to the
   closed unit cell gives `(decodeCell (e 0)).map Subtype.val ≤ volume` and
   mass at most `1`.  The mean identity
   `∫⁻ e, decodeCell (e 0) Set.univ ∂R = 1` then forces mass exactly `1`
   a.e.; equality against the unit-volume closed cell yields
   `(decodeCell (e 0)).map Subtype.val = phase d = (cellUniform d).map
   Subtype.val`, and injectivity of `Subtype.val` gives
   `decodeCell (e 0) = cellUniform d`.  Validity of the code then identifies
   `e 0`.
2. **Show the closed and half-open cube restrictions coincide a.e., then use
   the explicit `cellPart volume` computation.**  Equivalent to Route 1 but
   needs a separate identification of the zero-cell part with `cellPart volume`.
3. **Use the target marginal `(R ⊗ cellKernel).snd = cellUniform d` and
   disintegration to recover the zero-cell conditional law.**  Needs
   disintegration machinery and does not directly identify `e 0` on the
   support of `R`.
-/

namespace SharpTorus
open MeasureTheory ProbabilityTheory Filter OMA.S_arxiv_2307_10325
open scoped ENNReal Topology

noncomputable section

variable {d : ℕ}

/-- A fixed `(e,t)` witness of `assembled = volume` dominates the zero-cell
contribution translated back to the unit cell. -/
private theorem map_le_volume_of_assembled (e : CellSpace d) (t : Vec d)
    (hvol : assembled Subtype.val cellShift (cellKernel d) (e, t) = volume) :
    (decodeCell (e 0)).map Subtype.val ≤ (volume : Measure (Vec d)) := by
  have hle0 : (cellKernel d (cellShift 0 e)).map
      (site Subtype.val t (0 : Grid d)) ≤ volume := by
    rw [← hvol]
    exact Measure.le_sum (fun i : Grid d ↦
      (cellKernel d (cellShift i e)).map (site Subtype.val t i)) 0
  have hcell : cellKernel d (cellShift 0 e) = decodeCell (e 0) := by
    simp [cellKernel, cellShift]
  have hemb0 : embedCell (0 : Grid d) = 0 := by
    funext j
    simp [embedCell]
  have hsite : (fun k : UnitCell d ↦ site Subtype.val t (0 : Grid d) k) =
      (fun k : UnitCell d ↦ t + k.val) := by
    funext k
    simp [site, hemb0]
  have hle0' : (decodeCell (e 0)).map
      (fun k : UnitCell d ↦ t + k.val) ≤ volume := by
    simpa [hcell, hsite] using hle0
  have hsub_meas : Measurable (fun x : Vec d ↦ x - t) :=
    measurable_id.sub measurable_const
  have hsite_meas : Measurable (fun k : UnitCell d ↦ t + k.val) :=
    measurable_const.add measurable_subtype_coe
  have hmap := Measure.map_mono hle0' hsub_meas
  have hcomp : (fun x : Vec d ↦ x - t) ∘
      (fun k : UnitCell d ↦ t + k.val) = Subtype.val := by
    funext k
    simp
  have hleft : ((decodeCell (e 0)).map (fun k : UnitCell d ↦ t + k.val)).map
      (fun x : Vec d ↦ x - t) = (decodeCell (e 0)).map Subtype.val := by
    rw [Measure.map_map hsub_meas hsite_meas, hcomp]
  have htrans : (volume : Measure (Vec d)).map (fun x : Vec d ↦ x - t) = volume := by
    have h := (measurePreserving_add_left (volume : Measure (Vec d)) (-t)).map_eq
    have hfun : (fun x : Vec d ↦ x - t) =
        (fun x : Vec d ↦ -t + x) := by
      funext x
      simp [sub_eq_add_neg, add_comm]
    rwa [hfun]
  rwa [hleft, htrans] at hmap

theorem uniform_code_of_volume {R : ProbabilityMeasure (CellSpace d)}
    (hR : FieldProperties R)
    (hv : ¬ NonLebesgue (R : Measure (CellSpace d))) :
    ∀ᵐ e ∂(R : Measure (CellSpace d)), e 0 = testCode (cellUniform d) := by
  classical
  let μR : Measure (CellSpace d) := (R : Measure (CellSpace d))
  have hvol_w : ∀ᵐ w ∂(μR.prod (phase d)),
      assembled Subtype.val cellShift (cellKernel d) w = volume := by
    have hv' : ¬ ¬ ∀ᵐ w ∂(μR.prod (phase d)),
        assembled Subtype.val cellShift (cellKernel d) w = volume := by
      simpa [NonLebesgue, μR] using hv
    exact not_not.mp hv'
  have hvol_e : ∀ᵐ e ∂μR, ∀ᵐ t ∂phase d,
      assembled Subtype.val cellShift (cellKernel d) (e, t) = volume :=
    Measure.ae_ae_of_ae_prod hvol_w

  let C : Set (Vec d) := Set.univ.pi fun _ : Fin d => Set.Icc (0 : ℝ) 1
  have hC_meas : MeasurableSet C := by
    dsimp [C]
    exact MeasurableSet.pi Set.countable_univ fun _ _ => measurableSet_Icc
  have hCvol : (volume : Measure (Vec d)) C = 1 := by
    dsimp [C]
    rw [volume_pi_pi]
    simp [Real.volume_Icc]
  have hfund : fundamentalCube d =
      Set.pi Set.univ (fun _ : Fin d => Set.Ico (0 : ℝ) 1) := by
    rw [← box_fundamental]
    ext x
    simp [box]
  have hphase_eq : (volume : Measure (Vec d)).restrict C = phase d := by
    have hae : (Set.pi Set.univ (fun _ : Fin d => Set.Ico (0 : ℝ) 1)) =ᵐ[volume] C := by
      have h := (Measure.univ_pi_Ico_ae_eq_Icc
        (μ := fun _ : Fin d => (volume : Measure ℝ))
        (f := fun _ : Fin d => (0 : ℝ)) (g := fun _ : Fin d => (1 : ℝ)))
      have hC : C = Set.Icc (fun _ : Fin d => (0 : ℝ))
          (fun _ : Fin d => (1 : ℝ)) := by
        dsimp [C]
        simp
      rw [← volume_pi] at h
      simpa [hC] using h
    rw [phase, hfund]
    exact (Measure.restrict_congr_set hae).symm

  have hmap_le : ∀ᵐ e ∂μR, (decodeCell (e 0)).map Subtype.val ≤
      (volume : Measure (Vec d)) := by
    filter_upwards [hvol_e] with e he
    obtain ⟨t, ht⟩ := he.exists
    exact map_le_volume_of_assembled e t ht

  have hmass_le : ∀ᵐ e ∂μR, decodeCell (e 0) Set.univ ≤ 1 := by
    filter_upwards [hmap_le] with e hmap
    have hpre : (Subtype.val : UnitCell d → Vec d) ⁻¹' C = Set.univ := by
      ext k
      simp only [Set.mem_preimage, Set.mem_univ, iff_true]
      dsimp [C]
      exact k.2
    have hmassC : (decodeCell (e 0)).map Subtype.val C =
        decodeCell (e 0) Set.univ := by
      rw [Measure.map_apply measurable_subtype_coe hC_meas, hpre]
    calc
      decodeCell (e 0) Set.univ
          = (decodeCell (e 0)).map Subtype.val C := hmassC.symm
      _ ≤ (volume : Measure (Vec d)) C := hmap C
      _ = 1 := hCvol

  have hmeas_fun : Measurable (fun e : CellSpace d ↦
      decodeCell (e 0) Set.univ) :=
    (Measure.measurable_coe (α := UnitCell d) MeasurableSet.univ).comp
      (measurable_decodeCell.comp (measurable_pi_apply 0))

  have hmass_one : ∀ᵐ e ∂μR, decodeCell (e 0) Set.univ = 1 := by
    have hmean : (∫⁻ e, decodeCell (e 0) Set.univ ∂μR) = 1 := by
      simpa [μR] using hR.mean 0
    have hconst_int : (∫⁻ _ : CellSpace d, (1 : ℝ≥0∞) ∂μR) = 1 := by
      simp [μR]
    refine ae_eq_of_ae_le_of_lintegral_le (μ := μR)
      (f := fun e : CellSpace d ↦ decodeCell (e 0) Set.univ)
      (g := fun _ : CellSpace d ↦ (1 : ℝ≥0∞)) hmass_le ?_ aemeasurable_const ?_
    · rw [hmean]
      exact ENNReal.one_ne_top
    · rw [hconst_int, hmean]

  have hmap_eq_uniform : ∀ᵐ e ∂μR,
      (decodeCell (e 0)).map Subtype.val = phase d := by
    filter_upwards [hmap_le, hmass_one] with e hmap hmass
    let μ : Measure (UnitCell d) := decodeCell (e 0)
    have hμfin : IsFiniteMeasure μ := decodeCell_finite _
    have hmapfin : IsFiniteMeasure (μ.map Subtype.val) := by
      constructor
      rw [Measure.map_apply measurable_subtype_coe MeasurableSet.univ]
      simp [μ]
    have hleC : μ.map Subtype.val ≤ (volume : Measure (Vec d)).restrict C := by
      refine Measure.le_iff.mpr ?_
      intro s hs
      rw [Measure.restrict_apply hs]
      have hpre : (Subtype.val : UnitCell d → Vec d) ⁻¹' s =
          (Subtype.val) ⁻¹' (s ∩ C) := by
        ext k
        simp only [Set.mem_preimage, Set.mem_inter_iff]
        constructor
        · intro hk
          exact ⟨hk, k.2⟩
        · intro hk
          exact hk.1
      calc
        (μ.map Subtype.val) s = μ (Subtype.val ⁻¹' s) := by
          rw [Measure.map_apply measurable_subtype_coe hs]
        _ = μ (Subtype.val ⁻¹' (s ∩ C)) := by rw [hpre]
        _ = (μ.map Subtype.val) (s ∩ C) := by
          rw [Measure.map_apply measurable_subtype_coe (hs.inter hC_meas)]
        _ ≤ (volume : Measure (Vec d)) (s ∩ C) := hmap (s ∩ C)
    have huniv : (μ.map Subtype.val) Set.univ =
        ((volume : Measure (Vec d)).restrict C) Set.univ := by
      rw [Measure.restrict_apply_univ]
      have hmuuniv : (μ.map Subtype.val) Set.univ = μ Set.univ := by
        rw [Measure.map_apply measurable_subtype_coe MeasurableSet.univ]
        simp
      rw [hmuuniv]
      change decodeCell (e 0) Set.univ = (volume : Measure (Vec d)) C
      rw [hmass, hCvol]
    have hmap_eq_C : μ.map Subtype.val = (volume : Measure (Vec d)).restrict C :=
      Measure.eq_of_le_of_measure_univ_eq hleC huniv
    rw [hmap_eq_C, hphase_eq]

  have hdecode_eq_uniform : ∀ᵐ e ∂μR, decodeCell (e 0) = cellUniform d := by
    filter_upwards [hmap_eq_uniform] with e hmap
    have hphase : (decodeCell (e 0)).map Subtype.val = phase d := hmap
    have hcu : (cellUniform d).map Subtype.val = phase d := cellUniform_map d
    exact MeasurableEmbedding.map_injective
      (MeasurableEmbedding.subtype_coe hC_meas) (hphase.trans hcu.symm)

  filter_upwards [hR.valid, hdecode_eq_uniform] with e hvalid hdecode
  have htest_valid : testCode (decodeCell (e 0)) = e 0 := by
    rcases hvalid 0 with ⟨ν, hν⟩
    have hν' : testCode ((ν : Measure (UnitCell d))) = e 0 := by
      simpa [cellCode] using hν
    have hdec : decodeCell (e 0) = (ν : Measure (UnitCell d)) := by
      rw [← hν]
      exact decodeCell_code ((ν : Measure (UnitCell d)))
    rw [hdec]
    exact hν'
  rw [← htest_valid, hdecode]

end
end SharpTorus
