module

public import Torus.MirrorField
public import Torus.Compat

@[expose] public section

/-! Continuity of reflection on the valid part of the compact coding
space and passage to the limit under that support condition. -/

namespace SharpTorus
open MeasureTheory ProbabilityTheory Filter OMA.S_arxiv_2307_10325
open scoped ENNReal NNReal Topology
noncomputable section

variable {d : ℕ}

def validFields (d : ℕ) : Set (CellSpace d) :=
  {e | ∀ i, e i ∈ Set.range (cellCode (X := UnitCell d))}

theorem continuousOn_cell_decode (i : Grid d) :
    ContinuousOn (fun e : CellSpace d ↦ decodeCellFinite (e i)) (validFields d) := by
  intro e he
  let N := (decodeCellFinite (e i)).mass + 1
  let K := cellCode '' {μ : FiniteMeasure (UnitCell d) | μ.mass ≤ N}
  have hz : e i ∈ K :=
    ⟨decodeCellFinite (e i), by
      change (decodeCellFinite (e i)).mass ≤ (decodeCellFinite (e i)).mass + 1
      exact le_add_right le_rfl, cellCode_decodeCellFinite _ (he i)⟩
  have ht : Tendsto (fun w : CellSpace d ↦ w i) (𝓝[validFields d] e) (𝓝[K] (e i)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨((continuous_apply i).tendsto e).mono_left
      nhdsWithin_le_nhds, ?_⟩
    have hu : cellMassCoord i e < (N : ℝ≥0∞) := by
      rw [← ennreal_mass_decodeCellFinite_eq_cellMassCoord (he i)]
      exact ENNReal.coe_lt_coe.mpr (lt_add_of_pos_right _ (by norm_num))
    have hv : ∀ᶠ w in 𝓝[validFields d] e, cellMassCoord i w < (N : ℝ≥0∞) :=
      mem_nhdsWithin_of_mem_nhds ((isOpen_lt (continuous_cellMassCoord i) continuous_const).mem_nhds hu)
    filter_upwards [hv,self_mem_nhdsWithin] with w hw hw'
    refine ⟨decodeCellFinite (w i), ?_,cellCode_decodeCellFinite _ (hw' i)⟩
    change (decodeCellFinite (w i)).mass ≤ N
    rw [← ENNReal.coe_le_coe,ennreal_mass_decodeCellFinite_eq_cellMassCoord (hw' i)]
    exact hw.le
  exact ((continuousOn_decodeCellFinite_cap N) _ hz).tendsto.comp ht

theorem continuousOn_mirrorField : ContinuousOn (mirrorField (d := d)) (validFields d) := by
  refine continuousOn_pi.mpr fun i ↦ ?_
  have h := (FiniteMeasure.continuous_map continuous_mirrorOffset).comp_continuousOn
    (continuousOn_cell_decode (-i))
  exact continuous_testCode.comp_continuousOn h

theorem tendsto_on_validFields {Q : ℕ → ProbabilityMeasure (CellSpace d)}
    {R : ProbabilityMeasure (CellSpace d)} {f : CellSpace d → CellSpace d}
    (hm : Measurable f) (hc : ContinuousOn f (validFields d))
    (hQ : Tendsto Q atTop (𝓝 R))
    (hv : ∀ n, ∀ᵐ e ∂(Q n : Measure (CellSpace d)), e ∈ validFields d)
    (hu : ∀ᵐ e ∂(R : Measure (CellSpace d)), e ∈ validFields d) :
    Tendsto (fun n ↦ (Q n).map f) atTop (𝓝 (R.map f)) := by
  refine MeasureTheory.tendsto_of_forall_isOpen_le_liminf_nat' ?_
  intro G hG
  obtain ⟨U,hU,he⟩ := continuousOn_iff'.mp hc G hG
  have ha (S : ProbabilityMeasure (CellSpace d))
      (hs : ∀ᵐ e ∂(S : Measure (CellSpace d)), e ∈ validFields d) :
      (S.map f : Measure (CellSpace d)) G = (S : Measure (CellSpace d)) U := by
    have hz : (S : Measure (CellSpace d)) (validFields d)ᶜ = 0 := ae_iff.mp hs
    rw [ProbabilityMeasure.map_apply' S hm.aemeasurable hG.measurableSet,
      ← measure_inter_conull hz, he,measure_inter_conull hz]
  rw [ha R hu]
  have hb : (fun n ↦ ((Q n).map f : Measure (CellSpace d)) G) =
      fun n ↦ (Q n : Measure (CellSpace d)) U := funext fun n ↦ ha (Q n) (hv n)
  rw [hb]
  exact ProbabilityMeasure.le_liminf_measure_open_of_tendsto hQ hU

end
end SharpTorus
