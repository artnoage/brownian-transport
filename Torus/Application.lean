module

public import Torus.Bridge
public import Torus.Cost
public import Torus.LocalMass
public import Torus.Compat

@[expose] public section

/-! No measurability assumptions are needed to transfer cost sequences between
arbitrary original Brownian samples in the parameter range of the problem. -/

namespace SharpTorus
open MeasureTheory ProbabilityTheory Filter OMA.S_arxiv_2307_10325 OMA.R_arxiv_2307_10325_R1
open scoped ENNReal Topology

variable {d : ℕ} {p : ℝ} {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
  {P : Measure Ω} {Q : Measure Ω'}
  {W : Motion d Ω} {Y : ℕ → Ω → Vec d} {V : Motion d Ω'} {X : ℕ → Ω' → Vec d}

theorem continuous_flatDistance {d : ℕ} :
    Continuous (fun z : Vec d × Vec d ↦ flatDistance z.1 z.2) := by
  unfold flatDistance euclideanNorm
  fun_prop

theorem ball_cost_ae (hp : 0 < p) (hd : 3 ≤ d) (hs : BrownianSample P W Y (ballInitial d))
    (n : ℕ) : AEStronglyMeasurable (uniformCost p euclid (unitBall d))
      (P.map (ballOccupation W Y n)) := by
  have hn : (unitBall d).Nonempty := ⟨0, by simp [unitBall, euclideanNorm]⟩
  have hv := ((isOpen_unitBall d).measure_pos volume hn).ne'
  refine ae_measurable_uniformCost (isCompact_univ_pi fun _ ↦ isCompact_Icc)
    (measurableSet_unitBall d) (unitBall_subset_cube d) hv hp
    (continuous_euclideanNorm.comp (continuous_fst.sub continuous_snd))
    (fun x y ↦ euclideanNorm_nonneg (x-y)) ?_
  have hm := Measure.measurable_coe (measurableSet_unitBall d)
  exact (ae_map_iff (brownianSample_aemeasurable_ballOccupation hs n)
    (measurableSet_eq_fun hm (measurable_const (a := (∞ : ℝ≥0∞)))).compl).mpr
      (ae_ballOccupation_unitBall_ne_top hd hs n)

theorem torus_cost_ae (hp : 0 < p) (hs : BrownianSample P W Y (phase d)) (T : ℝ) :
    AEStronglyMeasurable (uniformCost p flatDistance (fundamentalCube d))
      (P.map (torusOccupation W Y T)) := by
  have hm : MeasurableSet (fundamentalCube d) := box_fundamental ▸ box_measurable (0 : Vec d) 1
  have hv : volume (fundamentalCube d) ≠ 0 := by simp [← box_fundamental, box_volume]
  have hsub : fundamentalCube d ⊆ Set.univ.pi (fun _ : Fin d => Set.Icc (0 : ℝ) 1) :=
    fun _ h i _ ↦ ⟨(h i).1, (h i).2.le⟩
  refine ae_measurable_uniformCost (isCompact_univ_pi fun _ ↦ isCompact_Icc)
    hm hsub hv hp continuous_flatDistance flatDistance_nonneg ?_
  exact (ae_map_iff (brownianSample_aemeasurable_torusOccupation hs T)
    (measurableSet_eq_fun (Measure.measurable_coe hm)
      (measurable_const (a := (∞ : ℝ≥0∞)))).compl).mpr
    (ae_torusOccupation_fundamentalCube_ne_top hs T)

theorem ball_cost_sequence_unique (hp : 0 < p) (hd : 3 ≤ d)
    (hs : BrownianSample P W Y (ballInitial d)) (ht : BrownianSample Q V X (ballInitial d)) :
    ballSeq p P W Y = ballSeq p Q V X := by
  funext n
  exact congrArg (· / _) (brownianSample_integral_ballOccupation_eq hs ht n
    (ball_cost_ae hp hd hs n))

theorem torus_cost_sequence_unique (hp : 0 < p)
    (hs : BrownianSample P W Y (phase d)) (ht : BrownianSample Q V X (phase d)) :
    torusSeq p P W Y = torusSeq p Q V X := by
  funext T
  exact congrArg (· / _) (brownianSample_integral_torusOccupation_eq hs ht T
    (torus_cost_ae hp hs T))

/-- The outstanding hypotheses only concern the common random environment and the
two finite transport models. All cost measurability and law transfers are proved. -/
def GridEstimates : Prop :=
  ∀ (d : ℕ) (p : ℝ), 0 < p → Allowed d p →
  ∃ M : CellModel d, M.Correction p ∧
    (∃ (Ω : Type) (_m : MeasurableSpace Ω) (P : Measure Ω) (W : Motion d Ω) (Y : ℕ → Ω → Vec d),
      IsProbabilityMeasure P ∧ BrownianSample P W Y (ballInitial d) ∧
      FiniteModel M p atTop (ballSeq p P W Y)) ∧
    (∃ (Ω : Type) (_m : MeasurableSpace Ω) (P : Measure Ω) (W : Motion d Ω) (Y : ℕ → Ω → Vec d),
      IsProbabilityMeasure P ∧ BrownianSample P W Y (phase d) ∧
      FiniteModel M p atTop (torusSeq p P W Y))

theorem GridEstimates.inputs (h : GridEstimates) : CellInputs := by
  intro d p hp hd
  obtain ⟨M, hc, ⟨Ω, m, P, W, Y, hP, hs, hb⟩, ⟨Ξ, m', Q, V, X, hQ, ht, htor⟩⟩ := h d p hp hd
  exact ⟨M, hc, ⟨Ω, m, P, W, Y, hP, hs, ball_cost_ae hp hd.dim hs, hb⟩,
    ⟨Ξ, m', Q, V, X, hQ, ht, torus_cost_ae hp ht, htor⟩⟩

theorem goal_of_grid_estimates (h : GridEstimates) : Goal := goal_of_cell_inputs h.inputs

theorem r1_of_grid_estimates (h : GridEstimates) : H1 ∧ H2 ∧ H3 := r1_of_cell_inputs h.inputs

end SharpTorus
