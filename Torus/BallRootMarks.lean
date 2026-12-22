module

public import Torus.BallTag
public import Torus.MarkLimit
public import Torus.Compat

@[expose] public section

/-! The two offsets from an interior root. The occupation-biased offset
is controlled by uniform integrability of the cell masses. -/

namespace SharpTorus
open MeasureTheory ProbabilityTheory Filter OMA.S_arxiv_2307_10325
open scoped ENNReal Topology BoundedContinuousFunction
noncomputable section

variable {d n : ℕ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {W : Motion d Ω} {Y : ℕ → Ω → Vec d}
  {R : ProbabilityMeasure (CellSpace d)}

theorem ballRootLaw_valid (h : BrownianSample P W Y (ballInitial d)) (n : ℕ) (x : Vec d) :
    ∀ᵐ e ∂(ballRootLaw h n x : Measure (CellSpace d)),
      ∀ j : Grid d, e j ∈ Set.range (cellCode (X := UnitCell d)) := by
  have he : MeasurableSet {e : CellSpace d | ∀ j : Grid d,
      e j ∈ Set.range (cellCode (X := UnitCell d))} := by
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun j ↦
      (measurable_pi_apply j) code_range_measurable
  apply (ae_map_iff (measurable_ballRoot h n x).aemeasurable he).mpr
  exact .of_forall fun ω j ↦ encodeField_valid (ballWindow h n ω)
    (j + label (ballLength d n • x))

theorem ballRootLaw_second (hd : 3 ≤ d) (h : BrownianSample P W Y (ballInitial d))
    (hn : 0 < n) (x : Vec d) (j : Grid d) :
    (∫⁻ e, (decodeCell (e j) Set.univ)^2 ∂(ballRootLaw h n x : Measure (CellSpace d))) ≤
      ENNReal.ofReal (2 * ballVarConst d 1 + 2) := by
  have hm : Measurable (fun e : CellSpace d ↦ (decodeCell (e j) Set.univ)^2) :=
    ((Measure.measurable_coe MeasurableSet.univ).comp
      (measurable_decodeCell.comp (measurable_pi_apply j))).pow_const _
  change (∫⁻ e, (decodeCell (e j) Set.univ)^2 ∂P.map (ballRoot h n x)) ≤ _
  rw [lintegral_map hm (measurable_ballRoot h n x)]
  refine le_of_eq_of_le ?_ (ballWindow_lintegral_cell_sq_le hd h hn (j + label (ballLength d n • x)))
  exact lintegral_congr fun ω ↦ congrArg (· ^ 2)
    (decodeField_mass (ballWindow h n ω) (j + label (ballLength d n • x)))

def BallRootLimit (h : BrownianSample P W Y (ballInitial d))
    (R : ProbabilityMeasure (CellSpace d)) : Prop :=
  ∀ x ∈ unitBall d, Tendsto (fun n ↦ ballRootLaw h n x) atTop (𝓝 R)

theorem ball_root_marks (hd : 3 ≤ d) (h : BrownianSample P W Y (ballInitial d))
    (ht : BallRootLimit h R) : BallSourceLimit h R ∧ BallTargetLimit h R := by
  constructor
  · intro x hx F
    let u : ProbabilityMeasure (UnitCell d) := ⟨cellUniform d,inferInstance⟩
    have hu : Tendsto (fun n ↦ (ballRootLaw h n x).prod u) atTop (𝓝 (R.prod u)) :=
      ProbabilityMeasure.continuous_prod.continuousAt.tendsto.comp
        ((ht x hx).prodMk_nhds (tendsto_const_nhds (x := u)))
    exact ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hu F
  · intro x hx F
    have hQ := ht x hx
    rw [← tendsto_add_atTop_iff_nat 1] at hQ ⊢
    exact weighted_limit_integral hQ (fun n ↦ ballRootLaw_valid h (n+1) x)
      (show ENNReal.ofReal (2 * ballVarConst d 1 + 2) ≠ ∞ from ENNReal.ofReal_ne_top)
      (fun n j ↦ ballRootLaw_second hd h (Nat.succ_pos n) x j) F

end
end SharpTorus
