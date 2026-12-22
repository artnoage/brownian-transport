module

public import Torus.BallWindow
public import Torus.FiniteMarks
public import Torus.Compat

@[expose] public section

/-! The two endpoints use the same encoded ball occupation. -/

namespace SharpTorus
open MeasureTheory ProbabilityTheory Filter OMA.S_arxiv_2307_10325
open scoped ENNReal Topology BoundedContinuousFunction
noncomputable section

variable {d : ℕ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  {W : Motion d Ω} {Y : ℕ → Ω → Vec d}

def ballRoot (h : BrownianSample P W Y (ballInitial d)) (n : ℕ) (x : Vec d) (ω : Ω) :=
  cellShift (label (ballLength d n • x)) (ballField h n ω)

theorem measurable_ballRoot (h : BrownianSample P W Y (ballInitial d)) (n : ℕ) (x : Vec d) :
    Measurable (ballRoot h n x) :=
  (continuous_cellShift _).measurable.comp (measurable_ballField h n)

def ballTag (h : BrownianSample P W Y (ballInitial d)) (n : ℕ) (w : Ω × Vec d) :=
  (ballRoot h n w.2 w.1, place (frac (ballLength d n • w.2)))

theorem measurable_ballTag (h : BrownianSample P W Y (ballInitial d)) (n : ℕ) :
    Measurable (ballTag h n) := by
  have ht : Continuous (Function.uncurry (cellShift (d := d))) :=
    continuous_prod_of_discrete_left.mpr continuous_cellShift
  have hs : Measurable (fun w : Ω × Vec d ↦ ballLength d n • w.2) := measurable_snd.const_smul (ballLength d n)
  exact (ht.measurable.comp ((measurable_label.comp hs).prodMk
    ((measurable_ballField h n).comp measurable_fst))).prodMk
      (measurable_place.comp (measurable_frac.comp hs))

variable [IsProbabilityMeasure P]

def ballRootLaw (h : BrownianSample P W Y (ballInitial d)) (n : ℕ) (x : Vec d) :
    ProbabilityMeasure (CellSpace d) :=
  ⟨P.map (ballRoot h n x),SharpTorus.isProbabilityMeasure_map (measurable_ballRoot h n x).aemeasurable⟩

def BallSourceLimit (h : BrownianSample P W Y (ballInitial d))
    (R : ProbabilityMeasure (CellSpace d)) : Prop :=
  ∀ x ∈ unitBall d, ∀ F : (CellSpace d × UnitCell d) →ᵇ ℝ,
    Tendsto (fun n ↦ ∫ z, F z ∂(ballRootLaw h n x : Measure (CellSpace d)).prod (cellUniform d))
      atTop (𝓝 (∫ z, F z ∂(R : Measure (CellSpace d)).prod (cellUniform d)))

def BallTargetLimit (h : BrownianSample P W Y (ballInitial d))
    (R : ProbabilityMeasure (CellSpace d)) : Prop :=
  ∀ x ∈ unitBall d, ∀ F : (CellSpace d × UnitCell d) →ᵇ ℝ,
    Tendsto (fun n ↦ ∫ z, F z ∂((ballRootLaw h n x : Measure (CellSpace d)) ⊗ₘ cellKernel d))
      atTop (𝓝 (∫ z, F z ∂((R : Measure (CellSpace d)) ⊗ₘ cellKernel d)))

end
end SharpTorus
