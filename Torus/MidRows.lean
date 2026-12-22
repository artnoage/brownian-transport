module

public import Torus.CommonReflection
public import Torus.Compat

@[expose] public section

/-! Convex averaging of stationary transport kernels. -/

namespace SharpTorus
open MeasureTheory ProbabilityTheory Filter OMA.S_arxiv_2307_10325
open scoped ENNReal NNReal Topology
noncomputable section

variable {E K A B : Type} [MeasurableSpace E] [MeasurableSpace K]
  [MeasurableSpace A] [MeasurableSpace B] {d : ℕ}

def halfSum (μ ν : Measure A) := (2 : ℝ≥0∞)⁻¹ • μ + (2 : ℝ≥0∞)⁻¹ • ν

theorem halfSum_apply (μ ν : Measure A) (s : Set A) :
    halfSum μ ν s = (2 : ℝ≥0∞)⁻¹ * μ s + (2 : ℝ≥0∞)⁻¹ * ν s := by
  simp [halfSum]

theorem halfSum_id (μ : Measure A) : halfSum μ μ = μ := by
  rw [halfSum,← add_smul,ENNReal.inv_two_add_inv_two,one_smul]

theorem halfSum_map (μ ν : Measure A) {f : A → B} (hf : Measurable f) :
    (halfSum μ ν).map f = halfSum (μ.map f) (ν.map f) := by
  rw [halfSum,Measure.map_add _ _ hf,Measure.map_smul _ hf.aemeasurable,Measure.map_smul _ hf.aemeasurable]
  rfl

instance isProbabilityMeasure_halfSum (μ ν : Measure A)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] : IsProbabilityMeasure (halfSum μ ν) := by
  constructor
  simp [halfSum_apply,ENNReal.inv_two_add_inv_two]

def midRows (κ η : Kernel E K) : Kernel E K where
  toFun e := halfSum (κ e) (η e)
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
    simp only [halfSum_apply]
    exact (measurable_const.mul (κ.measurable_coe hs)).add
      (measurable_const.mul (η.measurable_coe hs))

theorem midRows_apply (κ η : Kernel E K) (e : E) : midRows κ η e = halfSum (κ e) (η e) := rfl

instance isMarkovKernel_midRows (κ η : Kernel E K)
    [IsMarkovKernel κ] [IsMarkovKernel η] : IsMarkovKernel (midRows κ η) :=
  ⟨fun e ↦ isProbabilityMeasure_halfSum (κ e) (η e)⟩

theorem RowBalance.mid {P : Measure E} {τ : Grid d → E → E} {u : Measure K}
    {ν : Kernel E K} {κ η : Kernel E (K × Grid d × K)}
    (hk : RowBalance P τ u ν κ) (he : RowBalance P τ u ν η) :
    RowBalance P τ u ν (midRows κ η) := by
  filter_upwards [hk,he] with e h1 h2 j
  constructor
  · rw [midRows_apply,Measure.fst,halfSum_map _ _ measurable_fst]
    change halfSum (κ (τ j e)).fst (η (τ j e)).fst = _
    rw [(h1 j).1,(h2 j).1,halfSum_id]
  · have hh (z : Grid d) (x : E) (s : Set K) (hs : MeasurableSet s) :
        edgeSlice (midRows κ η).snd z x s =
          (2 : ℝ≥0∞)⁻¹ * edgeSlice κ.snd z x s + (2 : ℝ≥0∞)⁻¹ * edgeSlice η.snd z x s := by
      simp only [edgeSlice_apply _ _ _ hs,Kernel.snd_apply,midRows_apply,
        halfSum_map _ _ measurable_snd,halfSum_apply]
    ext s hs
    have ha := congrArg (fun μ : Measure K ↦ μ s) (h1 j).2
    have hb := congrArg (fun μ : Measure K ↦ μ s) (h2 j).2
    simp only [Measure.sum_apply _ hs] at ha hb ⊢
    simp_rw [fun z x ↦ hh z x s hs]
    rw [ENNReal.tsum_add,ENNReal.tsum_mul_left,ENNReal.tsum_mul_left,ha,hb,
      ← add_mul,ENNReal.inv_two_add_inv_two,one_mul]

end
end SharpTorus
