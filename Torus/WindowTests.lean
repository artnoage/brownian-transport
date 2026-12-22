module

public import Torus.BallMoments
public import Torus.MomentUniqueness
public import Torus.PartitionLaw
public import Torus.Compat

@[expose] public section

/-! A finite list of local tests, including any finite family of possibly
overlapping boxes. The combined test uses the same coefficients as the
integer projections in the moment uniqueness theorem. -/

namespace SharpTorus
open MeasureTheory ProbabilityTheory Filter OMA.S_arxiv_2307_10325
open scoped ENNReal NNReal Topology
noncomputable section

variable {d n m : ℕ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  {W : Motion d Ω} {Y : ℕ → Ω → Vec d} {V : Vec d → ℝ≥0∞}
  {F : Fin m → Vec d → ℝ≥0∞} {a : Vec d}

def BoundedTest (V : Vec d → ℝ≥0∞) : Prop :=
  Measurable V ∧ ∃ (A : Set (Vec d)) (b : ℝ≥0∞), MeasurableSet A ∧ volume A ≠ ∞ ∧ b ≠ ∞ ∧
    ∀ x, V x ≤ b * A.indicator 1 x

def WindowTests (F : Fin m → Vec d → ℝ≥0∞) : Prop :=
  (∀ i, Measurable (F i)) ∧ ∃ (A : Set (Vec d)) (b : ℝ≥0∞), MeasurableSet A ∧ volume A ≠ ∞ ∧
    b ≠ ∞ ∧ ∀ i x, F i x ≤ b * A.indicator 1 x

def TestsInside (F : Fin m → Vec d → ℝ≥0∞) (n : ℕ) (a : Vec d) : Prop :=
  ∀ i x, x ∉ openBallAt d (ballLength d n) → F i (a+x) = 0

def testSum (F : Fin m → Vec d → ℝ≥0∞) (c : Fin m → ℕ) (x : Vec d) : ℝ≥0∞ :=
  ∑ i, (c i : ℝ≥0∞) * F i x

theorem WindowTests.single (h : WindowTests F) (i : Fin m) : BoundedTest (F i) := by
  obtain ⟨hm,A,b,hA,ha,hb,hF⟩ := h
  exact ⟨hm i,A,b,hA,ha,hb,hF i⟩

theorem WindowTests.sum (h : WindowTests F) (c : Fin m → ℕ) : BoundedTest (testSum F c) := by
  obtain ⟨hm,A,b,hA,ha,hb,hF⟩ := h
  refine ⟨Finset.measurable_fun_sum _ (fun i _ ↦ measurable_const.mul (hm i)),
    A,∑ i, (c i : ℝ≥0∞)*b, hA,ha, ENNReal.sum_ne_top.mpr (fun i _ ↦
      ENNReal.mul_ne_top (by simp) hb),fun x ↦ ?_⟩
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ ↦ by
    rw [mul_assoc]
    exact mul_le_mul_right (hF i x) _

theorem TestsInside.sum (h : TestsInside F n a) (c : Fin m → ℕ) :
    ∀ x ∉ openBallAt d (ballLength d n), testSum F c (a+x) = 0 := by
  intro x hx
  simp [testSum,fun i ↦ h i x hx]

theorem BoundedTest.finite (h : BoundedTest V) (hd : 3 ≤ d) (j : ℕ) : freeChain V j ≠ ∞ := by
  obtain ⟨hm,A,b,hA,ha,hb,hV⟩ := h
  obtain ⟨C,hC,h⟩ := freeChain_geometric hd hm hA ha hb hV
  exact ne_top_of_le_ne_top (ENNReal.pow_ne_top hC) (h j)

theorem BoundedTest.factorial (h : BoundedTest V) (hd : 3 ≤ d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k, chainMoment (realChain V) k ≤ (k.factorial : ℝ) * C^k := by
  obtain ⟨hm,A,b,hA,ha,hb,hV⟩ := h
  exact chainMoment_factorial_bound hd hm hA ha hb hV

theorem BoundedTest.translated (h : BoundedTest V) (a : Vec d) :
    BoundedTest (fun x ↦ V (a+x)) := by
  obtain ⟨hm,A,b,hA,ha,hb,hV⟩ := h
  have ht : Measurable (fun x : Vec d ↦ a+x) := measurable_const.add measurable_id
  refine ⟨hm.comp ht,(fun x ↦ a+x) ⁻¹' A,b, hA.preimage ht,?_,hb, fun x ↦ ?_⟩
  · rwa [measure_preimage_add]
  · by_cases hx : a+x ∈ A
    · simpa [hx] using hV (a+x)
    · simpa [hx] using hV (a+x)

theorem scaledBallTest_finite (hd : 3 ≤ d) (hn : 0 < n)
    (hS : BrownianSample P W Y (ballInitial d)) (hv : BoundedTest V)
    (hs : ∀ x ∉ openBallAt d (ballLength d n), V x = 0) :
    ∀ᵐ ω ∂P, (∫⁻ x, V x ∂blowUp (ballLength d n) (ballOccupation W Y n ω)) ≠ ∞ := by
  have hi (i : ℕ) : ∀ᵐ ω ∂P, scaledPathTest W Y n V i ω < ∞ := by
    refine ae_lt_top' (aemeasurable_scaledPathTest hS hv.1 n i) ?_
    simpa only [zero_add, pow_one] using (scaledPathTest_moment hd hn hS hv.1 hs (hv.finite hd) i 0).1
  filter_upwards [ae_all_iff.mpr hi] with ω hω
  rw [lintegral_blowUp_scaleTest hv.1, ballOccupation, lintegral_finsetSum_measure]
  exact ENNReal.sum_ne_top.mpr fun i _ ↦ (hω i).ne

def ballVector (W : Motion d Ω) (Y : ℕ → Ω → Vec d)
    (F : Fin m → Vec d → ℝ≥0∞) (n : ℕ) (a : Vec d) (ω : Ω) (i : Fin m) :=
  scaledBallTest W Y n (fun x ↦ F i (a+x)) ω

theorem aemeasurable_ballVector (hS : BrownianSample P W Y (ballInitial d))
    (h : WindowTests F) (n : ℕ) (a : Vec d) :
    AEMeasurable (ballVector W Y F n a) P := by
  refine AEMeasurable.of_eval fun i ↦ ?_
  exact ENNReal.measurable_toReal.comp_aemeasurable
    ((Measure.measurable_lintegral ((h.single i).translated a).1).comp_aemeasurable
      ((measurable_blowUp _).comp_aemeasurable (brownianSample_aemeasurable_ballOccupation hS n)))

theorem ballVector_projection (hd : 3 ≤ d) (hn : 0 < n)
    (hS : BrownianSample P W Y (ballInitial d)) (h : WindowTests F)
    (hs : TestsInside F n a) (c : Fin m → ℕ) :
    (fun ω ↦ natLinComb c (ballVector W Y F n a ω)) =ᵐ[P]
    scaledBallTest W Y n (fun x ↦ testSum F c (a+x)) := by
  have hi (i : Fin m) := scaledBallTest_finite hd hn hS ((h.single i).translated a) (hs i)
  filter_upwards [ae_all_iff.mpr hi] with ω hω
  simp only [natLinComb,ballVector,scaledBallTest,testSum]
  rw [lintegral_finsetSum (f := fun i x ↦ (c i : ℝ≥0∞) * F i (a+x)) Finset.univ
    (fun i _ ↦ measurable_const.mul ((h.single i).translated a).1)]
  rw [ENNReal.toReal_sum]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [lintegral_const_mul' _ _ (by simp), ENNReal.toReal_mul, ENNReal.toReal_natCast]
  · intro i _
    rw [lintegral_const_mul' _ _ (by simp)]
    exact ENNReal.mul_ne_top (by simp) (hω i)

end
end SharpTorus
