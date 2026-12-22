module

public import Torus.ChainHomogeneity
public import Torus.FieldConcentration
public import Torus.Compat

@[expose] public section

/-! Centered mass estimates for normalized integer weights, with a bound
determined only by the volume of the support. -/

namespace SharpTorus
open Finset MeasureTheory ProbabilityTheory Filter OMA.S_arxiv_2307_10325
open scoped ENNReal NNReal Topology
noncomputable section

variable {d m : ℕ} {R : ProbabilityMeasure (CellSpace d)} {r δ s : ℝ}

def siteTest (μ : Measure (Vec d)) (V : Vec d → ℝ≥0∞) := (∫⁻ y, V y ∂μ).toReal

def meshWeight (D : BoxMesh d r δ) (c : Fin D.size → ℕ) (b : ℝ≥0∞) (x : Vec d) :=
  b * testSum (massTests D.cell) c x

theorem BoxMesh.measurable_testSum (D : BoxMesh d r δ) (c : Fin D.size → ℕ) :
    Measurable (testSum (massTests D.cell) c) :=
  Finset.measurable_fun_sum _ (fun i _ ↦ measurable_const.mul
    (measurable_const.indicator (D.meas i)))

theorem measurable_meshWeight (D : BoxMesh d r δ) (c : Fin D.size → ℕ) (b : ℝ≥0∞) :
    Measurable (meshWeight D c b) :=
  measurable_const.mul (D.measurable_testSum c)

theorem siteTest_meshWeight (D : BoxMesh d r δ) (c : Fin D.size → ℕ) (b : ℝ≥0∞)
    {μ : Measure (Vec d)} (hf : μ (box 0 r) ≠ ∞) :
    siteTest μ (meshWeight D c b) = b.toReal * natLinComb c (cellMass μ D.cell) := by
  unfold siteTest meshWeight
  rw [lintegral_const_mul b (D.measurable_testSum c),ENNReal.toReal_mul]
  congr 1
  simp only [testSum,massTests,natLinComb,cellMass]
  rw [lintegral_finsetSum (f := fun i x ↦ (c i : ℝ≥0∞) * (D.cell i).indicator 1 x)
    Finset.univ (fun i _ ↦ measurable_const.mul (measurable_const.indicator (D.meas i)))]
  rw [ENNReal.toReal_sum]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [lintegral_const_mul' _ _ (by simp),lintegral_indicator_one (D.meas i),
      ENNReal.toReal_mul,ENNReal.toReal_natCast]
  · intro i _
    rw [lintegral_const_mul' _ _ (by simp),lintegral_indicator_one (D.meas i)]
    exact ENNReal.mul_ne_top (by simp) (ne_top_of_le_ne_top hf (measure_mono (D.subset i)))

def fieldMeasure (d : ℕ) :=
  assembled (Subtype.val : UnitCell d → Vec d) cellShift (cellKernel d)

def fieldProb (R : ProbabilityMeasure (CellSpace d)) :=
  (R : Measure (CellSpace d)).prod (phase d)

instance fieldProb_probability (R : ProbabilityMeasure (CellSpace d)) :
    IsProbabilityMeasure (fieldProb R) := by unfold fieldProb; infer_instance

theorem CommonField.finite_on_box (u : CommonField R) (hd : 3 ≤ d) (v : Vec d) (r : ℝ) :
    ∀ᵐ w ∂fieldProb R, fieldMeasure d w (box v r) ≠ ∞ := by
  have ht : (∫⁻ w, fieldMeasure d w (box v r) ∂fieldProb R) = volume (box v r) :=
    (u.assembled_intensity hd).2 _ (box_measurable _ _)
  exact ae_lt_top (measurable_assembled_apply (box_measurable _ _)) (ht.trans_ne (box_volume_finite _ _))
    |>.mono fun _ h ↦ h.ne

def fieldMomentConst (d m : ℕ) := ((2*m).factorial : ℝ) * (4 * fieldGreenConst d)^(2*m)

def FieldEven (R : ProbabilityMeasure (CellSpace d)) (s : ℝ) (V : Vec d → ℝ≥0∞) : Prop :=
  ∀ k : ℕ, Integrable (fun w ↦ (siteTest (fieldMeasure d w) V - siteTest volume V)^(2*k))
      (fieldProb R) ∧ (∫ w, (siteTest (fieldMeasure d w) V - siteTest volume V)^(2*k)
        ∂fieldProb R) ≤ fieldMomentConst d k * s^((d+2)*k)

theorem CommonField.mesh_even (u : CommonField R) (hd : 3 ≤ d) (hr : 0 < r)
    (D : BoxMesh d r δ) (hD : ∀ i, ∃ v s, D.cell i = box v s) (c : Fin D.size → ℕ)
    (b : ℝ≥0∞) {v : Vec d} (hs : 1 ≤ s)
    (hV : ∀ x, meshWeight D c b x ≤ (box v s).indicator 1 x) :
    FieldEven R s (meshWeight D c b) := by
  have hu : MassMoments (fieldProb R) (fieldMeasure d) D.cell := u.box_mesh hd hr D hD
  have hv : volume (box v s) ≤ ENNReal.ofReal (s^d) := by
    rw [box_volume,ENNReal.ofReal_pow (zero_le_one.trans hs)]
  have he (k : ℕ) :
      Integrable (fun w ↦ siteTest (fieldMeasure d w) (meshWeight D c b) ^ k) (fieldProb R) ∧
      (∫ w, siteTest (fieldMeasure d w) (meshWeight D c b) ^ k ∂fieldProb R) =
        chainMoment (realChain (meshWeight D c b)) k := by
    have h := scaled_chain_moments (D.measurable_testSum c)
      (f := fun w ↦ natLinComb c (cellMass (fieldMeasure d w) D.cell)) (μ := fieldProb R) (hu c) b k
    have hEq : (fun w ↦ siteTest (fieldMeasure d w) (meshWeight D c b)^k) =ᵐ[fieldProb R]
        fun w ↦ (b.toReal * natLinComb c (cellMass (fieldMeasure d w) D.cell))^k :=
      (u.finite_on_box hd 0 r).mono fun _ hw ↦ congrArg (· ^ k) (siteTest_meshWeight D c b hw)
    exact ⟨h.1.congr hEq.symm,(integral_congr_ae hEq).trans h.2⟩
  have hz : realChain (meshWeight D c b) 0 = siteTest volume (meshWeight D c b) := by
    simp [realChain,freeChain,chainTail,siteTest]
  intro k
  have ht := field_centered_even_moments hd hs (box_measurable _ _) hv
    (measurable_meshWeight D c b) hV he k
  rw [hz] at ht
  exact ht

end
end SharpTorus
