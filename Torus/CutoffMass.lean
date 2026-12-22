module

public import Torus.BoxCutoff
public import Torus.Compat

@[expose] public section

/-! The cutoff is constant on a concentric cube that fills the unit box in the limit. -/

namespace SharpTorus
open MeasureTheory ProbabilityTheory Filter OMA.S_arxiv_2307_10325
open scoped ENNReal NNReal Topology ContDiff
noncomputable section

variable {d : ℕ} {δ r : ℝ}

def unusedFraction (d : ℕ) (δ : ℝ) := 1 - (1-δ)*(1-4*δ)^d

def middleBox (d : ℕ) (δ r : ℝ) :=
  box (fun _ : Fin d ↦ 2*δ*r) ((1-4*δ)*r)

theorem middleBox_subset (hr : 0 < r) (hδ : 0 < δ) :
    middleBox d δ r ⊆ box 0 r := by
  intro x hx
  refine mem_box.mpr fun i ↦ ?_
  have hi := mem_box.mp hx i
  simp only [Pi.zero_apply,zero_add]
  exact ⟨le_trans (by positivity) hi.1,by linarith [hi.2,mul_pos hδ hr]⟩

theorem middleBox_value (hr : 0 < r) (hδ : 0 < δ)
    {x : Vec d} (hx : x ∈ middleBox d δ r) :
    scaleCutoff (innerCutoff d δ) r x = 1 - δ := by
  rw [scaleCutoff,innerCutoff,Finset.prod_eq_one, mul_one]
  intro i _
  have hx' := mem_box.mp hx i
  have ha : 2*δ ≤ x i/r := (le_div_iff₀ hr).mpr hx'.1
  have hb : x i/r ≤ 1-2*δ := (div_le_iff₀ hr).mpr (by linarith [hx'.2])
  simp only [faceFactor,Pi.smul_apply,smul_eq_mul,← div_eq_inv_mul]
  rw [Real.smoothTransition.one_of_one_le
    ((le_div_iff₀ hδ).mpr (by linarith : 1*δ ≤ x i/r - δ)),
    Real.smoothTransition.one_of_one_le
    ((le_div_iff₀ hδ).mpr (by linarith : 1*δ ≤ 1 - δ - x i/r)),one_mul]

theorem unusedFraction_bound (d : ℕ) (hr : 0 < r) (hδ : 0 < δ) (hu : δ < 1/4) :
    weightMass (unusedWeight (scaleCutoff (innerCutoff d δ) r)) (box 0 r) / r^d ≤
      unusedFraction d δ := by
  let f := scaleCutoff (innerCutoff d δ) r
  let Q : Set (Vec d) := box 0 r
  let S := middleBox d δ r
  have hm : MeasurableSet S := box_measurable _ _
  have hf : UnitWeight f := scaledCutoff_unit d r hδ (by linarith)
  have he : (∫ x in S, f x) = ((1-4*δ)*r)^d * (1-δ) := by
    rw [setIntegral_congr_fun hm (g := fun _ ↦ 1-δ) (fun _ hx ↦ middleBox_value hr hδ hx),
      setIntegral_const]
    unfold S middleBox
    rw [box_real_volume _ (mul_nonneg (by linarith) hr.le),smul_eq_mul]
  have hi : IntegrableOn f Q := hf.density.integrableOn _ _
  have ht : (∫ x in S, f x) ≤ ∫ x in Q, f x :=
    setIntegral_mono_set hi (.of_forall hf.nonneg) (Eventually.of_forall
      fun _ hx ↦ middleBox_subset hr hδ hx)
  rw [he,mul_pow] at ht
  change (∫ x in Q, 1 - f x) / r^d ≤ _
  have hc : Integrable (fun _ : Vec d ↦ (1 : ℝ)) (volume.restrict Q) :=
    integrableOn_const (box_volume_finite (0 : Vec d) r)
  have he' : Integrable f (volume.restrict Q) := hi
  rw [div_le_iff₀ (pow_pos hr d),integral_sub hc he',setIntegral_const,smul_eq_mul,
    show volume.real Q = r^d from box_real_volume _ hr.le,unusedFraction]
  linarith

theorem unusedFraction_limit (d : ℕ) :
    Tendsto (unusedFraction d) (𝓝[>] 0) (𝓝 0) := by
  have hc : Continuous (unusedFraction d) := by unfold unusedFraction; fun_prop
  simpa [unusedFraction] using hc.continuousWithinAt (x := 0) (s := Set.Ioi 0) |>.tendsto

end
end SharpTorus
