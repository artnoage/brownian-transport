module

public import Torus.FiniteMix
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Torus.Compat

@[expose] public section

/-! Approximation in mean for observables of a stationary field.
The two errors can be made small in order, even when the bounds of
the approximants depend on the requested accuracy. -/

namespace SharpTorus
open MeasureTheory ProbabilityTheory Filter OMA.S_arxiv_2307_10325
open scoped ENNReal Topology BoundedContinuousFunction
noncomputable section

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {f g h k : X → ℝ} {A B : ℝ} {d : ℕ}

theorem cell_mean_approx {R : ProbabilityMeasure (CellSpace d)} {f : CellSpace d → ℝ}
    (hf : Integrable f (R : Measure (CellSpace d))) {ε : ℝ} (hε : 0 < ε) :
    ∃ (n : ℕ) (a : Fin n → CellAddress d) (G : (Fin n → ℝ) →ᵇ ℝ)
      (H : CellSpace d →ᵇ ℝ),
        (∫ e, |f e - H e| ∂(R : Measure (CellSpace d))) ≤ ε ∧
        ∀ e, (∀ c, cellEntry c e ≠ ∞) → H e = G (cellVector a e) := by
  let μ := (R : Measure (CellSpace d))
  obtain ⟨F,hF,hi⟩ := hf.exists_boundedContinuous_integral_sub_le (half_pos hε)
  obtain ⟨n,a,G,H,hH,hg⟩ := finite_cell_approx F (half_pos hε)
  refine ⟨n,a,G,H,?_,hg⟩
  have hit : Integrable (fun e ↦ |f e - F e|) μ := (hf.sub hi).abs
  simp only [Real.norm_eq_abs] at hF
  calc
    _ ≤ ∫ e, |f e - F e| + ε/2 ∂μ := by
      refine integral_mono (hf.sub (H.integrable (μ := μ))).abs
        (hit.add (integrable_const _)) (fun e ↦ ?_)
      exact (abs_sub_le (f e) (F e) (H e)).trans
        (add_le_add le_rfl (by rw [abs_sub_comm]; exact (hH e).le))
    _ ≤ ε := by
      rw [integral_add hit (integrable_const _),integral_const,probReal_univ,one_smul]
      exact (add_le_add hF le_rfl).trans (add_halves ε).le

theorem product_error {w x y z : ℝ} (hx : |x| ≤ B) (hy : |y| ≤ A) :
    |w*x-y*z| ≤ |w-y| * B + A * |x-z| := by
  refine (abs_sub_le (w*x) (y*x) (y*z)).trans ?_
  rw [← sub_mul,← mul_sub,abs_mul,abs_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left hx (abs_nonneg _))
    (mul_le_mul_of_nonneg_right hy (abs_nonneg _))

omit [IsProbabilityMeasure μ] in
theorem pair_integral_error (hf : Integrable f μ) (hg : Integrable g μ)
    (hh : Integrable h μ) (hk : Integrable k μ)
    (hb : ∀ x, |g x| ≤ B) (ha : ∀ x, |h x| ≤ A) :
    |(∫ x, f x * g x ∂μ) - ∫ x, h x * k x ∂μ| ≤
      (∫ x, |f x - h x| ∂μ) * B + A * (∫ x, |g x - k x| ∂μ) := by
  have hl := hf.mul_bdd hg.aestronglyMeasurable (c := B)
    (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs]; exact hb x)
  have hr := hk.bdd_mul hh.aestronglyMeasurable (c := A)
    (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs]; exact ha x)
  have h₁ : Integrable (fun x ↦ |f x - h x| * B) μ := (hf.sub hh).abs.mul_const B
  have h₂ : Integrable (fun x ↦ A * |g x - k x|) μ := (hg.sub hk).abs.const_mul A
  rw [← integral_sub hl hr,← integral_mul_const,← integral_const_mul,
    ← integral_add h₁ h₂]
  exact abs_integral_le_integral_abs.trans
    (integral_mono (hl.sub hr).abs
      (((hf.sub hh).abs.mul_const B).add ((hg.sub hk).abs.const_mul A))
      (fun x ↦ product_error (hb x) (ha x)))

theorem pair_mean_error (hf : Integrable f μ) (hg : Integrable g μ)
    (hh : Integrable h μ) (hk : Integrable k μ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hb : ∀ x, |g x| ≤ B) (ha : ∀ x, |h x| ≤ A) :
    |(∫ x, f x ∂μ) * (∫ x, g x ∂μ) - (∫ x, h x ∂μ) * (∫ x, k x ∂μ)| ≤
      (∫ x, |f x - h x| ∂μ) * B + A * (∫ x, |g x - k x| ∂μ) := by
  have hb' : |∫ x, g x ∂μ| ≤ B := abs_integral_le_integral_abs.trans (by
    simpa using integral_mono hg.abs (integrable_const B) hb)
  have ha' : |∫ x, h x ∂μ| ≤ A := abs_integral_le_integral_abs.trans (by
    simpa using integral_mono hh.abs (integrable_const A) ha)
  refine (product_error hb' ha').trans ?_
  rw [← integral_sub hf hh,← integral_sub hg hk]
  exact add_le_add (mul_le_mul_of_nonneg_right abs_integral_le_integral_abs hB)
    (mul_le_mul_of_nonneg_left abs_integral_le_integral_abs hA)

end
end SharpTorus
