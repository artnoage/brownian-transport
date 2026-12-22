module

public import Torus.CellAverage
public import Torus.Compat

@[expose] public section

/-! Scale the cell-average identity to the original Brownian horizon. -/

namespace SharpTorus
open MeasureTheory ProbabilityTheory Filter OMA.S_arxiv_2307_10325
open scoped ENNReal Topology
noncomputable section

variable {d n : ℕ}

theorem scale_cube_preimage {L : ℝ} (hL : 0 < L) :
    (L • ·) ⁻¹' box (0 : Vec d) L = fundamentalCube d := by
  ext x
  simp only [Set.mem_preimage, mem_box, Pi.zero_apply, Pi.smul_apply, smul_eq_mul,
    zero_add, mul_nonneg_iff_of_pos_left hL, mul_lt_iff_lt_one_right hL]
  rfl

theorem phase_average {L : ℝ} (hL : 0 < L) {g : Vec d → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ x, g (L • x) ∂phase d) =
      (ENNReal.ofReal (L^d))⁻¹ * ∫⁻ x in box (0 : Vec d) L, g x := by
  have he : (phase d).map (L • ·) =
      (ENNReal.ofReal (L^d))⁻¹ • (volume.restrict (box (0 : Vec d) L)) := by
    ext B hB
    rw [phase, ← scale_cube_preimage hL, ← Measure.restrict_map (measurable_const_smul L)
      (box_measurable _ _), Measure.restrict_apply hB, Measure.map_apply (measurable_const_smul L)
      (hB.inter (box_measurable _ _)), Measure.addHaar_preimage_smul volume hL.ne',
      Measure.smul_apply, Measure.restrict_apply hB, smul_eq_mul]
    simp [Vec, abs_of_pos (pow_pos hL d), ENNReal.ofReal_inv_of_pos (pow_pos hL d)]
  rw [← lintegral_map hg (measurable_const_smul L), he, lintegral_smul_measure, smul_eq_mul]

theorem uniform_average (hn : 0 < n) (f : Grid d → UnitCell d → ℝ≥0∞)
    (hf : Measurable (Function.uncurry f)) :
    (∫⁻ x, f (label ((n : ℝ) • x)) (place (frac ((n : ℝ) • x))) ∂phase d) =
      ∫⁻ x, ∫⁻ k, f (label ((n : ℝ) • x)) k ∂cellUniform d ∂phase d := by
  have hL : 0 < (n : ℝ) := by positivity
  have h₁ : Measurable (fun x : Vec d ↦ f (label x) (place (frac x))) :=
    hf.comp (measurable_label.prodMk (measurable_place.comp measurable_frac))
  have h₂ : Measurable (fun x : Vec d ↦ ∫⁻ k, f (label x) k ∂cellUniform d) :=
    (measurable_of_countable (fun i ↦ ∫⁻ k, f i k ∂cellUniform d)).comp measurable_label
  rw [phase_average hL h₁, phase_average hL h₂]
  exact congrArg (_ * ·) (cell_average hn volume (fun _ ↦ cellUniform d) f
    (fun _ ↦ hf.comp measurable_prodMk_left) (fun i _ ↦ (cellPart_volume i).symm))

theorem target_average (hd : 3 ≤ d) (hn : 0 < n) (μ : Measure (Vec d))
    (κ : Grid d → Measure (UnitCell d)) (f : Grid d → UnitCell d → ℝ≥0∞)
    (hf : Measurable (Function.uncurry f))
    (hk : ∀ i, residue n i = i → κ i = cellPart (blowUp n μ) i) :
    (ENNReal.ofReal (gridTime d n))⁻¹ *
      (∫⁻ x in fundamentalCube d, f (label ((n : ℝ) • x)) (place (frac ((n : ℝ) • x))) ∂μ) =
      ∫⁻ x, ∫⁻ k, f (label ((n : ℝ) • x)) k ∂κ (label ((n : ℝ) • x)) ∂phase d := by
  have hL : 0 < (n : ℝ) := by positivity
  have h₁ : Measurable (fun x : Vec d ↦ f (label x) (place (frac x))) :=
    hf.comp (measurable_label.prodMk (measurable_place.comp measurable_frac))
  have h₂ : Measurable (fun x : Vec d ↦ ∫⁻ k, f (label x) k ∂κ (label x)) :=
    (measurable_of_countable (fun i ↦ ∫⁻ k, f i k ∂κ i)).comp measurable_label
  have hv : (n : ℝ)^d = (n : ℝ)^2 * gridTime d n := by
    unfold gridTime
    rw [← pow_add, Nat.add_sub_of_le (by omega : 2 ≤ d)]
  have he : (ENNReal.ofReal ((n : ℝ)^d))⁻¹ * ENNReal.ofReal ((n : ℝ)^2) =
      (ENNReal.ofReal (gridTime d n))⁻¹ := by
    rw [hv, ENNReal.ofReal_mul (sq_nonneg _), ENNReal.mul_inv
      (Or.inl (ENNReal.ofReal_pos.mpr (sq_pos_of_pos hL)).ne') (Or.inl ENNReal.ofReal_ne_top),
      mul_comm _ (ENNReal.ofReal (gridTime d n))⁻¹, mul_assoc,
      ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr (sq_pos_of_pos hL)).ne'
        ENNReal.ofReal_ne_top, mul_one]
  rw [phase_average hL h₂, ← cell_average hn _ κ f (fun _ ↦ hf.comp measurable_prodMk_left) hk,
    blowUp_restrict (box_measurable _ _) (scale_cube_preimage hL),
    blowUp, lintegral_smul_measure, smul_eq_mul, lintegral_map h₁ (measurable_const_smul _), ← mul_assoc, he]

end
end SharpTorus
