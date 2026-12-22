module

public import Torus.Expected
public import Torus.Compat

@[expose] public section

/-! Exact transport scaling with the Brownian mass factor L². -/

namespace SharpTorus
open MeasureTheory OMA.S_arxiv_2307_10325
open scoped ENNReal
noncomputable section

variable {d : ℕ} {p L : ℝ} {μ ν : Measure (Vec d)}
  {D D' : Vec d → Vec d → ℝ}

def blowUp (L : ℝ) (μ : Measure (Vec d)) : Measure (Vec d) :=
  ENNReal.ofReal (L^2) • μ.map (fun x ↦ L • x)

theorem undo_blowUp (hL : 0 < L) (μ : Measure (Vec d)) : blowUp L⁻¹ (blowUp L μ) = μ := by
  unfold blowUp
  rw [Measure.map_smul _ (measurable_const_smul L⁻¹).aemeasurable, Measure.map_map (measurable_const_smul L⁻¹) (measurable_const_smul L),
    smul_smul, ← ENNReal.ofReal_mul (sq_nonneg _), inv_pow,
    inv_mul_cancel₀ (sq_pos_of_pos hL).ne', ENNReal.ofReal_one, one_smul]
  simp [Function.comp_def, hL.ne']

theorem blowUp_univ (L : ℝ) (μ : Measure (Vec d)) :
    blowUp L μ Set.univ = ENNReal.ofReal (L^2) * μ Set.univ := by
  rw [blowUp, Measure.smul_apply, Measure.map_apply (measurable_const_smul L) .univ]
  rfl

instance blowUp_finite (L : ℝ) (μ : Measure (Vec d)) [IsFiniteMeasure μ] :
    IsFiniteMeasure (blowUp L μ) :=
  ⟨by rw [blowUp_univ]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩

theorem transport_blowUp_le [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hL : 0 < L)
    (he : μ Set.univ = ν Set.univ) (p : ℝ)
    (hn : ∀ x y, 0 ≤ D x y) (hn' : ∀ x y, 0 ≤ D' x y)
    (hm : Measurable (fun z : Vec d × Vec d ↦ D' z.1 z.2))
    (hscale : ∀ x y, D' (L • x) (L • y) = L * D x y) :
    transportCost p D' (blowUp L μ) (blowUp L ν) ≤ L ^ (p + 2) * transportCost p D μ ν := by
  obtain ⟨ρ, h₁, h₂⟩ := finite_prod_coupling_marginals μ ν he
  rw [mul_comm, ← div_le_iff₀ (Real.rpow_pos_of_pos hL _)]
  unfold transportCost
  refine le_csInf ⟨_, ρ, h₁, h₂, rfl⟩ ?_
  rintro _ ⟨π, hπ, hπ', rfl⟩
  let f (z : Vec d × Vec d) := (L • z.1, L • z.2)
  have hf : Measurable f := (measurable_fst.const_smul L).prodMk (measurable_snd.const_smul L)
  let ξ := ENNReal.ofReal (L^2) • π.map f
  have hs : ξ.map Prod.fst = blowUp L μ := by
    rw [show ξ = _ from rfl, Measure.map_smul _ measurable_fst.aemeasurable, Measure.map_map measurable_fst hf, blowUp,
      ← hπ, Measure.map_map (measurable_const_smul L) measurable_fst]
    rfl
  have hd : ξ.map Prod.snd = blowUp L ν := by
    rw [show ξ = _ from rfl, Measure.map_smul _ measurable_snd.aemeasurable, Measure.map_map measurable_snd hf, blowUp,
      ← hπ', Measure.map_map (measurable_const_smul L) measurable_snd]
    rfl
  rw [div_le_iff₀ (Real.rpow_pos_of_pos hL _)]
  refine (transportCost_le_of_coupling p hn' hs hd).trans_eq ?_
  unfold ξ
  rw [integral_smul_measure, ENNReal.toReal_ofReal (sq_nonneg L), smul_eq_mul,
    integral_map hf.aemeasurable (hm.pow_const p).aestronglyMeasurable]
  simp only [f, hscale, Real.mul_rpow hL.le (hn _ _)]
  rw [integral_const_mul, Real.rpow_add hL, Real.rpow_two]
  ring

theorem transport_blowUp [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hL : 0 < L)
    (he : μ Set.univ = ν Set.univ) (p : ℝ)
    (hn : ∀ x y, 0 ≤ D x y) (hn' : ∀ x y, 0 ≤ D' x y)
    (hm : Measurable (fun z : Vec d × Vec d ↦ D z.1 z.2))
    (hm' : Measurable (fun z : Vec d × Vec d ↦ D' z.1 z.2))
    (hscale : ∀ x y, D' (L • x) (L • y) = L * D x y) :
    transportCost p D' (blowUp L μ) (blowUp L ν) = L ^ (p + 2) * transportCost p D μ ν := by
  refine le_antisymm (transport_blowUp_le hL he p hn hn' hm' hscale) ?_
  have hi : ∀ x y, D (L⁻¹ • x) (L⁻¹ • y) = L⁻¹ * D' x y := by
    intro x y
    rw [← inv_mul_cancel_left₀ hL.ne' (D (L⁻¹ • x) (L⁻¹ • y)), ← hscale,
      smul_inv_smul₀ hL.ne', smul_inv_smul₀ hL.ne']
  have he' : blowUp L μ Set.univ = blowUp L ν Set.univ := by simp only [blowUp_univ, he]
  have h := transport_blowUp_le (inv_pos.mpr hL) he' p hn' hn hm hi
  rw [undo_blowUp hL, undo_blowUp hL, Real.inv_rpow hL.le] at h
  exact (le_inv_mul_iff₀ (Real.rpow_pos_of_pos hL _)).mp h

theorem euclideanNorm_smul_pos (hL : 0 < L) (x : Vec d) :
    euclideanNorm (L • x) = L * euclideanNorm x := by
  rw [norm_identification, norm_identification, WithLp.toLp_smul,
    _root_.norm_smul, Real.norm_eq_abs, abs_of_pos hL]

def flatAt (L : ℝ) (x y : Vec d) := euclideanNorm fun j ↦ min |x j - y j| (L - |x j - y j|)

theorem flatAt_smul (hL : 0 < L) (x y : Vec d) :
    flatAt L (L • x) (L • y) = L * flatDistance x y := by
  unfold flatAt flatDistance
  rw [← euclideanNorm_smul_pos hL]
  congr 1
  funext j
  simp only [Pi.smul_apply, smul_eq_mul, ← mul_sub, abs_mul, abs_of_pos hL]
  rw [mul_min_of_nonneg _ _ hL.le, mul_sub, mul_one]

end
end SharpTorus
