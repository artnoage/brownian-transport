module

public import Torus.Problem
public import Torus.Compat

@[expose] public section

/-! Transport costs as infima of costs of admissible plans. -/

namespace SharpTorus

open OMA.S_arxiv_2307_10325
open MeasureTheory
open Filter
open scoped ENNReal NNReal

noncomputable section

/-! ## Elementary facts about the statement's distances -/

lemma euclideanNorm_nonneg {d : ℕ} (x : Vec d) : 0 ≤ euclideanNorm x := by
  unfold euclideanNorm
  exact Real.sqrt_nonneg _

lemma flatDistance_nonneg {d : ℕ} (x y : Vec d) : 0 ≤ flatDistance x y := by
  unfold flatDistance
  exact euclideanNorm_nonneg _

/-! ## `transportCost` bounds from the defining `sInf` -/

/-- The transport cost is nonnegative whenever the pointwise distance is. -/
lemma transportCost_nonneg {d : ℕ} (p : ℝ) {dist : Vec d → Vec d → ℝ}
    (hdist : ∀ x y, 0 ≤ dist x y) (μ ν : Measure (Vec d)) :
    0 ≤ transportCost p dist μ ν := by
  unfold transportCost
  apply Real.sInf_nonneg
  rintro r ⟨π, _hfst, _hsnd, rfl⟩
  exact integral_nonneg fun z => Real.rpow_nonneg (hdist z.1 z.2) p

/-- Any explicit coupling gives an upper bound for `transportCost`. -/
lemma transportCost_le_of_coupling {d : ℕ} (p : ℝ) {dist : Vec d → Vec d → ℝ}
    {μ ν : Measure (Vec d)} {π : Measure (Vec d × Vec d)}
    (hdist : ∀ x y, 0 ≤ dist x y)
    (hfst : Measure.map Prod.fst π = μ)
    (hsnd : Measure.map Prod.snd π = ν) :
    transportCost p dist μ ν ≤ ∫ z, dist z.1 z.2 ^ p ∂π := by
  unfold transportCost
  refine csInf_le ?_ ?_
  · refine ⟨0, ?_⟩
    rintro r ⟨ρ, _hρfst, _hρsnd, rfl⟩
    exact integral_nonneg fun z => Real.rpow_nonneg (hdist z.1 z.2) p
  · exact ⟨π, hfst, hsnd, rfl⟩

/-- Swapping source and target swaps the cost kernel. -/
lemma transportCost_swap {d : ℕ} (p : ℝ) {dist : Vec d → Vec d → ℝ}
    (hmeas : Measurable fun z : Vec d × Vec d => dist z.1 z.2 ^ p)
    (μ ν : Measure (Vec d)) :
    transportCost p dist μ ν =
      transportCost p (fun x y => dist y x) ν μ := by
  unfold transportCost
  apply congrArg sInf
  ext r
  constructor
  · rintro ⟨π, hfst, hsnd, rfl⟩
    refine ⟨Measure.map Prod.swap π, ?_, ?_, ?_⟩
    · calc
        Measure.map Prod.fst (Measure.map Prod.swap π)
            = Measure.map (Prod.fst ∘ Prod.swap) π := by
                rw [Measure.map_map measurable_fst measurable_swap]
        _ = Measure.map Prod.snd π := by rfl
        _ = ν := hsnd
    · calc
        Measure.map Prod.snd (Measure.map Prod.swap π)
            = Measure.map (Prod.snd ∘ Prod.swap) π := by
                rw [Measure.map_map measurable_snd measurable_swap]
        _ = Measure.map Prod.fst π := by rfl
        _ = μ := hfst
    · let f : Vec d × Vec d → ℝ := fun z => dist z.2 z.1 ^ p
      have hfmeas : AEStronglyMeasurable f (Measure.map Prod.swap π) :=
        (by simpa [f, Function.comp_def] using (hmeas.comp measurable_swap).aestronglyMeasurable)
      have hmap := integral_map (μ := π) (φ := Prod.swap)
        measurable_swap.aemeasurable hfmeas
      calc
        ∫ z, dist z.1 z.2 ^ p ∂π
            = ∫ z, f (Prod.swap z) ∂π := by rfl
        _ = ∫ z, f z ∂Measure.map Prod.swap π := hmap.symm
        _ = ∫ z, (fun x y => dist y x) z.1 z.2 ^ p
              ∂Measure.map Prod.swap π := by rfl
  · rintro ⟨π, hfst, hsnd, rfl⟩
    refine ⟨Measure.map Prod.swap π, ?_, ?_, ?_⟩
    · calc
        Measure.map Prod.fst (Measure.map Prod.swap π)
            = Measure.map (Prod.fst ∘ Prod.swap) π := by
                rw [Measure.map_map measurable_fst measurable_swap]
        _ = Measure.map Prod.snd π := by rfl
        _ = μ := hsnd
    · calc
        Measure.map Prod.snd (Measure.map Prod.swap π)
            = Measure.map (Prod.snd ∘ Prod.swap) π := by
                rw [Measure.map_map measurable_snd measurable_swap]
        _ = Measure.map Prod.fst π := by rfl
        _ = ν := hfst
    · let f : Vec d × Vec d → ℝ := fun z => dist z.1 z.2 ^ p
      have hfmeas : AEStronglyMeasurable f (Measure.map Prod.swap π) :=
        (by simpa [f] using hmeas.aestronglyMeasurable)
      have hmap := integral_map (μ := π) (φ := Prod.swap)
        measurable_swap.aemeasurable hfmeas
      calc
        ∫ z, dist z.2 z.1 ^ p ∂π
            = ∫ z, f (Prod.swap z) ∂π := by rfl
        _ = ∫ z, f z ∂Measure.map Prod.swap π := hmap.symm
        _ = ∫ z, dist z.1 z.2 ^ p ∂Measure.map Prod.swap π := by rfl

/-! ## Product couplings and diameter bounds -/

/-- The product of two probability measures is a coupling with exact marginals. -/
lemma prod_coupling_marginals {d : ℕ} (μ ν : Measure (Vec d))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    Measure.map Prod.fst (μ.prod ν) = μ ∧
      Measure.map Prod.snd (μ.prod ν) = ν := by
  constructor <;> simp

/-- For finite measures of equal total mass, a normalized product coupling exists. -/
lemma finite_prod_coupling_marginals {d : ℕ} (μ ν : Measure (Vec d))
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hmass : μ Set.univ = ν Set.univ) :
    ∃ π : Measure (Vec d × Vec d),
      Measure.map Prod.fst π = μ ∧ Measure.map Prod.snd π = ν := by
  by_cases h0 : ν Set.univ = 0
  · have hμ0 : μ Set.univ = 0 := hmass.trans h0
    have hμ : μ = 0 := Measure.measure_univ_eq_zero.mp hμ0
    have hν : ν = 0 := Measure.measure_univ_eq_zero.mp h0
    refine ⟨0, ?_, ?_⟩
    · rw [hμ]
      simp
    · rw [hν]
      simp
  · refine ⟨(ν Set.univ)⁻¹ • (μ.prod ν), ?_, ?_⟩
    · calc
        Measure.map Prod.fst ((ν Set.univ)⁻¹ • (μ.prod ν))
            = (ν Set.univ)⁻¹ • Measure.map Prod.fst (μ.prod ν) := by
                rw [Measure.map_smul _ measurable_fst.aemeasurable]
        _ = (ν Set.univ)⁻¹ • ((ν Set.univ) • μ) := by
                rw [Measure.map_fst_prod]
        _ = ((ν Set.univ)⁻¹ * ν Set.univ) • μ := by
                rw [← smul_smul]
        _ = (1 : ℝ≥0∞) • μ := by
                rw [ENNReal.inv_mul_cancel h0 (measure_ne_top ν Set.univ)]
        _ = μ := by rw [one_smul]
    · calc
        Measure.map Prod.snd ((ν Set.univ)⁻¹ • (μ.prod ν))
            = (ν Set.univ)⁻¹ • Measure.map Prod.snd (μ.prod ν) := by
                rw [Measure.map_smul _ measurable_snd.aemeasurable]
        _ = (ν Set.univ)⁻¹ • ((μ Set.univ) • ν) := by
                rw [Measure.map_snd_prod]
        _ = (ν Set.univ)⁻¹ • ((ν Set.univ) • ν) := by
                rw [hmass]
        _ = ((ν Set.univ)⁻¹ * ν Set.univ) • ν := by
                rw [← smul_smul]
        _ = (1 : ℝ≥0∞) • ν := by
                rw [ENNReal.inv_mul_cancel h0 (measure_ne_top ν Set.univ)]
        _ = ν := by rw [one_smul]

/-- Diameter bound for probability measures. -/
lemma transportCost_le_diameter_probability {d : ℕ} (p : ℝ) {dist : Vec d → Vec d → ℝ}
    {μ ν : Measure (Vec d)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hdist : ∀ x y, 0 ≤ dist x y) (hp : 0 ≤ p)
    {R : ℝ} (hbound : ∀ x y, dist x y ≤ R) :
    transportCost p dist μ ν ≤ R ^ p := by
  have hc := prod_coupling_marginals (μ := μ) (ν := ν)
  have hle := transportCost_le_of_coupling p hdist hc.1 hc.2
  have hgint : Integrable (fun _ : Vec d × Vec d => R ^ p) (μ.prod ν) :=
    integrable_const _
  have hmono :
      ∫ z, dist z.1 z.2 ^ p ∂(μ.prod ν) ≤ R ^ p := by
    have hstep := integral_mono_of_nonneg
      (f := fun z : Vec d × Vec d => dist z.1 z.2 ^ p)
      (g := fun _ : Vec d × Vec d => R ^ p)
      (Eventually.of_forall fun z => Real.rpow_nonneg (hdist z.1 z.2) p)
      hgint
      (Eventually.of_forall fun z => Real.rpow_le_rpow (hdist z.1 z.2) (hbound z.1 z.2) hp)
    have hreal : (μ.prod ν).real Set.univ = 1 := by
      rw [measureReal_def, measure_univ]
      simp
    simpa [hreal] using hstep
  exact le_trans hle hmono

/-- Diameter bound for finite measures of equal total mass. -/
lemma transportCost_le_diameter_finite {d : ℕ} (p : ℝ) {dist : Vec d → Vec d → ℝ}
    {μ ν : Measure (Vec d)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hmass : μ Set.univ = ν Set.univ)
    (hdist : ∀ x y, 0 ≤ dist x y) (hp : 0 ≤ p)
    {R : ℝ} (hbound : ∀ x y, dist x y ≤ R) :
    transportCost p dist μ ν ≤ R ^ p * (μ Set.univ).toReal := by
  by_cases h0 : μ Set.univ = 0
  · have hμ : μ = 0 := Measure.measure_univ_eq_zero.mp h0
    have hν : ν = 0 := Measure.measure_univ_eq_zero.mp (hmass.symm.trans h0)
    have hπ := transportCost_le_of_coupling (dist := dist) (p := p)
      (μ := 0) (ν := 0) (π := 0) hdist (by simp) (by simp)
    have hzero : ∫ z : Vec d × Vec d, dist z.1 z.2 ^ p ∂(0 : Measure (Vec d × Vec d)) = 0 := by
      simp
    rw [hμ, hν]
    simpa [hzero] using hπ
  · obtain ⟨π, hfst, hsnd⟩ := finite_prod_coupling_marginals μ ν hmass
    have hπ_univ : π Set.univ = μ Set.univ := by
      rw [← hfst, Measure.map_apply measurable_fst MeasurableSet.univ]
      simp
    have : IsFiniteMeasure π := by
      constructor
      rw [hπ_univ]
      exact measure_lt_top μ Set.univ
    have hle := transportCost_le_of_coupling p hdist hfst hsnd
    have hgint : Integrable (fun _ : Vec d × Vec d => R ^ p) π :=
      integrable_const _
    have hmono : ∫ z, dist z.1 z.2 ^ p ∂π ≤ ∫ _ : Vec d × Vec d, R ^ p ∂π :=
      integral_mono_of_nonneg
        (f := fun z : Vec d × Vec d => dist z.1 z.2 ^ p)
        (g := fun _ : Vec d × Vec d => R ^ p)
        (Eventually.of_forall fun z => Real.rpow_nonneg (hdist z.1 z.2) p)
        hgint
        (Eventually.of_forall fun z =>
          Real.rpow_le_rpow (hdist z.1 z.2) (hbound z.1 z.2) hp)
    have hconst : ∫ _ : Vec d × Vec d, R ^ p ∂π = R ^ p * (μ Set.univ).toReal := by
      rw [integral_const, measureReal_def, hπ_univ, smul_eq_mul, mul_comm]
    exact le_trans hle (by simpa [hconst] using hmono)

/-! ## Uniform-cost wrappers -/

lemma uniformCost_nonneg {d : ℕ} (p : ℝ) {dist : Vec d → Vec d → ℝ}
    (hdist : ∀ x y, 0 ≤ dist x y) (S : Set (Vec d)) (μ : Measure (Vec d)) :
    0 ≤ uniformCost p dist S μ := by
  unfold uniformCost
  exact transportCost_nonneg p hdist _ _

lemma uniformCost_eq_transportCost {d : ℕ} (p : ℝ) (dist : Vec d → Vec d → ℝ)
    (S : Set (Vec d)) (μ : Measure (Vec d)) :
    uniformCost p dist S μ =
      transportCost p dist (μ.restrict S)
        ((μ S / volume S) • volume.restrict S) := by
  rfl

end

end SharpTorus
