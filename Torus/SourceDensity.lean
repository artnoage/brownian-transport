module

public import Torus.FillPlan
public import Torus.Compat

@[expose] public section

/-! Bounded measurable densities in a fixed realization. -/

namespace SharpTorus
open MeasureTheory ProbabilityTheory Filter OMA.S_arxiv_2307_10325
open scoped ENNReal NNReal Topology
noncomputable section

variable {d : ℕ} {r p b : ℝ} {a : Vec d} {f g : Vec d → ℝ}

structure BddTest (f : Vec d → ℝ) : Prop where
  meas : Measurable f
  bdd : ∃ C : ℝ, ∀ x, |f x| ≤ C

theorem BddTest.const (d : ℕ) (b : ℝ) : BddTest (fun _ : Vec d ↦ b) :=
  ⟨measurable_const,|b|,fun _ ↦ le_rfl⟩

theorem BddTest.add (h : BddTest f) (h' : BddTest g) : BddTest (fun x ↦ f x + g x) := by
  obtain ⟨C,hC⟩ := h.bdd
  obtain ⟨D,hD⟩ := h'.bdd
  exact ⟨h.meas.add h'.meas,C+D,fun x ↦ (abs_add_le _ _).trans (add_le_add (hC x) (hD x))⟩

theorem BddTest.sub (h : BddTest f) (h' : BddTest g) : BddTest (fun x ↦ f x - g x) := by
  obtain ⟨C,hC⟩ := h.bdd
  obtain ⟨D,hD⟩ := h'.bdd
  exact ⟨h.meas.sub h'.meas,C+D,fun x ↦ (abs_sub _ _).trans (add_le_add (hC x) (hD x))⟩

theorem BddTest.integrableOn (h : BddTest f) (a : Vec d) (r : ℝ) :
    IntegrableOn f (box a r) := by
  obtain ⟨B,hb⟩ := h.bdd
  exact (integrableOn_const (C := B) (box_volume_finite a r)).mono' h.meas.aestronglyMeasurable
    (.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact hb x)

theorem BddTest.pow (h : BddTest f) (hp : 0 ≤ p) : BddTest (fun x ↦ |f x| ^ p) := by
  obtain ⟨C,hC⟩ := h.bdd
  refine ⟨(Real.continuous_rpow_const hp).measurable.comp h.meas.abs,C^p,fun x ↦ ?_⟩
  rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
  exact Real.rpow_le_rpow (abs_nonneg _) (hC x) hp

structure SourceDensity (f : Vec d → ℝ) extends BddTest f where
  nonneg : ∀ x, 0 ≤ f x

theorem UnitWeight.density (h : UnitWeight f) : SourceDensity f :=
  ⟨⟨h.meas,1,h.abs_le_one⟩,h.nonneg⟩

theorem SourceDensity.const (d : ℕ) (hb : 0 ≤ b) : SourceDensity (fun _ : Vec d ↦ b) :=
  ⟨BddTest.const d b,fun _ ↦ hb⟩

theorem SourceDensity.plus (h : SourceDensity f) (h' : SourceDensity g) :
    SourceDensity (fun x ↦ f x + g x) :=
  ⟨h.add h'.toBddTest,fun x ↦ add_nonneg (h.nonneg x) (h'.nonneg x)⟩

theorem SourceDensity.mass (h : SourceDensity f) (a : Vec d) (r : ℝ) :
    boxDensity a r f Set.univ = ENNReal.ofReal (∫ x in box a r, f x) := by
  rw [boxDensity,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
  exact (ofReal_integral_eq_lintegral_ofReal (h.integrableOn a r) (.of_forall h.nonneg)).symm

theorem SourceDensity.finite (h : SourceDensity f) (a : Vec d) (r : ℝ) :
    IsFiniteMeasure (boxDensity a r f) := ⟨(h.mass a r).trans_lt ENNReal.ofReal_lt_top⟩

theorem ae_boxDensity (a : Vec d) (r : ℝ) (f : Vec d → ℝ) :
    ∀ᵐ x ∂boxDensity a r f, x ∈ box a r := by
  rw [ae_iff]
  change boxDensity a r f (box a r)ᶜ = 0
  rw [boxDensity,withDensity_apply _ (box_measurable a r).compl,
    Measure.restrict_restrict (box_measurable a r).compl,Set.compl_inter_self,setLIntegral_empty]

theorem SourceDensity.add_measure (h : SourceDensity f) (h' : SourceDensity g)
    (a : Vec d) (r : ℝ) :
    boxDensity a r (fun x ↦ f x + g x) = boxDensity a r f + boxDensity a r g := by
  have he : (fun x ↦ ENNReal.ofReal (f x + g x)) =
      (fun x ↦ ENNReal.ofReal (f x)) + (fun x ↦ ENNReal.ofReal (g x)) := by
    funext x
    exact ENNReal.ofReal_add (h.nonneg _) (h'.nonneg _)
  unfold boxDensity
  rw [he]
  exact withDensity_add_left (ENNReal.measurable_ofReal.comp h.meas) _

theorem boxDensity_flat (hr : 0 < r) {m : ℝ≥0∞} (hm : m ≠ ∞) :
    boxDensity a r (fun _ ↦ m.toReal / r^d) Set.univ = m := by
  rw [(SourceDensity.const d (div_nonneg ENNReal.toReal_nonneg (pow_nonneg hr.le _))).mass,
    setIntegral_const,box_real_volume _ hr.le,smul_eq_mul,mul_div_cancel₀ _ (pow_pos hr d).ne',
    ENNReal.ofReal_toReal hm]

end
end SharpTorus
