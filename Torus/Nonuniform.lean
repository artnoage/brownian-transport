module

public import Torus.CoverDefect
public import Torus.NearUniform
public import Torus.Compat

@[expose] public section

/-! A closed set missing the uniform cell and receiving positive
occupation weight in every finite torus and every weak limit. -/

namespace SharpTorus
open MeasureTheory ProbabilityTheory Filter OMA.S_arxiv_2307_10325
open scoped ENNReal Topology BoundedContinuousFunction
noncomputable section

variable {d n : ℕ} {c : ℝ} {U : Set (CellCode (UnitCell d))}
  {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {W : Motion d Ω} {Y : ℕ → Ω → Vec d}

def outsideEvent (U : Set (CellCode (UnitCell d))) :=
  {w : CellSpace d × UnitCell d | w.1 0 ∉ U}

theorem outsideEvent_closed (hu : IsOpen U) : IsClosed (outsideEvent U) :=
  hu.isClosed_compl.preimage (show Continuous (fun w : CellSpace d × UnitCell d ↦ w.1 0) by
    fun_prop)

theorem outsideEvent_measure (hu : IsOpen U) (Q : Measure (CellSpace d)) [SFinite Q] :
    (Q ⊗ₘ cellKernel d) (outsideEvent U) = ∫⁻ e, outsideMass U e ∂Q := by
  rw [Measure.compProd_apply (outsideEvent_closed hu).measurableSet]
  apply lintegral_congr
  intro e
  by_cases he : e 0 ∈ U <;> simp [outsideEvent, outsideMass, Set.preimage, he]

theorem outsideEvent_lower (hd : 3 ≤ d) (hn : 0 < n) (h : BrownianSample P W Y (phase d))
    {α : ℝ} (hc : 0 < c) (hα : 0 < α) (hl : (d : ℝ) * α ≤ 1 / 4)
    (hu : IsOpen U) (hg : neighborhoodBound U c)
    (hgrid : ((⌊gridTime d n / (α * (c / n) ^ 2)⌋₊ : ℝ) + 1) * (4 * (c / n)) ^ d ≤ 1 / 8) :
    ENNReal.ofReal (3/32) ≤
      ((torusFieldLaw h n : Measure (CellSpace d)) ⊗ₘ cellKernel d) (outsideEvent U) := by
  let T := gridTime d n
  let r := c/(n : ℝ)
  have ht : 0 < T := zero_lt_one.trans_le (gridTime_one hn)
  have hr : 0 < r := by unfold r; positivity
  have hh := torus_capture h ht hr hα hl
  have ho := torus_cover_outside hd hn h hc hα hg hgrid
  have hm := measurable_outsideMass hu.measurableSet
  have hx := measurable_atOrigin (measurable_torusField h n) n
  have hw : Measurable (fun w ↦ outsideMass U (atOrigin n (torusField h n) w)) := hm.comp hx
  let v := ENNReal.ofReal (1/8) + ENNReal.ofReal (1/32)
  apply ENNReal.le_of_add_le_add_left (show v ≠ ∞ from ENNReal.add_ne_top.mpr
    ⟨ENNReal.ofReal_ne_top, ENNReal.ofReal_ne_top⟩)
  calc
    _ = (ENNReal.ofReal T)⁻¹ * ENNReal.ofReal (T/4) := by
      rw [show T/4 = T * (1/4) by ring, ENNReal.ofReal_mul ht.le, ← mul_assoc,
        ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr ht).ne' ENNReal.ofReal_ne_top, one_mul]
      unfold v
      rw [← ENNReal.ofReal_add (by norm_num) (by norm_num),
        ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
      norm_num
    _ ≤ (ENNReal.ofReal T)⁻¹ * ∫⁻ ω, torusCatch W Y T r α ω ∂P := mul_le_mul_right hh _
    _ ≤ ∫⁻ ω, (v + ∫⁻ x, outsideMass U (atOrigin n (torusField h n) (ω,x)) ∂phase d) ∂P := by
      rw [← lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr ht).ne')]
      exact lintegral_mono_ae ho
    _ = _ := by
      rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
        outsideEvent_measure hu]
      refine congrArg (v + ·) ?_
      change _ = ∫⁻ e, outsideMass U e ∂(P.prod (phase d)).map (atOrigin n (torusField h n))
      rw [lintegral_map hm hx, lintegral_prod _ hw.aemeasurable]

theorem persistent_defect (hd : 3 ≤ d) (h : BrownianSample P W Y (phase d)) :
    ∃ U : Set (CellCode (UnitCell d)), IsOpen U ∧ testCode (cellUniform d) ∈ U ∧
      ∀ n : ℕ, 0 < n → ENNReal.ofReal (3/32) ≤
        ((torusFieldLaw h n : Measure (CellSpace d)) ⊗ₘ cellKernel d) (outsideEvent U) := by
  have hd' : 0 < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  let α : ℝ := 1 / (4*d)
  have hα : 0 < α := by unfold α; positivity
  have hl : (d : ℝ) * α ≤ 1 / 4 := by unfold α; apply le_of_eq; field_simp
  obtain ⟨c,hc,hgrid⟩ := torus_grid_size hd hα
  obtain ⟨U,hu,he,hg⟩ := nearUniform (d := d) hc
  refine ⟨U,hu,he,fun n hn ↦ outsideEvent_lower hd hn h hc hα hl hu hg ?_⟩
  simpa only [lengthAt_gridTime hd] using hgrid (gridTime_one (d := d) hn)

theorem limit_defect (hd : 3 ≤ d) (h : BrownianSample P W Y (phase d))
    {a : ℕ → ℕ} (ha : ∀ i, 0 < a i) {R : ProbabilityMeasure (CellSpace d)}
    (ht : Tendsto (torusFieldLaw h ∘ a) atTop (𝓝 R)) :
    ∃ U : Set (CellCode (UnitCell d)), IsOpen U ∧ testCode (cellUniform d) ∈ U ∧
      ENNReal.ofReal (3/32) ≤ ((R : Measure (CellSpace d)) ⊗ₘ cellKernel d) (outsideEvent U) := by
  obtain ⟨U,hu,he,hb⟩ := persistent_defect hd h
  have hR := torusField_limit hd h ha ht
  let Q : ℕ → ProbabilityMeasure (CellSpace d × UnitCell d) := fun i ↦
    ⟨(torusFieldLaw h (a i) : Measure (CellSpace d)) ⊗ₘ cellKernel d,
      (torusField_limit hd h (a := fun _ ↦ a i) (fun _ ↦ ha i)
        (R := torusFieldLaw h (a i)) tendsto_const_nhds).target⟩
  let S : ProbabilityMeasure (CellSpace d × UnitCell d) :=
    ⟨(R : Measure (CellSpace d)) ⊗ₘ cellKernel d, hR.target⟩
  have hw : Tendsto Q atTop (𝓝 S) := by
    apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
    intro F
    exact weighted_limit_integral ht (fun n ↦ torusFieldLaw_valid h (a n))
      (show fieldBound d ≠ ∞ from ENNReal.ofReal_ne_top)
      (fun i j ↦ torusFieldLaw_second hd h (ha i) j) F
  have hh := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hw (outsideEvent_closed hu)
  refine ⟨U, hu, he, le_trans ?_ hh⟩
  have H := limsup_le_limsup (f := (atTop : Filter ℕ))
    (u := fun _ : ℕ ↦ ENNReal.ofReal (3/32))
    (v := fun i ↦ (Q i : Measure (CellSpace d × UnitCell d)) (outsideEvent U))
    (.of_forall fun i ↦ hb _ (ha i))
  rwa [limsup_const] at H

theorem limit_cell_nonuniform (hd : 3 ≤ d) (h : BrownianSample P W Y (phase d))
    {a : ℕ → ℕ} (ha : ∀ i, 0 < a i) {R : ProbabilityMeasure (CellSpace d)}
    (ht : Tendsto (torusFieldLaw h ∘ a) atTop (𝓝 R)) :
    ¬ ∀ᵐ e ∂(R : Measure (CellSpace d)), e 0 = testCode (cellUniform d) := by
  intro he
  obtain ⟨U,hu,hh,hb⟩ := limit_defect hd h ha ht
  rw [outsideEvent_measure hu] at hb
  have hz : outsideMass U =ᵐ[(R : Measure (CellSpace d))] (fun _ ↦ 0) := by
    filter_upwards [he] with e hE
    simp [outsideMass,hE,hh]
  rw [lintegral_congr_ae hz, lintegral_zero] at hb
  exact (ENNReal.ofReal_pos.mpr (by norm_num : (0 : ℝ) < 3/32)).not_ge hb

end
end SharpTorus
