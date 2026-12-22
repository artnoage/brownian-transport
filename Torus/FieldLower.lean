module

public import Torus.GridPlans
public import Torus.Diagonal
public import Torus.CellIntensity
public import Torus.Positive
public import Torus.Compat

@[expose] public section

/-! A lower bound in terms of every joint subsequential limit of the actual
torus field and normalized cost. This step does not use a fixed-box upper
bound or any identification of two local laws. -/

namespace SharpTorus
open MeasureTheory ProbabilityTheory Filter OMA.S_arxiv_2307_10325
open scoped ENNReal Topology
noncomputable section

variable {d : ℕ} {p b : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {W : Motion d Ω} {Y : ℕ → Ω → Vec d}
  {a : ℕ → ℕ} {R : ProbabilityMeasure (CellSpace d)}

def fieldCost (R : ProbabilityMeasure (CellSpace d)) (p r : ℝ) :=
  (∫ w, uniformCost p euclid (box 0 r) (assembled Subtype.val cellShift (cellKernel d) w)
    ∂(R : Measure (CellSpace d)).prod (phase d)) / r ^ d

theorem LimitingPlan.upper_at_infinity {G : ℝ → ℝ} (h : LimitingPlan d p G b)
    (hd : 3 ≤ d) (hp : 0 < p) (hp' : p < 1) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ r in atTop, G r ≤ b + ε := by
  obtain ⟨_, _, _, _, _, _, _, hπ, hm, hs, _, hi, hg, hb, _⟩ := h
  obtain ⟨η, A, _, hη, hr⟩ := hm.cube_lower hπ (by omega) hp hp' hi hs
  have hc := (cell_crossing_integral_tendsto hp hp'
    (measurable_id.abs : Measurable fun z : ℝ ↦ |z|) abs_nonneg hη).const_mul A
  filter_upwards [hr, eventually_gt_atTop (0 : ℝ),
    hc.eventually (gt_mem_nhds (by simpa using hε : A * 0 < ε))] with r hR hr' hh
  rw [hg _ hr']
  simp only [root, max_eq_left hp'.le, inv_one, Real.rpow_one] at hb ⊢
  exact hR.trans (add_le_add hb hh.le)

theorem grid_field_lower (hd : 3 ≤ d) (hp : 0 < p) (hp' : p < 1)
    (h : BrownianSample P W Y (phase d)) (ha : ∀ n, 0 < a n)
    (ht : Tendsto (torusFieldLaw h ∘ a) atTop (𝓝 R))
    (hf : Tendsto (gridCost p P W Y ∘ a) atTop (𝓝 b)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ r in atTop, fieldCost R p r ≤ b + ε := by
  intro ε hε
  by_cases hn : NonLebesgue (R : Measure (CellSpace d))
  · have hs := (torusField_limit hd h ha ht).invariant
    have H := grid_limiting_plan hd hp hp' h ha ht hf hs hn
    filter_upwards [H.upper_at_infinity hd hp hp' hε, eventually_gt_atTop (0 : ℝ)] with r hr hpos
    rw [CellModel.profile, if_pos hpos, root, max_eq_left hp'.le, inv_one, Real.rpow_one] at hr
    exact hr
  · have hb : 0 ≤ b := ge_of_tendsto hf (.of_forall fun i ↦ gridCost_nonneg p P W Y (a i))
    have hv := not_not.mp (show ¬ ¬ ∀ᵐ w ∂(R : Measure (CellSpace d)).prod (phase d),
      assembled Subtype.val cellShift (cellKernel d) w = volume from hn)
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    have he : (fun w ↦ uniformCost p euclid (box 0 r)
        (assembled Subtype.val cellShift (cellKernel d) w)) =ᵐ[(R : Measure (CellSpace d)).prod
          (phase d)] (fun _ ↦ (0 : ℝ)) :=
      hv.mono fun w hw ↦ by dsimp only; rw [hw, volume_box_cost_zero hp hr]
    rw [fieldCost, integral_congr_ae he, integral_zero, zero_div]
    exact add_nonneg hb hε.le

/-- All the limits here are along the same subsequence, with no hypothesis
on a putative limit model. -/
theorem torus_field_cost_subsequence (hd : Allowed d p) (hp : 0 < p) (hp' : p < 1)
    (h : BrownianSample P W Y (phase d)) (ha : ∀ n, 0 < a n) :
    ∃ (R : ProbabilityMeasure (CellSpace d)) (b : ℝ) (φ : ℕ → ℕ), StrictMono φ ∧ 0 < b ∧
      Tendsto (torusFieldLaw h ∘ (a ∘ φ)) atTop (𝓝 R) ∧ FieldProperties R ∧
      MarkLimits h (a ∘ φ) R ∧
      (∀ j : Grid d, ∀ B : Set (UnitCell d), MeasurableSet B →
        (∫⁻ e, decodeCell (e j) B ∂(R : Measure (CellSpace d))) = cellUniform d B) ∧
      Tendsto (gridCost p P W Y ∘ (a ∘ φ)) atTop (𝓝 b) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ r in atTop, fieldCost R p r ≤ b + ε := by
  obtain ⟨K, _, hK⟩ := torus_uniform_upper hd.dim hp (sublinear_gap hp hp' hd)
  obtain ⟨c, hc, hl⟩ := torus_positive hd.dim
  have hi : ∀ i, (gridCost p P W Y ∘ a) i ∈ Set.Icc (c ^ p / 8) K :=
    fun i ↦ ⟨hl h hp (gridTime_one (ha i)), hK h (gridTime_one (ha i))⟩
  obtain ⟨b, hb, ψ, hψ, hlim⟩ := isCompact_Icc.tendsto_subseq hi
  obtain ⟨R, φ, hφ, ht, hR, hm⟩ :=
    torus_marked_subsequence hd.dim h (a := a ∘ ψ) (fun n ↦ ha (ψ n))
  have hf : Tendsto (gridCost p P W Y ∘ (a ∘ (ψ ∘ φ))) atTop (𝓝 b) := hlim.comp hφ.tendsto_atTop
  have ha' : ∀ i, 0 < (a ∘ (ψ ∘ φ)) i := fun i ↦ ha _
  exact ⟨R, b, ψ ∘ φ, hψ.comp hφ, lt_of_lt_of_le (by positivity) hb.1, ht, hR, hm,
    fun j _ hB ↦ torusField_limit_cell_mean_apply hd.dim h ha' ht j hB, hf,
    grid_field_lower hd.dim hp hp' h ha' ht hf⟩

end
end SharpTorus
