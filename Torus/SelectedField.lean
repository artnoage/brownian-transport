module

public import Torus.LebesgueCell
public import Torus.Nonuniform
public import Torus.FieldLower
public import Torus.Compat

@[expose] public section

/-! Selection at the lower limit of the actual torus costs. No uniqueness
or joint convergence assumption is needed to choose this field. -/

namespace SharpTorus
open MeasureTheory ProbabilityTheory Filter OMA.S_arxiv_2307_10325
open scoped ENNReal Topology
noncomputable section

variable {d : ℕ} {p : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {W : Motion d Ω} {Y : ℕ → Ω → Vec d}
  {a : ℕ → ℕ} {R : ProbabilityMeasure (CellSpace d)}

theorem torus_field_nontrivial (hd : 3 ≤ d) (h : BrownianSample P W Y (phase d))
    (ha : ∀ i, 0 < a i) (ht : Tendsto (torusFieldLaw h ∘ a) atTop (𝓝 R)) :
    NonLebesgue (R : Measure (CellSpace d)) := by
  by_contra hv
  exact limit_cell_nonuniform hd h ha ht
    (uniform_code_of_volume (torusField_limit hd h ha ht) hv)

structure SelectedField (p : ℝ) (h : BrownianSample P W Y (phase d))
    (R : ProbabilityMeasure (CellSpace d)) : Prop where
  properties : FieldProperties R
  random : NonLebesgue (R : Measure (CellSpace d))
  intensity : ∀ j : Grid d, ∀ B : Set (UnitCell d), MeasurableSet B →
    (∫⁻ e, decodeCell (e j) B ∂(R : Measure (CellSpace d))) = cellUniform d B
  witness : ∃ a : ℕ → ℕ, (∀ n, 0 < a n) ∧ Tendsto a atTop atTop ∧
    Tendsto (torusFieldLaw h ∘ a) atTop (𝓝 R) ∧ MarkLimits h a R ∧
    Tendsto (gridCost p P W Y ∘ a) atTop (𝓝 (liminf (gridCost p P W Y) atTop))

theorem gridCost_bounded_below (p : ℝ) (P : Measure Ω) (W : Motion d Ω) (Y : ℕ → Ω → Vec d) :
    IsBoundedUnder (· ≥ ·) atTop (gridCost p P W Y) :=
  isBoundedUnder_of_eventually_ge (.of_forall (gridCost_nonneg p P W Y))

omit [IsProbabilityMeasure P] in
theorem gridCost_bounded_above (hd : Allowed d p) (hp : 0 < p) (hp' : p < 1)
    (h : BrownianSample P W Y (phase d)) :
    IsBoundedUnder (· ≤ ·) atTop (gridCost p P W Y) := by
  obtain ⟨K, _, hK⟩ := torus_uniform_upper hd.dim hp (sublinear_gap hp hp' hd)
  apply isBoundedUnder_of_eventually_le (a := K)
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn using hK h (gridTime_one hn)

omit [IsProbabilityMeasure P] in
theorem gridCost_liminf_pos (hd : Allowed d p) (hp : 0 < p) (hp' : p < 1)
    (h : BrownianSample P W Y (phase d)) : 0 < liminf (gridCost p P W Y) atTop := by
  obtain ⟨c, hc, hl⟩ := torus_positive hd.dim
  refine lt_of_lt_of_le (by positivity : 0 < c ^ p / 8)
    (le_liminf_of_le (gridCost_bounded_above hd hp hp' h).isCoboundedUnder_ge ?_)
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn using hl h hp (gridTime_one hn)

theorem exists_selected_field (hd : Allowed d p) (hp : 0 < p) (hp' : p < 1)
    (h : BrownianSample P W Y (phase d)) :
    ∃ R : ProbabilityMeasure (CellSpace d), SelectedField p h R := by
  obtain ⟨x, hx, hx'⟩ := exists_seq_tendsto_liminf
    (gridCost_bounded_above hd hp hp' h).isCoboundedUnder_ge (gridCost_bounded_below p P W Y)
  let y (i : ℕ) := max 1 (x i)
  have he : x =ᶠ[atTop] y := by
    filter_upwards [hx'.eventually (eventually_ge_atTop (1 : ℕ))] with i hi
    exact (max_eq_right hi).symm
  have hy : ∀ i, 0 < y i := fun i ↦ le_max_left 1 _
  obtain ⟨R, φ, hφ, ht, hR, hm⟩ := torus_marked_subsequence hd.dim h hy
  have ha : ∀ i, 0 < (y ∘ φ) i := fun i ↦ hy (φ i)
  have hf : Tendsto (gridCost p P W Y ∘ y) atTop (𝓝 (liminf (gridCost p P W Y) atTop)) :=
    hx.congr' (he.mono fun _ hi ↦ congrArg (gridCost p P W Y) hi)
  exact ⟨R, hR, torus_field_nontrivial hd.dim h ha ht,
    fun j _ hB ↦ torusField_limit_cell_mean_apply hd.dim h ha ht j hB,
    y ∘ φ, ha, (hx'.congr' he).comp hφ.tendsto_atTop, ht, hm, hf.comp hφ.tendsto_atTop⟩

variable {h : BrownianSample P W Y (phase d)}

def SelectedField.model (s : SelectedField p h R) : CellModel d :=
  compactModel (d := d) (R : Measure (CellSpace d)) s.properties.invariant s.random

theorem SelectedField.plan (s : SelectedField p h R) (hd : 3 ≤ d) (hp : 0 < p) (hp' : p < 1) :
    LimitingPlan d p (s.model.profile p) (liminf (gridCost p P W Y) atTop) := by
  obtain ⟨_,ha,_,ht,_,hf⟩ := s.witness
  exact grid_limiting_plan hd hp hp' h ha ht hf s.properties.invariant s.random

theorem SelectedField.lower (s : SelectedField p h R) (hd : 3 ≤ d) (hp : 0 < p) (hp' : p < 1) :
    limsup (s.model.profile p) atTop ≤ liminf (gridCost p P W Y) atTop := by
  refine le_of_forall_gt_imp_ge_of_dense fun b hb ↦ ?_
  refine limsup_le_of_le (isCoboundedUnder_le_of_le atTop (s.model.profile_nonneg p)) ?_
  simpa only [add_sub_cancel] using
    (s.plan hd hp hp').upper_at_infinity hd hp hp' (sub_pos.mpr hb)

end
end SharpTorus
