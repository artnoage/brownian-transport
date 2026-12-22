module

public import Torus.Scales
public import Torus.Crossing
public import Mathlib.Topology.Order.LiminfLimsup
public import Torus.Compat

@[expose] public section

/-! The limiting argument in the direct proof. All inputs are inequalities at finite scales.
In particular no convergence of ordinary cube costs is assumed. -/

namespace SharpTorus
open Filter MeasureTheory
open scoped Topology

variable {ι : Type*} {l : Filter ι} {d : ℕ} {p : ℝ} {G : ℝ → ℝ} {f : ι → ℝ}

/-- G is the root of the mean cost per volume on a cube. -/
structure CubeBounds (G : ℝ → ℝ) : Prop where
  nonneg : ∀ R, 0 ≤ G R
  bounded : IsBoundedUnder (· ≤ ·) atTop G
  positive : ∃ a : ℝ, 0 < a ∧ ∃ᶠ R in atTop, a ≤ G R

theorem CubeBounds.pos (h : CubeBounds G) : 0 < limsup G atTop := by
  obtain ⟨_, ha, hfreq⟩ := h.positive
  exact lt_of_lt_of_le ha (le_limsup_of_frequently_le hfreq h.bounded)

/-- A finite-volume upper estimate after merging large blocks. The constant may depend on
the tolerated boundary contribution. The choice of the bottom scale precedes the volume limit. -/
def MergeBound (d : ℕ) (p : ℝ) (G : ℝ → ℝ) (l : Filter ι) (f : ι → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ A : ℝ, ∀ᶠ M : ℝ in atTop,
    ∀ᶠ x in l, ∃ r : ℝ, M ≤ r ∧
      f x ≤ G r + ε + A * M ^ (min p 1 - ((d : ℝ) - 2) / 2)

/-- The displacement law can be given on nonnegative real lengths. -/
def DirectRepair (p : ℝ) (G : ℝ → ℝ) (e : ℝ) : Prop :=
  ∃ (ρ : Measure ℝ) (A : ℝ), IsProbabilityMeasure ρ ∧
    Integrable (fun z : ℝ ↦ |z| ^ p) ρ ∧
    ∀ᶠ R in atTop, G R ≤ e + A * ∫ z, crossing p (1 + |z|) R ∂ρ

/-- At fixed cutoff, the first finite scale error is small at large k. The second need only
vanish at fixed k, so no rate of mixing is required. -/
def SmoothRepair (G : ℝ → ℝ) (e : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ A : ℝ, ∀ᶠ k : ℕ in atTop, ∃ h : ℝ → ℝ,
    Tendsto h atTop (𝓝 0) ∧ ∀ᶠ R in atTop, G R ≤ e + ε + A / (k : ℝ) + h R

/-- A low-cost subsequence admits a single stationary competitor of root energy e.
Only its finite cube repair bounds are retained in this interface. -/
def ExtractionBound (p : ℝ) (G : ℝ → ℝ) (l : Filter ι) (f : ι → ℝ) : Prop :=
  ∀ b : ℝ, (∃ᶠ x in l, f x ≤ b) → ∃ e : ℝ, e ≤ b ∧
    ((p < 1 ∧ DirectRepair p G e) ∨ (1 ≤ p ∧ SmoothRepair G e))

theorem MergeBound.upper_of_bounded (h : MergeBound d p G l f)
    (hp : 0 < p) (hd : Allowed d p) (hG : IsBoundedUnder (· ≤ ·) atTop G)
    {b : ℝ} (hb : limsup G atTop < b) : ∀ᶠ x in l, f x < b := by
  let ε := (b - limsup G atTop) / 4
  have he : 0 < ε := by unfold ε; linarith
  obtain ⟨A, hA⟩ := h ε he
  have hc : Tendsto (fun M : ℝ ↦ A * M ^ (min p 1 - ((d : ℝ) - 2) / 2)) atTop (𝓝 0) :=
    by simpa using (cost_error_vanishes hp hd).const_mul A
  have htail := eventually_lt_of_limsup_lt (show limsup G atTop < limsup G atTop + ε by
    linarith) hG
  obtain ⟨R, hR⟩ := eventually_atTop.1 htail
  obtain ⟨M, hM, hMR, hm⟩ :=
    (hA.and ((eventually_ge_atTop R).and (hc.eventually (gt_mem_nhds he)))).exists
  filter_upwards [hM] with x hx
  obtain ⟨r, hr, hcost⟩ := hx
  have hg' := hR r (hMR.trans hr)
  change A * M ^ (min p 1 - ((d : ℝ) - 2) / 2) < ε at hm
  unfold ε at *
  linarith

theorem MergeBound.upper (h : MergeBound d p G l f)
    (hp : 0 < p) (hd : Allowed d p) (hg : CubeBounds G)
    {b : ℝ} (hb : limsup G atTop < b) : ∀ᶠ x in l, f x < b :=
  h.upper_of_bounded hp hd hg.bounded hb

theorem CubeBounds.le_of_vanishing_error (hg : CubeBounds G) {e : ℝ} {h : ℝ → ℝ}
    (ht : Tendsto h atTop (𝓝 0)) (hb : ∀ᶠ R in atTop, G R ≤ e + h R) :
    limsup G atTop ≤ e := by
  refine le_of_forall_gt_imp_ge_of_dense fun b hb' ↦ ?_
  apply limsup_le_of_le (isCoboundedUnder_le_of_le atTop hg.nonneg)
  filter_upwards [hb, ht.eventually (gt_mem_nhds (sub_pos.mpr hb'))] with R hR he
  change h R < b - e at he
  linarith

theorem DirectRepair.lower (hg : CubeBounds G) (hp : 0 < p) (hp1 : p < 1)
    {e : ℝ} (hr : DirectRepair p G e) : limsup G atTop ≤ e := by
  obtain ⟨ρ, A, hρ, hi, h⟩ := hr
  have ht := cell_crossing_integral_tendsto hp hp1
    (measurable_id.abs : Measurable fun z : ℝ ↦ |z|) abs_nonneg hi
  refine hg.le_of_vanishing_error ?_ h
  simpa only [id_eq, mul_zero] using ht.const_mul A

theorem SmoothRepair.lower (hg : CubeBounds G) {e : ℝ} (hr : SmoothRepair G e) :
    limsup G atTop ≤ e := by
  refine le_of_forall_gt_imp_ge_of_dense fun b hb ↦ ?_
  let ε := (b - e) / 2
  have he : 0 < ε := by unfold ε; linarith
  obtain ⟨A, hA⟩ := hr ε he
  have ht : Tendsto (fun k : ℕ ↦ A / (k : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  obtain ⟨k, hk, ha⟩ := (hA.and (ht.eventually (gt_mem_nhds he))).exists
  obtain ⟨h, hh, hcost⟩ := hk
  have hle := hg.le_of_vanishing_error hh hcost
  change A / (k : ℝ) < ε at ha
  unfold ε at *
  linarith

theorem ExtractionBound.lower (h : ExtractionBound p G l f) (hp : 0 < p)
    (hg : CubeBounds G) {a : ℝ} (ha : a < limsup G atTop) : ∀ᶠ x in l, a < f x := by
  by_contra hn
  have hf : ∃ᶠ x in l, f x ≤ a := by simpa only [Filter.Frequently, not_le] using hn
  obtain ⟨e, he, hr⟩ := h a hf
  have hle : limsup G atTop ≤ e := by
    rcases hr with ⟨hp1, hd⟩ | ⟨_, hs⟩
    · exact hd.lower hg hp hp1
    · exact hs.lower hg
  exact ha.not_ge (hle.trans he)

/-- Both models can use this theorem, with different index filters. -/
theorem root_convergence (hp : 0 < p) (hd : Allowed d p) (hg : CubeBounds G)
    (hu : MergeBound d p G l f) (hl : ExtractionBound p G l f) :
    Tendsto f l (𝓝 (limsup G atTop)) :=
  tendsto_order.2 ⟨fun _ h ↦ hl.lower hp hg h, fun _ h ↦ hu.upper hp hd hg h⟩

end SharpTorus
