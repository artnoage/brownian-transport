module

public import Torus.Residual
public import Torus.Compat

@[expose] public section

/-! The finite-domain restriction and repair inequality for the specific uniform cost. -/

namespace SharpTorus
open MeasureTheory OMA.S_arxiv_2307_10325
open scoped ENNReal

variable {d : ℕ} {S : Set (Vec d)} {π : Measure (Vec d × Vec d)}

theorem inside_left (hs : MeasurableSet S) :
    (π.restrict (S ×ˢ S)).fst ≤ π.fst.restrict S := by
  unfold Measure.fst
  rw [Measure.restrict_map measurable_fst hs]
  exact Measure.map_mono (Measure.restrict_mono_set _ (fun _ hx ↦ hx.1)) measurable_fst

theorem inside_right (hs : MeasurableSet S) :
    (π.restrict (S ×ˢ S)).snd ≤ π.snd.restrict S := by
  unfold Measure.snd
  rw [Measure.restrict_map measurable_snd hs]
  exact Measure.map_mono (Measure.restrict_mono_set _ (fun _ hx ↦ hx.2)) measurable_snd

/-- The mass deficit is bounded by the two crossing masses even when the target is empty. -/
theorem crossing_mass (hs : MeasurableSet S) {m : ℝ≥0∞}
    (hm : m * π.snd S = π.fst S) :
    π.fst S - min 1 m * π (S ×ˢ S) ≤ π (S ×ˢ Sᶜ) + π (Sᶜ ×ˢ S) := by
  classical
  have ha : π.fst S ≤ π (S ×ˢ S) + π (S ×ˢ Sᶜ) := by
    rw [Measure.fst_apply hs]
    refine (measure_mono ?_).trans (measure_union_le _ _)
    intro x h
    exact if hx : x.2 ∈ S then Or.inl ⟨h, hx⟩ else Or.inr ⟨h, hx⟩
  have hb : π.snd S ≤ π (S ×ˢ S) + π (Sᶜ ×ˢ S) := by
    rw [Measure.snd_apply hs]
    refine (measure_mono ?_).trans (measure_union_le _ _)
    intro x h
    exact if hx : x.1 ∈ S then Or.inl ⟨hx, h⟩ else Or.inr ⟨hx, h⟩
  rw [tsub_le_iff_right, add_comm _ (_ * _)]
  rcases le_total 1 m with h | h
  · rw [min_eq_left h, one_mul]
    exact ha.trans (add_le_add_right le_self_add _)
  · rw [min_eq_right h, ← hm]
    calc
      _ ≤ m * (π (S ×ˢ S) + π (Sᶜ ×ˢ S)) := mul_le_mul_right hb m
      _ = _ := mul_add _ _ _
      _ ≤ _ := by
        apply add_le_add_right
        exact (mul_le_of_le_one_left' h).trans le_add_self

/-- Retain a fraction of the internal edges and repair the rest once. Here the original plan
is oriented from the occupation measure to volume, matching the public definition. -/
theorem uniformCost_le_cut {p D : ℝ} {dist : Vec d → Vec d → ℝ}
    (hs : MeasurableSet S) (hvol : volume S ≠ 0) (hvol' : volume S ≠ ∞)
    (hloc : π.fst S ≠ ∞) (hsecond : π.snd = volume)
    (hd : ∀ x y, 0 ≤ dist x y) (hp : 0 ≤ p) (hD : 0 ≤ D)
    (hf : Measurable (fun z : Vec d × Vec d ↦ dist z.1 z.2 ^ p))
    (hb : ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ D) :
    uniformCost p dist S π.fst ≤ (∫ z in S ×ˢ S, dist z.1 z.2 ^ p ∂π) +
      D ^ p * (π (S ×ˢ Sᶜ) + π (Sᶜ ×ˢ S)).toReal := by
  let m := π.fst S / volume S
  let a := min 1 m
  let θ := π.restrict (S ×ˢ S)
  have ha : a ≤ 1 := min_le_left _ _
  have hm : m * volume S = π.fst S := ENNReal.div_mul_cancel hvol hvol'
  have hu : (π.fst.restrict S) Set.univ = (m • volume.restrict S) Set.univ := by
    simp [Measure.smul_apply, hm]
  have hl : θ.fst ≤ π.fst.restrict S := inside_left hs
  have hr : θ.snd ≤ volume.restrict S := hsecond ▸ inside_right (π := π) hs
  have hθ : a • θ ≤ θ := by
    intro s
    exact mul_le_of_le_one_left' ha
  have hx : (a • θ).fst ≤ π.fst.restrict S := (Measure.fst_mono hθ).trans hl
  have hy : (a • θ).snd ≤ m • volume.restrict S := by
    unfold Measure.snd
    rw [Measure.map_smul _ measurable_snd.aemeasurable]
    intro s
    exact mul_le_mul' (min_le_right (1 : ℝ≥0∞) m) (hr s)
  let : IsFiniteMeasure (π.fst.restrict S) := ⟨by simpa using hloc.lt_top⟩
  let : IsFiniteMeasure (m • volume.restrict S) := ⟨hu.symm.trans_lt (measure_lt_top _ _)⟩
  let : IsFiniteMeasure θ :=
    ⟨by rw [← Measure.fst_univ]; exact (hl _).trans_lt (measure_lt_top _ _)⟩
  let : IsFiniteMeasure (a • θ) := isFiniteMeasure_of_le θ hθ
  have hcost := transportCost_le_subplan hu hx hy hd hp hf hs
    (ae_restrict_mem hs) (Measure.ae_smul_measure (ae_restrict_mem hs) m) hb
  have hi := subplan_cost_integrable hd hp hf
    (subplan_distance_bound hs (ae_restrict_mem hs) (ae_restrict_mem hs) hl hr hb)
  have hi' := integral_mono_measure hθ
    (ae_of_all θ fun z ↦ Real.rpow_nonneg (hd z.1 z.2) p) hi
  refine hcost.trans (add_le_add hi' (mul_le_mul_of_nonneg_left ?_
    (Real.rpow_nonneg hD p)))
  have h₁ : π (S ×ˢ Sᶜ) ≤ π.fst S := by
    rw [Measure.fst_apply hs]
    exact measure_mono fun _ h ↦ h.1
  have h₂ : π (Sᶜ ×ˢ S) ≤ volume S := by
    rw [← hsecond, Measure.snd_apply hs]
    exact measure_mono fun _ h ↦ h.2
  apply ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
    ⟨(h₁.trans_lt hloc.lt_top).ne, (h₂.trans_lt hvol'.lt_top).ne⟩)
  rw [Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul]
  change π.fst S - a * (π.restrict (S ×ˢ S)) Set.univ ≤ _
  rw [Measure.restrict_apply_univ]
  exact crossing_mass hs (by rw [hsecond, hm] : m * π.snd S = π.fst S)

end SharpTorus
