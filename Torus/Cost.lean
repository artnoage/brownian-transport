module

public import Torus.Projection
public import Torus.Cube
public import Torus.Compat

@[expose] public section

/-! Measurability of the exact transport functional in the problem.
The boundedness requirement is on the support of the two marginals. -/

namespace SharpTorus
open MeasureTheory OMA.S_arxiv_2307_10325
open scoped ENNReal
noncomputable section

variable {d : ℕ} {S K : Set (Vec d)} {p : ℝ} {dist : Vec d → Vec d → ℝ}
  {A : Type*} [MeasurableSpace A] {μ ν : A → Measure (Vec d)}

theorem measurable_transportCost (hK : IsCompact K) (hp : 0 < p)
    (hc : Continuous (fun z : Vec d × Vec d ↦ dist z.1 z.2)) (hn : ∀ x y, 0 ≤ dist x y)
    (hm : Measurable μ) (hn' : Measurable ν)
    (hf : ∀ a, IsFiniteMeasure (μ a)) (hg : ∀ a, IsFiniteMeasure (ν a))
    (hμ : ∀ a, ∀ᵐ x ∂μ a, x ∈ K) (hν : ∀ a, ∀ᵐ x ∂ν a, x ∈ K)
    (he : ∀ a, μ a Set.univ = ν a Set.univ) :
    Measurable (fun a ↦ transportCost p dist (μ a) (ν a)) := by
  let c (z : Vec d × Vec d) := dist z.1 z.2 ^ p
  have hc' : Continuous c := hc.rpow_const (fun _ ↦ Or.inr hp.le)
  refine measurable_of_Iio fun r ↦ ?_
  have h := measurable_feasibility hK hc' (fun z ↦ Real.rpow_nonneg (hn z.1 z.2) p)
    hm hn' hf hg r
  convert h using 1
  ext a
  change transportCost p dist (μ a) (ν a) < r ↔ _
  constructor
  · intro hlt
    obtain ⟨ξ, h₁, h₂⟩ := finite_prod_coupling_marginals (μ a) (ν a) (he a)
    unfold transportCost at hlt
    obtain ⟨_, ⟨π, hπ, hπ', rfl⟩, hr⟩ :=
      exists_lt_of_csInf_lt (by exact ⟨_, ξ, h₁, h₂, rfl⟩) hlt
    have hu : π Set.univ = μ a Set.univ := by
      rw [← hπ, Measure.map_apply measurable_fst MeasurableSet.univ]
      rfl
    have hx : ∀ᵐ x ∂π, x.1 ∈ K := (ae_map_iff measurable_fst.aemeasurable hK.measurableSet).mp
      (hπ.symm ▸ hμ a)
    have hy : ∀ᵐ x ∂π, x.2 ∈ K := (ae_map_iff measurable_snd.aemeasurable hK.measurableSet).mp
      (hπ'.symm ▸ hν a)
    exact ⟨π, ⟨hu.trans_lt (measure_lt_top _ _)⟩, ae_iff.mp (hx.and hy), hr, hπ, hπ'⟩
  · rintro ⟨π, _, _, hr, h₁, h₂⟩
    exact (transportCost_le_of_coupling p hn h₁ h₂).trans_lt hr

open Classical in
/-- Only the branch with finite mass matters under the occupation laws. -/
def finiteRestriction (S : Set (Vec d)) (m : Measure (Vec d)) : Measure (Vec d) :=
  if m S = ∞ then 0 else m.restrict S

theorem finiteRestriction_measurable (hs : MeasurableSet S) :
    Measurable (finiteRestriction S) := by
  unfold finiteRestriction
  refine Measurable.ite (measurableSet_eq_fun (Measure.measurable_coe hs) measurable_const)
    measurable_const (Measure.measurable_of_measurable_coe _ fun s h ↦ ?_)
  simp_rw [Measure.restrict_apply h]
  exact Measure.measurable_coe (h.inter hs)

theorem finiteRestriction_finite (S : Set (Vec d)) (m : Measure (Vec d)) :
    IsFiniteMeasure (finiteRestriction S m) := by
  unfold finiteRestriction
  split
  · infer_instance
  · rename_i h
    exact ⟨by rwa [Measure.restrict_apply_univ, lt_top_iff_ne_top]⟩

theorem measurable_uniform_version (hK : IsCompact K) (hs : MeasurableSet S) (hsub : S ⊆ K)
    (hpos : volume S ≠ 0) (hp : 0 < p)
    (hc : Continuous (fun z : Vec d × Vec d ↦ dist z.1 z.2)) (hn : ∀ x y, 0 ≤ dist x y) :
    ∃ F : Measure (Vec d) → ℝ, Measurable F ∧
      ∀ m : Measure (Vec d), m S ≠ ∞ → F m = uniformCost p dist S m := by
  let α := finiteRestriction S
  let β (m : Measure (Vec d)) := (α m Set.univ / volume S) • volume.restrict S
  have ha : Measurable α := finiteRestriction_measurable hs
  have hb : Measurable β :=
    (((Measure.measurable_coe MeasurableSet.univ).comp ha).div_const _).smul_measure _
  have hf : ∀ m, IsFiniteMeasure (α m) := finiteRestriction_finite S
  have hv : volume S ≠ ∞ := measure_ne_top_of_subset hsub hK.measure_lt_top.ne
  have he (m) : α m Set.univ = β m Set.univ := by
    simp only [β, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ,
      ENNReal.div_mul_cancel hpos hv]
  have hg (m) : IsFiniteMeasure (β m) := ⟨(he m).symm.trans_lt (measure_lt_top _ _)⟩
  have hx (m) : ∀ᵐ x ∂α m, x ∈ K := by
    unfold α finiteRestriction
    split
    · simp
    · exact (ae_restrict_mem hs).mono fun _ h ↦ hsub h
  have hy (m) : ∀ᵐ x ∂β m, x ∈ K := by
    apply Measure.ae_smul_measure
    exact (ae_restrict_mem hs).mono fun _ h ↦ hsub h
  refine ⟨_, measurable_transportCost hK hp hc hn ha hb hf hg hx hy he, ?_⟩
  intro m hm
  simp only [β, α, finiteRestriction, if_neg hm, Measure.restrict_apply_univ, uniformCost]

theorem ae_measurable_uniformCost (hK : IsCompact K) (hs : MeasurableSet S) (hsub : S ⊆ K)
    (hpos : volume S ≠ 0) (hp : 0 < p)
    (hc : Continuous (fun z : Vec d × Vec d ↦ dist z.1 z.2)) (hn : ∀ x y, 0 ≤ dist x y)
    {Q : Measure (Measure (Vec d))} (hfin : ∀ᵐ m ∂Q, m S ≠ ∞) :
    AEStronglyMeasurable (uniformCost p dist S) Q := by
  obtain ⟨F, hF, he⟩ := measurable_uniform_version hK hs hsub hpos hp hc hn
  exact hF.aestronglyMeasurable.congr (hfin.mono he)

end
end SharpTorus
