module

public import Torus.Minimum
public import Mathlib.MeasureTheory.Function.Floor
public import Torus.Compat

@[expose] public section

/-! Exact measurable minimizers for the transport cost, even for an unbounded
family of finite masses. -/

namespace SharpTorus
open MeasureTheory OMA.S_arxiv_2307_10325
open scoped ENNReal NNReal
noncomputable section

variable {d : ℕ} {S K : Set (Vec d)} {p : ℝ} {dist : Vec d → Vec d → ℝ}
  {A : Type*} [MeasurableSpace A] {μ ν : A → Measure (Vec d)}

theorem measurable_optimal_plan (hK : IsCompact K) (hp : 0 < p)
    (hc : Continuous (fun z : Vec d × Vec d ↦ dist z.1 z.2)) (hn : ∀ x y, 0 ≤ dist x y)
    (hm : Measurable μ) (hn' : Measurable ν)
    (hf : ∀ a, IsFiniteMeasure (μ a)) (hg : ∀ a, IsFiniteMeasure (ν a))
    (hμ : ∀ a, ∀ᵐ x ∂μ a, x ∈ K) (hν : ∀ a, ∀ᵐ x ∂ν a, x ∈ K)
    (he : ∀ a, μ a Set.univ = ν a Set.univ) :
    ∃ π : A → Measure (Vec d × Vec d), Measurable π ∧ ∀ a,
      (π a).fst = μ a ∧ (π a).snd = ν a ∧
        (∫ z, dist z.1 z.2 ^ p ∂π a) = transportCost p dist (μ a) (ν a) := by
  let f (ξ : FiniteMeasure (Vec d × Vec d)) := (endpointCodes ξ, objective dist p ξ)
  let g (a : A) := ((testCode (μ a), testCode (ν a)), transportCost p dist (μ a) (ν a))
  have hgm : Measurable g :=
    ((measurable_testCode.comp hm).prodMk (measurable_testCode.comp hn')).prodMk
      (measurable_transportCost hK hp hc hn hm hn' hf hg hμ hν he)
  let n (a : A) := ⌈(μ a).real Set.univ⌉₊
  have hnmeas : Measurable n := ((Measure.measurable_coe MeasurableSet.univ).comp hm).ennreal_toReal.nat_ceil
  have H (k : ℕ) : ∃ ρ : A → FiniteMeasure (Vec d × Vec d),
      Measurable (fun a ↦ (ρ a : Measure (Vec d × Vec d))) ∧ ∀ a, n a = k → f (ρ a) = g a := by
    have hcpt : IsCompact (planCap K k) :=
      isCompact_setOfPred_finiteMeasure_le_of_isCompact k (hK.prod hK)
    have hzero : (0 : FiniteMeasure (Vec d × Vec d)) ∈ planCap K k := by
      exact ⟨le_trans ((FiniteMeasure.mass_zero_iff _).mpr rfl).le (by positivity),
        (FiniteMeasure.null_iff_toMeasure_null _ _).mpr rfl⟩
    let t (a : A) := if n a = k then g a else f 0
    have ht : Measurable t :=
      Measurable.ite (measurableSet_eq_fun hnmeas measurable_const) hgm measurable_const
    have hh (a) : t a ∈ f '' planCap K k := by
      unfold t
      split
      · rename_i h
        have hle : (μ a).real Set.univ ≤ ((k : ℝ≥0) : ℝ) := by
          rw [← h, NNReal.coe_natCast]
          exact Nat.le_ceil _
        obtain ⟨ξ, hξ, hs, hd, heq⟩ :=
          minimum_transportCost hK hp hc hn (hμ a) (hν a) (he a) hle
        exact ⟨ξ, hξ, Prod.ext (Prod.ext (congrArg testCode hs) (congrArg testCode hd)) heq⟩
      · exact ⟨0, hzero, rfl⟩
    have hfc : ContinuousOn f (planCap K k) :=
      continuous_endpointCodes.continuousOn.prodMk (objective_continuous hK hp hc hn)
    obtain ⟨ρ, hρ, hρ'⟩ := select_finite_measure hcpt ⟨0, hzero⟩ hfc ht hh
    exact ⟨ρ, hρ, fun a ha ↦ (hρ' a).2.trans (if_pos ha)⟩
  choose ρ hρ heq using H
  have hmeas : Measurable (fun x : A × ℕ ↦ (ρ x.2 x.1 : Measure (Vec d × Vec d))) :=
    measurable_from_prod_countable_left hρ
  refine ⟨fun a ↦ ρ (n a) a, hmeas.comp (measurable_id.prodMk hnmeas), ?_⟩
  intro a
  have he' := heq (n a) a rfl
  have hec := congrArg Prod.fst he'
  exact ⟨testCode_injective (congrArg Prod.fst hec), testCode_injective (congrArg Prod.snd hec),
    congrArg Prod.snd he'⟩

/-- A measurable optimal plan on every input of finite mass in S. The map can be
applied to the unrestricted occupation measure, including the infinite-time ball model. -/
theorem measurable_uniform_plan (hK : IsCompact K) (hs : MeasurableSet S) (hsub : S ⊆ K)
    (hpos : volume S ≠ 0) (hp : 0 < p)
    (hc : Continuous (fun z : Vec d × Vec d ↦ dist z.1 z.2)) (hn : ∀ x y, 0 ≤ dist x y) :
    ∃ π : Measure (Vec d) → Measure (Vec d × Vec d), Measurable π ∧
    ∀ m : Measure (Vec d), m S ≠ ∞ →
      (π m).fst = m.restrict S ∧ (π m).snd = (m S / volume S) • volume.restrict S ∧
      (∫ z, dist z.1 z.2 ^ p ∂π m) = uniformCost p dist S m := by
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
  obtain ⟨π, hπ, he'⟩ := measurable_optimal_plan hK hp hc hn ha hb hf hg hx hy he
  refine ⟨π, hπ, fun m hm ↦ ?_⟩
  simpa only [β, α, finiteRestriction, if_neg hm, Measure.restrict_apply_univ, uniformCost] using he' m

end
end SharpTorus
