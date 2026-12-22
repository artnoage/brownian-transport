module

public import Torus.OrbitBound
public import Torus.CodeSupport
public import Torus.Canonical
public import Torus.Compat

@[expose] public section

/-! Subsequence limits of the actual Brownian occupations on tori.
Every cell is a finite measure of mean mass one, including after passage
to the limit. No assumption on any limiting law is used here. -/

namespace SharpTorus
open MeasureTheory ProbabilityTheory Filter OMA.S_arxiv_2307_10325
open scoped ENNReal Topology
noncomputable section

variable {d : ℕ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {W : Motion d Ω} {Y : ℕ → Ω → Vec d}

structure FieldProperties (R : ProbabilityMeasure (CellSpace d)) : Prop where
  invariant : ShiftInvariant (R : Measure (CellSpace d))
  valid : ∀ᵐ e ∂(R : Measure (CellSpace d)), ∀ j : Grid d,
    e j ∈ Set.range (cellCode (X := UnitCell d))
  mean : ∀ j : Grid d, (∫⁻ e, decodeCell (e j) Set.univ ∂(R : Measure (CellSpace d))) = 1
  second : ∀ j : Grid d, (∫⁻ e, decodeCell (e j) Set.univ ^ 2
    ∂(R : Measure (CellSpace d))) ≤ fieldBound d
  target : IsProbabilityMeasure ((R : Measure (CellSpace d)) ⊗ₘ cellKernel d)

theorem torusField_limit (hd : 3 ≤ d) (h : BrownianSample P W Y (phase d))
    {a : ℕ → ℕ} (ha : ∀ n, 0 < a n) {R : ProbabilityMeasure (CellSpace d)}
    (ht : Tendsto (torusFieldLaw h ∘ a) atTop (𝓝 R)) :
    FieldProperties R := by
  let Q := torusFieldLaw h ∘ a
  have hv : ∀ n, ∀ᵐ e ∂(Q n : Measure (CellSpace d)), ∀ j : Grid d,
      e j ∈ Set.range (cellCode (X := UnitCell d)) :=
    fun n ↦ torusFieldLaw_valid h (a n)
  have hc : fieldBound d ≠ ∞ := ENNReal.ofReal_ne_top
  have hs : ∀ n (j : Grid d), (∫⁻ e, decodeCell (e j) Set.univ ^ 2
      ∂(Q n : Measure (CellSpace d))) ≤ fieldBound d :=
    fun n j ↦ torusFieldLaw_second hd h (ha n) j
  have hm : ∀ j : Grid d, Tendsto (fun n ↦ ∫⁻ e, decodeCell (e j) Set.univ
      ∂(Q n : Measure (CellSpace d))) atTop (𝓝 1) :=
    fun j ↦ tendsto_const_nhds.congr fun n ↦ (torusFieldLaw_mean hd h (ha n) j).symm
  exact {
    invariant := shiftInvariant_limit ht (.of_forall fun n ↦ torusFieldLaw_invariant h (ha n))
    valid := valid_limit_codes ht hv (fun n j ↦ (torusFieldLaw_mean hd h (ha n) j).le)
    mean := limit_mass_lintegral_eq ht hv ENNReal.one_ne_top hc hm hs
    second := limit_mass_sq_lintegral_le ht hv hc hs
    target := limit_compProd_isProbabilityMeasure ht hv hc hm hs
  }

/-- Start with any sequence of positive integer sides. No tightness or
uniform integrability hypothesis is needed. -/
theorem torusField_subsequence (hd : 3 ≤ d) (h : BrownianSample P W Y (phase d))
    {a : ℕ → ℕ} (ha : ∀ n, 0 < a n) :
    ∃ (R : ProbabilityMeasure (CellSpace d)) (φ : ℕ → ℕ), StrictMono φ ∧
      Tendsto (torusFieldLaw h ∘ (a ∘ φ)) atTop (𝓝 R) ∧ FieldProperties R := by
  obtain ⟨R, φ, hφ, ht⟩ := cell_subsequence (torusFieldLaw h ∘ a)
  exact ⟨R, φ, hφ, ht, torusField_limit hd h (a := a ∘ φ) (fun n ↦ ha (φ n)) ht⟩

theorem exists_torus_field (hd : 3 ≤ d) :
    ∃ (R : ProbabilityMeasure (CellSpace d)) (a : ℕ → ℕ),
      StrictMono a ∧ Tendsto a atTop atTop ∧
      Tendsto (torusFieldLaw (canonical_brownianSample d (phase d)) ∘ a) atTop (𝓝 R) ∧
      FieldProperties R := by
  obtain ⟨R, φ, hφ, ht, hR⟩ := torusField_subsequence hd (canonical_brownianSample d (phase d))
    (a := Nat.succ) Nat.succ_pos
  have hψ : StrictMono (Nat.succ ∘ φ) := strictMono_nat_of_lt_succ fun i ↦
    Nat.succ_lt_succ (hφ (Nat.lt_succ_self i))
  exact ⟨R, _, hψ, hψ.tendsto_atTop, ht, hR⟩

end
end SharpTorus
