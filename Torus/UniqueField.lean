module

public import Torus.BallRootLimit
public import Torus.SelectedField
public import Torus.Compat

@[expose] public section

/-! A single limiting law for all samples and powers. No transport
hypothesis is used to prove existence, uniqueness or convergence here. -/

namespace SharpTorus
open MeasureTheory ProbabilityTheory Filter OMA.S_arxiv_2307_10325
open scoped ENNReal Topology BoundedContinuousFunction
noncomputable section

variable {d : ℕ} {Ω Ξ : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ]
  {P : Measure Ω} [IsProbabilityMeasure P] {W : Motion d Ω} {Y : ℕ → Ω → Vec d}
  {U : Measure Ξ} [IsProbabilityMeasure U] {V : Motion d Ξ} {X : ℕ → Ξ → Vec d}
  {R : ProbabilityMeasure (CellSpace d)}

theorem torus_field_converges (hd : 3 ≤ d) (h : BrownianSample P W Y (phase d))
    (ht : BrownianSample U V X (phase d)) {N : ℕ → ℕ} (hN : Tendsto N atTop atTop)
    (hl : Tendsto (torusFieldLaw ht ∘ N) atTop (𝓝 R)) :
    Tendsto (torusFieldLaw h) atTop (𝓝 R) := by
  refine ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr fun F ↦
    Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  have hδ : 0 < ε/3 := by positivity
  obtain ⟨m,a,G,H,ha,hg⟩ := finite_cell_approx F hδ
  obtain ⟨b,r,hr,hf⟩ := exists_codeFits a
  obtain ⟨Q,hQ,_⟩ := hf.law hd hr
  have hm := hf.integral_limit hd hr h hg hQ
  rw [← hf.expectation hd hr ht hg hQ hN hl] at hm
  filter_upwards [Metric.tendsto_nhds.mp hm _ hδ] with n hn
  rw [Real.dist_eq] at hn ⊢
  have h1 := abs_le.mp (approx_field_mean ha (torusFieldLaw h n))
  have h2 := abs_le.mp (approx_field_mean ha R)
  have h3 := abs_lt.mp hn
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

structure CommonField (R : ProbabilityMeasure (CellSpace d)) : Prop where
  properties : FieldProperties R
  random : NonLebesgue (R : Measure (CellSpace d))
  torus : ∀ {A : Type} [MeasurableSpace A] {L : Measure A} [IsProbabilityMeasure L]
    {B : Motion d A} {Z : ℕ → A → Vec d} (h : BrownianSample L B Z (phase d)),
    Tendsto (torusFieldLaw h) atTop (𝓝 R)
  ball : ∀ {A : Type} [MeasurableSpace A] {L : Measure A} [IsProbabilityMeasure L]
    {B : Motion d A} {Z : ℕ → A → Vec d} (h : BrownianSample L B Z (ballInitial d)),
    BallRootLimit h R

theorem commonField_of_subsequence (hd : 3 ≤ d) (ht : BrownianSample U V X (phase d))
    {N : ℕ → ℕ} (hN : Tendsto N atTop atTop)
    (hl : Tendsto (torusFieldLaw ht ∘ N) atTop (𝓝 R)) : CommonField R := by
  have hh := torus_field_converges hd ht ht hN hl
  have hs : Tendsto (torusFieldLaw ht ∘ Nat.succ) atTop (𝓝 R) :=
    hh.comp (strictMono_nat_of_lt_succ (fun i ↦ Nat.lt_succ_self _)).tendsto_atTop
  exact ⟨torusField_limit hd ht Nat.succ_pos hs,torus_field_nontrivial hd ht Nat.succ_pos hs,
    fun h ↦ torus_field_converges hd h ht hN hl,fun h ↦ ball_root_limit hd h ht hN hl⟩

theorem unique_common_field (hd : 3 ≤ d) : ∃! R : ProbabilityMeasure (CellSpace d), CommonField R := by
  obtain ⟨R,a,_,ha,ht,_⟩ := exists_torus_field hd
  let hc := canonical_brownianSample d (phase d)
  have h := commonField_of_subsequence hd hc ha ht
  exact ⟨R,h,fun _ h' ↦ tendsto_nhds_unique (h'.torus hc) (h.torus hc)⟩

theorem SelectedField.commonField {p : ℝ} {h : BrownianSample P W Y (phase d)}
    (s : SelectedField p h R) (hd : 3 ≤ d) : CommonField R := by
  obtain ⟨_,_,ha,ht,_⟩ := s.witness
  exact commonField_of_subsequence hd h ha ht

end
end SharpTorus
