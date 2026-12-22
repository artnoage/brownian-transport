module

public import Torus.CodeSupport
public import Torus.Compat

@[expose] public section

namespace SharpTorus

open MeasureTheory Filter TopologicalSpace Metric
open scoped ENNReal NNReal Topology

noncomputable section

/-- In any space with `HasOuterApproxClosed`, the set of finite measures assigning at
least `α` to a fixed closed set `F` is closed in the weak topology. -/
lemma isClosed_finiteMeasure_ge_closed {X : Type*} [MeasurableSpace X] [TopologicalSpace X]
    [OpensMeasurableSpace X] [HasOuterApproxClosed X] {F : Set X} (hF : IsClosed F)
    (α : ℝ≥0∞) :
    IsClosed {μ : FiniteMeasure X | α ≤ (μ : Measure X) F} := by
  rw [isClosed_iff_clusterPt]
  intro μ hcl
  let S : Set (FiniteMeasure X) := {ν | α ≤ (ν : Measure X) F}
  have hne : NeBot (𝓝 μ ⊓ 𝓟 S) := hcl.neBot
  have htend : Tendsto (id : FiniteMeasure X → FiniteMeasure X) (𝓝 μ ⊓ 𝓟 S) (𝓝 μ) :=
    tendsto_id.mono_left inf_le_left
  have hport := FiniteMeasure.limsup_measure_closed_le_of_tendsto htend hF
  have hev : ∀ᶠ (ν : FiniteMeasure X) in 𝓝 μ ⊓ 𝓟 S, α ≤ (ν : Measure X) F :=
    eventually_inf_principal.mpr (.of_forall fun _ hν ↦ hν)
  have hconst : α ≤ limsup (fun ν : FiniteMeasure X ↦ (ν : Measure X) F) (𝓝 μ ⊓ 𝓟 S) := by
    have h1 := limsup_le_limsup (f := 𝓝 μ ⊓ 𝓟 S) (u := fun _ : FiniteMeasure X ↦ α)
      (v := fun ν : FiniteMeasure X ↦ (ν : Measure X) F) hev
    simpa only [limsup_const] using h1
  exact hconst.trans hport

/-- For any separation scale `c > 0`, there is an open neighborhood `U` of
`testCode (cellUniform d)` in `CellCode (UnitCell d)` on which `decodeCell z A` is
controlled by `cellUniform d B + ENNReal.ofReal (1 / 32)` simultaneously for all
`c`-separated pairs of sets `A, B : Set (UnitCell d)`. -/
theorem nearUniform {d : ℕ} {c : ℝ} (hc : 0 < c) :
    ∃ U : Set (CellCode (UnitCell d)), IsOpen U ∧ testCode (cellUniform d) ∈ U ∧
      ∀ z ∈ U, ∀ A B : Set (UnitCell d),
        (∀ x ∈ A, ∀ y, dist x y < c → y ∈ B) →
        decodeCell z A ≤ cellUniform d B + ENNReal.ofReal (1 / 32) := by
  classical
  have hc3 : 0 < c / 3 := by linarith
  obtain ⟨S, hScover⟩ := isCompact_univ.elim_finite_subcover
    (fun p : UnitCell d ↦ Metric.ball p (c / 3))
    (fun _ ↦ Metric.isOpen_ball)
    (fun x _ ↦ Set.mem_iUnion.mpr ⟨x, Metric.mem_ball_self hc3⟩)
  let F : Finset (UnitCell d) → Set (UnitCell d) :=
    fun T ↦ ⋃ p ∈ T, Metric.closedBall p (c / 3)
  have hF_closed : ∀ T : Finset (UnitCell d), IsClosed (F T) := fun T ↦
    T.finite_toSet.isClosed_biUnion fun p _ ↦ Metric.isClosed_closedBall
  let badM : Finset (UnitCell d) → Set (FiniteMeasure (UnitCell d)) := fun T ↦
    {μ | μ.mass ≤ (2 : ℝ≥0)} ∩
      {μ | cellUniform d (F T) + ENNReal.ofReal (1 / 32) ≤ (μ : Measure (UnitCell d)) (F T)}
  have hbad_compact : ∀ T : Finset (UnitCell d), IsCompact (cellCode '' badM T) := fun T ↦ by
    have hk : IsCompact (badM T) :=
      (isCompact_setOfPred_finiteMeasure_le_of_compactSpace (UnitCell d) (2 : ℝ≥0)).inter_right
        (isClosed_finiteMeasure_ge_closed (hF_closed T) _)
    exact hk.image continuous_testCode
  let U : Set (CellCode (UnitCell d)) :=
    {z | z ∅ 0 < (2 : ℝ≥0∞)} ∩ ⋂ T ∈ S.powerset, (cellCode '' badM T)ᶜ
  refine ⟨U, ?_, ?_, ?_⟩
  · refine IsOpen.inter ?_ ?_
    · exact isOpen_lt
        ((continuous_apply (0 : ℕ)).comp
          (continuous_apply (∅ : Finset (countableBasis (UnitCell d)))))
        continuous_const
    · exact S.powerset.finite_toSet.isOpen_biInter fun T _ ↦
        (hbad_compact T).isClosed.isOpen_compl
  · refine ⟨?_, ?_⟩
    · change testCode (cellUniform d) ∅ 0 < (2 : ℝ≥0∞)
      have heq : testCode (cellUniform d) ∅ 0 = (cellUniform d) Set.univ := by
        simpa [cellCode] using cellCode_empty_zero (⟨cellUniform d, inferInstance⟩ : FiniteMeasure _)
      rw [heq, measure_univ]
      exact ENNReal.one_lt_two
    · simp only [Set.mem_iInter, Set.mem_compl_iff]
      intro T _ hmem
      rcases hmem with ⟨μ, hμbad, hμeq⟩
      have hmeas_eq : (μ : Measure (UnitCell d)) = cellUniform d :=
        testCode_injective hμeq
      have hge : cellUniform d (F T) + ENNReal.ofReal (1 / 32) ≤ cellUniform d (F T) :=
        hmeas_eq ▸ hμbad.2
      have hlt : cellUniform d (F T) < cellUniform d (F T) + ENNReal.ofReal (1 / 32) :=
        ENNReal.lt_add_right (measure_ne_top (cellUniform d) (F T))
          (ENNReal.ofReal_pos.mpr (by norm_num)).ne'
      exact (lt_of_lt_of_le hlt hge).false
  · intro z hz A B hAB
    by_cases hvalid : z ∈ Set.range (cellCode (X := UnitCell d))
    · rcases hvalid with ⟨μ, rfl⟩
      have hdec : decodeCell (cellCode μ) = (μ : Measure (UnitCell d)) :=
        decodeCell_code (μ : Measure (UnitCell d))
      rw [hdec]
      let T : Finset (UnitCell d) := S.filter (fun p ↦ ∃ x ∈ A, dist x p < c / 3)
      have hTS : T ∈ S.powerset := Finset.mem_powerset.mpr (Finset.filter_subset _ S)
      have hA_sub : A ⊆ F T := by
        intro x hxA
        have hxU : x ∈ ⋃ p ∈ S, Metric.ball p (c / 3) := hScover (Set.mem_univ x)
        simp only [Set.mem_iUnion, exists_prop] at hxU
        rcases hxU with ⟨p, hpS, hxp⟩
        have hpT : p ∈ T := Finset.mem_filter.mpr ⟨hpS, x, hxA, hxp⟩
        exact Set.mem_biUnion hpT (Metric.ball_subset_closedBall hxp)
      have hF_sub : F T ⊆ B := by
        intro y hyF
        simp only [F, Set.mem_iUnion, exists_prop] at hyF
        rcases hyF with ⟨p, hpT, hyp⟩
        rcases (Finset.mem_filter.mp hpT).2 with ⟨x, hxA, hxp⟩
        have hdist : dist x y < c := by
          have h1 : dist x y ≤ dist x p + dist p y := dist_triangle x p y
          have h2 : dist p y ≤ c / 3 := by rwa [dist_comm]
          linarith
        exact hAB x hxA y hdist
      have hmass_le : μ.mass ≤ (2 : ℝ≥0) := by
        have hlt2 : (μ : Measure (UnitCell d)) Set.univ < (2 : ℝ≥0∞) := by
          rw [← cellCode_empty_zero μ]
          exact hz.1
        have h1 := ENNReal.toNNReal_mono (ENNReal.natCast_ne_top 2) (by simpa using hlt2.le)
        rw [ENNReal.toNNReal_natCast] at h1
        exact h1
      have hnotbad : μ ∉ badM T := by
        intro hbad
        have havoid := (Set.mem_iInter₂.mp hz.2) T hTS
        exact havoid ⟨μ, hbad, rfl⟩
      have hμF_le : (μ : Measure (UnitCell d)) (F T) ≤
          cellUniform d (F T) + ENNReal.ofReal (1 / 32) := by
        by_contra hgt
        exact hnotbad ⟨hmass_le, (lt_of_not_ge hgt).le⟩
      calc
        (μ : Measure (UnitCell d)) A ≤ (μ : Measure (UnitCell d)) (F T) := measure_mono hA_sub
        _ ≤ cellUniform d (F T) + ENNReal.ofReal (1 / 32) := hμF_le
        _ ≤ cellUniform d B + ENNReal.ofReal (1 / 32) :=
              add_le_add_left (measure_mono hF_sub) _
    · have hzero : decodeCell z = 0 := by
        unfold decodeCell
        exact if_neg hvalid
      rw [hzero]
      simp

end

end SharpTorus
