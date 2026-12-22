module

public import Torus.MovingMesh
public import Torus.FieldTransport
public import Torus.Compat

@[expose] public section

/-! A test for a random measure to have the same finite mass law as
the ball limit. This test involves only integer moments. -/

namespace SharpTorus
open MeasureTheory ProbabilityTheory Filter OMA.S_arxiv_2307_10325
open scoped ENNReal Topology
noncomputable section

variable {d m : ℕ} {r δ : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  {μ : Ω → Measure (Vec d)} {A : Fin m → Set (Vec d)}

def MassMoments (P : Measure Ω) (μ : Ω → Measure (Vec d)) (A : Fin m → Set (Vec d)) : Prop :=
  ∀ c : Fin m → ℕ, ∀ k : ℕ,
    Integrable (fun ω ↦ natLinComb c (cellMass (μ ω) A) ^ k) P ∧
      (∫ ω, natLinComb c (cellMass (μ ω) A) ^ k ∂P) = windowMoment (massTests A) c k

def CellModel.MassIdentities (M : CellModel d) : Prop :=
  ∀ q : ℚ, 0 < (q : ℝ) → ∀ δ : ℝ, 0 < δ → ∀ D : BoxMesh d (q : ℝ) δ,
    MassMoments (M.P.prod (phase d)) (assembled M.a M.τ M.ν) D.cell

theorem FieldTransport.intensity {M : CellModel d} {p b : ℝ} (h : FieldTransport M p b) :
    AEMeasurable (assembled M.a M.τ M.ν) (M.P.prod (phase d)) ∧
      ∀ S : Set (Vec d), MeasurableSet S →
        (∫⁻ w, assembled M.a M.τ M.ν w S ∂M.P.prod (phase d)) = volume S := by
  obtain ⟨π,ρ,hρ,hπ,hm,hmar,_⟩ := h
  have hfst : Measurable (fun w ↦ (π w).fst) := (Measure.measurable_map _ measurable_fst).comp hπ
  refine ⟨hfst.aemeasurable.congr (hmar.mono fun _ hw ↦ hw.1),fun S hs ↦ ?_⟩
  refine Eq.trans ?_ (hm.intensity hs)
  exact lintegral_congr_ae (hmar.mono fun _ hw ↦ congrArg (fun ν : Measure (Vec d) ↦ ν S) hw.1.symm)

theorem aemeasurable_cellMass (hμ : AEMeasurable μ P) (hA : ∀ i, MeasurableSet (A i)) :
    AEMeasurable (fun ω ↦ cellMass (μ ω) A) P :=
  AEMeasurable.of_eval fun i ↦
    ENNReal.measurable_toReal.comp_aemeasurable ((Measure.measurable_coe (hA i)).comp_aemeasurable hμ)

theorem MassMoments.law [IsProbabilityMeasure P] (h : MassMoments P μ A)
    (hμ : AEMeasurable μ P) (hA : ∀ i, MeasurableSet (A i)) :
    ∃ Q : ProbabilityMeasure (Fin m → ℝ), IsWindowLimit (massTests A) Q ∧
      (Q : Measure (Fin m → ℝ)) = P.map (fun ω ↦ cellMass (μ ω) A) := by
  have hm := aemeasurable_cellMass hμ hA
  refine ⟨⟨_,SharpTorus.isProbabilityMeasure_map hm⟩,⟨?_,?_⟩,rfl⟩
  · have he : MeasurableSet {x : Fin m → ℝ | ∀ i, 0 ≤ x i} := by
      simp only [Set.ofPred_forall]
      exact MeasurableSet.iInter fun i ↦ measurableSet_le measurable_const (measurable_pi_apply i)
    apply (ae_map_iff hm he).mpr
    exact ae_of_all _ fun ω _ ↦ ENNReal.toReal_nonneg
  · intro c k
    have hg := ((continuous_natLinComb c).pow k).aestronglyMeasurable
      (μ := P.map (fun ω ↦ cellMass (μ ω) A))
    exact ⟨(integrable_map_measure hg hm).mpr (h c k).1, (integral_map hm hg).trans (h c k).2⟩

theorem BoxMesh.field_limit [IsProbabilityMeasure P] (D : BoxMesh d r δ) (hr : 0 < r)
    (hμ : AEMeasurable μ P) (h : MassMoments P μ D.cell) (p : ℝ) :
    ∃ Q : ProbabilityMeasure (Fin D.size → ℝ), IsWindowLimit (massTests D.cell) Q ∧
      D.limitCost p Q = D.mean P μ p 0 := by
  obtain ⟨Q,hQ,hmap⟩ := h.law hμ D.meas
  have hc := continuous_meshCost p D.point D.weights_nonneg (D.weights_sum hr)
  refine ⟨Q,hQ,?_⟩
  have he : D.atCorner 0 = D.cell := by
    funext i
    ext x
    simp [BoxMesh.atCorner]
  rw [BoxMesh.limitCost, hmap, integral_map (aemeasurable_cellMass hμ D.meas)
    hc.aestronglyMeasurable, BoxMesh.mean, he]
  simp only [zero_add]

end
end SharpTorus
