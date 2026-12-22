module

public import Torus.SharpLower
public import Torus.Compat

@[expose] public section

/-! Explicit marginal and integrability certificates for the selected field.
The infinite measure is random. All bounded-box costs in its profile
are finite expectations. -/

namespace SharpTorus
open MeasureTheory ProbabilityTheory Filter OMA.S_arxiv_2307_10325
open scoped ENNReal Topology
noncomputable section

variable {d : ℕ} {p b : ℝ} {M : CellModel d}

def FieldTransport (M : CellModel d) (p b : ℝ) : Prop :=
  ∃ (π : M.E × Vec d → Measure (Vec d × Vec d)) (ρ : Measure (Vec d)),
    IsProbabilityMeasure ρ ∧ Measurable π ∧ StationaryMean (M.P.prod (phase d)) π ρ ∧
    (∀ᵐ w ∂M.P.prod (phase d), (π w).fst = assembled M.a M.τ M.ν w ∧ (π w).snd = volume) ∧
    Integrable (fun z ↦ euclideanNorm z ^ p) ρ ∧
    0 < (∫ z, euclideanNorm z ^ p ∂ρ) ∧ (∫ z, euclideanNorm z ^ p ∂ρ) ≤ b

theorem CellModel.Approximants.transport (h : M.Approximants p b) (hp : 0 < p) :
    FieldTransport M p (b ^ max 1 p) := by
  obtain ⟨hb, θ, σ, δ, B, hσ, hδ, hs, hd, ht, hi, he⟩ := h
  have hinv : ∀ z e, M.τ z (M.τ (-z) e) = e := by
    intro z e
    rw [M.action, add_neg_cancel, M.zero]
  obtain ⟨κ, hκ, hr, hki, hke⟩ :=
    extract_rows M.P M.u M.ν M.finite M.shift M.cont hinv M.locate M.cell hp θ σ δ
      hσ hδ hs hd (Real.rpow_nonneg hb _) ht hi he
  have hj : Measurable (fun x : M.E × M.K × Grid d × M.K ↦ jump M.a x.2) :=
    (measurable_jump M.locate.measurable).comp measurable_snd
  have hg : Measurable (fun z : Vec d ↦ euclideanNorm z ^ p) :=
    continuous_euclideanNorm.measurable.pow_const _
  have hid : (∫ z, euclideanNorm z ^ p ∂jumpLaw M.P κ M.a) =
      ∫ x, edgeCost M.a p x ∂(M.P ⊗ₘ κ) :=
    integral_map hj.aemeasurable hg.aestronglyMeasurable
  have hm := measurable_glued (κ := κ) M.locate.measurable (fun i ↦ (M.shift i).measurable)
  have ht' := stationary_glued (κ := κ) M.locate.measurable M.shift
  have hi' : Integrable (fun z ↦ euclideanNorm z ^ p) (jumpLaw M.P κ M.a) :=
    (integrable_map_measure hg.aestronglyMeasurable hj.aemeasurable).mpr hki
  have hmar := CellModel.marginals hr
  refine ⟨_, _, SharpTorus.isProbabilityMeasure_map hj.aemeasurable, hm, ht', hmar, hi',
    ht'.energy_pos hm hp hi' (hmar.mono fun _ hw ↦ hw.2) ?_, hid.trans_le hke⟩
  intro hn
  apply M.random
  filter_upwards [hn, hmar] with w hw hM using hM.1.symm.trans hw

theorem FieldTransport.box_integrable (h : FieldTransport M p b) {r : ℝ}
    (hp : 0 < p) (hr : 0 < r) :
    Integrable (fun w ↦ uniformCost p euclid (box 0 r) (assembled M.a M.τ M.ν w))
      (M.P.prod (phase d)) := by
  obtain ⟨π, ρ, hρ, hπ, hm, hmar, _⟩ := h
  let S := box (0 : Vec d) r
  let L := M.P.prod (phase d)
  have hs : MeasurableSet S := box_measurable _ _
  have hv : volume S ≠ 0 := by
    unfold S
    rw [box_volume]
    exact pow_ne_zero _ (ENNReal.ofReal_pos.mpr hr).ne'
  have hk : S ⊆ Set.univ.pi (fun i : Fin d ↦ Set.Icc (0 : ℝ) r) := by
    intro x hx j _
    simpa using And.intro (mem_box.mp hx j).1 (mem_box.mp hx j).2.le
  have hfst : Measurable (fun w ↦ (π w).fst) := (Measure.measurable_map _ measurable_fst).comp hπ
  have hmass : Integrable (fun w ↦ ((π w).fst S).toReal) L :=
    integrable_toReal_of_lintegral_ne_top ((Measure.measurable_coe hs).comp hfst).aemeasurable
      (by rw [hm.intensity hs]; exact box_volume_finite _ _)
  have hcost : Integrable (fun w ↦ uniformCost p euclid S (π w).fst) L :=
    integrable_uniformCost_of_mass (isCompact_univ_pi fun _ ↦ isCompact_Icc) hs hk hv hp
      (continuous_euclideanNorm.comp (continuous_fst.sub continuous_snd))
      (fun x y ↦ euclideanNorm_nonneg (x-y)) hfst.aemeasurable
      (hm.locally_finite hπ hs (box_volume_finite _ _)) hmass
  exact hcost.congr (hmar.mono fun _ hw ↦ congrArg (uniformCost p euclid S) hw.1)

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {W : Motion d Ω} {Y : ℕ → Ω → Vec d}
  {h : BrownianSample P W Y (phase d)} {R : ProbabilityMeasure (CellSpace d)}

theorem SelectedField.transport (s : SelectedField p h R)
    (hd : Allowed d p) (hp : 0 < p) (hp' : p < 1) :
    FieldTransport s.model p (liminf (torusSeq p P W Y) atTop) := by
  obtain ⟨_,ha,_,ht,_,hf⟩ := s.witness
  have hb := (gridCost_liminf_pos hd hp hp' h).le
  have hA := grid_approximants hd.dim hp h ha ht hb
    (by simpa only [max_eq_left hp'.le, Real.rpow_one] using hf)
    s.properties.invariant s.random
  rw [torus_liminf_grid hd hp hp' h]
  have hu := hA.transport hp
  rw [max_eq_left hp'.le, Real.rpow_one] at hu
  exact hu

theorem SelectedField.box_integrable (s : SelectedField p h R)
    (hd : Allowed d p) (hp : 0 < p) (hp' : p < 1) {r : ℝ} (hr : 0 < r) :
    Integrable (fun w ↦ uniformCost p euclid (box 0 r)
      (assembled Subtype.val cellShift (cellKernel d) w)) ((R : Measure (CellSpace d)).prod (phase d)) :=
  (s.transport hd hp hp').box_integrable hp hr

end
end SharpTorus
