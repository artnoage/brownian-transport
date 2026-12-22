module

public import Torus.FlatBox
public import Torus.Compat

@[expose] public section

/-! A local comparison criterion for the integer sequence of tori and
its implications for the real-time conjecture. -/

namespace SharpTorus
open MeasureTheory ProbabilityTheory Filter OMA.S_arxiv_2307_10325
open scoped ENNReal Topology
noncomputable section

variable {d n : ℕ} {p b r : ℝ} {M : CellModel d}
  {Ω Ξ : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ]
  {P : Measure Ω} {W : Motion d Ω} {Y : ℕ → Ω → Vec d}
  {Q : Measure Ξ} [IsProbabilityMeasure Q] {V : Motion d Ξ} {X : ℕ → Ξ → Vec d}
  {h : BrownianSample Q V X (phase d)} {R : ProbabilityMeasure (CellSpace d)}

def GridMeshPrices (p : ℝ) (P : Measure Ω) (W : Motion d Ω) (Y : ℕ → Ω → Vec d) : Prop :=
  ∀ r : ℝ, 0 < r → ∀ δ : ℝ, 0 < δ → ∀ (D : BoxMesh d r δ) (U : ProbabilityMeasure (Fin D.size → ℝ)),
    IsWindowLimit (massTests D.cell) U → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ n : ℕ in atTop, ∀ a : Vec d, box a r ⊆ box 0 (n : ℝ) →
        |D.mean P (fun ω ↦ blowUp n (torusOccupation W Y (gridTime d n) ω)) p a -
          D.limitCost p U| < ε

theorem GridMeshPrices.local_limit (hj : GridMeshPrices p P W Y)
    (hd : 3 ≤ d) (hp : 0 < p) (hp' : p ≤ 1) (hr : 0 < r)
    (hs : BrownianSample P W Y (phase d)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ a, box a r ⊆ box 0 (n : ℝ) →
      |expectedCost P (fun ω ↦ blowUp n (torusOccupation W Y (gridTime d n) ω))
        p (flatAt n) (box a r) - ballBoxValue d p r| < ε := by
  have : IsProbabilityMeasure P := brownianSample_isProbabilityMeasure hs
  have he : 0 < ε/3 := by positivity
  obtain ⟨δ,hδ,heq⟩ := exists_mesh_radius d hp hr he
  obtain ⟨D⟩ := exists_box_mesh d hr hδ
  obtain ⟨U,hU,_⟩ := exists_unique_mass_law hd hr D.meas D.subset
  have hb := D.price_error hd hr hδ hp hp' hU
  rw [abs_sub_comm,heq] at hb
  filter_upwards [hj r hr δ hδ D U hU _ he, eventually_gt_atTop 0,
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (2*r))] with n hn hn' hL
  intro a ha
  have htime := zero_lt_one.trans_le (gridTime_one (d := d) hn')
  have hl := torus_partition_law hd hs htime
  dsimp only at hl
  rw [lengthAt_gridTime hd] at hl
  have H := D.mean_error a hr hδ.le hp hp' hl.meas (hl.mean (box_measurable _ _) ha)
  rw [heq] at H
  have H' := (abs_sub_le _ _ _).trans_lt (add_lt_add_of_le_of_lt H (hn a ha))
  have H'' := (abs_sub_le _ _ _).trans_lt (add_lt_add_of_lt_of_le H' hb)
  rw [show ε/3+ε/3+ε/3 = ε by ring] at H''
  unfold expectedCost
  simp_rw [uniformCost_on_box _ _ a hL]
  exact H''

theorem GridMeshPrices.grid_boxes (hj : GridMeshPrices p P W Y)
    (hd : 3 ≤ d) (hp : 0 < p) (hp' : p ≤ 1)
    (hs : BrownianSample P W Y (phase d))
    (ht : FieldTransport M p b) (hm : M.FineMassIdentities) :
    GridBoxes M p P W Y := by
  intro q hq ε hε
  have hpos : 0 < ε * (q : ℝ)^d := mul_pos hε (pow_pos hq d)
  filter_upwards [hj.local_limit hd hp hp' hq hs hpos] with n hn
  intro a ha
  have H := (abs_lt.mp (hn a ha)).2
  rw [ht.profile_price hd hp hp' hm q hq] at H
  rw [add_mul]
  exact (sub_lt_iff_lt_add'.mp H).le

theorem SelectedField.torus_of_mass_moments (s : SelectedField p h R)
    (hd : Allowed d p) (hp : 0 < p) (hp' : p < 1)
    (hm : s.model.FineMassIdentities) (hj : GridMeshPrices p Q V X) :
    0 < limsup (s.model.profile p) atTop ∧
    Tendsto (torusSeq p Q V X) atTop (𝓝 (limsup (s.model.profile p) atTop)) := by
  have hb := hj.grid_boxes hd.dim hp hp'.le h (s.transport hd hp hp') hm
  exact ⟨s.torus_limit_pos hd hp hp' hb, s.torus hd hp hp' hb⟩

theorem SelectedField.compare_of_mass_moments (s : SelectedField p h R)
    (hd : Allowed d p) (hp : 0 < p) (hp' : p < 1)
    (hs : BrownianSample P W Y (ballInitial d))
    (hm : s.model.FineMassIdentities) (hj : GridMeshPrices p Q V X)
    (hb : BallObservations s.model P W Y) :
    ∃ c : ℝ, 0 < c ∧ Tendsto (ballSeq p P W Y) atTop (𝓝 c) ∧
      Tendsto (torusSeq p Q V X) atTop (𝓝 c) :=
  s.compare hd hp hp' hs hb
    ((s.transport hd hp hp').ball_rational hd.dim hp hp'.le hm hs)
    (hj.grid_boxes hd.dim hp hp'.le h (s.transport hd hp hp') hm)

end
end SharpTorus
