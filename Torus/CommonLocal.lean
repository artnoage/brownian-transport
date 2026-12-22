module

public import Torus.GridWindow
public import Torus.TorusWindowLaw
public import Torus.Compat

@[expose] public section

/-! Common fixed-window transport prices and the remaining conditions
for convergence of the two global costs. -/

namespace SharpTorus
open MeasureTheory ProbabilityTheory Filter OMA.S_arxiv_2307_10325
open scoped ENNReal Topology
noncomputable section

variable {d : ℕ} {p r ε : ℝ} {Ω Ξ : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ]
  {P : Measure Ω} {W : Motion d Ω} {Y : ℕ → Ω → Vec d}
  {Q : Measure Ξ} {V : Motion d Ξ} {X : ℕ → Ξ → Vec d}

theorem grid_mesh_prices (hd : 3 ≤ d) (ht : BrownianSample Q V X (phase d)) (p : ℝ) :
    GridMeshPrices p Q V X := by
  intro r hr δ _ D U hU ε hε
  exact D.torus_uniform hd hr ht hU p hε

theorem uniform_torus_box_limit (hd : 3 ≤ d) (hr : 0 < r) (hp : 0 < p) (hp' : p ≤ 1)
    (ht : BrownianSample Q V X (phase d)) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ a, box a r ⊆ box 0 (n : ℝ) →
      |expectedCost Q (fun ω ↦ blowUp n (torusOccupation V X (gridTime d n) ω))
        p (flatAt n) (box a r) - ballBoxValue d p r| < ε :=
  (grid_mesh_prices hd ht p).local_limit hd hp hp' hr ht hε

/-- The two size parameters tend to infinity independently. Both domains
are in the rescaled coordinates and each box has its own random target mass. -/
theorem common_local_price (hd : 3 ≤ d) (hr : 0 < r) (hp : 0 < p) (hp' : p ≤ 1)
    (hs : BrownianSample P W Y (ballInitial d)) (ht : BrownianSample Q V X (phase d))
    (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n k : ℕ, N ≤ n → N ≤ k → ∀ a b : Vec d,
      box a r ⊆ openBallAt d (ballLength d n) → box b r ⊆ box 0 (k : ℝ) →
      |expectedCost P (fun ω ↦ blowUp (ballLength d n) (ballOccupation W Y n ω))
        p euclid (box a r) -
        expectedCost Q (fun ω ↦ blowUp k (torusOccupation V X (gridTime d k) ω))
        p (flatAt k) (box b r)| < ε := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (uniform_ball_box_limit hd hr hp hp' hs (half_pos hε))
  obtain ⟨K,hK⟩ := eventually_atTop.mp (uniform_torus_box_limit hd hr hp hp' ht (half_pos hε))
  refine ⟨max N K,?_⟩
  intro n k hn' hk' a b ha hb
  have hn := hN n ((le_max_left _ _).trans hn')
  have hk := hK k ((le_max_right _ _).trans hk')
  have H := hk b hb
  rw [abs_sub_comm] at H
  exact (abs_sub_le _ _ _).trans_lt ((add_lt_add (hn a ha) H).trans_eq (add_halves ε))

variable [IsProbabilityMeasure Q] {h : BrownianSample Q V X (phase d)}
  {R : ProbabilityMeasure (CellSpace d)}

theorem SelectedField.torus_of_field_moments (s : SelectedField p h R)
    (hd : Allowed d p) (hp : 0 < p) (hp' : p < 1)
    (hm : s.model.FineMassIdentities) :
    0 < limsup (s.model.profile p) atTop ∧
    Tendsto (torusSeq p Q V X) atTop (𝓝 (limsup (s.model.profile p) atTop)) :=
  s.torus_of_mass_moments hd hp hp' hm (grid_mesh_prices hd.dim h p)

theorem SelectedField.common_of_field_moments (s : SelectedField p h R)
    (hd : Allowed d p) (hp : 0 < p) (hp' : p < 1)
    (hs : BrownianSample P W Y (ballInitial d))
    (hm : s.model.FineMassIdentities) (hb : BallObservations s.model P W Y) :
    ∃ c : ℝ, 0 < c ∧
      (∀ {A : Type} [MeasurableSpace A] {L : Measure A} {U : Motion d A} {Z : ℕ → A → Vec d},
        BrownianSample L U Z (ballInitial d) → Tendsto (ballSeq p L U Z) atTop (𝓝 c)) ∧
      (∀ {A : Type} [MeasurableSpace A] {L : Measure A} {U : Motion d A} {Z : ℕ → A → Vec d},
        BrownianSample L U Z (phase d) → Tendsto (torusSeq p L U Z) atTop (𝓝 c)) := by
  have H := s.transport hd hp hp'
  exact selected_comparison_all_samples hd hp hp' hs h ⟨R,s,hb,
    H.ball_rational hd.dim hp hp'.le hm hs,
    (grid_mesh_prices hd.dim h p).grid_boxes hd.dim hp hp'.le h H hm⟩

end
end SharpTorus
