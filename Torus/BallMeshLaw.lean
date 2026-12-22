module

public import Torus.WindowCost
public import Torus.MeshCost
public import Torus.Compat

@[expose] public section

/-! Local mass vectors of actual translated measurable sets, and
convergence of their expected finite transport costs. -/

namespace SharpTorus
open MeasureTheory ProbabilityTheory Filter OMA.S_arxiv_2307_10325
open scoped ENNReal NNReal Topology
noncomputable section

variable {d n m : ℕ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  {W : Motion d Ω} {Y : ℕ → Ω → Vec d}
  {F : Fin m → Vec d → ℝ≥0∞} {a : Vec d} {Q : ProbabilityMeasure (Fin m → ℝ)}
  {A : Fin m → Set (Vec d)}

def massTests (A : Fin m → Set (Vec d)) (i : Fin m) : Vec d → ℝ≥0∞ :=
  (A i).indicator 1

theorem windowTests_mass (hm : ∀ i, MeasurableSet (A i)) (hf : ∀ i, volume (A i) ≠ ∞) :
    WindowTests (massTests A) := by
  refine ⟨fun i ↦ measurable_const.indicator (hm i), ⋃ i, A i, 1, MeasurableSet.iUnion hm,
    ?_,by simp,fun i x ↦ ?_⟩
  · refine ne_top_of_le_ne_top ?_ (measure_iUnion_le A)
    rw [tsum_fintype]
    exact ENNReal.sum_ne_top.mpr (fun i _ ↦ hf i)
  · by_cases hx : x ∈ A i
    · have he : x ∈ ⋃ j, A j := Set.mem_iUnion.mpr ⟨i,hx⟩
      simp only [massTests,Set.indicator_of_mem hx,Set.indicator_of_mem he,one_mul,le_refl]
    · simp [massTests,hx]

theorem massTests_inside
    (hs : ∀ i, (fun x ↦ a + x) ⁻¹' A i ⊆ openBallAt d (ballLength d n)) :
    TestsInside (massTests A) n a := by
  intro i x hx
  have h : a+x ∉ A i := fun hi ↦ hx (hs i hi)
  exact Set.indicator_of_notMem h (1 : Vec d → ℝ≥0∞)

def ballMassVector (W : Motion d Ω) (Y : ℕ → Ω → Vec d) (A : Fin m → Set (Vec d))
    (n : ℕ) (a : Vec d) (ω : Ω) (i : Fin m) :=
  (blowUp (ballLength d n) (ballOccupation W Y n ω) ((fun x ↦ a+x) ⁻¹' A i)).toReal

omit [MeasurableSpace Ω] in
theorem ballMassVector_eq (W : Motion d Ω) (Y : ℕ → Ω → Vec d)
    (hm : ∀ i, MeasurableSet (A i)) (n : ℕ) (a : Vec d) :
    ballMassVector W Y A n a = ballVector W Y (massTests A) n a := by
  funext ω i
  have ht : Measurable (fun x : Vec d ↦ a+x) := measurable_const.add measurable_id
  have he : (fun x ↦ massTests A i (a+x)) =
      ((fun x ↦ a+x) ⁻¹' A i).indicator (1 : Vec d → ℝ≥0∞) := by
    funext x
    by_cases hx : a+x ∈ A i <;> simp [massTests,hx]
  rw [ballVector, scaledBallTest, he, lintegral_indicator_one ((hm i).preimage ht)]
  rfl

theorem ball_mesh_limit (hd : 3 ≤ d) (hS : BrownianSample P W Y (ballInitial d))
    (hm : ∀ i, MeasurableSet (A i)) (hf : ∀ i, volume (A i) ≠ ∞)
    {N : ℕ → ℕ} (ht : Tendsto N atTop atTop) (hn : ∀ t, 0 < N t)
    {u : ℕ → Vec d} (hs : ∀ t i, (fun x ↦ u t+x) ⁻¹' A i ⊆ openBallAt d (ballLength d (N t))) :
    ∃ Q : ProbabilityMeasure (Fin m → ℝ), IsWindowLimit (massTests A) Q ∧
      Tendsto (fun t ↦ ballWindowLaw hS (windowTests_mass hm hf) (N t) (u t)) atTop (𝓝 Q) ∧
      ∀ (p : ℝ) (v : Fin m → Vec d) (q : Fin m → ℝ), (∀ i, 0 ≤ q i) → (∑ i, q i) = 1 →
        Tendsto (fun t ↦ ∫ ω, meshCost p v q (ballMassVector W Y A (N t) (u t) ω) ∂P)
          atTop (𝓝 (∫ x, meshCost p v q x ∂(Q : Measure (Fin m → ℝ)))) := by
  have h := windowTests_mass hm hf
  have hs' (t : ℕ) := massTests_inside (hs t)
  obtain ⟨Q,hQ,hlim⟩ := ball_window_law hd hS h ht hn hs'
  refine ⟨Q,hQ,hlim,fun p v q hq hsum ↦ ?_⟩
  simp_rw [ballMassVector_eq W Y hm]
  apply ball_window_cost hd hS h ht hn hs' hQ (continuous_meshCost p v hq hsum) (meshBound_pos v p)
  intro x
  rw [abs_of_nonneg (meshCost_nonneg p v q x)]
  exact meshCost_linear_le p v hq hsum x

end
end SharpTorus
