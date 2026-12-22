module

public import Torus.SampleEdges
public import Torus.Compat

@[expose] public section

/-! A finite observer only needs tests of a single endpoint. The optimizer,
the energy bound and the subsequential joint law are all constructed. -/

namespace SharpTorus
open MeasureTheory ProbabilityTheory Filter OMA.S_arxiv_2307_10325
open scoped ENNReal Topology BoundedContinuousFunction
noncomputable section

variable {ι : Type*} {d : ℕ} {M : CellModel d} {Ω : Type} [MeasurableSpace Ω]
  {P : Measure Ω} {W : Motion d Ω} {Y : ℕ → Ω → Vec d} {p : ℝ} {l : Filter ι}
  {A B : ι → Measure (M.E × M.K)} {f : ι → ℝ}

structure EndpointTests (M : CellModel d) (l : Filter ι)
    (A B : ι → Measure (M.E × M.K)) : Prop where
  intensity : IsProbabilityMeasure (M.P ⊗ₘ M.ν)
  source : ∀ F : (M.E × M.K) →ᵇ ℝ,
    Tendsto (fun i ↦ ∫ x, F x ∂A i) l (𝓝 (∫ x, F x ∂M.P.prod M.u))
  target : ∀ F : (M.E × M.K) →ᵇ ℝ,
    Tendsto (fun i ↦ ∫ x, F x ∂B i) l (𝓝 (∫ x, F x ∂M.P ⊗ₘ M.ν))

theorem EndpointTests.edges [NeBot l] (h : EndpointTests M l A B)
    (he : ∀ᶠ i in l, Recorded M p (A i) (B i) (f i)) : EdgeEstimates M p l f := by
  classical
  let Q (i : ι) (θ : ProbabilityMeasure (M.E × M.K × Grid d × M.K)) :=
    (θ : Measure (M.E × M.K × Grid d × M.K)).map origin = A i ∧
    (θ : Measure (M.E × M.K × Grid d × M.K)).map (arrival M.τ) = B i ∧
    Integrable (edgeCost M.a p) (θ : Measure (M.E × M.K × Grid d × M.K)) ∧
    (∫ x, edgeCost M.a p x ∂(θ : Measure (M.E × M.K × Grid d × M.K))) ≤ f i
  obtain ⟨_, θ₀, _⟩ := he.exists
  have H (i) : ∃ θ, Recorded M p (A i) (B i) (f i) → Q i θ := by
    by_cases hi : Recorded M p (A i) (B i) (f i)
    · obtain ⟨θ,hθ⟩ := hi
      exact ⟨θ, fun _ ↦ hθ⟩
    · exact ⟨θ₀, fun h' ↦ (hi h').elim⟩
  choose θ hθ using H
  refine ⟨θ, ⟨M.P.prod M.u, inferInstance⟩, ⟨M.P ⊗ₘ M.ν, h.intensity⟩,
    fun _ ↦ 1, fun _ ↦ 0, rfl, rfl, ?_, ?_, tendsto_const_nhds, tendsto_const_nhds, ?_⟩
  · apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
    intro F
    refine (h.source F).congr' ?_
    filter_upwards [he] with i hi
    simp only [ProbabilityMeasure.toMeasure_map, (hθ i hi).1]
  · apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
    intro F
    refine (h.target F).congr' ?_
    filter_upwards [he] with i hi
    simp only [ProbabilityMeasure.toMeasure_map, (hθ i hi).2.1]
  · filter_upwards [he] with i hi
    simpa only [one_mul, add_zero] using And.intro zero_le_one (hθ i hi).2.2

def BallObservations (M : CellModel d) (P : Measure Ω) (W : Motion d Ω)
    (Y : ℕ → Ω → Vec d) : Prop :=
  ∃ (k : Vec d → M.K) (e : ℕ → Ω → M.E),
    Measurable k ∧ (∀ u ∈ fundamentalCube d, M.a (k u) = u) ∧
    (∀ᶠ n in atTop, Measurable (e n)) ∧ EndpointTests M atTop
      (fun n ↦ seenUniform P (ballOccupation W Y n) (unitBall d)
        (observe M k (e n) (ballLength d n)) (ballMass d n))
      (fun n ↦ seenTarget P (ballOccupation W Y n) (unitBall d)
        (observe M k (e n) (ballLength d n)) (ballMass d n))

def TorusObservations (M : CellModel d) (P : Measure Ω) (W : Motion d Ω)
    (Y : ℕ → Ω → Vec d) : Prop :=
  ∃ (k : Vec d → M.K) (e : ℝ → Ω → M.E),
    Measurable k ∧ (∀ u ∈ fundamentalCube d, M.a (k u) = u) ∧
    (∀ᶠ T in atTop, Measurable (e T) ∧ CellPeriodic M (meshCount d T) (e T)) ∧
    EndpointTests M atTop
      (fun T ↦ seenUniform P (torusOccupation W Y T) (fundamentalCube d)
        (observe M k (e T) (meshCount d T)) T)
      (fun T ↦ seenTarget P (torusOccupation W Y T) (fundamentalCube d)
        (observe M k (e T) (meshCount d T)) T)

theorem BallObservations.edges (hd : 3 ≤ d) (hp : 0 < p) (hS : BrownianSample P W Y (ballInitial d))
    (h : BallObservations M P W Y) : EdgeEstimates M p atTop (ballPerVolume p P W Y) := by
  obtain ⟨k,e,hk,hk',he,h⟩ := h
  apply h.edges
  filter_upwards [eventually_gt_atTop (0 : ℕ), he] with n hn hen
  rw [ball_volume_formula hd hS p hn]
  exact ball_recorded hd hp hS hn hen hk hk'

theorem TorusObservations.edges [IsProbabilityMeasure P] (hd : 3 ≤ d) (hp : 0 < p)
    (hS : BrownianSample P W Y (phase d)) (h : TorusObservations M P W Y) :
    EdgeEstimates M p atTop (torusPerVolume p P W Y) := by
  obtain ⟨k,e,hk,hk',he,h⟩ := h
  apply h.edges
  filter_upwards [eventually_ge_atTop (1 : ℝ), he] with T ht het
  rw [torus_volume_formula hd hS p (zero_lt_one.trans_le ht)]
  exact torus_recorded hd hp hS ht het.1 hk hk' het.2

end
end SharpTorus
