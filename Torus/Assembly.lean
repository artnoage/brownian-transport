module

public import Torus.Limits
public import Torus.Transport
public import Torus.Compat

@[expose] public section

/-! Conditional assembly for the exact Left to Solve target and each of its R1 comparisons. -/

namespace SharpTorus
open Filter MeasureTheory OMA.S_arxiv_2307_10325 OMA.R_arxiv_2307_10325_R1
open scoped Topology ENNReal

noncomputable section

variable {Ω : Type} [MeasurableSpace Ω] {d : ℕ} {p : ℝ}

/-- The exact normalized sequence in the ball clause. -/
def ballSeq (p : ℝ) (P : Measure Ω) (W : Motion d Ω) (Y : ℕ → Ω → Vec d) (n : ℕ) : ℝ :=
  (∫ ω, uniformCost p (fun x y ↦ euclideanNorm (x - y)) (unitBall d)
    (ballOccupation W Y n ω) ∂P) /
      (((n : ℝ) / ballCapacity d) ^ exponent d p * (volume (unitBall d)).toReal)

/-- The exact normalized function in the torus clause. -/
def torusSeq (p : ℝ) (P : Measure Ω) (W : Motion d Ω) (Y : ℕ → Ω → Vec d) (T : ℝ) : ℝ :=
  (∫ ω, uniformCost p flatDistance (fundamentalCube d)
    (torusOccupation W Y T ω) ∂P) / T ^ exponent d p

theorem ballSeq_nonneg (hd : Allowed d p) (P : Measure Ω) (W : Motion d Ω)
    (Y : ℕ → Ω → Vec d) (n : ℕ) : 0 ≤ ballSeq p P W Y n := by
  apply div_nonneg
  · exact integral_nonneg fun _ ↦ uniformCost_nonneg p
      (fun x y ↦ euclideanNorm_nonneg (x - y)) _ _
  · exact mul_nonneg (Real.rpow_nonneg
      (div_nonneg (Nat.cast_nonneg n) (capacity_pos hd.dim).le) _) ENNReal.toReal_nonneg

theorem torusSeq_nonneg (p : ℝ) (P : Measure Ω) (W : Motion d Ω)
    (Y : ℕ → Ω → Vec d) (T : ℝ) (ht : 0 ≤ T) : 0 ≤ torusSeq p P W Y T := by
  exact div_nonneg (integral_nonneg fun _ ↦ uniformCost_nonneg p flatDistance_nonneg _ _)
    (Real.rpow_nonneg ht _)

/-- The common root is the identity in the concave range. -/
def root (p : ℝ) (x : ℝ) : ℝ := x ^ (max 1 p)⁻¹

/-- Root costs are only an intermediate device. The result here is for integrated costs. -/
theorem cost_convergence {ι : Type*} {l : Filter ι} {f : ι → ℝ} {G : ℝ → ℝ}
    (hp : 0 < p) (hd : Allowed d p) (hg : CubeBounds G)
    (hf : ∀ᶠ i in l, 0 ≤ f i) (hu : MergeBound d p G l (root p ∘ f))
    (hl : ExtractionBound p G l (root p ∘ f)) :
    Tendsto f l (𝓝 ((limsup G atTop) ^ max 1 p)) := by
  have h := root_convergence hp hd hg hu hl
  have hq : 0 < max 1 p := lt_max_of_lt_left zero_lt_one
  refine (h.rpow_const (p := max 1 p) (.inr hq.le)).congr' ?_
  filter_upwards [hf] with i hi
  exact Real.rpow_inv_rpow hi hq.ne'

/-- The outstanding model inputs. No limit of the cube profile or either original sequence
is assumed. The profile must be the same across all probability spaces. -/
structure ModelEstimates (d : ℕ) (p : ℝ) (G : ℝ → ℝ) : Prop where
  cubes : CubeBounds G
  ball : ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : Motion d Ω) (Y : ℕ → Ω → Vec d), BrownianSample P W Y (ballInitial d) →
      MergeBound d p G atTop (root p ∘ ballSeq p P W Y) ∧
      ExtractionBound p G atTop (root p ∘ ballSeq p P W Y)
  torus : ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : Motion d Ω) (Y : ℕ → Ω → Vec d),
    BrownianSample P W Y (volume.restrict (fundamentalCube d)) →
      MergeBound d p G atTop (root p ∘ torusSeq p P W Y) ∧
      ExtractionBound p G atTop (root p ∘ torusSeq p P W Y)

/-- This proposition remains to be proved from the Brownian and geometric estimates. -/
def FiniteScaleInputs : Prop :=
  ∀ (d : ℕ) (p : ℝ), 0 < p → Allowed d p → ∃ G : ℝ → ℝ, ModelEstimates d p G

theorem ModelEstimates.ball_limit {G : ℝ → ℝ} (h : ModelEstimates d p G)
    (hp : 0 < p) (hd : Allowed d p) (P : Measure Ω) [IsProbabilityMeasure P]
    (W : Motion d Ω) (Y : ℕ → Ω → Vec d) (hs : BrownianSample P W Y (ballInitial d)) :
    Tendsto (ballSeq p P W Y) atTop (𝓝 ((limsup G atTop) ^ max 1 p)) := by
  obtain ⟨hu, hl⟩ := h.ball Ω P W Y hs
  exact cost_convergence hp hd h.cubes (Eventually.of_forall (ballSeq_nonneg hd P W Y)) hu hl

theorem ModelEstimates.torus_limit {G : ℝ → ℝ} (h : ModelEstimates d p G)
    (hp : 0 < p) (hd : Allowed d p) (P : Measure Ω) [IsProbabilityMeasure P]
    (W : Motion d Ω) (Y : ℕ → Ω → Vec d)
    (hs : BrownianSample P W Y (volume.restrict (fundamentalCube d))) :
    Tendsto (torusSeq p P W Y) atTop (𝓝 ((limsup G atTop) ^ max 1 p)) := by
  obtain ⟨hu, hl⟩ := h.torus Ω P W Y hs
  exact cost_convergence hp hd h.cubes
    ((eventually_ge_atTop (0 : ℝ)).mono (torusSeq_nonneg p P W Y)) hu hl

theorem h1_of_estimates (inputs : FiniteScaleInputs) : H1 := by
  intro d p hp hd
  obtain ⟨G, h⟩ := inputs d p hp hd
  exact ⟨_, Real.rpow_pos_of_pos h.cubes.pos (max 1 p),
    fun _ _ P _ W Y hs ↦ h.ball_limit hp hd P W Y hs⟩

theorem h2_of_estimates (inputs : FiniteScaleInputs) : H2 := by
  intro d p hp hd Ω _ P _ W₁ W₂ Y₁ Y₂ h₁ h₂ a b hab ha
  obtain ⟨G, h⟩ := inputs d p hp hd
  have hc : limsup G atTop ^ max 1 p ≤ a :=
    le_of_tendsto (h.ball_limit hp hd P W₁ Y₁ h₁) (ha.mono fun _ hlt ↦ hlt.le)
  exact (h.torus_limit hp hd P W₂ Y₂ h₂).eventually (gt_mem_nhds (hc.trans_lt hab))

theorem h3_of_estimates (inputs : FiniteScaleInputs) : H3 := by
  intro d p hp hd Ω _ P _ W₁ W₂ Y₁ Y₂ h₁ h₂ a b hab hb
  obtain ⟨G, h⟩ := inputs d p hp hd
  have hc : b ≤ limsup G atTop ^ max 1 p :=
    ge_of_tendsto (h.ball_limit hp hd P W₁ Y₁ h₁) (hb.mono fun _ hlt ↦ hlt.le)
  exact (h.torus_limit hp hd P W₂ Y₂ h₂).eventually (lt_mem_nhds (hab.trans_le hc))

/-- The exact problem follows conditionally on the finite-scale estimates. -/
theorem goal_of_estimates (inputs : FiniteScaleInputs) : Goal := by
  intro d p hp hd
  obtain ⟨G, h⟩ := inputs d p hp hd
  refine ⟨_, Real.rpow_pos_of_pos h.cubes.pos (max 1 p), ?_⟩
  intro Ω _ P _ W₁ W₂ Y₁ Y₂ h₁ h₂
  exact ⟨h.ball_limit hp hd P W₁ Y₁ h₁, h.torus_limit hp hd P W₂ Y₂ h₂⟩

end
end SharpTorus
