module

public import Torus.Phase
public import Torus.Closure
public import Torus.Compat

@[expose] public section

/-! A common random environment and the data required at finite volume. -/

namespace SharpTorus
open MeasureTheory ProbabilityTheory Filter OMA.S_arxiv_2307_10325
open scoped ENNReal Topology
noncomputable section

/-- K can be the closed unit cube, with both offset laws giving zero weight to the
discarded faces. E can be a countable product of spaces of finite measures. -/
structure CellModel (d : ℕ) where
  E : Type
  K : Type
  [me : MeasurableSpace E]
  [meK : MeasurableSpace K]
  [metricE : MetricSpace E]
  [complete : CompleteSpace E]
  [second : SecondCountableTopology E]
  [borelE : BorelSpace E]
  [metricK : MetricSpace K]
  [compact : CompactSpace K]
  [borelK : BorelSpace K]
  [inh : Nonempty K]
  P : Measure E
  [prob : IsProbabilityMeasure P]
  u : Measure K
  [probU : IsProbabilityMeasure u]
  ν : Kernel E K
  [sf : IsSFiniteKernel ν]
  finite : ∀ᵐ e ∂P, IsFiniteMeasure (ν e)
  τ : Grid d → E → E
  shift : ∀ i, MeasurePreserving (τ i) P P
  cont : ∀ i, Continuous (τ i)
  action : ∀ i j e, τ i (τ j e) = τ (i + j) e
  zero : ∀ e, τ 0 e = e
  a : K → Vec d
  locate : Continuous a
  cell : ∀ k j, a k j ∈ Set.Icc (0 : ℝ) 1
  uniform : u.map a = phase d
  random : ¬ ∀ᵐ w ∂P.prod (phase d), assembled a τ ν w = volume

namespace CellModel

attribute [instance] me meK metricE complete second borelE metricK compact borelK inh prob probU sf

variable {d : ℕ} (M : CellModel d) {p b : ℝ}

def profile (p R : ℝ) : ℝ :=
  if 0 < R then root p ((∫ w, uniformCost p euclid (box 0 R) (assembled M.a M.τ M.ν w)
    ∂M.P.prod (phase d)) / R ^ d) else 0

theorem profile_nonneg (p R : ℝ) : 0 ≤ M.profile p R := by
  unfold profile
  split
  · exact Real.rpow_nonneg (div_nonneg (integral_nonneg fun _ ↦ uniformCost_nonneg p
      (fun x y ↦ euclideanNorm_nonneg (x-y)) _ _) (by positivity)) _
  · exact le_rfl

/-- Finite edge approximants with no joint convergence hypothesis. The bound b is
on root cost and the convergence of upper bounds is on the unrooted scale. -/
def Approximants (p b : ℝ) : Prop :=
  0 ≤ b ∧ ∃ (θ : ℕ → ProbabilityMeasure (M.E × M.K × Grid d × M.K))
    (σ δ : ProbabilityMeasure (M.E × M.K)) (B : ℕ → ℝ),
    (σ : Measure (M.E × M.K)) = M.P.prod M.u ∧
    (δ : Measure (M.E × M.K)) = M.P ⊗ₘ M.ν ∧
    Tendsto (fun i ↦ (θ i).map origin) atTop (𝓝 σ) ∧
    Tendsto (fun i ↦ (θ i).map (arrival M.τ))
      atTop (𝓝 δ) ∧ Tendsto B atTop (𝓝 (b ^ max 1 p)) ∧
    (∀ i, Integrable (edgeCost M.a p) (θ i : Measure (M.E × M.K × Grid d × M.K))) ∧
    (∀ i, (∫ x, edgeCost M.a p x ∂(θ i : Measure (M.E × M.K × Grid d × M.K))) ≤ B i)

/-- Only needed in the convex range. The rows can first be symmetrized using
reflection of the environment. -/
def Correction (p : ℝ) : Prop :=
  1 ≤ p → ∀ κ : Kernel M.E (M.K × Grid d × M.K), IsMarkovKernel κ →
    RowBalance M.P M.τ M.u M.ν κ → Integrable (edgeCost M.a p) (M.P ⊗ₘ κ) →
    SmoothRepair (M.profile p) (root p (∫ x, edgeCost M.a p x ∂(M.P ⊗ₘ κ)))

theorem correction_of_lt_one (hp : p < 1) : M.Correction p :=
  fun h ↦ False.elim (hp.not_ge h)

variable {M} {κ : Kernel M.E (M.K × Grid d × M.K)}

theorem marginals (hr : RowBalance M.P M.τ M.u M.ν κ) :
    ∀ᵐ w ∂M.P.prod (phase d), (glued M.a M.τ κ w).fst = assembled M.a M.τ M.ν w ∧
      (glued M.a M.τ κ w).snd = volume := by
  have hh := (Measure.quasiMeasurePreserving_fst (μ := M.P) (ν := phase d)).tendsto_ae.eventually hr
  filter_upwards [hh] with w hw
  exact ⟨glued_fst M.locate.measurable M.action (fun j ↦ (hw j).2) w.2,
    glued_snd M.locate.measurable M.uniform (fun j ↦ (hw j).1) w.2⟩

theorem profile_eq (hr : RowBalance M.P M.τ M.u M.ν κ) (p : ℝ) (R : ℝ) (hR : 0 < R) :
    M.profile p R = root p (cubeMean p (M.P.prod (phase d)) (glued M.a M.τ κ) R) := by
  rw [profile, if_pos hR, cubeMean]
  congr 2
  apply integral_congr_ae
  filter_upwards [marginals hr] with w hw using by rw [hw.1]

theorem limit_of_rows [IsMarkovKernel κ] (hb : 0 ≤ b) (hr : RowBalance M.P M.τ M.u M.ν κ)
    (hi : Integrable (edgeCost M.a p) (M.P ⊗ₘ κ))
    (he : (∫ x, edgeCost M.a p x ∂(M.P ⊗ₘ κ)) ≤ b ^ max 1 p)
    (hc : M.Correction p) : LimitingPlan d p (M.profile p) b := by
  have hj : Measurable (fun x : M.E × M.K × Grid d × M.K ↦ jump M.a x.2) :=
    (measurable_jump M.locate.measurable).comp measurable_snd
  have hg : Measurable (fun z : Vec d ↦ euclideanNorm z ^ p) :=
    continuous_euclideanNorm.measurable.pow_const _
  have hid : (∫ z, euclideanNorm z ^ p ∂jumpLaw M.P κ M.a) =
      ∫ x, edgeCost M.a p x ∂(M.P ⊗ₘ κ) :=
    integral_map hj.aemeasurable hg.aestronglyMeasurable
  refine ⟨M.E × Vec d, inferInstance, M.P.prod (phase d), glued M.a M.τ κ,
    jumpLaw M.P κ M.a, inferInstance, SharpTorus.isProbabilityMeasure_map hj.aemeasurable,
    measurable_glued M.locate.measurable (fun i ↦ (M.shift i).measurable),
    stationary_glued M.locate.measurable M.shift, (marginals hr).mono (fun _ hw ↦ hw.2),
    ?_, (integrable_map_measure hg.aestronglyMeasurable hj.aemeasurable).mpr hi,
    profile_eq hr p, ?_, ?_⟩
  · intro hn
    apply M.random
    filter_upwards [hn, marginals hr] with w hw hm using hm.1.symm.trans hw
  · rw [hid, root]
    exact (Real.rpow_inv_le_iff_of_pos (integral_nonneg fun _ ↦ edgeCost_nonneg _ _ _)
      hb (lt_max_of_lt_left zero_lt_one)).mpr he
  · rw [hid]
    exact fun h ↦ hc h κ inferInstance hr hi

theorem Approximants.limit (h : M.Approximants p b) (hp : 0 < p) (hc : M.Correction p) :
    LimitingPlan d p (M.profile p) b := by
  obtain ⟨hb, θ, σ, δ, B, hσ, hδ, hs, hd, ht, hi, he⟩ := h
  have hinv : ∀ z e, M.τ z (M.τ (-z) e) = e := by
    intro z e
    rw [M.action, add_neg_cancel, M.zero]
  obtain ⟨κ, hκ, hr, hki, hke⟩ :=
    extract_rows M.P M.u M.ν M.finite M.shift M.cont hinv M.locate M.cell hp θ σ δ
      hσ hδ hs hd (Real.rpow_nonneg hb _) ht hi he
  exact limit_of_rows hb hr hki hke hc

end CellModel
end
end SharpTorus
