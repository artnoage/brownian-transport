import Torus.Problem
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Process.FiniteDimensionalLaws

namespace SharpTorus

open Filter MeasureTheory ProbabilityTheory OMA.S_arxiv_2307_10325
open scoped NNReal ENNReal BigOperators Topology

noncomputable section

/-! ### Section 1: Deterministic dyadic path reconstruction -/

/-- The dyadic nonnegative time `k / 2^n` indexed by `p = (n, k) : ℕ × ℕ`. -/
def dyadicTime (p : ℕ × ℕ) : ℝ≥0 :=
  (p.2 : ℝ≥0) / (2 : ℝ≥0) ^ p.1

/-- The dyadic floor index `(n, ⌊2^n * t⌋₊)` approximating `t : ℝ≥0` from below. -/
def dyadicFloor (n : ℕ) (t : ℝ≥0) : ℕ × ℕ :=
  (n, Nat.floor ((2 : ℝ) ^ n * (t : ℝ)))

lemma measurable_dyadicFloor (n : ℕ) : Measurable (dyadicFloor n) := by
  refine Measurable.prodMk measurable_const ?_
  exact Nat.measurable_floor.comp (measurable_const.mul NNReal.continuous_coe.measurable)

lemma coe_dyadicTime_dyadicFloor (n : ℕ) (t : ℝ≥0) :
    ((dyadicTime (dyadicFloor n t) : ℝ≥0) : ℝ) =
      (Nat.floor ((2 : ℝ) ^ n * (t : ℝ)) : ℝ) / (2 : ℝ) ^ n := by
  simp [dyadicTime, dyadicFloor]

lemma dyadicTime_dyadicFloor_le (n : ℕ) (t : ℝ≥0) :
    ((dyadicTime (dyadicFloor n t) : ℝ≥0) : ℝ) ≤ (t : ℝ) := by
  rw [coe_dyadicTime_dyadicFloor]
  have hpos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  rw [div_le_iff₀ hpos]
  have hnonneg : (0 : ℝ) ≤ (2 : ℝ) ^ n * (t : ℝ) := by positivity
  simpa [mul_comm] using Nat.floor_le hnonneg

lemma sub_le_dyadicTime_dyadicFloor (n : ℕ) (t : ℝ≥0) :
    (t : ℝ) - ((1 : ℝ) / 2) ^ n ≤ ((dyadicTime (dyadicFloor n t) : ℝ≥0) : ℝ) := by
  rw [coe_dyadicTime_dyadicFloor]
  have hpos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hlt : (2 : ℝ) ^ n * (t : ℝ) < (Nat.floor ((2 : ℝ) ^ n * (t : ℝ)) : ℝ) + 1 :=
    Nat.lt_floor_add_one _
  have hdiv : (t : ℝ) < (Nat.floor ((2 : ℝ) ^ n * (t : ℝ)) : ℝ) / (2 : ℝ) ^ n + 1 / (2 : ℝ) ^ n := by
    have := div_lt_div_of_pos_right hlt hpos
    rw [mul_div_cancel_left₀ _ hpos.ne', add_div] at this
    exact this
  have hpow : ((1 : ℝ) / 2) ^ n = 1 / (2 : ℝ) ^ n := by
    rw [one_div, inv_pow, one_div]
  linarith

lemma tendsto_dyadicTime_dyadicFloor (t : ℝ≥0) :
    Tendsto (fun n => dyadicTime (dyadicFloor n t)) atTop (𝓝 t) := by
  rw [← NNReal.tendsto_coe]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le
    (g := fun n => (t : ℝ) - ((1 : ℝ) / 2) ^ n) (h := fun _ => (t : ℝ)) ?_ tendsto_const_nhds
    (fun n => sub_le_dyadicTime_dyadicFloor n t) (fun n => dyadicTime_dyadicFloor_le n t)
  have hzero : Tendsto (fun n : ℕ => ((1 : ℝ) / 2) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  simpa using tendsto_const_nhds.sub hzero

/-- Deterministic measurable reconstruction of a path from its dyadic samples. -/
def dyadicRecon (t : ℝ≥0) (f : ℕ × ℕ → ℝ) : ℝ :=
  (limsup (fun n => (f (dyadicFloor n t) : EReal)) atTop).toReal

lemma measurable_dyadicRecon :
    Measurable (fun p : ℝ≥0 × (ℕ × ℕ → ℝ) => dyadicRecon p.1 p.2) := by
  unfold dyadicRecon
  refine Measurable.ereal_toReal (Measurable.limsup fun n => ?_)
  refine measurable_coe_real_ereal.comp ?_
  have heval : Measurable (fun q : (ℕ × ℕ → ℝ) × (ℕ × ℕ) => q.1 q.2) :=
    measurable_from_prod_countable_left fun p => measurable_pi_apply p
  exact heval.comp (measurable_snd.prodMk ((measurable_dyadicFloor n).comp measurable_fst))

lemma dyadicRecon_eq_of_continuous {g : ℝ≥0 → ℝ} (hg : Continuous g) (t : ℝ≥0) :
    dyadicRecon t (fun p => g (dyadicTime p)) = g t := by
  unfold dyadicRecon
  have hlim : Tendsto (fun n => (g (dyadicTime (dyadicFloor n t)) : EReal)) atTop (𝓝 (g t : EReal)) :=
    (continuous_coe_real_ereal.tendsto (g t)).comp
      ((hg.tendsto t).comp (tendsto_dyadicTime_dyadicFloor t))
  rw [hlim.limsup_eq, EReal.toReal_coe]

/-- Countable dyadic encoding of a single `d`-dimensional Brownian path with initial point. -/
abbrev PathCode (d : ℕ) := Vec d × (Fin d → ℕ × ℕ → ℝ)

/-- Countable dyadic encoding of an entire `BrownianSample`. -/
abbrev SampleCode (d : ℕ) := (ℕ → Vec d) × (ℕ → Fin d → ℕ × ℕ → ℝ)

/-- Reconstructed `d`-dimensional path from a `PathCode`. -/
def codePath {d : ℕ} (c : PathCode d) (t : ℝ) : Vec d :=
  fun j => c.1 j + dyadicRecon t.toNNReal (c.2 j)

lemma measurable_dyadicRecon_comp {α : Type*} [MeasurableSpace α]
    {t : α → ℝ≥0} {f : α → ℕ × ℕ → ℝ} (ht : Measurable t) (hf : Measurable f) :
    Measurable (fun a => dyadicRecon (t a) (f a)) := by
  have h : (fun a => dyadicRecon (t a) (f a)) =
      (fun p : ℝ≥0 × (ℕ × ℕ → ℝ) => dyadicRecon p.1 p.2) ∘ fun a => (t a, f a) := rfl
  rw [h]
  exact measurable_dyadicRecon.comp (ht.prodMk hf)

lemma measurable_codePath {d : ℕ} :
    Measurable (fun p : ℝ × PathCode d => codePath p.2 p.1) := by
  unfold codePath
  refine measurable_pi_lambda _ fun j => ?_
  have h1 : Measurable (fun p : ℝ × PathCode d => p.2.1 j) :=
    (measurable_pi_apply j).comp (measurable_fst.comp measurable_snd)
  have ht : Measurable (fun p : ℝ × PathCode d => p.1.toNNReal) :=
    continuous_real_toNNReal.measurable.comp measurable_fst
  have hf : Measurable (fun p : ℝ × PathCode d => p.2.2 j) :=
    (measurable_pi_apply j).comp (measurable_snd.comp measurable_snd)
  exact h1.add (measurable_dyadicRecon_comp ht hf)

lemma measurable_codePath_of_code {d : ℕ} (c : PathCode d) : Measurable (codePath c) :=
  measurable_codePath.comp (measurable_id.prodMk measurable_const)

/-- Reconstructed single-path occupation measure on `[0, ∞)`. -/
def codeSingleOccupation {d : ℕ} (c : PathCode d) : Measure (Vec d) :=
  Measure.map (codePath c) (volume.restrict (Set.Ici (0 : ℝ)))

/-- Reconstructed `n`-path ball occupation measure from a `SampleCode`. -/
def codeBallOccupation {d : ℕ} (n : ℕ) (c : SampleCode d) : Measure (Vec d) :=
  ∑ i ∈ Finset.range n, codeSingleOccupation (c.1 i, c.2 i)

/-- Reconstructed torus occupation measure on `[0, T]` from a `SampleCode`. -/
def codeTorusOccupation {d : ℕ} (T : ℝ) (c : SampleCode d) : Measure (Vec d) :=
  Measure.map (fun (t : ℝ) j => Int.fract (codePath (c.1 0, c.2 0) t j))
    (volume.restrict (Set.Icc (0 : ℝ) T))

lemma measurable_codeSingleOccupation {d : ℕ} :
    Measurable (codeSingleOccupation (d := d)) := by
  refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
  have hmeas_ind : Measurable
      (fun p : ℝ × PathCode d => s.indicator (1 : Vec d → ℝ≥0∞) (codePath p.2 p.1)) :=
    (measurable_const.indicator hs).comp measurable_codePath
  have heq : (fun c : PathCode d => codeSingleOccupation c s) =
      fun c => ∫⁻ t, s.indicator (1 : Vec d → ℝ≥0∞) (codePath c t)
        ∂(volume.restrict (Set.Ici (0 : ℝ))) := by
    ext c
    unfold codeSingleOccupation
    rw [Measure.map_apply (measurable_codePath_of_code c) hs,
      ← lintegral_indicator_one ((measurable_codePath_of_code c) hs)]
    refine lintegral_congr fun t => ?_
    by_cases ht : codePath c t ∈ s <;> simp [ht]
  rw [heq]
  exact hmeas_ind.lintegral_prod_left'

lemma measurable_codeBallOccupation {d : ℕ} (n : ℕ) :
    Measurable (codeBallOccupation (d := d) n) := by
  unfold codeBallOccupation
  refine Finset.measurable_sum (Finset.range n) fun i _ => ?_
  exact measurable_codeSingleOccupation.comp
    (((measurable_pi_apply i).comp measurable_fst).prodMk
      ((measurable_pi_apply i).comp measurable_snd))

lemma measurable_codeTorusPath {d : ℕ} :
    Measurable (fun p : ℝ × SampleCode d => fun j : Fin d =>
      Int.fract (codePath (p.2.1 0, p.2.2 0) p.1 j)) := by
  refine measurable_pi_lambda _ fun j => ?_
  refine measurable_fract.comp ?_
  have hcode : Measurable (fun p : ℝ × SampleCode d =>
      (p.1, (p.2.1 0, p.2.2 0))) :=
    measurable_fst.prodMk
      (((measurable_pi_apply 0).comp (measurable_fst.comp measurable_snd)).prodMk
        ((measurable_pi_apply 0).comp (measurable_snd.comp measurable_snd)))
  exact (measurable_pi_apply j).comp (measurable_codePath.comp hcode)

lemma measurable_codeTorusOccupation {d : ℕ} (T : ℝ) :
    Measurable (codeTorusOccupation (d := d) T) := by
  refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
  have hmeas_ind : Measurable (fun p : ℝ × SampleCode d =>
      s.indicator (1 : Vec d → ℝ≥0∞) (fun j => Int.fract (codePath (p.2.1 0, p.2.2 0) p.1 j))) :=
    (measurable_const.indicator hs).comp measurable_codeTorusPath
  have heq : (fun c : SampleCode d => codeTorusOccupation T c s) =
      fun c => ∫⁻ t, s.indicator (1 : Vec d → ℝ≥0∞)
        (fun j => Int.fract (codePath (c.1 0, c.2 0) t j))
        ∂(volume.restrict (Set.Icc (0 : ℝ) T)) := by
    ext c
    unfold codeTorusOccupation
    have hm : Measurable (fun (t : ℝ) j => Int.fract (codePath (c.1 0, c.2 0) t j)) :=
      measurable_codeTorusPath.comp (measurable_id.prodMk measurable_const)
    rw [Measure.map_apply hm hs, ← lintegral_indicator_one (hm hs)]
    refine lintegral_congr fun t => ?_
    by_cases ht : (fun j => Int.fract (codePath (c.1 0, c.2 0) t j)) ∈ s <;> simp [ht]
  rw [heq]
  exact hmeas_ind.lintegral_prod_left'

/-! ### Section 2: Simultaneous countable reconstruction and a.e. joint measurability -/

/-- Extract the countable dyadic code of a `BrownianSample`. -/
def sampleCode {d : ℕ} {Ω : Type} (W : Motion d Ω) (Y : ℕ → Ω → Vec d) (ω : Ω) : SampleCode d :=
  (fun i => Y i ω, fun i j p => W i j (dyadicTime p) ω)

/-- Extract the countable dyadic code of the `i`-th path. -/
def pathCode {d : ℕ} {Ω : Type} (W : Motion d Ω) (Y : ℕ → Ω → Vec d) (i : ℕ) (ω : Ω) : PathCode d :=
  (Y i ω, fun j p => W i j (dyadicTime p) ω)

section SampleProperties

variable {d : ℕ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  {W : Motion d Ω} {Y : ℕ → Ω → Vec d} {μ : Measure (Vec d)}

lemma brownianSample_isProbabilityMeasure (hS : BrownianSample P W Y μ) :
    IsProbabilityMeasure P :=
  hS.2.2.2.2.1.isProbabilityMeasure

lemma brownianSample_aemeasurable_W_eval (hS : BrownianSample P W Y μ)
    (i : ℕ) (j : Fin d) (t : ℝ≥0) : AEMeasurable (W i j t) P :=
  (hS.1 i j).aemeasurable t

lemma brownianSample_aemeasurable_W_dyadic_coord (hS : BrownianSample P W Y μ)
    (i : ℕ) (j : Fin d) :
    AEMeasurable (fun ω (p : ℕ × ℕ) => W i j (dyadicTime p) ω) P :=
  aemeasurable_pi_lambda _ fun p => brownianSample_aemeasurable_W_eval hS i j (dyadicTime p)

lemma brownianSample_aemeasurable_W_dyadic_path (hS : BrownianSample P W Y μ) (i : ℕ) :
    AEMeasurable (fun ω (j : Fin d) (p : ℕ × ℕ) => W i j (dyadicTime p) ω) P :=
  aemeasurable_pi_lambda _ fun j => brownianSample_aemeasurable_W_dyadic_coord hS i j

lemma brownianSample_aemeasurable_W_dyadic_all (hS : BrownianSample P W Y μ) :
    AEMeasurable (fun ω (i : ℕ) (j : Fin d) (p : ℕ × ℕ) => W i j (dyadicTime p) ω) P :=
  aemeasurable_pi_lambda _ fun i => brownianSample_aemeasurable_W_dyadic_path hS i

lemma brownianSample_aemeasurable_Y_all (hS : BrownianSample P W Y μ) :
    AEMeasurable (fun ω i => Y i ω) P :=
  aemeasurable_pi_lambda _ fun i => (hS.2.2.2.1 i).1

lemma brownianSample_aemeasurable_sampleCode (hS : BrownianSample P W Y μ) :
    AEMeasurable (sampleCode W Y) P :=
  (brownianSample_aemeasurable_Y_all hS).prodMk (brownianSample_aemeasurable_W_dyadic_all hS)

lemma brownianSample_aemeasurable_pathCode (hS : BrownianSample P W Y μ) (i : ℕ) :
    AEMeasurable (pathCode W Y i) P :=
  (hS.2.2.2.1 i).1.prodMk (brownianSample_aemeasurable_W_dyadic_path hS i)

lemma brownianSample_ae_continuous_all (hS : BrownianSample P W Y μ) :
    ∀ᵐ ω ∂P, ∀ i j, Continuous (fun t => W i j t ω) := by
  rw [MeasureTheory.ae_all_iff]
  intro i
  rw [MeasureTheory.ae_all_iff]
  intro j
  exact hS.2.1 i j

lemma brownianSample_ae_codePath_eq (hS : BrownianSample P W Y μ) :
    ∀ᵐ ω ∂P, ∀ i t, codePath (pathCode W Y i ω) t = path W Y i ω t := by
  filter_upwards [brownianSample_ae_continuous_all hS] with ω hω i t
  ext j
  simp only [codePath, pathCode, path]
  rw [dyadicRecon_eq_of_continuous (hω i j)]

lemma brownianSample_ae_codeSingleOccupation_eq (hS : BrownianSample P W Y μ) :
    ∀ᵐ ω ∂P, ∀ i, codeSingleOccupation (pathCode W Y i ω) =
      Measure.map (path W Y i ω) (volume.restrict (Set.Ici (0 : ℝ))) := by
  filter_upwards [brownianSample_ae_codePath_eq hS] with ω hω i
  unfold codeSingleOccupation
  congr 1
  funext t
  exact hω i t

lemma brownianSample_ae_codeBallOccupation_eq (hS : BrownianSample P W Y μ) :
    ∀ᵐ ω ∂P, ∀ n, codeBallOccupation n (sampleCode W Y ω) = ballOccupation W Y n ω := by
  filter_upwards [brownianSample_ae_codeSingleOccupation_eq hS] with ω hω n
  unfold codeBallOccupation ballOccupation
  refine Finset.sum_congr rfl fun i _ => ?_
  exact hω i

lemma brownianSample_ae_codeTorusOccupation_eq (hS : BrownianSample P W Y μ) :
    ∀ᵐ ω ∂P, ∀ T, codeTorusOccupation T (sampleCode W Y ω) = torusOccupation W Y T ω := by
  filter_upwards [brownianSample_ae_codePath_eq hS] with ω hω T
  unfold codeTorusOccupation torusOccupation
  congr 1
  funext t j
  exact congrArg (fun x : Vec d => Int.fract (x j)) (hω 0 t)

/-- Strictly measurable dyadic path version of `W` obtained from `AEMeasurable.mk` of `sampleCode`. -/
def dyadicMotionVersion (hS : BrownianSample P W Y μ) : Motion d Ω :=
  fun i j t ω =>
    dyadicRecon t (((brownianSample_aemeasurable_sampleCode hS).mk (sampleCode W Y) ω).2 i j)

/-- Strictly measurable version of `Y` obtained from `AEMeasurable.mk` of `sampleCode`. -/
def dyadicInitialVersion (hS : BrownianSample P W Y μ) : ℕ → Ω → Vec d :=
  fun i ω => ((brownianSample_aemeasurable_sampleCode hS).mk (sampleCode W Y) ω).1 i

lemma measurable_dyadicMotionVersion_uncurry (hS : BrownianSample P W Y μ)
    (i : ℕ) (j : Fin d) :
    Measurable (fun p : ℝ≥0 × Ω => dyadicMotionVersion hS i j p.1 p.2) := by
  unfold dyadicMotionVersion
  have hmk := (brownianSample_aemeasurable_sampleCode hS).measurable_mk
  have hcoord : Measurable (fun ω : Ω =>
      ((brownianSample_aemeasurable_sampleCode hS).mk (sampleCode W Y) ω).2 i j) :=
    (measurable_pi_apply j).comp ((measurable_pi_apply i).comp (measurable_snd.comp hmk))
  exact measurable_dyadicRecon_comp measurable_fst (hcoord.comp measurable_snd)

lemma measurable_dyadicMotionVersion_eval (hS : BrownianSample P W Y μ)
    (i : ℕ) (j : Fin d) (t : ℝ≥0) :
    Measurable (dyadicMotionVersion hS i j t) := by
  have heq : dyadicMotionVersion hS i j t =
      (fun p : ℝ≥0 × Ω => dyadicMotionVersion hS i j p.1 p.2) ∘ fun ω => (t, ω) := rfl
  rw [heq]
  exact (measurable_dyadicMotionVersion_uncurry hS i j).comp
    (measurable_const.prodMk measurable_id)

lemma measurable_dyadicMotionVersion_path (hS : BrownianSample P W Y μ)
    (i : ℕ) (j : Fin d) :
    Measurable (fun ω t => dyadicMotionVersion hS i j t ω) :=
  measurable_pi_lambda _ fun t => measurable_dyadicMotionVersion_eval hS i j t

lemma measurable_dyadicInitialVersion (hS : BrownianSample P W Y μ) (i : ℕ) :
    Measurable (dyadicInitialVersion hS i) :=
  (measurable_pi_apply i).comp
    (measurable_fst.comp (brownianSample_aemeasurable_sampleCode hS).measurable_mk)

lemma measurable_path_dyadicVersion (hS : BrownianSample P W Y μ) (i : ℕ) :
    Measurable (fun p : ℝ × Ω =>
      path (dyadicMotionVersion hS) (dyadicInitialVersion hS) i p.2 p.1) := by
  have hmk := (brownianSample_aemeasurable_sampleCode hS).measurable_mk
  have hcode : Measurable (fun p : ℝ × Ω =>
      (p.1, (dyadicInitialVersion hS i p.2,
        ((brownianSample_aemeasurable_sampleCode hS).mk (sampleCode W Y) p.2).2 i))) :=
    measurable_fst.prodMk
      (((measurable_dyadicInitialVersion hS i).comp measurable_snd).prodMk
        (((measurable_pi_apply i).comp (measurable_snd.comp hmk)).comp measurable_snd))
  exact measurable_codePath.comp hcode

lemma ae_dyadicVersion_eq (hS : BrownianSample P W Y μ) :
    ∀ᵐ ω ∂P, (∀ i j t, dyadicMotionVersion hS i j t ω = W i j t ω) ∧
      (∀ i, dyadicInitialVersion hS i ω = Y i ω) := by
  filter_upwards [(brownianSample_aemeasurable_sampleCode hS).ae_eq_mk,
    brownianSample_ae_continuous_all hS] with ω hmk hcont
  refine ⟨fun i j t => ?_, fun i => ?_⟩
  · unfold dyadicMotionVersion
    rw [← hmk]
    exact dyadicRecon_eq_of_continuous (hcont i j) t
  · unfold dyadicInitialVersion
    rw [← hmk]
    rfl

/-- Simultaneous countable reconstruction theorem: every `BrownianSample` admits a strictly
measurable, jointly measurable modification `(W', Y')` that is itself a `BrownianSample`
and agrees with `(W, Y)` simultaneously for all `(i, j, t)` almost surely. -/
theorem dyadic_path_version (hS : BrownianSample P W Y μ) :
    ∃ (W' : Motion d Ω) (Y' : ℕ → Ω → Vec d),
      BrownianSample P W' Y' μ ∧
      (∀ i j, Measurable (fun p : ℝ≥0 × Ω => W' i j p.1 p.2)) ∧
      (∀ i, Measurable (Y' i)) ∧
      (∀ i, Measurable (fun p : ℝ × Ω => path W' Y' i p.2 p.1)) ∧
      (∀ᵐ ω ∂P, (∀ i j t, W' i j t ω = W i j t ω) ∧ (∀ i, Y' i ω = Y i ω)) := by
  refine ⟨dyadicMotionVersion hS, dyadicInitialVersion hS, ?_,
    measurable_dyadicMotionVersion_uncurry hS, measurable_dyadicInitialVersion hS,
    measurable_path_dyadicVersion hS, ae_dyadicVersion_eq hS⟩
  have hae := ae_dyadicVersion_eq hS
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j
    refine ⟨(hS.1 i j).toIsPreBrownianReal.congr fun t => ?_, ?_⟩
    · filter_upwards [hae] with ω hω using (hω.1 i j t).symm
    · filter_upwards [hae, hS.2.1 i j] with ω hω hcont
      have hfun : (fun t => dyadicMotionVersion hS i j t ω) = (fun t => W i j t ω) :=
        funext (hω.1 i j)
      rwa [hfun]
  · intro i j
    filter_upwards [hae, hS.2.1 i j] with ω hω hcont
    have hfun : (fun t => dyadicMotionVersion hS i j t ω) = (fun t => W i j t ω) :=
      funext (hω.1 i j)
    rwa [hfun]
  · refine hS.2.2.1.congr fun ij => ?_
    filter_upwards [hae] with ω hω
    funext t
    exact (hω.1 ij.1 ij.2 t).symm
  · intro i
    have hYi : Y i =ᵐ[P] dyadicInitialVersion hS i := by
      filter_upwards [hae] with ω hω using (hω.2 i).symm
    refine ⟨(measurable_dyadicInitialVersion hS i).aemeasurable, ?_⟩
    rw [← Measure.map_congr hYi, (hS.2.2.2.1 i).2]
  · refine hS.2.2.2.2.1.congr fun i => ?_
    filter_upwards [hae] with ω hω using (hω.2 i).symm
  · refine hS.2.2.2.2.2.congr ?_ ?_
    · filter_upwards [hae] with ω hω
      funext i
      exact (hω.2 i).symm
    · filter_upwards [hae] with ω hω
      funext i j t
      exact (hω.1 i j t).symm

lemma brownianSample_aemeasurable_W_path (hS : BrownianSample P W Y μ)
    (i : ℕ) (j : Fin d) : AEMeasurable (fun ω t => W i j t ω) P := by
  refine ⟨fun ω t => dyadicMotionVersion hS i j t ω,
    measurable_dyadicMotionVersion_path hS i j, ?_⟩
  filter_upwards [ae_dyadicVersion_eq hS] with ω hω
  funext t
  exact (hω.1 i j t).symm

lemma brownianSample_aemeasurable_W_all (hS : BrownianSample P W Y μ) :
    AEMeasurable (fun ω i j t => W i j t ω) P := by
  refine ⟨fun ω i j t => dyadicMotionVersion hS i j t ω,
    measurable_pi_lambda _ fun i => measurable_pi_lambda _ fun j =>
      measurable_dyadicMotionVersion_path hS i j, ?_⟩
  filter_upwards [ae_dyadicVersion_eq hS] with ω hω
  funext i j t
  exact (hω.1 i j t).symm

/-! ### Section 3: Occupation measure measurability and Tonelli formulas -/

lemma brownianSample_aemeasurable_singleOccupation (hS : BrownianSample P W Y μ) (i : ℕ) :
    AEMeasurable (fun ω => Measure.map (path W Y i ω) (volume.restrict (Set.Ici (0 : ℝ)))) P := by
  refine (measurable_codeSingleOccupation.comp_aemeasurable
    (brownianSample_aemeasurable_pathCode hS i)).congr ?_
  filter_upwards [brownianSample_ae_codeSingleOccupation_eq hS] with ω hω using hω i

lemma brownianSample_aemeasurable_ballOccupation (hS : BrownianSample P W Y μ) (n : ℕ) :
    AEMeasurable (ballOccupation W Y n) P := by
  refine ((measurable_codeBallOccupation n).comp_aemeasurable
    (brownianSample_aemeasurable_sampleCode hS)).congr ?_
  filter_upwards [brownianSample_ae_codeBallOccupation_eq hS] with ω hω using hω n

lemma brownianSample_aemeasurable_torusOccupation (hS : BrownianSample P W Y μ) (T : ℝ) :
    AEMeasurable (torusOccupation W Y T) P := by
  refine ((measurable_codeTorusOccupation T).comp_aemeasurable
    (brownianSample_aemeasurable_sampleCode hS)).congr ?_
  filter_upwards [brownianSample_ae_codeTorusOccupation_eq hS] with ω hω using hω T

lemma brownianSample_lintegral_singleOccupation (hS : BrownianSample P W Y μ) (i : ℕ)
    {f : Vec d → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ω, (∫⁻ x, f x ∂(Measure.map (path W Y i ω) (volume.restrict (Set.Ici (0 : ℝ))))) ∂P =
      ∫⁻ t in Set.Ici (0 : ℝ), ∫⁻ ω, f (path W Y i ω t) ∂P := by
  have : IsProbabilityMeasure P := brownianSample_isProbabilityMeasure hS
  let W' := dyadicMotionVersion hS
  let Y' := dyadicInitialVersion hS
  have hae := ae_dyadicVersion_eq hS
  have hpath_meas : Measurable (fun p : ℝ × Ω => path W' Y' i p.2 p.1) :=
    measurable_path_dyadicVersion hS i
  have h1 : ∫⁻ ω, (∫⁻ x, f x ∂(Measure.map (path W Y i ω) (volume.restrict (Set.Ici (0 : ℝ))))) ∂P =
      ∫⁻ ω, (∫⁻ t in Set.Ici (0 : ℝ), f (path W' Y' i ω t)) ∂P := by
    refine lintegral_congr_ae ?_
    filter_upwards [hae] with ω hω
    have hfun : path W Y i ω = path W' Y' i ω := by
      funext t j
      simp [path, W', Y', hω.1, hω.2]
    have hpath_ω : Measurable (path W' Y' i ω) :=
      hpath_meas.comp (measurable_id.prodMk measurable_const)
    rw [hfun, lintegral_map hf hpath_ω]
  have hcomp : Measurable (fun p : ℝ × Ω => f (path W' Y' i p.2 p.1)) := hf.comp hpath_meas
  rw [h1,
    ← lintegral_prod_symm' (μ := volume.restrict (Set.Ici (0 : ℝ))) (ν := P)
      (fun p : ℝ × Ω => f (path W' Y' i p.2 p.1)) hcomp,
    lintegral_prod _ hcomp.aemeasurable]
  refine lintegral_congr fun t => lintegral_congr_ae ?_
  filter_upwards [hae] with ω hω
  have hpt : path W' Y' i ω t = path W Y i ω t := by
    funext j
    simp [path, W', Y', hω.1, hω.2]
  rw [hpt]

lemma brownianSample_lintegral_ballOccupation (hS : BrownianSample P W Y μ) (n : ℕ)
    {f : Vec d → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ω, (∫⁻ x, f x ∂(ballOccupation W Y n ω)) ∂P =
      ∑ i ∈ Finset.range n, ∫⁻ t in Set.Ici (0 : ℝ), ∫⁻ ω, f (path W Y i ω t) ∂P := by
  have hsum : ∀ ω, ∫⁻ x, f x ∂(ballOccupation W Y n ω) =
      ∑ i ∈ Finset.range n,
        ∫⁻ x, f x ∂(Measure.map (path W Y i ω) (volume.restrict (Set.Ici (0 : ℝ)))) := by
    intro ω
    unfold ballOccupation
    rw [lintegral_finsetSum_measure]
  simp_rw [hsum]
  rw [lintegral_finsetSum']
  · refine Finset.sum_congr rfl fun i _ => brownianSample_lintegral_singleOccupation hS i hf
  · intro i _
    exact (Measure.measurable_lintegral hf).comp_aemeasurable
      (brownianSample_aemeasurable_singleOccupation hS i)

lemma brownianSample_lintegral_torusOccupation (hS : BrownianSample P W Y μ) (T : ℝ)
    {f : Vec d → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ω, (∫⁻ x, f x ∂(torusOccupation W Y T ω)) ∂P =
      ∫⁻ t in Set.Icc (0 : ℝ) T, ∫⁻ ω, f (fun j => Int.fract (path W Y 0 ω t j)) ∂P := by
  have : IsProbabilityMeasure P := brownianSample_isProbabilityMeasure hS
  let W' := dyadicMotionVersion hS
  let Y' := dyadicInitialVersion hS
  have hae := ae_dyadicVersion_eq hS
  have hpath_meas : Measurable (fun p : ℝ × Ω => fun j : Fin d =>
      Int.fract (path W' Y' 0 p.2 p.1 j)) := by
    refine measurable_pi_lambda _ fun j => measurable_fract.comp ?_
    exact (measurable_pi_apply j).comp (measurable_path_dyadicVersion hS 0)
  have h1 : ∫⁻ ω, (∫⁻ x, f x ∂(torusOccupation W Y T ω)) ∂P =
      ∫⁻ ω, (∫⁻ t in Set.Icc (0 : ℝ) T, f (fun j => Int.fract (path W' Y' 0 ω t j))) ∂P := by
    refine lintegral_congr_ae ?_
    filter_upwards [hae] with ω hω
    have hfun : (fun (t : ℝ) j => Int.fract (path W Y 0 ω t j)) =
        (fun (t : ℝ) j => Int.fract (path W' Y' 0 ω t j)) := by
      funext t j
      simp [path, W', Y', hω.1, hω.2]
    have hpath_ω : Measurable (fun (t : ℝ) j => Int.fract (path W' Y' 0 ω t j)) :=
      hpath_meas.comp (measurable_id.prodMk measurable_const)
    unfold torusOccupation
    rw [hfun, lintegral_map hf hpath_ω]
  have hcomp : Measurable (fun p : ℝ × Ω => f (fun j => Int.fract (path W' Y' 0 p.2 p.1 j))) :=
    hf.comp hpath_meas
  rw [h1,
    ← lintegral_prod_symm' (μ := volume.restrict (Set.Icc (0 : ℝ) T)) (ν := P)
      (fun p : ℝ × Ω => f (fun j => Int.fract (path W' Y' 0 p.2 p.1 j))) hcomp,
    lintegral_prod _ hcomp.aemeasurable]
  refine lintegral_congr fun t => lintegral_congr_ae ?_
  filter_upwards [hae] with ω hω
  have hpt : (fun j => Int.fract (path W' Y' 0 ω t j)) =
      (fun j => Int.fract (path W Y 0 ω t j)) := by
    funext j
    simp [path, W', Y', hω.1, hω.2]
  rw [hpt]

lemma brownianSample_lintegral_ballOccupation_apply (hS : BrownianSample P W Y μ) (n : ℕ)
    {s : Set (Vec d)} (hs : MeasurableSet s) :
    ∫⁻ ω, ballOccupation W Y n ω s ∂P =
      ∑ i ∈ Finset.range n, ∫⁻ t in Set.Ici (0 : ℝ), P.map (fun ω => path W Y i ω t) s := by
  have hind : Measurable (s.indicator (1 : Vec d → ℝ≥0∞)) := measurable_const.indicator hs
  have h1 : ∀ ω, ballOccupation W Y n ω s =
      ∫⁻ x, s.indicator (1 : Vec d → ℝ≥0∞) x ∂(ballOccupation W Y n ω) := by
    intro ω
    rw [lintegral_indicator_one hs]
  simp_rw [h1]
  rw [brownianSample_lintegral_ballOccupation hS n hind]
  refine Finset.sum_congr rfl fun i _ => lintegral_congr fun t => ?_
  have hmeas_pt : AEMeasurable (fun ω => path W Y i ω t) P :=
    aemeasurable_pi_lambda _ fun j =>
      ((measurable_pi_apply j).comp_aemeasurable (hS.2.2.2.1 i).1).add
        (brownianSample_aemeasurable_W_eval hS i j t.toNNReal)
  rw [← lintegral_indicator_one hs, lintegral_map' hind.aemeasurable hmeas_pt]

lemma brownianSample_lintegral_torusOccupation_apply (hS : BrownianSample P W Y μ) (T : ℝ)
    {s : Set (Vec d)} (hs : MeasurableSet s) :
    ∫⁻ ω, torusOccupation W Y T ω s ∂P =
      ∫⁻ t in Set.Icc (0 : ℝ) T, P.map (fun ω j => Int.fract (path W Y 0 ω t j)) s := by
  have hind : Measurable (s.indicator (1 : Vec d → ℝ≥0∞)) := measurable_const.indicator hs
  have h1 : ∀ ω, torusOccupation W Y T ω s =
      ∫⁻ x, s.indicator (1 : Vec d → ℝ≥0∞) x ∂(torusOccupation W Y T ω) := by
    intro ω
    rw [lintegral_indicator_one hs]
  simp_rw [h1]
  rw [brownianSample_lintegral_torusOccupation hS T hind]
  refine lintegral_congr fun t => ?_
  have hmeas_pt : AEMeasurable (fun ω j => Int.fract (path W Y 0 ω t j)) P :=
    aemeasurable_pi_lambda _ fun j =>
      measurable_fract.comp_aemeasurable
        (((measurable_pi_apply j).comp_aemeasurable (hS.2.2.2.1 0).1).add
          (brownianSample_aemeasurable_W_eval hS 0 j t.toNNReal))
  rw [← lintegral_indicator_one hs, lintegral_map' hind.aemeasurable hmeas_pt]

/-! ### Section 4: Finite-dimensional and process-level independence -/

lemma brownianSample_iIndepFun_coord (hS : BrownianSample P W Y μ) (i : ℕ) :
    iIndepFun (fun j : Fin d => fun ω t => W i j t ω) P :=
  hS.2.2.1.precomp (g := fun j : Fin d => (i, j)) (fun _ _ h => (Prod.mk.inj h).2)

lemma brownianSample_iIndepFun_coord_eval (hS : BrownianSample P W Y μ) (i : ℕ) (t : ℝ≥0) :
    iIndepFun (fun j : Fin d => fun ω => W i j t ω) P :=
  (brownianSample_iIndepFun_coord hS i).comp (fun _ f => f t) (fun _ => measurable_pi_apply t)

lemma brownianSample_iIndepFun_coord_sub (hS : BrownianSample P W Y μ) (i : ℕ) (s t : ℝ≥0) :
    iIndepFun (fun j : Fin d => fun ω => W i j t ω - W i j s ω) P :=
  (brownianSample_iIndepFun_coord hS i).comp (fun _ f => f t - f s)
    (fun _ => (measurable_pi_apply t).sub (measurable_pi_apply s))

lemma brownianSample_iIndepFun_coord_restrict (hS : BrownianSample P W Y μ)
    (i : ℕ) (I : Finset ℝ≥0) :
    iIndepFun (fun j : Fin d => fun ω => I.restrict (W i j · ω)) P :=
  (brownianSample_iIndepFun_coord hS i).comp (fun _ f => I.restrict f)
    (fun _ => Finset.measurable_restrict I)

lemma brownianSample_iIndepFun_coord_dyadic (hS : BrownianSample P W Y μ) (i : ℕ) :
    iIndepFun (fun j : Fin d => fun ω (p : ℕ × ℕ) => W i j (dyadicTime p) ω) P :=
  (brownianSample_iIndepFun_coord hS i).comp (fun _ f p => f (dyadicTime p))
    (fun _ => measurable_pi_lambda _ fun p => measurable_pi_apply (dyadicTime p))

lemma brownianSample_iIndepFun_motion_restrict (hS : BrownianSample P W Y μ) (I : Finset ℝ≥0) :
    iIndepFun (fun ij : ℕ × Fin d => fun ω => I.restrict (W ij.1 ij.2 · ω)) P :=
  hS.2.2.1.comp (fun _ f => I.restrict f) (fun _ => Finset.measurable_restrict I)

lemma brownianSample_iIndepFun_motion_dyadic (hS : BrownianSample P W Y μ) :
    iIndepFun (fun ij : ℕ × Fin d => fun ω (p : ℕ × ℕ) => W ij.1 ij.2 (dyadicTime p) ω) P :=
  hS.2.2.1.comp (fun _ f p => f (dyadicTime p))
    (fun _ => measurable_pi_lambda _ fun p => measurable_pi_apply (dyadicTime p))

lemma brownianSample_indepFun_Y_W_restrict (hS : BrownianSample P W Y μ) (I : Finset ℝ≥0) :
    IndepFun (fun ω i => Y i ω) (fun ω i j => I.restrict (W i j · ω)) P := by
  have hψ : Measurable (fun (w : ℕ → Fin d → ℝ≥0 → ℝ) (i : ℕ) (j : Fin d) => I.restrict (w i j)) :=
    measurable_pi_lambda _ fun i => measurable_pi_lambda _ fun j =>
      (Finset.measurable_restrict I).comp
        ((measurable_pi_apply j).comp (measurable_pi_apply i))
  exact hS.2.2.2.2.2.comp measurable_id hψ

lemma brownianSample_indepFun_Y_W_dyadic (hS : BrownianSample P W Y μ) :
    IndepFun (fun ω i => Y i ω) (fun ω i j (p : ℕ × ℕ) => W i j (dyadicTime p) ω) P := by
  have hψ : Measurable (fun (w : ℕ → Fin d → ℝ≥0 → ℝ) (i : ℕ) (j : Fin d) (p : ℕ × ℕ) =>
      w i j (dyadicTime p)) :=
    measurable_pi_lambda _ fun i => measurable_pi_lambda _ fun j =>
      measurable_pi_lambda _ fun p =>
        (measurable_pi_apply (dyadicTime p)).comp
          ((measurable_pi_apply j).comp (measurable_pi_apply i))
  exact hS.2.2.2.2.2.comp measurable_id hψ

lemma brownianSample_indepFun_Y_W_eval (hS : BrownianSample P W Y μ) (i : ℕ) (t : ℝ≥0) :
    IndepFun (Y i) (fun ω j => W i j t ω) P := by
  have hψ : Measurable (fun (w : ℕ → Fin d → ℝ≥0 → ℝ) (j : Fin d) => w i j t) :=
    measurable_pi_lambda _ fun j =>
      (measurable_pi_apply t).comp ((measurable_pi_apply j).comp (measurable_pi_apply i))
  exact hS.2.2.2.2.2.comp (measurable_pi_apply i) hψ

lemma brownianSample_indepFun_Y_W_path_dyadic (hS : BrownianSample P W Y μ) (i : ℕ) :
    IndepFun (Y i) (fun ω (j : Fin d) (p : ℕ × ℕ) => W i j (dyadicTime p) ω) P :=
  (brownianSample_indepFun_Y_W_dyadic hS).comp (measurable_pi_apply i) (measurable_pi_apply i)

lemma brownianSample_iIndepFun_W_dyadic_paths (hS : BrownianSample P W Y μ) :
    iIndepFun (fun i : ℕ => fun ω (j : Fin d) (p : ℕ × ℕ) => W i j (dyadicTime p) ω) P := by
  have : IsProbabilityMeasure P := brownianSample_isProbabilityMeasure hS
  rw [iIndepFun_iff_map_fun_eq_infinitePi_map₀' (brownianSample_aemeasurable_W_dyadic_path hS)]
  have hcur : (MeasurableEquiv.curry ℕ (Fin d) (ℕ × ℕ → ℝ)) ∘
      (fun ω (ij : ℕ × Fin d) (p : ℕ × ℕ) => W ij.1 ij.2 (dyadicTime p) ω) =
      (fun ω (i : ℕ) (j : Fin d) (p : ℕ × ℕ) => W i j (dyadicTime p) ω) := rfl
  have hmeas_pair : AEMeasurable
      (fun ω (ij : ℕ × Fin d) (p : ℕ × ℕ) => W ij.1 ij.2 (dyadicTime p) ω) P :=
    aemeasurable_pi_lambda _ fun ij => brownianSample_aemeasurable_W_dyadic_coord hS ij.1 ij.2
  have _ : ∀ (i : ℕ) (j : Fin d),
      IsProbabilityMeasure (P.map (fun ω (p : ℕ × ℕ) => W i j (dyadicTime p) ω)) :=
    fun i j => Measure.isProbabilityMeasure_map (brownianSample_aemeasurable_W_dyadic_coord hS i j)
  have hmap_pair :
      P.map (fun ω (ij : ℕ × Fin d) (p : ℕ × ℕ) => W ij.1 ij.2 (dyadicTime p) ω) =
        Measure.infinitePi
          (fun ij : ℕ × Fin d => P.map (fun ω (p : ℕ × ℕ) => W ij.1 ij.2 (dyadicTime p) ω)) :=
    (brownianSample_iIndepFun_motion_dyadic hS).map_fun_eq_infinitePi_map₀'
      (fun ij => brownianSample_aemeasurable_W_dyadic_coord hS ij.1 ij.2)
  rw [← hcur, ← AEMeasurable.map_map_of_aemeasurable
      (MeasurableEquiv.curry ℕ (Fin d) (ℕ × ℕ → ℝ)).measurable.aemeasurable hmeas_pair,
    hmap_pair,
    Measure.infinitePi_map_curry (fun i j => P.map (fun ω (p : ℕ × ℕ) => W i j (dyadicTime p) ω))]
  congr 1
  funext i
  exact ((brownianSample_iIndepFun_coord_dyadic hS i).map_fun_eq_infinitePi_map₀'
    (fun j => brownianSample_aemeasurable_W_dyadic_coord hS i j)).symm

lemma brownianSample_iIndepFun_pathCode (hS : BrownianSample P W Y μ) :
    iIndepFun (pathCode W Y) P := by
  have : IsProbabilityMeasure P := brownianSample_isProbabilityMeasure hS
  rw [iIndepFun_iff_finset]
  intro s
  change iIndepFun (fun i : s => pathCode W Y i.1) P
  rw [iIndepFun_iff_map_fun_eq_pi_map (fun i : s => brownianSample_aemeasurable_pathCode hS i.1)]
  have _ : ∀ i : s, IsProbabilityMeasure (P.map (Y i)) :=
    fun i => Measure.isProbabilityMeasure_map (hS.2.2.2.1 i).1
  have _ : ∀ i : s,
      IsProbabilityMeasure (P.map (fun ω (j : Fin d) (p : ℕ × ℕ) => W i j (dyadicTime p) ω)) :=
    fun i => Measure.isProbabilityMeasure_map (brownianSample_aemeasurable_W_dyadic_path hS i)
  apply (MeasurableEquiv.arrowProdEquivProdArrow (Vec d) (Fin d → ℕ × ℕ → ℝ) s).map_measurableEquiv_injective
  have hcomp :
      ⇑(MeasurableEquiv.arrowProdEquivProdArrow (Vec d) (Fin d → ℕ × ℕ → ℝ) s) ∘
        (fun ω (i : s) => pathCode W Y i ω) =
      fun ω => (fun (i : s) => Y i ω,
        fun (i : s) (j : Fin d) (p : ℕ × ℕ) => W i j (dyadicTime p) ω) := rfl
  have hmeas_s : AEMeasurable (fun ω (i : s) => pathCode W Y i.1 ω) P :=
    aemeasurable_pi_lambda _ fun i : s => brownianSample_aemeasurable_pathCode hS i.1
  rw [AEMeasurable.map_map_of_aemeasurable
      (MeasurableEquiv.arrowProdEquivProdArrow (Vec d) (Fin d → ℕ × ℕ → ℝ) s).measurable.aemeasurable
      hmeas_s,
    hcomp]
  have hind_s : IndepFun (fun ω (i : s) => Y i.1 ω)
      (fun ω (i : s) (j : Fin d) (p : ℕ × ℕ) => W i.1 j (dyadicTime p) ω) P :=
    (brownianSample_indepFun_Y_W_dyadic hS).comp
      (Finset.measurable_restrict s) (Finset.measurable_restrict s)
  rw [hind_s.map_prod_eq_prod_map_map
      (aemeasurable_pi_lambda _ fun i : s => (hS.2.2.2.1 i.1).1)
      (aemeasurable_pi_lambda _ fun i : s => brownianSample_aemeasurable_W_dyadic_path hS i.1)]
  have hY_s : P.map (fun ω (i : s) => Y i.1 ω) = Measure.pi (fun i : s => P.map (Y i.1)) :=
    (hS.2.2.2.2.1.restrict s).map_fun_eq_pi_map (fun i : s => (hS.2.2.2.1 i.1).1)
  have hW_s : P.map (fun ω (i : s) (j : Fin d) (p : ℕ × ℕ) => W i.1 j (dyadicTime p) ω) =
      Measure.pi (fun i : s => P.map (fun ω (j : Fin d) (p : ℕ × ℕ) => W i.1 j (dyadicTime p) ω)) :=
    ((brownianSample_iIndepFun_W_dyadic_paths hS).restrict s).map_fun_eq_pi_map
      (fun i : s => brownianSample_aemeasurable_W_dyadic_path hS i.1)
  rw [hY_s, hW_s]
  have hpair : ∀ i : s, P.map (pathCode W Y i.1) =
      (P.map (Y i.1)).prod (P.map (fun ω (j : Fin d) (p : ℕ × ℕ) => W i.1 j (dyadicTime p) ω)) :=
    fun i => (brownianSample_indepFun_Y_W_path_dyadic hS i.1).map_prod_eq_prod_map_map
      (hS.2.2.2.1 i.1).1 (brownianSample_aemeasurable_W_dyadic_path hS i.1)
  simp_rw [hpair]
  exact (measurePreserving_arrowProdEquivProdArrow (Vec d) (Fin d → ℕ × ℕ → ℝ) s
    (fun i : s => P.map (Y i.1))
    (fun i : s => P.map (fun ω (j : Fin d) (p : ℕ × ℕ) => W i.1 j (dyadicTime p) ω))).map_eq.symm

lemma brownianSample_iIndepFun_singleOccupation (hS : BrownianSample P W Y μ) :
    iIndepFun (fun i ω => Measure.map (path W Y i ω) (volume.restrict (Set.Ici (0 : ℝ)))) P := by
  have h1 : iIndepFun (fun i => codeSingleOccupation ∘ pathCode W Y i) P :=
    (brownianSample_iIndepFun_pathCode hS).comp (fun _ => codeSingleOccupation)
      (fun _ => measurable_codeSingleOccupation)
  refine h1.congr fun i => ?_
  filter_upwards [brownianSample_ae_codeSingleOccupation_eq hS] with ω hω using hω i

/-! ### Section 5: Cross-sample law uniqueness and invariances -/

lemma isPreBrownianReal_map_dyadic_eq {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} {B₁ : ℝ≥0 → Ω₁ → ℝ} {B₂ : ℝ≥0 → Ω₂ → ℝ}
    (hB₁ : IsPreBrownianReal B₁ P₁) (hB₂ : IsPreBrownianReal B₂ P₂) :
    P₁.map (fun ω (p : ℕ × ℕ) => B₁ (dyadicTime p) ω) =
      P₂.map (fun ω (p : ℕ × ℕ) => B₂ (dyadicTime p) ω) := by
  have : IsProbabilityMeasure P₁ := hB₁.isGaussianProcess.isProbabilityMeasure
  have : IsProbabilityMeasure P₂ := hB₂.isGaussianProcess.isProbabilityMeasure
  have h1 : AEMeasurable (fun ω (p : ℕ × ℕ) => B₁ (dyadicTime p) ω) P₁ :=
    aemeasurable_pi_lambda _ fun p => hB₁.aemeasurable (dyadicTime p)
  have h2 : AEMeasurable (fun ω (p : ℕ × ℕ) => B₂ (dyadicTime p) ω) P₂ :=
    aemeasurable_pi_lambda _ fun p => hB₂.aemeasurable (dyadicTime p)
  have hfin : ∀ I : Finset (ℕ × ℕ),
      P₁.map (fun ω => I.restrict (fun p => B₁ (dyadicTime p) ω)) =
        P₂.map (fun ω => I.restrict (fun p => B₂ (dyadicTime p) ω)) := by
    intro I
    classical
    let J : Finset ℝ≥0 := I.image dyadicTime
    let φ : (J → ℝ) → (I → ℝ) :=
      fun x p => x ⟨dyadicTime p.1, Finset.mem_image_of_mem dyadicTime p.2⟩
    have hφ : Measurable φ := measurable_pi_lambda _ fun p => measurable_pi_apply _
    have hcomp₁ : (fun ω => I.restrict (fun p => B₁ (dyadicTime p) ω)) =
        φ ∘ (fun ω => J.restrict (B₁ · ω)) := rfl
    have hcomp₂ : (fun ω => I.restrict (fun p => B₂ (dyadicTime p) ω)) =
        φ ∘ (fun ω => J.restrict (B₂ · ω)) := rfl
    rw [hcomp₁, hcomp₂,
      ← AEMeasurable.map_map_of_aemeasurable hφ.aemeasurable (hB₁.hasLaw J).aemeasurable,
      ← AEMeasurable.map_map_of_aemeasurable hφ.aemeasurable (hB₂.hasLaw J).aemeasurable,
      (hB₁.hasLaw J).map_eq, (hB₂.hasLaw J).map_eq]
  have hp1 := isProjectiveLimit_map h1
  have hp2 := isProjectiveLimit_map h2
  simp_rw [hfin] at hp1
  have _ : ∀ I : Finset (ℕ × ℕ),
      IsProbabilityMeasure (P₂.map (fun ω => I.restrict (fun p => B₂ (dyadicTime p) ω))) :=
    fun I => Measure.isProbabilityMeasure_map ((Finset.measurable_restrict I).comp_aemeasurable h2)
  exact hp1.unique hp2

lemma brownianSample_map_sampleCode_eq {Ω₁ Ω₂ : Type} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} {W₁ : Motion d Ω₁} {W₂ : Motion d Ω₂}
    {Y₁ : ℕ → Ω₁ → Vec d} {Y₂ : ℕ → Ω₂ → Vec d}
    (hS₁ : BrownianSample P₁ W₁ Y₁ μ) (hS₂ : BrownianSample P₂ W₂ Y₂ μ) :
    P₁.map (sampleCode W₁ Y₁) = P₂.map (sampleCode W₂ Y₂) := by
  have : IsProbabilityMeasure P₁ := brownianSample_isProbabilityMeasure hS₁
  have : IsProbabilityMeasure P₂ := brownianSample_isProbabilityMeasure hS₂
  unfold sampleCode
  rw [(brownianSample_indepFun_Y_W_dyadic hS₁).map_prod_eq_prod_map_map
      (brownianSample_aemeasurable_Y_all hS₁) (brownianSample_aemeasurable_W_dyadic_all hS₁),
    (brownianSample_indepFun_Y_W_dyadic hS₂).map_prod_eq_prod_map_map
      (brownianSample_aemeasurable_Y_all hS₂) (brownianSample_aemeasurable_W_dyadic_all hS₂)]
  congr 1
  · rw [hS₁.2.2.2.2.1.map_fun_eq_infinitePi_map₀' (fun i => (hS₁.2.2.2.1 i).1),
      hS₂.2.2.2.2.1.map_fun_eq_infinitePi_map₀' (fun i => (hS₂.2.2.2.1 i).1)]
    congr 1
    funext i
    rw [(hS₁.2.2.2.1 i).2, (hS₂.2.2.2.1 i).2]
  · rw [(brownianSample_iIndepFun_W_dyadic_paths hS₁).map_fun_eq_infinitePi_map₀'
        (brownianSample_aemeasurable_W_dyadic_path hS₁),
      (brownianSample_iIndepFun_W_dyadic_paths hS₂).map_fun_eq_infinitePi_map₀'
        (brownianSample_aemeasurable_W_dyadic_path hS₂)]
    congr 1
    funext i
    rw [(brownianSample_iIndepFun_coord_dyadic hS₁ i).map_fun_eq_infinitePi_map₀'
        (fun j => brownianSample_aemeasurable_W_dyadic_coord hS₁ i j),
      (brownianSample_iIndepFun_coord_dyadic hS₂ i).map_fun_eq_infinitePi_map₀'
        (fun j => brownianSample_aemeasurable_W_dyadic_coord hS₂ i j)]
    congr 1
    funext j
    exact isPreBrownianReal_map_dyadic_eq
      (hS₁.1 i j).toIsPreBrownianReal (hS₂.1 i j).toIsPreBrownianReal

lemma brownianSample_map_ballOccupation_eq {Ω₁ Ω₂ : Type}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} {W₁ : Motion d Ω₁} {W₂ : Motion d Ω₂}
    {Y₁ : ℕ → Ω₁ → Vec d} {Y₂ : ℕ → Ω₂ → Vec d}
    (hS₁ : BrownianSample P₁ W₁ Y₁ μ) (hS₂ : BrownianSample P₂ W₂ Y₂ μ) (n : ℕ) :
    P₁.map (ballOccupation W₁ Y₁ n) = P₂.map (ballOccupation W₂ Y₂ n) := by
  have h1 : P₁.map (ballOccupation W₁ Y₁ n) =
      (P₁.map (sampleCode W₁ Y₁)).map (codeBallOccupation n) := by
    rw [AEMeasurable.map_map_of_aemeasurable (measurable_codeBallOccupation n).aemeasurable
      (brownianSample_aemeasurable_sampleCode hS₁)]
    refine Measure.map_congr ?_
    filter_upwards [brownianSample_ae_codeBallOccupation_eq hS₁] with ω hω using (hω n).symm
  have h2 : P₂.map (ballOccupation W₂ Y₂ n) =
      (P₂.map (sampleCode W₂ Y₂)).map (codeBallOccupation n) := by
    rw [AEMeasurable.map_map_of_aemeasurable (measurable_codeBallOccupation n).aemeasurable
      (brownianSample_aemeasurable_sampleCode hS₂)]
    refine Measure.map_congr ?_
    filter_upwards [brownianSample_ae_codeBallOccupation_eq hS₂] with ω hω using (hω n).symm
  rw [h1, h2, brownianSample_map_sampleCode_eq hS₁ hS₂]

lemma brownianSample_map_torusOccupation_eq {Ω₁ Ω₂ : Type}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} {W₁ : Motion d Ω₁} {W₂ : Motion d Ω₂}
    {Y₁ : ℕ → Ω₁ → Vec d} {Y₂ : ℕ → Ω₂ → Vec d}
    (hS₁ : BrownianSample P₁ W₁ Y₁ μ) (hS₂ : BrownianSample P₂ W₂ Y₂ μ) (T : ℝ) :
    P₁.map (torusOccupation W₁ Y₁ T) = P₂.map (torusOccupation W₂ Y₂ T) := by
  have h1 : P₁.map (torusOccupation W₁ Y₁ T) =
      (P₁.map (sampleCode W₁ Y₁)).map (codeTorusOccupation T) := by
    rw [AEMeasurable.map_map_of_aemeasurable (measurable_codeTorusOccupation T).aemeasurable
      (brownianSample_aemeasurable_sampleCode hS₁)]
    refine Measure.map_congr ?_
    filter_upwards [brownianSample_ae_codeTorusOccupation_eq hS₁] with ω hω using (hω T).symm
  have h2 : P₂.map (torusOccupation W₂ Y₂ T) =
      (P₂.map (sampleCode W₂ Y₂)).map (codeTorusOccupation T) := by
    rw [AEMeasurable.map_map_of_aemeasurable (measurable_codeTorusOccupation T).aemeasurable
      (brownianSample_aemeasurable_sampleCode hS₂)]
    refine Measure.map_congr ?_
    filter_upwards [brownianSample_ae_codeTorusOccupation_eq hS₂] with ω hω using (hω T).symm
  rw [h1, h2, brownianSample_map_sampleCode_eq hS₁ hS₂]

lemma brownianSample_integral_ballOccupation_eq {Ω₁ Ω₂ : Type}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} {W₁ : Motion d Ω₁} {W₂ : Motion d Ω₂}
    {Y₁ : ℕ → Ω₁ → Vec d} {Y₂ : ℕ → Ω₂ → Vec d}
    (hS₁ : BrownianSample P₁ W₁ Y₁ μ) (hS₂ : BrownianSample P₂ W₂ Y₂ μ)
    (n : ℕ) {F : Measure (Vec d) → ℝ}
    (hF : AEStronglyMeasurable F (P₁.map (ballOccupation W₁ Y₁ n))) :
    ∫ ω, F (ballOccupation W₁ Y₁ n ω) ∂P₁ = ∫ ω, F (ballOccupation W₂ Y₂ n ω) ∂P₂ := by
  have hmap := brownianSample_map_ballOccupation_eq hS₁ hS₂ n
  rw [← integral_map (brownianSample_aemeasurable_ballOccupation hS₁ n) hF, hmap,
    integral_map (brownianSample_aemeasurable_ballOccupation hS₂ n) (hmap ▸ hF)]

lemma brownianSample_integral_torusOccupation_eq {Ω₁ Ω₂ : Type}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} {W₁ : Motion d Ω₁} {W₂ : Motion d Ω₂}
    {Y₁ : ℕ → Ω₁ → Vec d} {Y₂ : ℕ → Ω₂ → Vec d}
    (hS₁ : BrownianSample P₁ W₁ Y₁ μ) (hS₂ : BrownianSample P₂ W₂ Y₂ μ)
    (T : ℝ) {F : Measure (Vec d) → ℝ}
    (hF : AEStronglyMeasurable F (P₁.map (torusOccupation W₁ Y₁ T))) :
    ∫ ω, F (torusOccupation W₁ Y₁ T ω) ∂P₁ = ∫ ω, F (torusOccupation W₂ Y₂ T ω) ∂P₂ := by
  have hmap := brownianSample_map_torusOccupation_eq hS₁ hS₂ T
  rw [← integral_map (brownianSample_aemeasurable_torusOccupation hS₁ T) hF, hmap,
    integral_map (brownianSample_aemeasurable_torusOccupation hS₂ T) (hmap ▸ hF)]

/-- Negating the Brownian motion preserves `BrownianSample`. -/
lemma brownianSample_neg (hS : BrownianSample P W Y μ) :
    BrownianSample P (fun i j t ω => -W i j t ω) Y μ := by
  refine ⟨fun i j => (hS.1 i j).neg, ?_, ?_, hS.2.2.2.1, hS.2.2.2.2.1, ?_⟩
  · intro i j
    filter_upwards [hS.2.1 i j] with ω hω using hω.neg
  · exact hS.2.2.1.comp (fun _ f t => -f t)
      (fun _ => measurable_pi_lambda _ fun t => (measurable_pi_apply t).neg)
  · have hψ : Measurable (fun (w : ℕ → Fin d → ℝ≥0 → ℝ) (i : ℕ) (j : Fin d) (t : ℝ≥0) =>
        -w i j t) :=
      measurable_pi_lambda _ fun i => measurable_pi_lambda _ fun j =>
        measurable_pi_lambda _ fun t =>
          measurable_neg.comp
            ((measurable_pi_apply t).comp
              ((measurable_pi_apply j).comp (measurable_pi_apply i)))
    exact hS.2.2.2.2.2.comp measurable_id hψ

/-- Brownian scaling `t ↦ (√c)⁻¹ * W (c * t)` preserves `BrownianSample`. -/
lemma brownianSample_smul (hS : BrownianSample P W Y μ) {c : ℝ≥0} (hc : c ≠ 0) :
    BrownianSample P (fun i j t ω => (Real.sqrt (c : ℝ))⁻¹ * W i j (c * t) ω) Y μ := by
  refine ⟨fun i j => (hS.1 i j).smul hc, ?_, ?_, hS.2.2.2.1, hS.2.2.2.2.1, ?_⟩
  · intro i j
    filter_upwards [hS.2.1 i j] with ω hω
    exact continuous_const.mul (hω.comp (continuous_const.mul continuous_id))
  · exact hS.2.2.1.comp (fun _ f t => (Real.sqrt (c : ℝ))⁻¹ * f (c * t))
      (fun _ => measurable_pi_lambda _ fun t => measurable_const.mul (measurable_pi_apply (c * t)))
  · have hψ : Measurable (fun (w : ℕ → Fin d → ℝ≥0 → ℝ) (i : ℕ) (j : Fin d) (t : ℝ≥0) =>
        (Real.sqrt (c : ℝ))⁻¹ * w i j (c * t)) :=
      measurable_pi_lambda _ fun i => measurable_pi_lambda _ fun j =>
        measurable_pi_lambda _ fun t =>
          measurable_const.mul
            ((measurable_pi_apply (c * t)).comp
              ((measurable_pi_apply j).comp (measurable_pi_apply i)))
    exact hS.2.2.2.2.2.comp measurable_id hψ

/-- Pushing the initial points through a measurable map preserves `BrownianSample`. -/
lemma brownianSample_map_initial (hS : BrownianSample P W Y μ)
    {φ : Vec d → Vec d} (hφ : Measurable φ) :
    BrownianSample P W (fun i => φ ∘ Y i) (μ.map φ) := by
  refine ⟨hS.1, hS.2.1, hS.2.2.1, ?_, ?_, ?_⟩
  · intro i
    refine ⟨hφ.comp_aemeasurable (hS.2.2.2.1 i).1, ?_⟩
    rw [← AEMeasurable.map_map_of_aemeasurable hφ.aemeasurable (hS.2.2.2.1 i).1,
      (hS.2.2.2.1 i).2]
  · exact hS.2.2.2.2.1.comp (fun _ => φ) (fun _ => hφ)
  · have hΦ : Measurable (fun (y : ℕ → Vec d) (i : ℕ) => φ (y i)) :=
      measurable_pi_lambda _ fun i => hφ.comp (measurable_pi_apply i)
    exact hS.2.2.2.2.2.comp hΦ measurable_id

end SampleProperties

end

end SharpTorus
