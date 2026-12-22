module

public import Torus.ChainEntrance
public import Torus.Caught
public import Torus.TailPower
public import Torus.Compat

@[expose] public section

/-! A class of weights closed under appending one observation. Starting
with weight one, the finite dimensional Markov formula then suffices for
moments of any finite order. There is no conditional path law hypothesis. -/

namespace SharpTorus
open MeasureTheory ProbabilityTheory Filter OMA.S_arxiv_2307_10325
open scoped ENNReal NNReal
noncomputable section

variable {d : ℕ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  {W : Motion d Ω} {Y : ℕ → Ω → Vec d} {μ : Measure (Vec d)}
  {X : ℝ → Ω → Vec d} {a s : ℝ≥0} {A : Ω → ℝ≥0∞} {V : Vec d → ℝ≥0∞}

def OrderedFuture (P : Measure Ω) (X : ℝ → Ω → Vec d) (a : ℝ≥0) (A : Ω → ℝ≥0∞) :=
  ∀ (k : ℕ) (t : Fin k → ℝ≥0) (F : Fin k → Vec d → ℝ≥0∞), Monotone t →
    (∀ i, a ≤ t i) → (∀ i, Measurable (F i)) →
    (∫⁻ ω, A ω * ∏ i : Fin k, F i (X (t i) ω) ∂P) =
    ∫⁻ ω, A ω * orderedChain k a t F (X a ω) ∂P

theorem OrderedFuture.one (h : OrderedFuture P X a A) (hs : a ≤ s) (hv : Measurable V) :
    (∫⁻ ω, A ω * V (X s ω) ∂P) = ∫⁻ ω, A ω * heatOp (s-a) V (X a ω) ∂P := by
  have H := h 1 (fun _ ↦ s) (fun _ ↦ V) monotone_const (fun _ ↦ hs) (fun _ ↦ hv)
  simpa [orderedChain] using H

theorem OrderedFuture.observe (h : OrderedFuture P X a A) (hs : a ≤ s) (hv : Measurable V) :
    OrderedFuture P X s (fun ω ↦ A ω * V (X s ω)) := by
  intro k t F ht hst hF
  let u : Fin (k+1) → ℝ≥0 := Fin.cons s t
  let G : Fin (k+1) → Vec d → ℝ≥0∞ := Fin.cons V F
  have hu : Monotone u := by
    intro i j
    refine Fin.cases ?_ (fun i ↦ ?_) i
    · refine Fin.cases ?_ (fun j ↦ ?_) j
      · intro _; exact le_rfl
      · intro _; simpa [u] using hst j
    · refine Fin.cases ?_ (fun j ↦ ?_) j
      · intro hij
        exact (not_le_of_gt (Fin.succ_pos i) hij).elim
      · intro hij
        simpa [u] using ht (Fin.succ_le_succ_iff.mp hij)
  have h₀ : ∀ i, a ≤ u i := fun i ↦ Fin.cases (by simpa [u] using hs)
    (fun j ↦ by simpa [u] using hs.trans (hst j)) i
  have hG : ∀ i, Measurable (G i) := fun i ↦ Fin.cases (by simpa [G] using hv)
    (fun j ↦ by simpa [G] using hF j) i
  have H := h (k+1) u G hu h₀ hG
  have H' := h.one hs (V := fun x ↦ V x * orderedChain k s t F x)
    (hv.mul (measurable_orderedChain k s t F hF))
  simp only [u,G,Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ,orderedChain] at H
  simp only [mul_assoc]
  exact H.trans H'.symm

def jointPath (hS : BrownianSample P W Y μ) (i : ℕ) (t : ℝ) (ω : Ω) :=
  path (dyadicMotionVersion hS) (dyadicInitialVersion hS) i ω t

theorem measurable_jointPath (hS : BrownianSample P W Y μ) (i : ℕ) :
    Measurable (Function.uncurry (jointPath hS i)) := measurable_path_dyadicVersion hS i

theorem jointPath_initial (hS : BrownianSample P W Y μ) (i : ℕ)
    (hv : Measurable V) :
    (∫⁻ ω, V (jointPath hS i 0 ω) ∂P) = ∫⁻ x, V x ∂μ := by
  rw [← show (∫⁻ ω, V (path W Y i ω 0) ∂P) = ∫⁻ x, V x ∂μ by
    rw [lintegral_path_eval hS i 0 hv]
    simp only [Real.toNNReal_zero,heatOp_zero hv]]
  refine lintegral_congr_ae ?_
  filter_upwards [path_version_eq hS i] with ω hw
  rw [jointPath,hw]

theorem jointPath_ordered (hS : BrownianSample P W Y μ) (i : ℕ) :
    OrderedFuture P (jointPath hS i) 0 (fun _ ↦ 1) := by
  intro k t F ht _ hF
  simp only [one_mul, NNReal.coe_zero]
  rw [jointPath_initial hS i (measurable_orderedChain k 0 t F hF), ← ordered_k_time_formula hS i ht hF]
  refine lintegral_congr_ae ?_
  filter_upwards [path_version_eq hS i] with ω hw
  simp only [jointPath,hw]

end
end SharpTorus
