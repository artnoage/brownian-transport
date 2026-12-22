module

public import Torus.ChainMix
public import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
public import Torus.BallWindowLaw
public import Mathlib.Algebra.BigOperators.Fin
public import Torus.Compat

@[expose] public section

/-! The limiting moments of two separated observations agree with those
of independent copies, provided their Green coefficients are additive. -/

namespace SharpTorus
open MeasureTheory ProbabilityTheory Filter OMA.S_arxiv_2307_10325
open scoped ENNReal Topology
noncomputable section

variable {d m n : ℕ} {V W : Vec d → ℝ≥0∞}
  {F : Fin m → Vec d → ℝ≥0∞} {G : Fin n → Vec d → ℝ≥0∞}
  {Q : ProbabilityMeasure (Fin m → ℝ)} {S : ProbabilityMeasure (Fin n → ℝ)}

theorem BoundedTest.geometric (h : BoundedTest V) (hd : 3 ≤ d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ j, realChain V j ≤ C^(j+1) := by
  obtain ⟨hm,A,b,hA,ha,hb,hV⟩ := h
  obtain ⟨C,hC,h⟩ := freeChain_geometric hd hm hA ha hb hV
  refine ⟨C.toReal, ENNReal.toReal_nonneg, fun j ↦ ?_⟩
  simpa only [realChain, ENNReal.toReal_pow] using
    ENNReal.toReal_mono (ENNReal.pow_ne_top hC) (h j)

theorem BoundedTest.pair_factorial (h : BoundedTest V) (h' : BoundedTest W) (hd : 3 ≤ d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k, chainMoment (realChain V + realChain W) k ≤ (k.factorial : ℝ)*C^k := by
  obtain ⟨A,hA,hv⟩ := h.geometric hd
  obtain ⟨B,hB,hw⟩ := h'.geometric hd
  let D := A+B
  have hd' : 0 ≤ D := add_nonneg hA hB
  refine ⟨4*(2*D), by positivity, chainMoment_le
    (fun _ ↦ add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
    (by positivity) (fun j ↦ ?_)⟩
  have hv' := (hv j).trans (pow_le_pow_left₀ hA (le_add_of_nonneg_right hB) _)
  have hw' := (hw j).trans (pow_le_pow_left₀ hB (le_add_of_nonneg_left hA) _)
  rw [Pi.add_apply, mul_pow]
  refine (add_le_add hv' hw').trans ?_
  rw [← two_mul]
  exact mul_le_mul_of_nonneg_right (le_self_pow₀ (by norm_num) (by omega)) (by positivity)

def appendVectors (x : (Fin m → ℝ) × (Fin n → ℝ)) : Fin (m+n) → ℝ :=
  Fin.append x.1 x.2

theorem continuous_appendVectors : Continuous (appendVectors (m := m) (n := n)) := by
  refine continuous_pi fun i ↦ ?_
  refine Fin.addCases (motive := fun i ↦ Continuous (fun x ↦ appendVectors (m := m) (n := n) x i))
    (fun j ↦ ?_) (fun j ↦ ?_) i
  · simp only [appendVectors,Fin.append_left]
    exact (continuous_apply _).comp continuous_fst
  · simp only [appendVectors,Fin.append_right]
    exact (continuous_apply _).comp continuous_snd

theorem natLinComb_append (c : Fin (m+n) → ℕ) (x : (Fin m → ℝ) × (Fin n → ℝ)) :
    natLinComb c (appendVectors x) = natLinComb (c ∘ Fin.castAdd n) x.1 +
      natLinComb (c ∘ Fin.natAdd m) x.2 := by
  simp only [natLinComb,Fin.sum_univ_add,appendVectors,Fin.append_left,Fin.append_right,
    Function.comp_apply]

def appendLaw (Q : ProbabilityMeasure (Fin m → ℝ)) (S : ProbabilityMeasure (Fin n → ℝ)) :=
  (Q.prod S).map appendVectors

def pairChains (F : Fin m → Vec d → ℝ≥0∞) (G : Fin n → Vec d → ℝ≥0∞) (c : Fin (m+n) → ℕ) :=
  realChain (testSum F (c ∘ Fin.castAdd n)) + realChain (testSum G (c ∘ Fin.natAdd m))

theorem appendLaw_moment (hQ : IsWindowLimit F Q) (hS : IsWindowLimit G S)
    (c : Fin (m+n) → ℕ) (k : ℕ) :
    Integrable (fun x ↦ natLinComb c x ^ k) (appendLaw Q S : Measure (Fin (m+n) → ℝ)) ∧
      (∫ x, natLinComb c x ^ k ∂(appendLaw Q S : Measure (Fin (m+n) → ℝ))) =
        chainMoment (pairChains F G c) k := by
  let A := natLinComb (c ∘ Fin.castAdd n)
  let B := natLinComb (c ∘ Fin.natAdd m)
  let T (i : ℕ) (x : (Fin m → ℝ) × (Fin n → ℝ)) := A x.1 ^ i * B x.2 ^ (k-i) * (k.choose i : ℝ)
  let μ := (Q : Measure (Fin m → ℝ)).prod (S : Measure (Fin n → ℝ))
  have hi (i : ℕ) (_ : i ∈ Finset.range (k+1)) : Integrable (T i) μ :=
    (((hQ.2 (c ∘ Fin.castAdd n) i).1).mul_prod ((hS.2 (c ∘ Fin.natAdd m) (k-i)).1)).mul_const _
  have he (x : (Fin m → ℝ) × (Fin n → ℝ)) :
      natLinComb c (appendVectors x) ^ k = ∑ i ∈ Finset.range (k+1), T i x := by
    rw [natLinComb_append,add_pow]
  have hm : AEStronglyMeasurable (fun x ↦ natLinComb c x ^ k) (μ.map appendVectors) :=
    ((continuous_natLinComb c).pow k).aestronglyMeasurable
  have ht := (continuous_appendVectors (m := m) (n := n)).measurable.aemeasurable (μ := μ)
  change Integrable _ (μ.map appendVectors) ∧ (∫ x, natLinComb c x ^ k ∂μ.map appendVectors) = _
  rw [integrable_map_measure hm ht,integral_map ht hm]
  simp only [Function.comp_def,he]
  refine ⟨integrable_finsetSum _ hi,?_⟩
  rw [integral_finsetSum _ hi,pairChains,chainMoment_add]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  unfold T A B μ
  rw [integral_mul_const, integral_prod_mul (f := fun x ↦ natLinComb (c ∘ Fin.castAdd n) x ^ i)
    (g := fun y ↦ natLinComb (c ∘ Fin.natAdd m) y ^ (k-i)),
    (hQ.2 _ i).2, (hS.2 _ (k-i)).2]
  unfold windowMoment
  ring

end
end SharpTorus
