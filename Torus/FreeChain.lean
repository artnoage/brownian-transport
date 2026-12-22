module

public import Torus.BallFirstMoment
public import Torus.HeatKernel
public import Torus.Compat

@[expose] public section

/-! Nonnegative Green chains for fixed local tests. The index of freeChain
counts the gaps, so freeChain V k is the coefficient J_(k+1)(V). -/

namespace SharpTorus
open MeasureTheory ProbabilityTheory Filter OMA.S_arxiv_2307_10325
open scoped ENNReal NNReal Topology
noncomputable section

variable {d : ℕ} {V F G : Vec d → ℝ≥0∞} {A : Set (Vec d)}

def greenOp (F : Vec d → ℝ≥0∞) (x : Vec d) :=
  ∫⁻ t : ℝ in Set.Ici 0, heatOp t.toNNReal F x

def chainTail (V : Vec d → ℝ≥0∞) : ℕ → Vec d → ℝ≥0∞
  | 0 => fun _ ↦ 1
  | k+1 => greenOp (fun y ↦ V y * chainTail V k y)

def freeChain (V : Vec d → ℝ≥0∞) (k : ℕ) :=
  ∫⁻ x, V x * chainTail V k x

theorem measurable_greenOp (hf : Measurable F) : Measurable (greenOp F) :=
  (measurable_heatOp_uncurry hf).lintegral_prod_left'

theorem measurable_chainTail (hv : Measurable V) (k : ℕ) : Measurable (chainTail V k) := by
  induction k with
  | zero => exact measurable_const
  | succ k ih => exact measurable_greenOp (hv.mul ih)

theorem greenOp_mono (h : ∀ x, F x ≤ G x) (x : Vec d) : greenOp F x ≤ greenOp G x :=
  lintegral_mono fun _ ↦ lintegral_mono fun _ ↦ h _

theorem greenOp_mul (hf : Measurable F) (b : ℝ≥0∞) (x : Vec d) :
    greenOp (fun y ↦ b * F y) x = b * greenOp F x := by
  have he (t : ℝ) : heatOp t.toNNReal (fun y ↦ b * F y) x = b * heatOp t.toNNReal F x :=
    lintegral_const_mul b (hf.comp (measurable_const.add measurable_id))
  unfold greenOp
  simp_rw [he]
  exact lintegral_const_mul b ((measurable_heatOp_uncurry hf).comp measurable_prodMk_right)

theorem greenOp_translate (F : Vec d → ℝ≥0∞) (a x : Vec d) :
    greenOp (fun y ↦ F (a + y)) x = greenOp F (a+x) := by
  simp only [greenOp,heatOp,add_assoc]

theorem chainTail_translate (V : Vec d → ℝ≥0∞) (a : Vec d) (k : ℕ) (x : Vec d) :
    chainTail (fun y ↦ V (a + y)) k x = chainTail V k (a+x) := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    simp_rw [chainTail, ih]
    exact greenOp_translate (fun y ↦ V y * chainTail V k y) a x

theorem freeChain_translate (V : Vec d → ℝ≥0∞) (a : Vec d) (k : ℕ) :
    freeChain (fun y ↦ V (a+y)) k = freeChain V k := by
  simp only [freeChain,chainTail_translate]
  exact lintegral_add_left_eq_self (μ := (volume : Measure (Vec d)))
    (fun x ↦ V x * chainTail V k x) a

theorem chainTail_bound (hv : Measurable V) {K : ℝ≥0∞} (hK : ∀ x, greenOp V x ≤ K)
    (k : ℕ) (x : Vec d) : chainTail V k x ≤ K^k := by
  induction k generalizing x with
  | zero => simp [chainTail]
  | succ k ih =>
    rw [chainTail, pow_succ]
    calc
      _ ≤ greenOp (fun y ↦ K^k * V y) x :=
        greenOp_mono (fun y ↦ by rw [mul_comm (V y)]; exact mul_le_mul_left (ih y) _) _
      _ = K^k * greenOp V x := greenOp_mul hv _ _
      _ ≤ _ := mul_le_mul_right (hK x) _

theorem freeChain_bound (hv : Measurable V) {K : ℝ≥0∞} (hK : ∀ x, greenOp V x ≤ K)
    (k : ℕ) : freeChain V k ≤ (∫⁻ x, V x) * K^k := by
  unfold freeChain
  rw [← lintegral_mul_const _ hv]
  exact lintegral_mono fun x ↦ mul_le_mul_right (chainTail_bound hv hK k x) _

theorem freeChain_geometric (hd : 3 ≤ d) (hv : Measurable V)
    (hA : MeasurableSet A) (ha : volume A ≠ ∞)
    {b : ℝ≥0∞} (hb : b ≠ ∞) (hV : ∀ x, V x ≤ b * A.indicator 1 x) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ k, freeChain V k ≤ C^(k+1) := by
  let a := (volume A).toReal
  let B := ENNReal.ofReal
    ((1 + 2 * (a * (2 * Real.pi) ^ (-(d : ℝ) / 2)) / ((d : ℝ) - 2)) * (1 : ℝ) ^ 2)
  have he : ∀ x, greenOp V x ≤ b * B := by
    intro x
    have hh := lintegral_heatOp_indicator_le (d := d) hd hA (C := a)
      ENNReal.toReal_nonneg (r := 1) zero_lt_one (by simp [a, ENNReal.ofReal_toReal ha]) x
    exact (greenOp_mono hV x).trans ((greenOp_mul (measurable_const.indicator hA) b x).le.trans
      (mul_le_mul_right hh b))
  have hl : (∫⁻ x, V x) ≤ b * volume A := by
    refine (lintegral_mono hV).trans_eq ?_
    rw [lintegral_const_mul' _ _ hb, lintegral_indicator_one hA]
  let C := max (b * volume A) (b * B)
  refine ⟨C, (max_lt (ENNReal.mul_lt_top hb.lt_top ha.lt_top)
    (ENNReal.mul_lt_top hb.lt_top ENNReal.ofReal_lt_top)).ne, fun k ↦ ?_⟩
  rw [pow_succ']
  exact (freeChain_bound hv (K := C) (fun x ↦ (he x).trans (le_max_right _ _)) k).trans
    (mul_le_mul_left (hl.trans (le_max_left _ _)) _)

end
end SharpTorus
