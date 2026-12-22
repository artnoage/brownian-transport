module

public import Torus.FreeChain
public import Torus.Compat

@[expose] public section

/-! A power rule for tails of nonnegative measurable functions, with
no finiteness hypothesis. Only the two-time diagonal has to be removed. -/

namespace SharpTorus
open MeasureTheory Filter
open scoped ENNReal
noncomputable section

def tailIntegral (f : ℝ → ℝ≥0∞) (a : ℝ) :=
  ∫⁻ t in Set.Ici a, f t

theorem measurable_moving_tail {Ω : Type} [MeasurableSpace Ω] {f : ℝ × Ω → ℝ≥0∞}
    (hf : Measurable f) :
    Measurable (fun u : ℝ × Ω ↦ tailIntegral (fun t ↦ f (t,u.2)) u.1) := by
  let A := {w : (ℝ × Ω) × ℝ | w.1.1 ≤ w.2}
  have ha : MeasurableSet A := measurableSet_le (measurable_fst.comp measurable_fst) measurable_snd
  let g (w : (ℝ × Ω) × ℝ) := f (w.2, w.1.2)
  have hg : Measurable g :=
    hf.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst))
  have he (u : ℝ × Ω) : tailIntegral (fun t ↦ f (t,u.2)) u.1 =
      ∫⁻ t, A.indicator g (u,t) := by
    rw [tailIntegral, ← lintegral_indicator measurableSet_Ici]
    refine lintegral_congr fun t ↦ ?_
    by_cases h : u.1 ≤ t <;> simp [A,g,h]
  simp_rw [he]
  exact (hg.indicator ha).lintegral_prod_right'

variable {f g : ℝ → ℝ≥0∞}

theorem measurable_tailIntegral (hf : Measurable f) : Measurable (tailIntegral f) := by
  have hh := measurable_moving_tail (Ω := ℝ) (f := fun u ↦ f u.1) (hf.comp measurable_fst)
  exact hh.comp (measurable_id.prodMk (measurable_const (a := (0 : ℝ))))

theorem tail_product (hf : Measurable f) (hg : Measurable g) (a : ℝ) :
    tailIntegral f a * tailIntegral g a =
    tailIntegral (fun t ↦ f t * tailIntegral g t) a +
    tailIntegral (fun t ↦ g t * tailIntegral f t) a := by
  let A := {u : ℝ × ℝ | u.1 ≤ u.2}
  let G := fun u : ℝ × ℝ ↦ f u.1 * g u.2
  let μ : Measure ℝ := volume.restrict (Set.Ici a)
  have hA : MeasurableSet A := measurableSet_le measurable_fst measurable_snd
  have hG : Measurable G := (hf.comp measurable_fst).mul (hg.comp measurable_snd)
  have he : tailIntegral f a * tailIntegral g a = ∫⁻ u, G u ∂μ.prod μ :=
    (lintegral_prod_mul (μ := μ) (ν := μ) hf.aemeasurable hg.aemeasurable).symm
  rw [he, ← lintegral_add_compl _ hA]
  congr 1
  · rw [← lintegral_indicator hA, lintegral_prod _ (hG.indicator hA).aemeasurable]
    refine setLIntegral_congr_fun measurableSet_Ici fun s hs ↦ ?_
    have h : (fun t ↦ A.indicator G (s,t)) = (Set.Ici s).indicator (fun t ↦ f s * g t) := by
      funext t
      by_cases h : s ≤ t <;> simp [A,G,h]
    rw [h, lintegral_indicator measurableSet_Ici, Measure.restrict_restrict_of_subset
      (Set.Ici_subset_Ici.mpr hs), lintegral_const_mul _ hg]
    rfl
  · rw [← lintegral_indicator hA.compl, lintegral_prod_symm _ (hG.indicator hA.compl).aemeasurable]
    refine setLIntegral_congr_fun measurableSet_Ici fun s hs ↦ ?_
    have h : (fun t ↦ Aᶜ.indicator G (t,s)) = (Set.Ioi s).indicator (fun t ↦ g s * f t) := by
      funext t
      by_cases h : s < t
      · simp [A,G,h,h.not_ge,mul_comm]
      · simp [A,G,h,le_of_not_gt h]
    rw [h, lintegral_indicator measurableSet_Ioi, Measure.restrict_restrict_of_subset
      (Set.Ioi_subset_Ici_self.trans (Set.Ici_subset_Ici.mpr hs)),
      Measure.restrict_congr_set Ioi_ae_eq_Ici, lintegral_const_mul _ hf]
    rfl

theorem tail_power (hf : Measurable f) (a : ℝ) (k : ℕ) :
    (tailIntegral f a)^(k+1) =
      ((k+1 : ℕ) : ℝ≥0∞) * tailIntegral (fun t ↦ f t * (tailIntegral f t)^k) a := by
  induction k generalizing a with
  | zero => simp [tailIntegral]
  | succ k ih =>
    let g (t : ℝ) := f t * (tailIntegral f t)^k
    have hg : Measurable g := hf.mul ((measurable_tailIntegral hf).pow_const _)
    let D (t : ℝ) := f t * (tailIntegral f t)^(k+1)
    have h1 : (fun t ↦ g t * tailIntegral f t) = D := by
      funext t
      simp only [g,D,pow_succ,mul_assoc]
    have h2 : ((k+1 : ℕ) : ℝ≥0∞) * tailIntegral (fun t ↦ f t * tailIntegral g t) a =
        tailIntegral D a := by
      change _ * (∫⁻ t in Set.Ici a, f t * tailIntegral g t) = ∫⁻ t in Set.Ici a, D t
      rw [← lintegral_const_mul' _ _ (by simp)]
      refine lintegral_congr fun t ↦ ?_
      dsimp only [D]
      rw [ih t]
      unfold g
      ac_rfl
    rw [pow_succ', ih a, mul_left_comm, tail_product hf hg, h1, mul_add, h2]
    change _ = _ * tailIntegral D a
    simp only [Nat.cast_succ, add_mul, one_mul]
    ac_rfl

end
end SharpTorus
