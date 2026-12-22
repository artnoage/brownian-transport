module

public import Torus.Cube
public import Torus.Crossing
public import Torus.Compat

@[expose] public section

/-! A single nonnegative edge charge for the interior cost and both boundary deficits. -/

namespace SharpTorus
open MeasureTheory OMA.S_arxiv_2307_10325
open scoped ENNReal
noncomputable section

variable {d : ℕ} {R p : ℝ} {S : Set (Vec d)}

def euclid (x y : Vec d) : ℝ := euclideanNorm (x - y)

theorem euclid_pow_measurable (hp : 0 ≤ p) :
    Measurable (fun z : Vec d × Vec d ↦ euclid z.1 z.2 ^ p) :=
  ((Real.continuous_rpow_const hp).comp
    (continuous_euclideanNorm.comp (continuous_fst.sub continuous_snd))).measurable

def edgeCharge (S : Set (Vec d)) (p D : ℝ) (u : Vec d × Vec d) : ℝ≥0∞ :=
  (S ×ˢ S).indicator (fun z ↦ ENNReal.ofReal (euclid z.1 z.2 ^ p)) u +
    ((S ×ˢ Sᶜ).indicator (fun _ ↦ ENNReal.ofReal (D ^ p)) u +
     (Sᶜ ×ˢ S).indicator (fun _ ↦ ENNReal.ofReal (D ^ p)) u)

theorem edgeCharge_measurable (hs : MeasurableSet S) (hp : 0 ≤ p) (D : ℝ) :
    Measurable (edgeCharge S p D) :=
  ((euclid_pow_measurable hp).ennreal_ofReal.indicator (hs.prod hs)).add
    ((measurable_const.indicator (hs.prod hs.compl)).add
      (measurable_const.indicator (hs.compl.prod hs)))

theorem edgeCharge_integral (π : Measure (Vec d × Vec d)) (hs : MeasurableSet S)
    (hp : 0 ≤ p) (D : ℝ) :
    (∫⁻ u, edgeCharge S p D u ∂π) =
      (∫⁻ u in S ×ˢ S, ENNReal.ofReal (euclid u.1 u.2 ^ p) ∂π) +
        ENNReal.ofReal (D ^ p) * (π (S ×ˢ Sᶜ) + π (Sᶜ ×ˢ S)) := by
  unfold edgeCharge
  rw [lintegral_add_left ((euclid_pow_measurable hp).ennreal_ofReal.indicator (hs.prod hs)),
    lintegral_add_left (measurable_const.indicator (hs.prod hs.compl)),
    lintegral_indicator (hs.prod hs), lintegral_indicator_const (hs.prod hs.compl),
    lintegral_indicator_const (hs.compl.prod hs), mul_add]

/-- The expected-cost argument only needs an upper bound on the ordinary integral. -/
theorem ofReal_integral_le {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f : X → ℝ} (hf : ∀ x, 0 ≤ f x) :
    ENNReal.ofReal (∫ x, f x ∂μ) ≤ ∫⁻ x, ENNReal.ofReal (f x) ∂μ := by
  by_cases hi : Integrable f μ
  · exact (ofReal_integral_eq_lintegral_ofReal hi (ae_of_all μ hf)).le
  · rw [integral_undef hi, ENNReal.ofReal_zero]
    exact zero_le

theorem cube_cost_le_charge (π : Measure (Vec d × Vec d)) (hp : 0 < p) (hR : 0 < R)
    (hfin : π.fst (box 0 R) ≠ ∞) (hvol : π.snd = volume) :
    ENNReal.ofReal (uniformCost p euclid (box 0 R) π.fst) ≤
      ∫⁻ u, edgeCharge (box 0 R) p (Real.sqrt d * R) u ∂π := by
  have hn : volume (box (0 : Vec d) R) ≠ 0 := by
    rw [box_volume]
    exact pow_ne_zero _ (ENNReal.ofReal_pos.mpr hR).ne'
  have hd : 0 ≤ Real.sqrt d * R := by positivity
  have hh := uniformCost_le_cut (box_measurable 0 R) hn (box_volume_finite 0 R)
    hfin hvol (fun _ _ ↦ euclideanNorm_nonneg _) hp.le hd (euclid_pow_measurable hp.le)
    (box_diameter 0 hR.le)
  rw [edgeCharge_integral π (box_measurable 0 R) hp.le]
  refine (ENNReal.ofReal_le_ofReal hh).trans (ENNReal.ofReal_add_le.trans
    (add_le_add (ofReal_integral_le fun z ↦
      Real.rpow_nonneg (euclideanNorm_nonneg (z.1 - z.2)) p) ?_))
  rw [ENNReal.ofReal_mul (Real.rpow_nonneg hd p)]
  exact mul_le_mul_right ENNReal.ofReal_toReal_le _

/-- Incoming edges become outgoing edges after a translation and reversal of z. -/
theorem entry_volume (z : Vec d) (R : ℝ) :
    volume {x | x ∉ box 0 R ∧ x + z ∈ box 0 R} = volume (exits (-z) R) := by
  have he : {x | x ∉ box 0 R ∧ x + z ∈ box 0 R} = (fun x ↦ x + z) ⁻¹' exits (-z) R := by
    ext x
    simp [exits, and_comm]
  rw [he, measure_preimage_add_right]

theorem charge_at_displacement (z : Vec d) (R p D : ℝ) :
    (∫⁻ x : Vec d, edgeCharge (box 0 R) p D (x, x + z)) ≤
      ENNReal.ofReal (euclideanNorm z ^ p) * volume (box (0 : Vec d) R) +
        ENNReal.ofReal (D ^ p) * (volume (exits z R) + volume (exits (-z) R)) := by
  let Q := box (0 : Vec d) R
  let B := {x | x ∉ Q ∧ x + z ∈ Q}
  have hQ : MeasurableSet Q := box_measurable _ _
  have ht : MeasurableSet {x | x + z ∈ Q} := hQ.preimage (measurable_id.add_const z)
  have he : MeasurableSet (exits z R) := hQ.inter ht.compl
  have hb : MeasurableSet B := hQ.compl.inter ht
  let A := ENNReal.ofReal (euclideanNorm z ^ p)
  let c := ENNReal.ofReal (D ^ p)
  have hpt (x : Vec d) : edgeCharge Q p D (x, x + z) ≤
      Q.indicator (fun _ ↦ A) x + ((exits z R).indicator (fun _ ↦ c) x +
        B.indicator (fun _ ↦ c) x) := by
    unfold edgeCharge
    apply add_le_add
    · have hnorm : euclid x (x + z) = euclideanNorm z := by
        unfold euclid
        rw [show x - (x + z) = -z by abel, euclideanNorm_neg]
      by_cases hx : x ∈ Q <;> by_cases hy : x + z ∈ Q <;>
        simp [hx, hy, A, hnorm]
    · exact le_rfl
  refine (lintegral_mono hpt).trans ?_
  rw [lintegral_add_left (measurable_const.indicator hQ),
    lintegral_add_left (measurable_const.indicator he), lintegral_indicator_const hQ,
    lintegral_indicator_const he, lintegral_indicator_const hb,
    show volume B = volume (exits (-z) R) from entry_volume z R, ← mul_add]

end
end SharpTorus
