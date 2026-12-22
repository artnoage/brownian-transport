module

public import Torus.LocalCosts
public import Torus.Compat

@[expose] public section

/-! Dyadic subdivision with the bottom side prescribed before the domain.
Padding the enclosing box costs only a dimension-dependent constant in
the accumulated error. -/

namespace SharpTorus
open MeasureTheory Filter OMA.S_arxiv_2307_10325
open scoped ENNReal Topology
noncomputable section

variable {d : ℕ} {p v r L ε : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  {μ : Ω → Measure (Vec d)} {D B : Set (Vec d)} {b : Set (Vec d) → ℝ} {F : ℝ → ℝ}

theorem fixed_side_cover (hr : 0 < r) (hL : r ≤ L) :
    ∃ k : ℕ, L ≤ 2^k * r ∧ 2^k * r ≤ 2*L := by
  have hex : ∃ k : ℕ, L ≤ 2^k * r := by
    obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (L/r) (by norm_num : (1 : ℝ) < 2)
    exact ⟨k,((div_lt_iff₀ hr).mp hk).le⟩
  let k := Nat.find hex
  refine ⟨k,Nat.find_spec hex,?_⟩
  obtain hk | hk := Nat.eq_zero_or_pos k
  · rw [hk,pow_zero,one_mul]
    linarith
  · have hs : ¬ L ≤ 2^(k-1) * r := Nat.find_min hex (show k-1 < k by omega)
    rw [show (2 : ℝ)^k = 2 * 2^(k-1) by
      conv_lhs => rw [← Nat.succ_pred_eq_of_pos hk]
      rw [pow_succ',Nat.pred_eq_sub_one]]
    linarith

theorem PartitionLaw.prescribed (h : PartitionLaw P μ D v) (hp : 0 < p) (hv : 0 ≤ v)
    (hu : IsOpen D) (hb : AdditiveOnPieces b) (hr : 0 < r)
    (hF : ∀ t, r ≤ t → 0 ≤ F t) (ht : CostStep d p v r F)
    (hbase : ∀ y, volume (D ∩ box y r) ≠ 0 →
      expectedCost P μ p euclid (D ∩ box y r) ≤ b (D ∩ box y r))
    (k : ℕ) (x : Vec d) (hw : volume (D ∩ box x (2^k * r)) ≠ 0) :
    expectedCost P μ p euclid (D ∩ box x (2^k * r)) ≤
      b (D ∩ box x (2^k * r)) + F (2^k * r) := by
  induction k generalizing x with
  | zero =>
    rw [pow_zero,one_mul] at hw ⊢
    exact (hbase x hw).trans (le_add_of_nonneg_right (hF _ le_rfl))
  | succ k ih =>
    rw [pow_succ',mul_assoc] at hw ⊢
    have hk : r ≤ 2^k * r := le_mul_of_one_le_left hr.le (one_le_pow₀ (by norm_num))
    exact h.double (dist := euclid) hp hv (hr.trans_le hk) (fun x y ↦ euclideanNorm_nonneg (x-y)) (fun _ _ ↦ le_rfl)
      (continuous_euclideanNorm.comp (continuous_fst.sub continuous_snd)) hu hb (hF _ hk) ht hk Set.inter_subset_left hw
      (fun y _ hy ↦ ih y hy)

theorem PartitionLaw.base_price (h : PartitionLaw P μ D v) (hp : 0 < p) (hr : 0 < r)
    (hu : IsOpen D) {a : ℝ} (ha : 0 ≤ a)
    (hi : ∀ y, box y r ⊆ D → expectedCost P μ p euclid (box y r) ≤ a * r ^ d)
    (hs : ∀ y, ¬ box y r ⊆ D → D ∩ box y r ⊆ B)
    (y : Vec d) (hy : volume (D ∩ box y r) ≠ 0) :
    expectedCost P μ p euclid (D ∩ box y r) ≤ a * volume.real (D ∩ box y r) +
      blockBound d p r * volume.real ((D ∩ box y r) ∩ B) := by
  by_cases hf : box y r ⊆ D
  · rw [Set.inter_eq_self_of_subset_right hf,box_real_volume _ hr.le]
    have hn : 0 ≤ blockBound d p r := by unfold blockBound; positivity
    exact (hi y hf).trans (le_add_of_nonneg_right (mul_nonneg hn measureReal_nonneg))
  · rw [Set.inter_eq_self_of_subset_left (hs y hf)]
    exact (h.diameter (dist := euclid) hp hr (fun x y ↦ euclideanNorm_nonneg (x-y)) (fun _ _ ↦ le_rfl) (continuous_euclideanNorm.comp (continuous_fst.sub continuous_snd))
      (by linarith) (hu.measurableSet.inter (box_measurable y r))
      Set.inter_subset_left hy Set.inter_subset_right).trans
        (le_add_of_nonneg_left (mul_nonneg ha measureReal_nonneg))

end
end SharpTorus
