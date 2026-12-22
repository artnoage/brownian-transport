module

public import Torus.FixedSide
public import Torus.Compat

@[expose] public section

/-! A bound for the full ball by the price at one prescribed side. -/

namespace SharpTorus
open MeasureTheory Filter OMA.S_arxiv_2307_10325
open scoped ENNReal Topology
noncomputable section

variable {d : ℕ} {p v L ε : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  {W : Motion d Ω} {Y : ℕ → Ω → Vec d}

theorem padded_ball (d : ℕ) {r : ℝ} (hr : 0 < r) (hl : r ≤ L) :
    ∃ k : ℕ, openBallAt d L ∩ box (fun _ ↦ -L) (2^k * r) = openBallAt d L ∧
      (2^k * r)^d ≤ ((4 : ℝ)^d / (volume (unitBall d)).toReal) *
        volume.real (openBallAt d L) := by
  obtain ⟨k,hk,hk'⟩ := fixed_side_cover hr (show r ≤ 2*L by linarith)
  refine ⟨k,Set.inter_eq_self_of_subset_left ?_,?_⟩
  · intro x hx
    refine mem_box.mpr fun j ↦ ?_
    have hi := abs_lt.mp ((coordinate_bound x j).trans_lt hx)
    exact ⟨hi.1.le,by linarith [hi.2]⟩
  · have hu := ENNReal.toReal_pos (volume_unitBall_pos d).ne' (volume_unitBall_ne_top d)
    refine (pow_le_pow_left₀ (by positivity) (show (2:ℝ)^k * r ≤ 4*L by linarith) d).trans_eq ?_
    rw [ball_dilated_volume (hr.trans_le hl),mul_pow]
    field_simp

theorem fixed_side_estimate (hd : 3 ≤ d) (hp : 0 < p) (hgap : p < ((d : ℝ)-2)/2)
    (hε : 0 < ε) (hs : BrownianSample P W Y (ballInitial d)) :
    ∀ᶠ r : ℝ in atTop, ∀ᶠ n : ℕ in atTop, ∀ a : ℝ, 0 ≤ a →
      (∀ y, box y r ⊆ openBallAt d (ballLength d n) →
        expectedCost P (fun ω ↦ blowUp (ballLength d n) (ballOccupation W Y n ω))
          p euclid (box y r) ≤ a * r ^ d) →
      ballSeq p P W Y n ≤ a + 2*ε := by
  have hv := (ballVarConst_pos hd zero_le_one).le
  obtain ⟨K,hK,hstep⟩ := dyadic_shift_price hp hgap hv
  let C := (4 : ℝ)^d / (volume (unitBall d)).toReal
  have ht : Tendsto (fun r : ℝ ↦ r ^ (p - ((d : ℝ) - 2) / 2)) atTop (𝓝 0) := by
    simpa only [neg_sub] using tendsto_rpow_neg_atTop (sub_pos.mpr hgap)
  have he : Tendsto (fun r : ℝ ↦ K * r ^ (p - ((d : ℝ) - 2) / 2) * C) atTop (𝓝 0) := by
    simpa using (ht.const_mul K).mul_const C
  filter_upwards [eventually_gt_atTop (0 : ℝ), he.eventually (gt_mem_nhds hε)] with r hr hsmall
  have ht' : Tendsto (fun n ↦ blockBound d p r *
      (volume.real (ballCollar d (ballLength d n) r) /
        volume.real (openBallAt d (ballLength d n)))) atTop (𝓝 0) := by
    simpa only [mul_zero, Function.comp_def] using
      ((collar_ratio hd hr).comp (ballLength_tendsto hd)).const_mul (blockBound d p r)
  filter_upwards [(ballLength_tendsto hd).eventually (eventually_ge_atTop r),
    eventually_gt_atTop (0 : ℕ), ht'.eventually (gt_mem_nhds hε)] with n hl hn hstrip
  intro a ha hi
  let L := ballLength d n
  let D := openBallAt d L
  let B := ballCollar d L r
  let b := fun S : Set (Vec d) ↦ a * volume.real S + blockBound d p r * volume.real (S ∩ B)
  have hb : AdditiveOnPieces b := allowance_additive _ _ B (measurableSet_ballCollar _ _ _)
  have h : PartitionLaw P (fun ω ↦ blowUp L (ballOccupation W Y n ω)) D (ballVarConst d 1) :=
    ball_partition_law hd hs hn
  have hvol : 0 < volume.real D := openBall_volume_pos d (hr.trans_le hl)
  have h0 : volume D ≠ 0 := by
    intro hz
    rw [measureReal_def,hz,ENNReal.toReal_zero] at hvol
    exact lt_irrefl _ hvol
  obtain ⟨k,hcover,hbox⟩ := padded_ball d hr hl
  change D ∩ box (fun _ ↦ -L) (2^k * r) = D at hcover
  obtain ⟨F,hF,hrec⟩ := hstep r hr
  have hk : r ≤ 2^k * r := le_mul_of_one_le_left hr.le (one_le_pow₀ (by norm_num))
  have hs' : blockBound d p r * volume.real (D ∩ B) ≤ ε * volume.real D := by
    rw [Set.inter_eq_self_of_subset_right (show B ⊆ D from Set.sdiff_subset),
      ← div_le_iff₀ hvol, mul_div_assoc]
    exact le_of_lt hstrip
  have hf : F (2^k * r) ≤ ε * volume.real D := by
    refine (hF _ hk).2.trans ?_
    refine le_trans (mul_le_mul_of_nonneg_left hbox (by positivity)) ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_of_lt hsmall) hvol.le
  have hh := h.prescribed hp hv (openBall_open d L) hb hr (fun t ht ↦ (hF t ht).1) hrec
    (h.base_price hp hr (openBall_open d L) ha hi
      (fun _ hbad ↦ box_in_collar hr le_rfl hbad)) k (fun _ ↦ -L) (by rw [hcover]; exact h0)
  rw [hcover] at hh
  rw [← ball_volume_formula hd hs p hn]
  refine (div_le_iff₀ hvol).mpr (hh.trans ?_)
  change a * volume.real D + blockBound d p r * volume.real (D ∩ B) + F (2^k * r) ≤ _
  linarith

end
end SharpTorus
