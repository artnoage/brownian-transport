module

public import Torus.ScaleBound
public import Torus.Positive
public import Torus.Collar
public import Torus.Compat

@[expose] public section

/-! Uniform cost bounds from unit-intensity fluctuations. The constant depends
only on the dimension and power, including for cubes cut by the ball boundary. -/

namespace SharpTorus
open MeasureTheory Filter OMA.S_arxiv_2307_10325
open scoped ENNReal

variable {d : ℕ} {p v L : ℝ}

theorem flatAt_le_euclid (hl : 0 ≤ L) (x y : Vec d) :
    flatAt L x y ≤ euclideanNorm (x-y) := by
  apply Real.sqrt_le_sqrt
  apply Finset.sum_le_sum
  intro i _
  rw [Pi.sub_apply, sq_le_sq]
  exact abs_le.mpr ⟨le_min (by linarith [abs_nonneg (x i - y i)]) (by linarith),
    min_le_left _ _⟩

theorem continuous_flatAt (L : ℝ) :
    Continuous (fun z : Vec d × Vec d ↦ flatAt L z.1 z.2) := by
  unfold flatAt euclideanNorm
  fun_prop

theorem openBall_box (_hl : 0 < L) :
    openBallAt d L ∩ box (fun _ ↦ -L) (2*L) = openBallAt d L := by
  refine Set.inter_eq_self_of_subset_left fun x hx ↦ mem_box.mpr fun i ↦ ?_
  have hi := abs_lt.mp ((coordinate_bound x i).trans_lt hx)
  exact ⟨hi.1.le, by linarith [hi.2]⟩

theorem openBall_volume_pos (d : ℕ) (hl : 0 < L) : 0 < volume.real (openBallAt d L) := by
  rw [ball_dilated_volume hl]
  exact mul_pos (pow_pos hl _) (ENNReal.toReal_pos (volume_unitBall_pos d).ne'
    (volume_unitBall_ne_top d))

theorem openBall_open (d : ℕ) (L : ℝ) : IsOpen (openBallAt d L) :=
  isOpen_lt continuous_euclideanNorm continuous_const

theorem partition_uniform (hp : 0 < p) (hgap : p < ((d : ℝ) - 2) / 2) (hv : 0 ≤ v) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
      {μ : Ω → Measure (Vec d)} {D U : Set (Vec d)} {dist : Vec d → Vec d → ℝ},
      PartitionLaw P μ D v → (∀ a b, 0 ≤ dist a b) → (∀ a b, dist a b ≤ euclideanNorm (a-b)) →
      Continuous (fun z : Vec d × Vec d ↦ dist z.1 z.2) → IsOpen U →
      ∀ {x R}, 1 ≤ R → U ∩ box x R ⊆ D → volume (U ∩ box x R) ≠ 0 →
      expectedCost P μ p dist (U ∩ box x R) ≤ K * R ^ d := by
  obtain ⟨K,hK,F,hF,hbase,ht⟩ := dyadic_price hp hgap hv
  refine ⟨K,hK,?_⟩
  intro Ω _ P μ D U dist h hn he hc hu x R hR hs hw
  have hb : AdditiveOnPieces (fun _ : Set (Vec d) ↦ 0) := by
    intro ι _ S A _ _ _ _
    simp
  have hk := h.scales (b := fun _ ↦ 0) hp hv hn he hc hu hb zero_lt_one (fun r hr ↦ (hF r hr).1) ht
    (by
      intro r hr hr' y hy hy'
      rw [zero_add]
      exact (h.small hp (zero_lt_one.trans_le hr) hn he hc
        (hu.measurableSet.inter (box_measurable y r)) hy hy' Set.inter_subset_right).trans
          (hbase r hr (by simpa using hr'))) hR hs hw
  rw [zero_add] at hk
  exact hk.trans (hF R hR).2

theorem torus_uniform_upper (hd : 3 ≤ d) (hp : 0 < p) (hg : p < ((d : ℝ) - 2) / 2) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
      {W : Motion d Ω} {Y : ℕ → Ω → Vec d}, BrownianSample P W Y (phase d) →
      ∀ {T : ℝ}, 1 ≤ T → torusSeq p P W Y T ≤ K := by
  obtain ⟨K,hK,h⟩ := partition_uniform hp hg (torusVarConst_pos hd zero_le_one).le
  refine ⟨K,hK,?_⟩
  intro Ω _ P W Y hs T ht
  have ht' := zero_lt_one.trans_le ht
  let L := lengthAt d T
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hl : 1 ≤ L := Real.one_le_rpow ht (one_div_nonneg.mpr (by linarith))
  have hl' := zero_lt_one.trans_le hl
  have hb := h (torus_partition_law hd hs ht') (dist := flatAt L) (fun _ _ ↦ euclideanNorm_nonneg _)
    (flatAt_le_euclid hl'.le) (continuous_flatAt L) isOpen_univ (x := 0) hl
    Set.inter_subset_right (by
      rw [Set.univ_inter, box_volume]
      exact pow_ne_zero _ (ENNReal.ofReal_pos.mpr hl').ne')
  rw [Set.univ_inter] at hb
  rw [← torus_volume_formula hd hs p ht', torusPerVolume]
  change (∫ ω, uniformCost p (flatAt L) (box 0 L) (blowUp L (torusOccupation W Y T ω)) ∂P) /
    volume.real (box 0 L) ≤ K
  rw [box_real_volume _ hl'.le]
  exact (div_le_iff₀ (pow_pos hl' d)).mpr hb

theorem ball_uniform_upper (hd : 3 ≤ d) (hp : 0 < p) (hg : p < ((d : ℝ) - 2) / 2) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
      {W : Motion d Ω} {Y : ℕ → Ω → Vec d}, BrownianSample P W Y (ballInitial d) →
      ∀ {n : ℕ}, ballCapacity d ≤ (n : ℝ) → ballSeq p P W Y n ≤ K := by
  obtain ⟨K,hK,h⟩ := partition_uniform hp hg (ballVarConst_pos hd zero_le_one).le
  have hv := ENNReal.toReal_pos (volume_unitBall_pos d).ne' (volume_unitBall_ne_top d)
  refine ⟨K * 2^d / (volume (unitBall d)).toReal, by positivity, ?_⟩
  intro Ω _ P W Y hs n hn
  have hn' : 0 < n := by exact_mod_cast ((capacity_pos hd).trans_le hn)
  let L := lengthAt d (n / ballCapacity d)
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hl : 1 ≤ L :=
    Real.one_le_rpow ((one_le_div (capacity_pos hd)).mpr hn) (one_div_nonneg.mpr (by linarith))
  have hl' := zero_lt_one.trans_le hl
  have hb := h (ball_partition_law hd hs hn') (dist := euclid)
    (fun a b ↦ euclideanNorm_nonneg (a-b)) (fun _ _ ↦ le_rfl)
    (continuous_euclideanNorm.comp (continuous_fst.sub continuous_snd)) (openBall_open d L)
    (x := fun _ ↦ -L) (show 1 ≤ 2*L by linarith) Set.inter_subset_left
    (by
      rw [openBall_box hl']
      intro hzero
      have hh := openBall_volume_pos d hl'
      rw [measureReal_def, hzero, ENNReal.toReal_zero] at hh
      exact lt_irrefl _ hh)
  rw [openBall_box hl', mul_pow] at hb
  rw [← ball_volume_formula hd hs p hn', ballPerVolume]
  change (∫ ω, uniformCost p euclid (openBallAt d L) (blowUp L (ballOccupation W Y n ω)) ∂P) /
    volume.real (openBallAt d L) ≤ K * 2 ^ d / (volume (unitBall d)).toReal
  rw [ball_dilated_volume hl', ← div_div]
  exact div_le_div_of_nonneg_right ((div_le_iff₀ (pow_pos hl' d)).mpr
    (by rw [mul_assoc]; exact hb)) hv.le

end SharpTorus
