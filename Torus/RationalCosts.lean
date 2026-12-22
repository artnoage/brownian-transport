module

public import Torus.FiniteScales
public import Torus.Shell
public import Torus.Compat

@[expose] public section

/-! Estimates at one fixed rational radius at a time suffice for both upper bounds. -/

namespace SharpTorus
open MeasureTheory Filter OMA.S_arxiv_2307_10325
open scoped ENNReal Topology
noncomputable section

variable {d : ℕ} {p : ℝ} {M : CellModel d} {Ω : Type} [MeasurableSpace Ω]
  {P : Measure Ω} {W : Motion d Ω} {Y : ℕ → Ω → Vec d}

def BallRational (M : CellModel d) (p : ℝ) (P : Measure Ω) (W : Motion d Ω)
    (Y : ℕ → Ω → Vec d) : Prop :=
  RationalBoxes P (fun n ω ↦ blowUp (ballLength d n) (ballOccupation W Y n ω))
    (fun n ↦ openBallAt d (ballLength d n)) p (fun _ ↦ euclid)
    (fun r ↦ M.profile p r ^ max 1 p) atTop

def TorusRational {ι : Type} [Preorder ι] (τ : ι → ℝ) (M : CellModel d) (p : ℝ) (P : Measure Ω) (W : Motion d Ω)
    (Y : ℕ → Ω → Vec d) : Prop :=
  RationalBoxes P (fun i ω ↦ blowUp (lengthAt d (τ i)) (torusOccupation W Y (τ i) ω))
    (fun i ↦ box 0 (lengthAt d (τ i))) p (fun i ↦ flatAt (lengthAt d (τ i)))
    (fun r ↦ M.profile p r ^ max 1 p) atTop

theorem TorusRational.levels {ι : Type} [Preorder ι] {τ : ι → ℝ} (hτ : Tendsto τ atTop atTop)
    (hd : Allowed d p) (hp : 0 < p) (hg : p < ((d : ℝ)-2)/2)
    (hs : BrownianSample P W Y (phase d)) (h : TorusRational τ M p P W Y) :
    TowerUpper d p (M.profile p) atTop (root p ∘ (torusPerVolume p P W Y ∘ τ)) := by
  obtain ⟨K,_,hk⟩ := torus_uniform_upper hd.dim hp hg
  refine tower_of_local_means (M.profile_nonneg p) ?_ ⟨K,?_⟩ ?_
  · filter_upwards [hτ.eventually (eventually_gt_atTop (0 : ℝ))] with i ht
    simp only [Function.comp_apply]
    rw [torus_volume_formula hd.dim hs p ht]
    exact torusSeq_nonneg _ _ _ _ _ ht.le
  · filter_upwards [hτ.eventually (eventually_ge_atTop (1 : ℝ))] with i ht
    simp only [Function.comp_apply]
    rw [torus_volume_formula hd.dim hs p (zero_lt_one.trans_le ht)]
    exact hk hs ht
  intro ε hε
  have he : 0 < ε/4 := by positivity
  obtain ⟨m₀, h₀⟩ := eventually_atTop.mp
    (refined_comparison hp hg (torusVarConst_pos hd.dim zero_le_one).le 1 he)
  filter_upwards [eventually_ge_atTop m₀, eventually_gt_atTop (0 : ℝ)] with a ha ha'
  obtain ⟨m, q, ham, _, hq, hq', hlocal⟩ :=
    RationalBoxes.finite_max h hp ha' he (fun r ↦ Real.rpow_nonneg (M.profile_nonneg p r) _)
      (by
        filter_upwards [hτ.eventually (eventually_gt_atTop (0 : ℝ))] with i ht
        have hl : 0 < lengthAt d (τ i) := Real.rpow_pos_of_pos ht _
        intro r s y
        exact (torus_partition_law hd.dim hs ht).shell hd.dim hp (fun _ _ ↦ euclideanNorm_nonneg _)
          (flatAt_le_euclid hl.le) (continuous_flatAt _))
  have hm := ha'.trans_le ham
  have hc := @h₀ m (ha.trans ham)
  filter_upwards [hlocal, ((lengthAt_tendsto hd.dim).comp hτ).eventually (eventually_ge_atTop m),
    hτ.eventually (eventually_gt_atTop (0 : ℝ))] with i hi hl ht
  let L := lengthAt d (τ i)
  have hl' : 0 < L := hm.trans_le hl
  have hvol : 0 < volume.real (box (0 : Vec d) L) := by
    rw [box_real_volume _ hl'.le]
    exact pow_pos hl' _
  have H := hc (dist := flatAt L) (G := fun _ ↦ M.profile p q ^ max 1 p)
    (torus_partition_law hd.dim hs ht) (fun _ _ ↦ euclideanNorm_nonneg _)
    (flatAt_le_euclid hl'.le) (continuous_flatAt L)
    isOpen_univ (Set.univ_inter (box 0 L)) hl hvol (by rw [box_real_volume _ hl'.le, one_mul])
    (fun _ ↦ Real.rpow_nonneg (M.profile_nonneg p q) _) hi MeasurableSet.empty
    (by intro s _ _ y hy hbad; rw [Set.univ_inter] at hy; exact (hbad hy).elim)
    (by simp only [Set.inter_empty, measureReal_empty, mul_zero]; exact mul_nonneg he.le hvol.le)
  rw [show 4*(ε/4) = ε by ring] at H
  obtain ⟨_, _, _, hprice⟩ := H
  exact ⟨q, hq, hq', hprice⟩

theorem BallRational.levels (hd : Allowed d p) (hp : 0 < p) (hg : p < ((d : ℝ)-2)/2)
    (hs : BrownianSample P W Y (ballInitial d)) (h : BallRational M p P W Y) :
    TowerUpper d p (M.profile p) atTop (root p ∘ ballPerVolume p P W Y) := by
  obtain ⟨K,_,hk⟩ := ball_uniform_upper hd.dim hp hg
  refine tower_of_local_means (M.profile_nonneg p) ?_ ⟨K,?_⟩ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    rw [ball_volume_formula hd.dim hs p hn]
    exact ballSeq_nonneg hd _ _ _ _
  · filter_upwards [eventually_gt_atTop (0 : ℕ),
      tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (ballCapacity d))] with n hn hn'
    rw [ball_volume_formula hd.dim hs p hn]
    exact hk hs hn'
  intro ε hε
  have he : 0 < ε/4 := by positivity
  let C := (2:ℝ)^d / (volume (unitBall d)).toReal
  obtain ⟨m₀, h₀⟩ := eventually_atTop.mp
    (refined_comparison hp hg (ballVarConst_pos hd.dim zero_le_one).le C he)
  filter_upwards [eventually_ge_atTop m₀, eventually_gt_atTop (0 : ℝ)] with a ha ha'
  obtain ⟨m, q, ham, _, hq, hq', hlocal⟩ :=
    RationalBoxes.finite_max h hp ha' he (fun r ↦ Real.rpow_nonneg (M.profile_nonneg p r) _)
      (by
        filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
        intro r s y
        exact (ball_partition_law hd.dim hs hn).shell hd.dim hp (fun a b ↦ euclideanNorm_nonneg (a-b))
          (fun _ _ ↦ le_rfl) (continuous_euclideanNorm.comp (continuous_fst.sub continuous_snd)))
  have hm := ha'.trans_le ham
  have hc := @h₀ m (ha.trans ham)
  have ht : Tendsto (fun n ↦ blockBound d p m *
      (volume.real (ballCollar d (ballLength d n) (2*m)) /
        volume.real (openBallAt d (ballLength d n)))) atTop (𝓝 0) := by
    simpa only [mul_zero, Function.comp_def] using
      ((collar_ratio hd.dim (R := 2*m) (by positivity)).comp (ballLength_tendsto hd.dim)).const_mul
        (blockBound d p m)
  filter_upwards [hlocal, (ballLength_tendsto hd.dim).eventually (eventually_ge_atTop m),
    eventually_gt_atTop (0 : ℕ), ht.eventually (gt_mem_nhds he)] with n hi hl hn ht'
  let L := ballLength d n
  have hl' : 0 < L := hm.trans_le hl
  have hvol := openBall_volume_pos d hl'
  have hb : (2*L)^d ≤ C * volume.real (openBallAt d L) := by
    have hu := ENNReal.toReal_pos (volume_unitBall_pos d).ne' (volume_unitBall_ne_top d)
    rw [ball_dilated_volume hl', mul_pow]
    unfold C
    apply le_of_eq
    field_simp
  have hstrip : blockBound d p m * volume.real (openBallAt d L ∩ ballCollar d L (2*m)) ≤
      ε/4 * volume.real (openBallAt d L) := by
    rw [Set.inter_eq_self_of_subset_right (show ballCollar d L (2*m) ⊆ openBallAt d L
      from Set.sdiff_subset), ← div_le_iff₀ hvol, mul_div_assoc]
    exact le_of_lt ht'
  have H := hc (dist := euclid) (G := fun _ ↦ M.profile p q ^ max 1 p)
    (ball_partition_law hd.dim hs hn) (fun a b ↦ euclideanNorm_nonneg (a-b)) (fun _ _ ↦ le_rfl)
    (continuous_euclideanNorm.comp (continuous_fst.sub continuous_snd)) (openBall_open d L)
    (openBall_box hl') (show m ≤ 2*L by change m ≤ L at hl; linarith) hvol hb
    (fun _ ↦ Real.rpow_nonneg (M.profile_nonneg p q) _) hi (measurableSet_ballCollar _ _ _)
    (fun _ h1 h2 _ _ hbad ↦ box_in_collar (hm.trans_le h1) h2 hbad) hstrip
  rw [show 4*(ε/4) = ε by ring] at H
  obtain ⟨_, _, _, hprice⟩ := H
  exact ⟨q, hq, hq', hprice⟩

end
end SharpTorus
