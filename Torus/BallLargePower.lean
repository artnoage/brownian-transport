module

public import Torus.BallCollarWeighted
public import Torus.TorusLargePower
public import Torus.Higher
public import Torus.Compat

@[expose] public section

namespace SharpTorus

open Filter MeasureTheory ProbabilityTheory OMA.S_arxiv_2307_10325
open scoped NNReal ENNReal BigOperators Topology

noncomputable section

/-! ### Section 1: Scaling of `transportCost` and unweighted ball `DyadicRatioBound` -/

section BallBulkHelpers

variable {d : ℕ}

/-- Scalar homogeneity upper bound for Euclidean `transportCost` on compactly supported finite
measures. -/
lemma transportCost_smul_le {K : Set (Vec d)} {p c : ℝ}
    {μ ν : Measure (Vec d)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hK : IsCompact K) (hp : 0 < p) (hc : 0 ≤ c)
    (hμK : ∀ᵐ x ∂μ, x ∈ K) (hνK : ∀ᵐ x ∂ν, x ∈ K)
    (hmass : μ Set.univ = ν Set.univ) :
    transportCost p euclid (ENNReal.ofReal c • μ) (ENNReal.ofReal c • ν) ≤
      c * transportCost p euclid μ ν := by
  let N : ℝ≥0 := ⟨μ.real Set.univ, ENNReal.toReal_nonneg⟩
  obtain ⟨π, _, hπfst, hπsnd, hπobj⟩ :=
    minimum_transportCost (K := K) (p := p) (dist := euclid) (μ := μ) (ν := ν) (N := N)
      hK hp euclid_continuous_pair euclid_nonneg_pair hμK hνK hmass le_rfl
  let π' : Measure (Vec d × Vec d) := ENNReal.ofReal c • (π : Measure (Vec d × Vec d))
  have hfst' : Measure.map Prod.fst π' = ENNReal.ofReal c • μ := by
    dsimp only [π']
    rw [Measure.map_smul _ measurable_fst.aemeasurable]
    exact congrArg (ENNReal.ofReal c • ·) hπfst
  have hsnd' : Measure.map Prod.snd π' = ENNReal.ofReal c • ν := by
    dsimp only [π']
    rw [Measure.map_smul _ measurable_snd.aemeasurable]
    exact congrArg (ENNReal.ofReal c • ·) hπsnd
  refine (transportCost_le_of_coupling p euclid_nonneg_pair hfst' hsnd').trans_eq ?_
  dsimp only [π']
  rw [integral_smul_measure, ENNReal.toReal_ofReal hc, smul_eq_mul]
  exact congrArg (c * ·) (by simpa [objective] using hπobj)

/-- Elementary 3-term convexity inequality `(a + b + c)^p ≤ 4^(p - 1) * (a^p + b^p + c^p)` for
`1 ≤ p` and `a, b, c ≥ 0`. -/
private lemma four_pow_rpow_add3_le {p a b c : ℝ} (hp : 1 ≤ p)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    (a + b + c) ^ p ≤ (4 : ℝ) ^ (p - 1) * (a ^ p + b ^ p + c ^ p) := by
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have h2 : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → (x + y) ^ p ≤ (2 : ℝ) ^ (p - 1) * (x ^ p + y ^ p) := by
    intro x y hx hy
    have hconv := (convexOn_rpow hp).2 (Set.mem_Ici.mpr hx) (Set.mem_Ici.mpr hy)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simp only [smul_eq_mul] at hconv
    have hmul : (2 : ℝ) ^ p * ((x + y) / 2) ^ p ≤ (2 : ℝ) ^ p * ((x ^ p + y ^ p) / 2) := by
      refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg zero_le_two p)
      simpa only [show (1 / 2 : ℝ) * x + (1 / 2 : ℝ) * y = (x + y) / 2 by ring,
        show (1 / 2 : ℝ) * x ^ p + (1 / 2 : ℝ) * y ^ p = (x ^ p + y ^ p) / 2 by ring] using hconv
    have hlhs : (2 : ℝ) ^ p * ((x + y) / 2) ^ p = (x + y) ^ p := by
      rw [← Real.mul_rpow zero_le_two (by positivity : 0 ≤ (x + y) / 2)]
      congr 1; ring
    have hrhs : (2 : ℝ) ^ p * ((x ^ p + y ^ p) / 2) = (2 : ℝ) ^ (p - 1) * (x ^ p + y ^ p) := by
      have h2eq : (2 : ℝ) ^ p / 2 = (2 : ℝ) ^ (p - 1) := by
        rw [Real.rpow_sub two_pos, Real.rpow_one]
      calc
        (2 : ℝ) ^ p * ((x ^ p + y ^ p) / 2) = ((2 : ℝ) ^ p / 2) * (x ^ p + y ^ p) := by ring
        _ = (2 : ℝ) ^ (p - 1) * (x ^ p + y ^ p) := by rw [h2eq]
    rwa [hlhs, hrhs] at hmul
  have h1 := h2 (a + b) c (add_nonneg ha hb) hc
  have h2ab := h2 a b ha hb
  have h2nn : 0 ≤ (2 : ℝ) ^ (p - 1) := Real.rpow_nonneg zero_le_two _
  have h2ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (p - 1) := Real.one_le_rpow one_le_two (sub_nonneg.mpr hp)
  have h4eq : (2 : ℝ) ^ (p - 1) * (2 : ℝ) ^ (p - 1) = (4 : ℝ) ^ (p - 1) := by
    rw [← Real.mul_rpow zero_le_two zero_le_two]; norm_num
  have hcp_nn : 0 ≤ c ^ p := Real.rpow_nonneg hc p
  calc
    (a + b + c) ^ p
        ≤ (2 : ℝ) ^ (p - 1) * ((a + b) ^ p + c ^ p) := h1
    _ ≤ (2 : ℝ) ^ (p - 1) * ((2 : ℝ) ^ (p - 1) * (a ^ p + b ^ p) + (2 : ℝ) ^ (p - 1) * c ^ p) := by
          refine mul_le_mul_of_nonneg_left (add_le_add h2ab ?_) h2nn
          exact le_mul_of_one_le_left hcp_nn h2ge1
    _ = ((2 : ℝ) ^ (p - 1) * (2 : ℝ) ^ (p - 1)) * (a ^ p + b ^ p + c ^ p) := by ring
    _ = (4 : ℝ) ^ (p - 1) * (a ^ p + b ^ p + c ^ p) := by rw [h4eq]

/-- Unweighted `DyadicRatioBound` (`w ≡ 1`) for the blown-up ball occupation measure on any box
`box c R ⊆ openBallAt d (ballLength d n)` with bottom side `R / 2^N ≥ 1`. -/
theorem ball_dyadicRatioBound {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {W : Motion d Ω} {Y : ℕ → Ω → Vec d}
    (hd : 3 ≤ d) {p : ℝ} (hp : 1 ≤ p)
    (hs : BrownianSample P W Y (ballInitial d)) {n : ℕ} (hn : 0 < n)
    {c : Vec d} {R : ℝ} (hsub : box c R ⊆ openBallAt d (ballLength d n))
    {N : ℕ} (hscale : 1 ≤ R / (2 : ℝ) ^ N) :
    let m : ℕ := Nat.ceil (p / 2)
    DyadicRatioBound P
      (fun ω => blowUp (ballLength d n) (ballOccupation W Y n ω))
      (fun _ => (1 : ℝ)) p c R N
      (ballRpowMomentConst d 1 p)
      ((2 : ℝ) ^ (2 * m) * ballHigherMomentConst d 1 m) := by
  dsimp only
  let L : ℝ := ballLength d n
  have hL_pos : 0 < L := Real.rpow_pos_of_pos (div_pos (by positivity) (capacity_pos hd)) _
  have hR_pos : 0 < R := by
    have h2 : (0 : ℝ) < (2 : ℝ) ^ N := by positivity
    have h1 := (one_le_div h2).mp hscale
    linarith
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
  let m : ℕ := Nat.ceil (p / 2)
  have hm_ge : p / 2 ≤ (m : ℝ) := Nat.le_ceil (p / 2)
  have hpart := ball_partition_law hd hs hn
  have hscale_j : ∀ j ≤ N, 1 ≤ R / (2 ^ (N - j) : ℕ) := fun j hj => by
    have hpow_le : (2 : ℝ) ^ (N - j) ≤ (2 : ℝ) ^ N :=
      pow_le_pow_right₀ (by norm_num) (Nat.sub_le N j)
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ (N - j) := by positivity
    push_cast
    exact hscale.trans (div_le_div_of_nonneg_left hR_pos.le h2pos hpow_le)
  have hM1 : ∀ (a : Vec d) (r : ℝ), 0 < r → weightMass (fun _ => (1 : ℝ)) (box a r) = r ^ d :=
    fun a r hr => by
      unfold weightMass
      rw [setIntegral_const, box_real_volume a hr.le, smul_eq_mul, mul_one]
  have hfin_ball : ∀ᵐ ω ∂P, blowUp L (ballOccupation W Y n ω) (openBallAt d L) ≠ ∞ := by
    have hmean : ∫⁻ ω, blowUp L (ballOccupation W Y n ω) (openBallAt d L) ∂P =
        volume (openBallAt d L) := hpart.mean (measurableSet_openBallAt d L) subset_rfl
    have hlt : ∫⁻ ω, blowUp L (ballOccupation W Y n ω) (openBallAt d L) ∂P < ∞ := by
      rw [hmean]
      exact lt_top_iff_ne_top.mpr (volume_openBallAt_ne_top_of_pos d hL_pos)
    exact (ae_lt_top' ((Measure.measurable_coe (measurableSet_openBallAt d L)).comp_aemeasurable
      hpart.meas) hlt.ne).mono fun _ h => h.ne
  refine ⟨hpart.meas, hfin_ball.mono fun ω hω => ne_top_of_le_ne_top hω (measure_mono hsub),
    ?_, ?_, ?_⟩
  · intro j hj i
    let r : ℝ := R / (2 ^ (N - j) : ℕ)
    have hr1 : 1 ≤ r := hscale_j j hj
    have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one hr1
    have hsub_i : boxSub c R (2 ^ (N - j)) i ⊆ openBallAt d L :=
      (boxSub_subset hR_pos (pow_pos (by decide) _) i).trans hsub
    have hmom := ball_blowUp_box_rpow_moment_le hd hs hn hr1 hp hsub_i
    have hEq : (fun ω => |weightedRatio (fun _ => (1 : ℝ)) (boxSub c R (2 ^ (N - j)) i)
        (blowUp L (ballOccupation W Y n ω)) - 1| ^ p) =
        fun ω => (r ^ d) ^ (-p) *
          |(blowUp L (ballOccupation W Y n ω) (boxSub c R (2 ^ (N - j)) i)).toReal - r ^ d| ^ p := by
      funext ω
      unfold weightedRatio boxSub
      rw [hM1 _ r hr_pos]
      have hrd_pos : 0 < r ^ d := pow_pos hr_pos d
      rw [show (blowUp L (ballOccupation W Y n ω) (box (boxSubCorner c R (2 ^ (N - j)) i) r)).toReal / r ^ d - 1 =
          ((blowUp L (ballOccupation W Y n ω) (box (boxSubCorner c R (2 ^ (N - j)) i) r)).toReal - r ^ d) / r ^ d
          by field_simp [hrd_pos.ne'],
        abs_div, abs_of_pos hrd_pos, Real.div_rpow (abs_nonneg _) hrd_pos.le,
        div_eq_mul_inv, ← Real.rpow_neg hrd_pos.le, mul_comm]
    rw [hEq]
    exact hmom.1.const_mul _
  · intro j hj i
    let r : ℝ := R / (2 ^ (N - j) : ℕ)
    have hr1 : 1 ≤ r := hscale_j j hj
    have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one hr1
    have hsub_i : boxSub c R (2 ^ (N - j)) i ⊆ openBallAt d L :=
      (boxSub_subset hR_pos (pow_pos (by decide) _) i).trans hsub
    have hmom := ball_blowUp_box_rpow_moment_le hd hs hn hr1 hp hsub_i
    have hEq : (fun ω => |weightedRatio (fun _ => (1 : ℝ)) (boxSub c R (2 ^ (N - j)) i)
        (blowUp L (ballOccupation W Y n ω)) - 1| ^ p) =
        fun ω => (r ^ d) ^ (-p) *
          |(blowUp L (ballOccupation W Y n ω) (boxSub c R (2 ^ (N - j)) i)).toReal - r ^ d| ^ p := by
      funext ω
      unfold weightedRatio boxSub
      rw [hM1 _ r hr_pos]
      have hrd_pos : 0 < r ^ d := pow_pos hr_pos d
      rw [show (blowUp L (ballOccupation W Y n ω) (box (boxSubCorner c R (2 ^ (N - j)) i) r)).toReal / r ^ d - 1 =
          ((blowUp L (ballOccupation W Y n ω) (box (boxSubCorner c R (2 ^ (N - j)) i) r)).toReal - r ^ d) / r ^ d
          by field_simp [hrd_pos.ne'],
        abs_div, abs_of_pos hrd_pos, Real.div_rpow (abs_nonneg _) hrd_pos.le,
        div_eq_mul_inv, ← Real.rpow_neg hrd_pos.le, mul_comm]
    rw [hEq, integral_const_mul]
    have hstep := mul_le_mul_of_nonneg_left hmom.2 (Real.rpow_nonneg (pow_nonneg hr_pos.le d) (-p))
    refine hstep.trans_eq ?_
    rw [← Real.rpow_natCast r d, ← Real.rpow_mul hr_pos.le]
    calc
      r ^ ((d : ℝ) * -p) * (ballRpowMomentConst d 1 p * r ^ ((((d : ℝ) + 2) / 2) * p))
          = ballRpowMomentConst d 1 p * (r ^ ((d : ℝ) * -p) * r ^ ((((d : ℝ) + 2) / 2) * p)) := by ring
      _ = ballRpowMomentConst d 1 p * r ^ (-(((d : ℝ) - 2) / 2) * p) := by
          rw [← Real.rpow_add hr_pos]
          congr 2; ring
  · intro j hj i
    let r : ℝ := R / (2 ^ (N - j) : ℕ)
    have hr1 : 1 ≤ r := hscale_j j hj
    have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one hr1
    have hrd_pos : 0 < r ^ d := pow_pos hr_pos d
    have hsub_i : boxSub c R (2 ^ (N - j)) i ⊆ openBallAt d L :=
      (boxSub_subset hR_pos (pow_pos (by decide) _) i).trans hsub
    have hM_eq : weightMass (fun _ => (1 : ℝ)) (boxSub c R (2 ^ (N - j)) i) = r ^ d :=
      hM1 _ r hr_pos
    have hset : {ω | weightedRatio (fun _ => (1 : ℝ)) (boxSub c R (2 ^ (N - j)) i)
          (blowUp L (ballOccupation W Y n ω)) < 1 / 2} =
        {ω | (blowUp L (ballOccupation W Y n ω) (boxSub c R (2 ^ (N - j)) i)).toReal <
          r ^ d / 2} := by
      ext ω
      simp only [Set.mem_ofPred_eq, weightedRatio, hM_eq, div_lt_iff₀ hrd_pos]
      constructor <;> intro h <;> linarith
    rw [hset]
    have htail := ball_blowUp_box_low_mass_prob_le hd hs hn hr1 hsub_i m
    have hexp_le : -(((d - 2) * m : ℕ) : ℝ) ≤ -(((d : ℝ) - 2) / 2) * p := by
      have hd2 : 2 ≤ d := by omega
      have hsub_d : ((d - 2 : ℕ) : ℝ) = (d : ℝ) - 2 := Nat.cast_sub hd2
      have hd_nn : (0 : ℝ) ≤ (d : ℝ) - 2 := by
        have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
        linarith
      push_cast
      rw [hsub_d]
      nlinarith
    have hr_mono : r ^ (-(((d - 2) * m : ℕ) : ℝ)) ≤ r ^ (-(((d : ℝ) - 2) / 2) * p) :=
      Real.rpow_le_rpow_of_exponent_le hr1 hexp_le
    exact htail.trans (mul_le_mul_of_nonneg_left hr_mono
      (mul_nonneg (by positivity) (ballHigherMomentConst_pos hd zero_le_one m).le))

end BallBulkHelpers

/-! ### Section 2: Intermediate density, deterministic 3-piece bound, and repair majorant decay -/

section BallDensityRepair

variable {d : ℕ}

/-- Piecewise-constant intermediate density on `openBallAt d L` combining the `(1 - η)` bulk
averages on `dilatedGridBox k L i` (`i ∈ interiorGridIdx d k`) with the `collarWeight` average. -/
def intermediateDensity (d k : ℕ) (η L : ℝ) (μ : Measure (Vec d)) (y : Vec d) : ℝ :=
  (1 - η) * (∑ i ∈ interiorGridIdx d k,
      (dilatedGridBox k L i).indicator
        (fun _ => (μ (dilatedGridBox k L i)).toReal / volume.real (dilatedGridBox k L i)) y) +
    collarWeight d k η L y *
      (((μ.withDensity (fun z => ENNReal.ofReal (collarWeight d k η L z)))
          (openBallAt d L)).toReal /
        ∫ z in openBallAt d L, collarWeight d k η L z)

/-- Explicit density-repair constant for `ballRepairMajorant`. -/
def ballRepairConst (d : ℕ) (p : ℝ) : ℝ :=
  (3 : ℝ) ^ p * cubeRepairConst d p * (2 : ℝ) ^ p *
    (ballJacLow d / 2) ^ (1 - p) * (ballJacHigh d) ^ (p - 1) * (4 : ℝ) ^ (p - 1)

lemma ballRepairConst_nonneg (hd : 0 < d) (p : ℝ) : 0 ≤ ballRepairConst d p := by
  unfold ballRepairConst
  have h1 : 0 ≤ (3 : ℝ) ^ p := Real.rpow_nonneg (by norm_num) p
  have h2 := cubeRepairConst_nonneg d p
  have h3 : 0 ≤ (2 : ℝ) ^ p := Real.rpow_nonneg zero_le_two p
  have h4 : 0 ≤ (ballJacLow d / 2) ^ (1 - p) :=
    Real.rpow_nonneg (div_nonneg (ballJacLow_pos hd).le zero_le_two) _
  have h5 : 0 ≤ (ballJacHigh d) ^ (p - 1) := Real.rpow_nonneg (ballJacHigh_pos hd).le _
  have h6 : 0 ≤ (4 : ℝ) ^ (p - 1) := Real.rpow_nonneg (by norm_num) _
  exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg h1 h2) h3) h4) h5) h6

/-- Explicit deterministic majorant bounding the global density-repair cost from the intermediate
measure `τ` to the uniform measure on `openBallAt d L`. -/
def ballRepairMajorant (d k : ℕ) (η L p : ℝ) (μ : Measure (Vec d)) : ℝ :=
  let D := openBallAt d L
  let wL := collarWeight d k η L
  let μw := μ.withDensity (fun z => ENNReal.ofReal (wL z))
  let aCol := (μw D).toReal / ∫ z in D, wL z
  let aBall := (μ D).toReal / volume.real D
  ballRepairConst d p * L ^ p *
      ((∑ i ∈ interiorGridIdx d k, volume.real (dilatedGridBox k L i) *
          |(μ (dilatedGridBox k L i)).toReal / volume.real (dilatedGridBox k L i) - 1| ^ p) +
        volume.real D * |aCol - 1| ^ p +
        volume.real D * |aBall - 1| ^ p) +
    if aBall < 1 / 2 then (2 * L) ^ p * (volume.real D / 2) else 0

lemma ballRepairMajorant_nonneg (hd : 0 < d) {k : ℕ} {η L p : ℝ} (hL : 0 < L)
    (μ : Measure (Vec d)) : 0 ≤ ballRepairMajorant d k η L p μ := by
  unfold ballRepairMajorant
  dsimp only
  have h1 : 0 ≤ ballRepairConst d p * L ^ p :=
    mul_nonneg (ballRepairConst_nonneg hd p) (Real.rpow_nonneg hL.le p)
  have h2 : 0 ≤ (∑ i ∈ interiorGridIdx d k, volume.real (dilatedGridBox k L i) *
        |(μ (dilatedGridBox k L i)).toReal / volume.real (dilatedGridBox k L i) - 1| ^ p) +
      volume.real (openBallAt d L) *
        |((μ.withDensity (fun z => ENNReal.ofReal (collarWeight d k η L z)))
            (openBallAt d L)).toReal / (∫ z in openBallAt d L, collarWeight d k η L z) - 1| ^ p +
      volume.real (openBallAt d L) *
        |(μ (openBallAt d L)).toReal / volume.real (openBallAt d L) - 1| ^ p := by
    refine add_nonneg (add_nonneg ?_ ?_) ?_
    · exact Finset.sum_nonneg fun _ _ =>
        mul_nonneg ENNReal.toReal_nonneg (Real.rpow_nonneg (abs_nonneg _) p)
    · exact mul_nonneg ENNReal.toReal_nonneg (Real.rpow_nonneg (abs_nonneg _) p)
    · exact mul_nonneg ENNReal.toReal_nonneg (Real.rpow_nonneg (abs_nonneg _) p)
  have h3 : 0 ≤ if (μ (openBallAt d L)).toReal / volume.real (openBallAt d L) < 1 / 2 then
      (2 * L) ^ p * (volume.real (openBallAt d L) / 2) else 0 := by
    split_ifs
    · exact mul_nonneg (Real.rpow_nonneg (by positivity) p) (div_nonneg ENNReal.toReal_nonneg zero_le_two)
    · exact le_rfl
  exact add_nonneg (mul_nonneg h1 h2) h3

/-- Deterministic 3-piece `L^p` triangle decomposition of `uniformCost p euclid (openBallAt d L) μ`
into interior-cube uniform costs, weighted collar cost, and `ballRepairMajorant`. -/
theorem uniformCost_openBall_three_piece_le (hd : 3 ≤ d) {k : ℕ} (hk : 0 < k)
    {η L p : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1) (hL : 0 < L) (hp : 1 ≤ p)
    {μ : Measure (Vec d)} (hfin : μ (openBallAt d L) ≠ ∞) :
    let D := openBallAt d L
    let wL := collarWeight d k η L
    let μw := μ.withDensity (fun z => ENNReal.ofReal (wL z))
    (uniformCost p euclid D μ) ^ p⁻¹ ≤
      (∑ i ∈ interiorGridIdx d k, uniformCost p euclid (dilatedGridBox k L i) μ) ^ p⁻¹ +
        (weightedCost p euclid D wL μw) ^ p⁻¹ +
        (ballRepairMajorant d k η L p μ) ^ p⁻¹ := by
  classical
  dsimp only
  have hd0 : 0 < d := by omega
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
  let D : Set (Vec d) := openBallAt d L
  let U : Set (Vec d) := interiorUnion d k L
  let I : Finset (Fin d → Fin k) := interiorGridIdx d k
  let B : (Fin d → Fin k) → Set (Vec d) := dilatedGridBox k L
  let wL : Vec d → ℝ := collarWeight d k η L
  let μw : Measure (Vec d) := μ.withDensity (fun z => ENNReal.ofReal (wL z))
  let Mw : ℝ := ∫ z in D, wL z
  let aBox : (Fin d → Fin k) → ℝ := fun i => (μ (B i)).toReal / volume.real (B i)
  let aCol : ℝ := (μw D).toReal / Mw
  let aBall : ℝ := (μ D).toReal / volume.real D
  let u : Vec d → ℝ := intermediateDensity d k η L μ
  have hD_meas : MeasurableSet D := measurableSet_openBallAt d L
  have hU_meas : MeasurableSet U := interiorUnion_measurable d k L
  have hU_sub_D : U ⊆ D := interiorUnion_subset_openBallAt hL
  have hD_vol_pos : 0 < volume.real D := openBall_volume_pos d hL
  have hD_vol_fin : (volume : Measure (Vec d)) D ≠ ∞ := volume_openBallAt_ne_top_of_pos d hL
  have hD_vol_ne0 : (volume : Measure (Vec d)) D ≠ 0 := by
    intro h0; rw [measureReal_def, h0, ENNReal.toReal_zero] at hD_vol_pos; exact lt_irrefl 0 hD_vol_pos
  have hB_side_pos : 0 < 2 * L / (k : ℝ) := by positivity
  have hB_vol_pos : ∀ i, 0 < volume.real (B i) := fun i => by
    change 0 < volume.real (box (boxSubCorner (fun _ => -L) (2 * L) k i) (2 * L / (k : ℝ)))
    rw [box_real_volume _ hB_side_pos.le]
    exact pow_pos hB_side_pos d
  have hB_vol_ne0 : ∀ i, (volume : Measure (Vec d)) (B i) ≠ 0 := fun i => by
    intro h0
    have hpos := hB_vol_pos i
    rw [measureReal_def, h0, ENNReal.toReal_zero] at hpos
    exact lt_irrefl 0 hpos
  have hB_vol_fin : ∀ i, (volume : Measure (Vec d)) (B i) ≠ ∞ := fun i => box_volume_finite _ _
  have hB_sub_D : ∀ i ∈ I, B i ⊆ D := fun i hi => dilatedGridBox_subset_openBallAt hL hi
  have hB_disj : Pairwise (fun i₁ i₂ => Disjoint (B i₁) (B i₂)) := dilatedGridBox_disjoint hk hL
  have hMw_pos : 0 < Mw := lt_of_lt_of_le (mul_pos hη0 hD_vol_pos) (collarWeight_integral_ge hη0 hη1 hL)
  have hMw_wd : ((volume : Measure (Vec d)).restrict D).withDensity (fun z => ENNReal.ofReal (wL z))
      Set.univ = ENNReal.ofReal Mw := by
    have : IsFiniteMeasure ((volume : Measure (Vec d)).restrict D) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.mpr hD_vol_fin⟩
    have hint_w : IntegrableOn wL D := by
      refine Integrable.of_bound (measurable_collarWeight d k η L).aestronglyMeasurable 1
        (ae_of_all _ fun y => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (collarWeight_nonneg hη0 hη1 y)]
      exact collarWeight_le_one hη1 y
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact (ofReal_integral_eq_lintegral_ofReal hint_w
      (ae_of_all _ fun y => collarWeight_nonneg hη0 hη1 y)).symm
  have hμw_le : μw D ≤ μ D := by
    dsimp only [μw]
    rw [withDensity_apply _ hD_meas]
    calc
      ∫⁻ y in D, ENNReal.ofReal (wL y) ∂μ
          ≤ ∫⁻ _ in D, (1 : ℝ≥0∞) ∂μ :=
            setLIntegral_mono' hD_meas fun y _ => by
              rw [← ENNReal.ofReal_one]
              exact ENNReal.ofReal_le_ofReal (collarWeight_le_one hη1 y)
      _ = μ D := by rw [setLIntegral_const, one_mul]
  have hμw_fin : μw D ≠ ∞ := ne_top_of_le_ne_top hfin hμw_le
  have hμB_fin : ∀ i ∈ I, μ (B i) ≠ ∞ := fun i hi =>
    ne_top_of_le_ne_top hfin (measure_mono (hB_sub_D i hi))
  -- Exact source decomposition of `μ.restrict D`
  have hsrc_decomp :
      μ.restrict D =
        (∑ i ∈ I, ENNReal.ofReal (1 - η) • μ.restrict (B i)) + μw.restrict D := by
    ext S hS
    rw [Measure.add_apply, Measure.finsetSum_apply]
    simp only [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply hS]
    have hdisjS : Set.Pairwise (I : Set (Fin d → Fin k)) (fun i₁ i₂ => Disjoint (S ∩ B i₁) (S ∩ B i₂)) :=
      fun i₁ _ i₂ _ hne => (hB_disj hne).mono Set.inter_subset_right Set.inter_subset_right
    have hsum_U : ∑ i ∈ I, μ (S ∩ B i) = μ (S ∩ U) := by
      rw [← measure_biUnion_finset hdisjS (fun i _ => hS.inter (dilatedGridBox_measurable k L i))]
      congr 1
      ext y
      simp only [U, interiorUnion, I, B, Set.mem_iUnion, Set.mem_inter_iff]
      tauto
    have hμw_S : μw (S ∩ D) = ENNReal.ofReal η * μ (S ∩ U) + μ ((S ∩ D) \ U) := by
      dsimp only [μw]
      rw [withDensity_apply _ (hS.inter hD_meas)]
      have hsplit : S ∩ D = (S ∩ U) ∪ ((S ∩ D) \ U) := by
        ext y
        simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_sdiff]
        constructor
        · rintro ⟨hyS, hyD⟩
          by_cases hyU : y ∈ U
          · exact Or.inl ⟨hyS, hyU⟩
          · exact Or.inr ⟨⟨hyS, hyD⟩, hyU⟩
        · rintro (⟨hyS, hyU⟩ | ⟨⟨hyS, hyD⟩, _⟩)
          · exact ⟨hyS, hU_sub_D hyU⟩
          · exact ⟨hyS, hyD⟩
      have hdisj2 : Disjoint (S ∩ U) ((S ∩ D) \ U) :=
        Set.disjoint_left.mpr fun _ h1 h2 => h2.2 h1.2
      conv_lhs => rw [hsplit]
      rw [lintegral_union ((hS.inter hD_meas).diff hU_meas) hdisj2]
      have h1 : ∫⁻ y in S ∩ U, ENNReal.ofReal (wL y) ∂μ = ENNReal.ofReal η * μ (S ∩ U) := by
        rw [← setLIntegral_const]
        refine setLIntegral_congr_fun (hS.inter hU_meas) fun y hy => ?_
        classical
        unfold wL collarWeight
        rw [if_pos hy.2]
      have h2 : ∫⁻ y in (S ∩ D) \ U, ENNReal.ofReal (wL y) ∂μ = μ ((S ∩ D) \ U) := by
        have hc := setLIntegral_const (μ := μ) (s := (S ∩ D) \ U) (1 : ℝ≥0∞)
        rw [one_mul] at hc
        rw [← hc]
        refine setLIntegral_congr_fun ((hS.inter hD_meas).diff hU_meas) fun y hy => ?_
        classical
        unfold wL collarWeight
        rw [if_neg hy.2, ENNReal.ofReal_one]
      rw [h1, h2]
    have hsplitD : S ∩ D = (S ∩ U) ∪ ((S ∩ D) \ U) := by
      ext y
      simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_sdiff]
      constructor
      · rintro ⟨hyS, hyD⟩
        by_cases hyU : y ∈ U
        · exact Or.inl ⟨hyS, hyU⟩
        · exact Or.inr ⟨⟨hyS, hyD⟩, hyU⟩
      · rintro (⟨hyS, hyU⟩ | ⟨⟨hyS, hyD⟩, _⟩)
        · exact ⟨hyS, hU_sub_D hyU⟩
        · exact ⟨hyS, hyD⟩
    have hdisj2 : Disjoint (S ∩ U) ((S ∩ D) \ U) :=
      Set.disjoint_left.mpr fun _ h1 h2 => h2.2 h1.2
    rw [← Finset.mul_sum, hsum_U, hμw_S, ← add_assoc, ← add_mul,
      ← ENNReal.ofReal_add (sub_nonneg.mpr hη1) hη0.le, show (1 - η) + η = 1 by ring,
      ENNReal.ofReal_one, one_mul, ← measure_union hdisj2 ((hS.inter hD_meas).diff hU_meas),
      ← hsplitD]
  -- Intermediate density measure `τ` and its exact decomposition
  let τ : Measure (Vec d) :=
    ((volume : Measure (Vec d)).restrict D).withDensity (fun y => ENNReal.ofReal (u y))
  have hu_meas : Measurable u := by
    unfold u intermediateDensity
    refine (measurable_const.mul (Finset.measurable_sum _ fun i _ =>
      measurable_const.indicator (dilatedGridBox_measurable k L i))).add
      ((measurable_collarWeight d k η L).mul measurable_const)
  have hu_nn : ∀ y, 0 ≤ u y := fun y => by
    unfold u intermediateDensity
    refine add_nonneg (mul_nonneg (sub_nonneg.mpr hη1) (Finset.sum_nonneg fun i _ => ?_))
      (mul_nonneg (collarWeight_nonneg hη0 hη1 y) (div_nonneg ENNReal.toReal_nonneg hMw_pos.le))
    by_cases hy : y ∈ dilatedGridBox k L i
    · rw [Set.indicator_of_mem hy]
      exact div_nonneg ENNReal.toReal_nonneg (hB_vol_pos i).le
    · rw [Set.indicator_of_notMem hy]
  have hτ_decomp :
      τ = (∑ i ∈ I, ENNReal.ofReal (1 - η) •
            ((μ (B i) / volume (B i)) • (volume : Measure (Vec d)).restrict (B i))) +
          weightedTarget D wL μw := by
    ext S hS
    dsimp only [τ]
    rw [withDensity_apply _ hS, Measure.restrict_restrict hS, Measure.add_apply, Measure.finsetSum_apply]
    have hsplit_u : ∀ y, ENNReal.ofReal (u y) =
        (∑ i ∈ I, ENNReal.ofReal (1 - η) *
          (B i).indicator (fun _ => ENNReal.ofReal (aBox i)) y) +
        ENNReal.ofReal aCol * ENNReal.ofReal (wL y) := fun y => by
      have hterm1_nn : 0 ≤ (1 - η) * ∑ i ∈ I, (B i).indicator (fun _ => aBox i) y := by
        refine mul_nonneg (sub_nonneg.mpr hη1) (Finset.sum_nonneg fun i _ => ?_)
        by_cases hy : y ∈ B i
        · rw [Set.indicator_of_mem hy]; exact div_nonneg ENNReal.toReal_nonneg (hB_vol_pos i).le
        · rw [Set.indicator_of_notMem hy]
      have hterm2_nn : 0 ≤ wL y * aCol :=
        mul_nonneg (collarWeight_nonneg hη0 hη1 y) (div_nonneg ENNReal.toReal_nonneg hMw_pos.le)
      dsimp only [u, intermediateDensity]
      rw [ENNReal.ofReal_add hterm1_nn hterm2_nn,
        ENNReal.ofReal_mul (sub_nonneg.mpr hη1),
        ENNReal.ofReal_sum_of_nonneg (fun i _ => by
          by_cases hy : y ∈ B i
          · rw [Set.indicator_of_mem hy]; exact div_nonneg ENNReal.toReal_nonneg (hB_vol_pos i).le
          · rw [Set.indicator_of_notMem hy]),
        Finset.mul_sum, ENNReal.ofReal_mul (collarWeight_nonneg hη0 hη1 y), mul_comm (ENNReal.ofReal (wL y))]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      congr 1
      by_cases hy : y ∈ B i
      · simp [Set.indicator_of_mem hy, aBox]
      · simp [Set.indicator_of_notMem hy]
    simp_rw [hsplit_u]
    have hm1 : Measurable (fun y => ∑ i ∈ I, ENNReal.ofReal (1 - η) *
        (B i).indicator (fun _ => ENNReal.ofReal (aBox i)) y) :=
      Finset.measurable_sum _ fun i _ =>
        measurable_const.mul (measurable_const.indicator (dilatedGridBox_measurable k L i))
    have hm2 : Measurable (fun y => ENNReal.ofReal aCol * ENNReal.ofReal (wL y)) :=
      measurable_const.mul (measurable_collarWeight d k η L).ennreal_ofReal
    rw [lintegral_add_left hm1]
    have hsum_lint :
        ∫⁻ a in S ∩ D, ∑ i ∈ I, ENNReal.ofReal (1 - η) *
            (B i).indicator (fun _ => ENNReal.ofReal (aBox i)) a =
          ∑ i ∈ I, ∫⁻ a in S ∩ D, ENNReal.ofReal (1 - η) *
            (B i).indicator (fun _ => ENNReal.ofReal (aBox i)) a :=
      lintegral_finsetSum I fun i _ =>
        measurable_const.mul (measurable_const.indicator (dilatedGridBox_measurable k L i))
    rw [hsum_lint]
    congr 1
    · refine Finset.sum_congr rfl fun i hi => ?_
      rw [lintegral_const_mul _ (measurable_const.indicator (dilatedGridBox_measurable k L i)),
        lintegral_indicator (dilatedGridBox_measurable k L i),
        Measure.restrict_restrict (dilatedGridBox_measurable k L i),
        setLIntegral_const]
      have hinter : dilatedGridBox k L i ∩ (S ∩ D) = S ∩ B i := by
        ext y
        simp only [Set.mem_inter_iff]
        exact ⟨fun ⟨hyB, hyS, _⟩ => ⟨hyS, hyB⟩, fun ⟨hyS, hyB⟩ => ⟨hyB, hyS, hB_sub_D i hi hyB⟩⟩
      have hrat_eq : ENNReal.ofReal (aBox i) = μ (B i) / volume (B i) := by
        dsimp only [aBox]
        rw [ENNReal.ofReal_div_of_pos (hB_vol_pos i), ENNReal.ofReal_toReal (hμB_fin i hi),
          measureReal_def, ENNReal.ofReal_toReal (hB_vol_fin i)]
      simp only [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply hS, hinter, hrat_eq]
    · unfold weightedTarget
      rw [lintegral_const_mul _ (measurable_collarWeight d k η L).ennreal_ofReal,
        Measure.smul_apply, smul_eq_mul, withDensity_apply _ hS, Measure.restrict_restrict hS,
        hMw_wd]
      congr 1
      dsimp only [aCol]
      rw [ENNReal.ofReal_div_of_pos hMw_pos, ENNReal.ofReal_toReal hμw_fin]
  -- Equal masses of `μ.restrict D`, `τ`, and `(μ D / volume D) • volume.restrict D`
  let ν : Measure (Vec d) := (μ D / volume D) • (volume : Measure (Vec d)).restrict D
  have hmass_μτ : (μ.restrict D) Set.univ = τ Set.univ := by
    rw [hsrc_decomp, hτ_decomp, Measure.add_apply, Measure.add_apply,
      Measure.finsetSum_apply, Measure.finsetSum_apply]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ,
        ENNReal.div_mul_cancel (hB_vol_ne0 i) (hB_vol_fin i)]
    · unfold weightedTarget
      simp only [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ, hMw_wd,
        ENNReal.div_mul_cancel (ENNReal.ofReal_pos.mpr hMw_pos).ne' ENNReal.ofReal_ne_top]
  have hmass_τν : τ Set.univ = ν Set.univ := by
    rw [← hmass_μτ]
    simp only [ν, Measure.restrict_apply_univ, Measure.smul_apply, smul_eq_mul,
      ENNReal.div_mul_cancel hD_vol_ne0 hD_vol_fin]
  -- Compact support `Kset = closedCubeAt (-L) (2 * L)`
  let Kset : Set (Vec d) := closedCubeAt (fun _ : Fin d => -L) (2 * L)
  have hK_cpt : IsCompact Kset := isCompact_univ_pi fun _ => isCompact_Icc
  have hD_sub_K : D ⊆ Kset := fun y hy j _ => by
    have hj := mem_box.mp (openBallAt_subset_cubeBox hL hy) j
    exact ⟨hj.1, hj.2.le⟩
  have hae_of_restrict_sub : ∀ (m : Measure (Vec d)) (S : Set (Vec d)),
      MeasurableSet S → S ⊆ Kset → ∀ᵐ x ∂(m.restrict S), x ∈ Kset :=
    fun m S hS hSK => (ae_restrict_mem hS).mono fun _ hx => hSK hx
  have hae_μ : ∀ᵐ x ∂(μ.restrict D), x ∈ Kset := hae_of_restrict_sub μ D hD_meas hD_sub_K
  have hae_ν : ∀ᵐ x ∂ν, x ∈ Kset :=
    Measure.ae_smul_measure (hae_of_restrict_sub volume D hD_meas hD_sub_K) _
  have hae_τ : ∀ᵐ x ∂τ, x ∈ Kset := by
    dsimp only [τ]
    have hnull : ((volume.restrict D).withDensity (fun y => ENNReal.ofReal (u y))) Ksetᶜ = 0 := by
      rw [withDensity_apply _ hK_cpt.measurableSet.compl]
      have h0 : (volume.restrict D) Ksetᶜ = 0 := by
        rw [Measure.restrict_apply hK_cpt.measurableSet.compl]
        have hempty : Ksetᶜ ∩ D = ∅ := Set.eq_empty_iff_forall_notMem.mpr
          fun x ⟨hx1, hx2⟩ => hx1 (hD_sub_K hx2)
        rw [hempty, measure_empty]
      exact setLIntegral_measure_zero _ _ h0
    exact ae_iff.mpr hnull
  have : IsFiniteMeasure (μ.restrict D) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.mpr hfin⟩
  have : IsFiniteMeasure τ := ⟨hmass_μτ ▸ measure_lt_top (μ.restrict D) Set.univ⟩
  have : IsFiniteMeasure ν := ⟨hmass_τν ▸ measure_lt_top τ Set.univ⟩
  -- Triangle inequality: `uniformCost D μ ^ p⁻¹ ≤ (cost μ.restrict D → τ)^p⁻¹ + (cost τ → ν)^p⁻¹`
  have htri := root_transportCost_triangle (K := Kset) (p := p) (dist := euclid)
    (μ := μ.restrict D) (η := τ) (ν := ν)
    (N := ((μ.restrict D).real Set.univ).toNNReal)
    hK_cpt hp_pos euclid_continuous_pair euclid_nonneg_pair euclid_triangle_pair
    hae_μ hae_τ hae_ν hmass_μτ hmass_τν (Real.le_coe_toNNReal _)
  have hroot_eq : ∀ x : ℝ, root p x = x ^ p⁻¹ := fun x => by simp [root, max_eq_right hp]
  simp only [hroot_eq] at htri
  -- Piece 1 + Piece 2: bound `transportCost p euclid (μ.restrict D) τ` via `transportCost_finset_sum_le`
  let ι := Option {i : Fin d → Fin k // i ∈ I}
  let src : ι → Measure (Vec d) := fun o => match o with
    | none => μw.restrict D
    | some idx => ENNReal.ofReal (1 - η) • μ.restrict (B idx.1)
  let tgt : ι → Measure (Vec d) := fun o => match o with
    | none => weightedTarget D wL μw
    | some idx => ENNReal.ofReal (1 - η) • ((μ (B idx.1) / volume (B idx.1)) •
        (volume : Measure (Vec d)).restrict (B idx.1))
  have hsrc_fin : ∀ o : ι, IsFiniteMeasure (src o) := fun o => match o with
    | none => ⟨by simp [src, lt_top_iff_ne_top.mpr hμw_fin]⟩
    | some idx => ⟨by
        simp only [src, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lt_top_iff_ne_top.mpr (hμB_fin idx.1 idx.2))⟩
  have htgt_mass : ∀ o : ι, src o Set.univ = tgt o Set.univ := fun o => match o with
    | none => by
        simp only [src, tgt, weightedTarget, Measure.restrict_apply_univ, Measure.smul_apply,
          smul_eq_mul, hMw_wd,
          ENNReal.div_mul_cancel (ENNReal.ofReal_pos.mpr hMw_pos).ne' ENNReal.ofReal_ne_top]
    | some idx => by
        simp only [src, tgt, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ,
          ENNReal.div_mul_cancel (hB_vol_ne0 idx.1) (hB_vol_fin idx.1)]
  have htgt_fin : ∀ o : ι, IsFiniteMeasure (tgt o) := fun o =>
    ⟨htgt_mass o ▸ (hsrc_fin o).measure_univ_lt_top⟩
  have hsrc_K : ∀ o : ι, ∀ᵐ x ∂(src o), x ∈ Kset := fun o => match o with
    | none => hae_of_restrict_sub μw D hD_meas hD_sub_K
    | some idx => Measure.ae_smul_measure
        (hae_of_restrict_sub μ (B idx.1) (dilatedGridBox_measurable k L idx.1)
          ((hB_sub_D idx.1 idx.2).trans hD_sub_K)) _
  have htgt_K : ∀ o : ι, ∀ᵐ x ∂(tgt o), x ∈ Kset := fun o => match o with
    | none => by
        dsimp only [tgt, weightedTarget]
        refine Measure.ae_smul_measure ?_ _
        have hnull : ((volume.restrict D).withDensity (fun y => ENNReal.ofReal (wL y))) Ksetᶜ = 0 := by
          rw [withDensity_apply _ hK_cpt.measurableSet.compl]
          have h0 : (volume.restrict D) Ksetᶜ = 0 := by
            rw [Measure.restrict_apply hK_cpt.measurableSet.compl]
            have hempty : Ksetᶜ ∩ D = ∅ := Set.eq_empty_iff_forall_notMem.mpr
              fun x ⟨hx1, hx2⟩ => hx1 (hD_sub_K hx2)
            rw [hempty, measure_empty]
          exact setLIntegral_measure_zero _ _ h0
        exact ae_iff.mpr hnull
    | some idx => Measure.ae_smul_measure (Measure.ae_smul_measure
        (hae_of_restrict_sub volume (B idx.1) (dilatedGridBox_measurable k L idx.1)
          ((hB_sub_D idx.1 idx.2).trans hD_sub_K)) _) _
  have hsum_src : ∑ o : ι, src o = μ.restrict D := by
    rw [Fintype.sum_option, add_comm, hsrc_decomp]
    congr 1
    exact Finset.sum_coe_sort I (fun i => ENNReal.ofReal (1 - η) • μ.restrict (B i))
  have hsum_tgt : ∑ o : ι, tgt o = τ := by
    rw [Fintype.sum_option, add_comm, hτ_decomp]
    congr 1
    exact Finset.sum_coe_sort I (fun i => ENNReal.ofReal (1 - η) •
      ((μ (B i) / volume (B i)) • (volume : Measure (Vec d)).restrict (B i)))
  have hstep12 : transportCost p euclid (μ.restrict D) τ ≤
      (∑ i ∈ I, uniformCost p euclid (B i) μ) + weightedCost p euclid D wL μw := by
    rw [← hsum_src, ← hsum_tgt]
    have hsubadd := transportCost_finset_sum_le hK_cpt hp_pos hsrc_K htgt_K htgt_mass
    refine hsubadd.trans ?_
    rw [Fintype.sum_option, add_comm]
    refine add_le_add ?_ (le_of_eq rfl)
    have hle_each : ∀ idx : {i : Fin d → Fin k // i ∈ I},
        transportCost p euclid (src (some idx)) (tgt (some idx)) ≤
          uniformCost p euclid (B idx.1) μ := by
      intro idx
      let : IsFiniteMeasure (μ.restrict (B idx.1)) :=
        ⟨by rw [Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.mpr (hμB_fin idx.1 idx.2)⟩
      have hmi : (μ.restrict (B idx.1)) Set.univ =
          ((μ (B idx.1) / volume (B idx.1)) • (volume : Measure (Vec d)).restrict (B idx.1)) Set.univ := by
        simp only [Measure.restrict_apply_univ, Measure.smul_apply, smul_eq_mul,
          ENNReal.div_mul_cancel (hB_vol_ne0 idx.1) (hB_vol_fin idx.1)]
      let : IsFiniteMeasure ((μ (B idx.1) / volume (B idx.1)) •
          (volume : Measure (Vec d)).restrict (B idx.1)) :=
        ⟨hmi ▸ measure_lt_top (μ.restrict (B idx.1)) Set.univ⟩
      have hsm := transportCost_smul_le hK_cpt hp_pos (sub_nonneg.mpr hη1)
        (hae_of_restrict_sub μ (B idx.1) (dilatedGridBox_measurable k L idx.1)
          ((hB_sub_D idx.1 idx.2).trans hD_sub_K))
        (Measure.ae_smul_measure (hae_of_restrict_sub volume (B idx.1)
          (dilatedGridBox_measurable k L idx.1) ((hB_sub_D idx.1 idx.2).trans hD_sub_K)) _)
        hmi
      have hnn := uniformCost_nonneg p euclid_nonneg_pair (B idx.1) μ
      exact hsm.trans (mul_le_of_le_one_left hnn (by linarith))
    calc
      ∑ idx : {i : Fin d → Fin k // i ∈ I},
          transportCost p euclid (src (some idx)) (tgt (some idx))
          ≤ ∑ idx : {i : Fin d → Fin k // i ∈ I}, uniformCost p euclid (B idx.1) μ :=
            Finset.sum_le_sum fun idx _ => hle_each idx
      _ = ∑ i ∈ I, uniformCost p euclid (B i) μ :=
            Finset.sum_coe_sort I (fun i => uniformCost p euclid (B i) μ)
  have hstep12_rpow : (transportCost p euclid (μ.restrict D) τ) ^ p⁻¹ ≤
      (∑ i ∈ I, uniformCost p euclid (B i) μ) ^ p⁻¹ + (weightedCost p euclid D wL μw) ^ p⁻¹ := by
    have h1 := Real.rpow_le_rpow (transportCost_nonneg p euclid_nonneg_pair _ _) hstep12
      (inv_nonneg.mpr hp_pos.le)
    exact h1.trans (rpow_inv_add_le hp
      (Finset.sum_nonneg fun _ _ => uniformCost_nonneg p euclid_nonneg_pair _ _)
      (weightedCost_nonneg p euclid_nonneg_pair _ _ _))
  -- Piece 3: bound `transportCost p euclid τ ν ≤ ballRepairMajorant d k η L p μ`
  have hstep3 : transportCost p euclid τ ν ≤ ballRepairMajorant d k η L p μ := by
    have hterm1_nn : 0 ≤ ballRepairConst d p * L ^ p *
        ((∑ i ∈ I, volume.real (B i) * |aBox i - 1| ^ p) +
          volume.real D * |aCol - 1| ^ p +
          volume.real D * |aBall - 1| ^ p) :=
      mul_nonneg (mul_nonneg (ballRepairConst_nonneg hd0 p) (Real.rpow_nonneg hL.le p))
        (add_nonneg (add_nonneg
          (Finset.sum_nonneg fun _ _ => mul_nonneg ENNReal.toReal_nonneg (Real.rpow_nonneg (abs_nonneg _) p))
          (mul_nonneg ENNReal.toReal_nonneg (Real.rpow_nonneg (abs_nonneg _) p)))
          (mul_nonneg ENNReal.toReal_nonneg (Real.rpow_nonneg (abs_nonneg _) p)))
    by_cases haBall : 1 / 2 ≤ aBall
    · have hnot_lt : ¬ aBall < 1 / 2 := not_lt.mpr haBall
      unfold ballRepairMajorant
      dsimp only
      rw [if_neg hnot_lt, add_zero]
      -- Identify `ν` as `(volume.restrict D).withDensity (ofReal ∘ const aBall)`
      have hν_wd : ν = ((volume : Measure (Vec d)).restrict D).withDensity
          (fun _ => ENNReal.ofReal aBall) := by
        dsimp only [ν, aBall]
        rw [withDensity_const, ENNReal.ofReal_div_of_pos hD_vol_pos,
          ENNReal.ofReal_toReal hfin, measureReal_def, ENNReal.ofReal_toReal hD_vol_fin]
      -- Pull back from `openBallAt d L` to `cubeBox d L`
      have hpull := transportCost_openBall_withDensity_le_cubeBox hd0 hp_pos.le hL
        (v := fun _ => aBall) hu_meas hu_nn measurable_const
        (fun _ => div_nonneg ENNReal.toReal_nonneg hD_vol_pos.le)
      rw [← hν_wd] at hpull
      -- Apply `CubeRepair.transportCost_box_repair` on `cubeBox d L = box (-L) (2 * L)`
      let uC : Vec d → ℝ := fun x => u (cubeToBall x) * ballJac d L x
      let vC : Vec d → ℝ := fun x => aBall * ballJac d L x
      have huC_meas : Measurable uC :=
        (hu_meas.comp continuous_cubeToBall.measurable).mul (measurable_ballJac d L)
      have hvC_meas : Measurable vC := measurable_const.mul (measurable_ballJac d L)
      have huC_nn : ∀ x ∈ cubeBox d L, 0 ≤ uC x := fun x _ =>
        mul_nonneg (hu_nn _) (ballJac_nonneg hd0 L x)
      have hb_pos : 0 < ballJacLow d / 2 := half_pos (ballJacLow_pos hd0)
      have hvC_ge : ∀ x ∈ cubeBox d L, ballJacLow d / 2 ≤ vC x := fun x _ => by
        dsimp only [vC]
        have h1 : (1 / 2 : ℝ) * ballJacLow d ≤ aBall * ballJac d L x :=
          mul_le_mul haBall (ballJacLow_le_ballJac d L x) (ballJacLow_pos hd0).le (by linarith)
        linarith
      -- Pointwise bound on `u y` (hence integrability of `uC`, `vC`, `|uC - vC|^p`)
      let M_u : ℝ := (1 - η) * (∑ i ∈ I, aBox i) + aCol
      have hu_le_M : ∀ y, u y ≤ M_u := fun y => by
        dsimp only [u, intermediateDensity, M_u]
        refine add_le_add (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_)
          (sub_nonneg.mpr hη1)) ?_
        · by_cases hy : y ∈ B i
          · rw [Set.indicator_of_mem hy]
          · rw [Set.indicator_of_notMem hy]; exact div_nonneg ENNReal.toReal_nonneg (hB_vol_pos i).le
        · exact mul_le_of_le_one_left (div_nonneg ENNReal.toReal_nonneg hMw_pos.le)
            (collarWeight_le_one hη1 y)
      have hfin_cb : (volume : Measure (Vec d)) (cubeBox d L) ≠ ∞ := box_volume_finite _ _
      have : IsFiniteMeasure ((volume : Measure (Vec d)).restrict (cubeBox d L)) :=
        ⟨by rw [Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.mpr hfin_cb⟩
      have huC_int : IntegrableOn uC (cubeBox d L) := by
        refine Integrable.of_bound huC_meas.aestronglyMeasurable (M_u * ballJacHigh d)
          (ae_of_all _ fun x => ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hu_nn _) (ballJac_nonneg hd0 L x))]
        exact mul_le_mul (hu_le_M _) (ballJac_le_ballJacHigh hd0 L x)
          (ballJac_nonneg hd0 L x) ((hu_nn 0).trans (hu_le_M 0))
      have hvC_int : IntegrableOn vC (cubeBox d L) := by
        refine Integrable.of_bound hvC_meas.aestronglyMeasurable (aBall * ballJacHigh d)
          (ae_of_all _ fun x => ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by linarith) (ballJac_nonneg hd0 L x))]
        exact mul_le_mul_of_nonneg_left (ballJac_le_ballJacHigh hd0 L x) (by linarith)
      have hLp_int : IntegrableOn (fun x => |uC x - vC x| ^ p) (cubeBox d L) := by
        have hmeas_Lp : Measurable (fun x => |uC x - vC x| ^ p) :=
          ((continuous_abs.rpow_const fun _ => Or.inr hp_pos.le).measurable).comp
            (huC_meas.sub hvC_meas)
        refine Integrable.of_bound hmeas_Lp.aestronglyMeasurable
          (((M_u + aBall) * ballJacHigh d) ^ p) (ae_of_all _ fun x => ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) p)]
        refine Real.rpow_le_rpow (abs_nonneg _) ?_ hp_pos.le
        have h1 : |uC x - vC x| ≤ uC x + vC x := by
          have := abs_sub (uC x) (vC x)
          rwa [abs_of_nonneg (mul_nonneg (hu_nn _) (ballJac_nonneg hd0 L x)),
            abs_of_nonneg (mul_nonneg (by linarith) (ballJac_nonneg hd0 L x))] at this
        have h2 : uC x ≤ M_u * ballJacHigh d :=
          mul_le_mul (hu_le_M _) (ballJac_le_ballJacHigh hd0 L x)
            (ballJac_nonneg hd0 L x) ((hu_nn 0).trans (hu_le_M 0))
        have h3 : vC x ≤ aBall * ballJacHigh d :=
          mul_le_mul_of_nonneg_left (ballJac_le_ballJacHigh hd0 L x) (by linarith)
        linarith
      -- Equal total integral of `uC` and `vC` on `cubeBox d L`
      have hmass_uv : ∫ x in cubeBox d L, uC x = ∫ x in cubeBox d L, vC x := by
        rw [setIntegral_cubeBox_ballJac_eq hd0 hL hu_meas hu_nn,
          setIntegral_cubeBox_ballJac_eq hd0 hL measurable_const (fun _ => by linarith)]
        have : IsFiniteMeasure ((volume : Measure (Vec d)).restrict D) :=
          ⟨by rw [Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.mpr hD_vol_fin⟩
        have hu_intD : IntegrableOn u D := by
          refine Integrable.of_bound hu_meas.aestronglyMeasurable M_u (ae_of_all _ fun y => ?_)
          rw [Real.norm_eq_abs, abs_of_nonneg (hu_nn y)]
          exact hu_le_M y
        have hlu : ∫ y in D, u y = (τ Set.univ).toReal := by
          dsimp only [τ]
          rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
            ← ofReal_integral_eq_lintegral_ofReal hu_intD (ae_of_all _ hu_nn),
            ENNReal.toReal_ofReal (setIntegral_nonneg hD_meas fun y _ => hu_nn y)]
        have hlv : ∫ _ in D, aBall = (ν Set.univ).toReal := by
          rw [setIntegral_const, smul_eq_mul, hν_wd, withDensity_apply _ MeasurableSet.univ,
            Measure.restrict_univ, setLIntegral_const, ENNReal.toReal_mul,
            ENNReal.toReal_ofReal (by linarith), measureReal_def, mul_comm]
        rw [hlu, hlv, hmass_τν]
      have hrep := transportCost_box_repair (c := fun _ : Fin d => -L) (r := 2 * L)
        (b := ballJacLow d / 2) (p := p) (by positivity) hb_pos hp
        huC_meas hvC_meas huC_nn hvC_ge huC_int hvC_int hLp_int hmass_uv
      -- Transfer `∫_{cubeBox d L} |uC - vC|^p` back to `openBallAt d L`
      have hLp_pull : ∫ x in cubeBox d L, |uC x - vC x| ^ p ≤
          (ballJacHigh d) ^ (p - 1) * ∫ y in D, |u y - aBall| ^ p := by
        have hpt_J : ∀ x, |uC x - vC x| ^ p ≤
            (ballJacHigh d) ^ (p - 1) * (|u (cubeToBall x) - aBall| ^ p * ballJac d L x) := fun x => by
          have hJ_pos : 0 < ballJac d L x :=
            lt_of_lt_of_le (ballJacLow_pos hd0) (ballJacLow_le_ballJac d L x)
          have hsub_mul : |uC x - vC x| ^ p = |u (cubeToBall x) - aBall| ^ p * (ballJac d L x) ^ p := by
            dsimp only [uC, vC]
            rw [← sub_mul, abs_mul, abs_of_pos hJ_pos, Real.mul_rpow (abs_nonneg _) hJ_pos.le]
          have hJ_pow : (ballJac d L x) ^ p ≤ (ballJacHigh d) ^ (p - 1) * ballJac d L x := by
            have h1 : (ballJac d L x) ^ p = (ballJac d L x) ^ (p - 1) * ballJac d L x := by
              conv_lhs => rw [show p = (p - 1) + 1 by ring]
              rw [Real.rpow_add hJ_pos, Real.rpow_one]
            rw [h1]
            exact mul_le_mul_of_nonneg_right
              (Real.rpow_le_rpow hJ_pos.le (ballJac_le_ballJacHigh hd0 L x) (sub_nonneg.mpr hp))
              hJ_pos.le
          rw [hsub_mul]
          calc
            |u (cubeToBall x) - aBall| ^ p * (ballJac d L x) ^ p
                ≤ |u (cubeToBall x) - aBall| ^ p * ((ballJacHigh d) ^ (p - 1) * ballJac d L x) :=
                  mul_le_mul_of_nonneg_left hJ_pow (Real.rpow_nonneg (abs_nonneg _) p)
            _ = (ballJacHigh d) ^ (p - 1) * (|u (cubeToBall x) - aBall| ^ p * ballJac d L x) := by ring
        have hmeas_rhs : Measurable (fun y => |u y - aBall| ^ p) :=
          ((continuous_abs.rpow_const fun _ => Or.inr hp_pos.le).measurable).comp
            (hu_meas.sub measurable_const)
        have hint_rhs : IntegrableOn (fun x => |u (cubeToBall x) - aBall| ^ p * ballJac d L x)
            (cubeBox d L) := by
          refine Integrable.of_bound
            ((hmeas_rhs.comp continuous_cubeToBall.measurable).mul (measurable_ballJac d L)).aestronglyMeasurable
            ((M_u + aBall) ^ p * ballJacHigh d) (ae_of_all _ fun x => ?_)
          rw [Real.norm_eq_abs, abs_of_nonneg
            (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) p) (ballJac_nonneg hd0 L x))]
          refine mul_le_mul (Real.rpow_le_rpow (abs_nonneg _) ?_ hp_pos.le)
            (ballJac_le_ballJacHigh hd0 L x) (ballJac_nonneg hd0 L x)
            (Real.rpow_nonneg (by linarith [hu_nn 0, hu_le_M 0]) p)
          have h1 := abs_sub (u (cubeToBall x)) aBall
          have haBall_abs : |aBall| = aBall := abs_of_nonneg (by linarith)
          rw [abs_of_nonneg (hu_nn _), haBall_abs] at h1
          linarith [hu_le_M (cubeToBall x)]
        calc
          ∫ x in cubeBox d L, |uC x - vC x| ^ p
              ≤ ∫ x in cubeBox d L,
                  (ballJacHigh d) ^ (p - 1) * (|u (cubeToBall x) - aBall| ^ p * ballJac d L x) :=
                integral_mono hLp_int (hint_rhs.const_mul _) hpt_J
          _ = (ballJacHigh d) ^ (p - 1) *
                ∫ x in cubeBox d L, |u (cubeToBall x) - aBall| ^ p * ballJac d L x :=
                integral_const_mul _ _
          _ = (ballJacHigh d) ^ (p - 1) * ∫ y in D, |u y - aBall| ^ p := by
                rw [setIntegral_cubeBox_ballJac_eq hd0 hL hmeas_rhs
                  (fun _ => Real.rpow_nonneg (abs_nonneg _) p)]
      -- Bound `∫ y in D, |u y - aBall|^p` by splitting `D = (⋃ i ∈ I, B i) ∪ (D \ U)`
      have hLp_D : ∫ y in D, |u y - aBall| ^ p ≤
          (4 : ℝ) ^ (p - 1) *
            ((∑ i ∈ I, volume.real (B i) * |aBox i - 1| ^ p) +
              volume.real D * |aCol - 1| ^ p +
              volume.real D * |aBall - 1| ^ p) := by
        have : IsFiniteMeasure ((volume : Measure (Vec d)).restrict D) :=
          ⟨by rw [Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.mpr hD_vol_fin⟩
        have hmeas_D : Measurable (fun y => |u y - aBall| ^ p) :=
          ((continuous_abs.rpow_const fun _ => Or.inr hp_pos.le).measurable).comp
            (hu_meas.sub measurable_const)
        have hint_D : IntegrableOn (fun y => |u y - aBall| ^ p) D := by
          refine Integrable.of_bound hmeas_D.aestronglyMeasurable ((M_u + aBall) ^ p)
            (ae_of_all _ fun y => ?_)
          rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) p)]
          refine Real.rpow_le_rpow (abs_nonneg _) ?_ hp_pos.le
          have h1 := abs_sub (u y) aBall
          have haBall_abs : |aBall| = aBall := abs_of_nonneg (by linarith)
          rw [abs_of_nonneg (hu_nn y), haBall_abs] at h1
          linarith [hu_le_M y]
        have hsplitD : D = U ∪ (D \ U) := (Set.union_sdiff_cancel hU_sub_D).symm
        have hdisjDU : Disjoint U (D \ U) := Set.disjoint_left.mpr fun _ h1 h2 => h2.2 h1
        have hint_U : ∫ y in U, |u y - aBall| ^ p =
            ∑ i ∈ I, ∫ y in B i, |u y - aBall| ^ p :=
          integral_biUnion_finset I (fun i _ => dilatedGridBox_measurable k L i)
            (fun i₁ _ i₂ _ hne => hB_disj hne)
            (fun i hi => hint_D.mono_set (hB_sub_D i hi))
        have hpiece_i : ∀ i ∈ I, ∫ y in B i, |u y - aBall| ^ p ≤
            (4 : ℝ) ^ (p - 1) * volume.real (B i) *
              (|aBox i - 1| ^ p + |aCol - 1| ^ p + |aBall - 1| ^ p) := fun i hi => by
          have hpt : ∀ y ∈ B i, |u y - aBall| ^ p ≤
              (4 : ℝ) ^ (p - 1) * (|aBox i - 1| ^ p + |aCol - 1| ^ p + |aBall - 1| ^ p) := by
            intro y hy
            have hyU : y ∈ U := Set.mem_iUnion₂.mpr ⟨i, hi, hy⟩
            have hsum_y : ∑ j ∈ I, (B j).indicator (fun _ => aBox j) y = aBox i := by
              rw [Finset.sum_eq_single i]
              · exact Set.indicator_of_mem hy _
              · intro j _ hji
                have hnot : y ∉ B j := Set.disjoint_left.mp (hB_disj hji.symm) hy
                exact Set.indicator_of_notMem hnot _
              · intro hnot; exact (hnot hi).elim
            have hw_y : collarWeight d k η L y = η := by
              classical
              unfold collarWeight
              rw [if_pos hyU]
            have hu_y : u y - aBall = (1 - η) * (aBox i - 1) + η * (aCol - 1) + (1 - aBall) := by
              dsimp only [u, intermediateDensity]
              rw [hsum_y, hw_y]
              change (1 - η) * aBox i + η * aCol - aBall = _
              ring
            have habs_le : |u y - aBall| ≤ |aBox i - 1| + |aCol - 1| + |aBall - 1| := by
              rw [hu_y]
              have h1η : |1 - η| = 1 - η := abs_of_nonneg (sub_nonneg.mpr hη1)
              have h1 : |(1 - η) * (aBox i - 1) + η * (aCol - 1) + (1 - aBall)| ≤
                  |(1 - η) * (aBox i - 1)| + |η * (aCol - 1)| + |1 - aBall| :=
                (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
              rw [abs_mul (1 - η), abs_mul η, h1η, abs_of_pos hη0, abs_sub_comm 1 aBall] at h1
              have hle1 : (1 - η) * |aBox i - 1| ≤ |aBox i - 1| :=
                mul_le_of_le_one_left (abs_nonneg _) (by linarith)
              have hle2 : η * |aCol - 1| ≤ |aCol - 1| :=
                mul_le_of_le_one_left (abs_nonneg _) hη1
              linarith
            exact (Real.rpow_le_rpow (abs_nonneg _) habs_le hp_pos.le).trans
              (four_pow_rpow_add3_le hp (abs_nonneg _) (abs_nonneg _) (abs_nonneg _))
          have h1 := setIntegral_mono_on (hint_D.mono_set (hB_sub_D i hi))
            (integrableOn_const (hB_vol_fin i)) (dilatedGridBox_measurable k L i) hpt
          rw [setIntegral_const, smul_eq_mul] at h1
          linarith
        have hpiece_diff : ∫ y in D \ U, |u y - aBall| ^ p ≤
            (4 : ℝ) ^ (p - 1) * volume.real (D \ U) * (|aCol - 1| ^ p + |aBall - 1| ^ p) := by
          have hpt : ∀ y ∈ D \ U, |u y - aBall| ^ p ≤
              (4 : ℝ) ^ (p - 1) * (|aCol - 1| ^ p + |aBall - 1| ^ p) := by
            intro y hy
            have hsum_y : ∑ j ∈ I, (B j).indicator (fun _ => aBox j) y = 0 := by
              refine Finset.sum_eq_zero fun j hj => ?_
              have hnot : y ∉ B j := fun h => hy.2 (Set.mem_iUnion₂.mpr ⟨j, hj, h⟩)
              exact Set.indicator_of_notMem hnot _
            have hw_y : collarWeight d k η L y = 1 := by
              classical
              unfold collarWeight
              rw [if_neg hy.2]
            have hu_y : u y - aBall = (aCol - 1) + (1 - aBall) := by
              dsimp only [u, intermediateDensity]
              rw [hsum_y, mul_zero, zero_add, hw_y, one_mul]
              change aCol - aBall = _
              ring
            have habs_le : |u y - aBall| ≤ 0 + |aCol - 1| + |aBall - 1| := by
              rw [hu_y, zero_add]
              calc
                |(aCol - 1) + (1 - aBall)| ≤ |aCol - 1| + |1 - aBall| := abs_add_le _ _
                _ = |aCol - 1| + |aBall - 1| := by rw [abs_sub_comm 1 aBall]
            have h3 := (Real.rpow_le_rpow (abs_nonneg _) habs_le hp_pos.le).trans
              (four_pow_rpow_add3_le hp le_rfl (abs_nonneg _) (abs_nonneg _))
            rw [Real.zero_rpow hp_pos.ne', zero_add] at h3
            exact h3
          have hfin_diff : (volume : Measure (Vec d)) (D \ U) ≠ ∞ :=
            ne_top_of_le_ne_top hD_vol_fin (measure_mono Set.sdiff_subset)
          have h1 := setIntegral_mono_on (hint_D.mono_set Set.sdiff_subset)
            (integrableOn_const hfin_diff) (hD_meas.diff hU_meas) hpt
          rw [setIntegral_const, smul_eq_mul] at h1
          linarith
        have hvol_sum : (∑ i ∈ I, volume.real (B i)) + volume.real (D \ U) = volume.real D := by
          have hvolU : volume.real U = ∑ i ∈ I, volume.real (B i) := by
            unfold U interiorUnion
            have hBf : ∀ i ∈ interiorGridIdx d k,
                (volume : Measure (Vec d)) (dilatedGridBox k L i) ≠ ∞ :=
              fun i _ => hB_vol_fin i
            rw [measureReal_def, measure_biUnion_finset (fun i₁ _ i₂ _ hne => hB_disj hne)
              (fun i _ => dilatedGridBox_measurable k L i),
              ENNReal.toReal_sum hBf]
            rfl
          rw [← hvolU, measureReal_def, measureReal_def, measureReal_def,
            ← ENNReal.toReal_add (ne_top_of_le_ne_top hD_vol_fin (measure_mono hU_sub_D))
              (ne_top_of_le_ne_top hD_vol_fin (measure_mono Set.sdiff_subset)),
            ← measure_union hdisjDU (hD_meas.diff hU_meas), ← hsplitD]
        have hunion_D : ∫ y in D, |u y - aBall| ^ p =
            (∑ i ∈ I, ∫ y in B i, |u y - aBall| ^ p) + ∫ y in D \ U, |u y - aBall| ^ p := by
          conv_lhs => rw [hsplitD]
          rw [setIntegral_union hdisjDU (hD_meas.diff hU_meas)
            (hint_D.mono_set hU_sub_D) (hint_D.mono_set Set.sdiff_subset), hint_U]
        rw [hunion_D]
        have hsum_bd :
            (∑ i ∈ I, ∫ y in B i, |u y - aBall| ^ p) ≤
              (4 : ℝ) ^ (p - 1) *
                ((∑ i ∈ I, volume.real (B i) * |aBox i - 1| ^ p) +
                  (∑ i ∈ I, volume.real (B i)) * |aCol - 1| ^ p +
                  (∑ i ∈ I, volume.real (B i)) * |aBall - 1| ^ p) := by
          calc
            ∑ i ∈ I, ∫ y in B i, |u y - aBall| ^ p
                ≤ ∑ i ∈ I, (4 : ℝ) ^ (p - 1) * volume.real (B i) *
                    (|aBox i - 1| ^ p + |aCol - 1| ^ p + |aBall - 1| ^ p) :=
                  Finset.sum_le_sum fun i hi => hpiece_i i hi
            _ = (4 : ℝ) ^ (p - 1) *
                  ((∑ i ∈ I, volume.real (B i) * |aBox i - 1| ^ p) +
                    (∑ i ∈ I, volume.real (B i)) * |aCol - 1| ^ p +
                    (∑ i ∈ I, volume.real (B i)) * |aBall - 1| ^ p) := by
                  simp_rw [mul_assoc, ← Finset.mul_sum, mul_add, Finset.sum_add_distrib,
                    ← Finset.sum_mul]
                  ring
        have hcomb :
            (4 : ℝ) ^ (p - 1) *
                ((∑ i ∈ I, volume.real (B i) * |aBox i - 1| ^ p) +
                  (∑ i ∈ I, volume.real (B i)) * |aCol - 1| ^ p +
                  (∑ i ∈ I, volume.real (B i)) * |aBall - 1| ^ p) +
              (4 : ℝ) ^ (p - 1) * volume.real (D \ U) * (|aCol - 1| ^ p + |aBall - 1| ^ p) =
            (4 : ℝ) ^ (p - 1) *
              ((∑ i ∈ I, volume.real (B i) * |aBox i - 1| ^ p) +
                volume.real D * |aCol - 1| ^ p +
                volume.real D * |aBall - 1| ^ p) := by
          rw [← hvol_sum]; ring
        linarith [hsum_bd, hpiece_diff]
      -- Combine pullback + `transportCost_box_repair` + `hLp_pull` + `hLp_D`
      have hcoef1_nn : 0 ≤ (3 : ℝ) ^ p * (cubeRepairConst d p * (2 * L) ^ p * (ballJacLow d / 2) ^ (1 - p)) :=
        mul_nonneg (Real.rpow_nonneg (by norm_num) p)
          (mul_nonneg (mul_nonneg (cubeRepairConst_nonneg d p) (Real.rpow_nonneg (by positivity) p))
            (Real.rpow_nonneg hb_pos.le _))
      calc
        transportCost p euclid τ ν
            ≤ (3 : ℝ) ^ p * transportCost p euclid
                (boxDensity (fun _ : Fin d => -L) (2 * L) uC)
                (boxDensity (fun _ : Fin d => -L) (2 * L) vC) := hpull
        _ ≤ (3 : ℝ) ^ p * (cubeRepairConst d p * (2 * L) ^ p * (ballJacLow d / 2) ^ (1 - p) *
              ∫ x in cubeBox d L, |uC x - vC x| ^ p) :=
              mul_le_mul_of_nonneg_left hrep (Real.rpow_nonneg (by norm_num) p)
        _ = ((3 : ℝ) ^ p * (cubeRepairConst d p * (2 * L) ^ p * (ballJacLow d / 2) ^ (1 - p))) *
              ∫ x in cubeBox d L, |uC x - vC x| ^ p := by ring
        _ ≤ ((3 : ℝ) ^ p * (cubeRepairConst d p * (2 * L) ^ p * (ballJacLow d / 2) ^ (1 - p))) *
              ((ballJacHigh d) ^ (p - 1) *
                ((4 : ℝ) ^ (p - 1) *
                  ((∑ i ∈ I, volume.real (B i) * |aBox i - 1| ^ p) +
                    volume.real D * |aCol - 1| ^ p +
                    volume.real D * |aBall - 1| ^ p))) :=
              mul_le_mul_of_nonneg_left
                (hLp_pull.trans (mul_le_mul_of_nonneg_left hLp_D (Real.rpow_nonneg (ballJacHigh_pos hd0).le _)))
                hcoef1_nn
        _ = ballRepairConst d p * L ^ p *
              ((∑ i ∈ I, volume.real (B i) * |aBox i - 1| ^ p) +
                volume.real D * |aCol - 1| ^ p +
                volume.real D * |aBall - 1| ^ p) := by
              unfold ballRepairConst
              rw [Real.mul_rpow zero_le_two hL.le]
              ring
    · have haBall_lt : aBall < 1 / 2 := lt_of_not_ge haBall
      unfold ballRepairMajorant
      dsimp only
      rw [if_pos haBall_lt]
      have hdiam : ∀ x ∈ D, ∀ y ∈ D, euclid x y ≤ 2 * L := fun x hx y hy => by
        change euclideanNorm (x - y) ≤ 2 * L
        have h1 : euclideanNorm (x - y) ≤ euclideanNorm x + euclideanNorm y := by
          have hsub : x - y = x + (-y) := sub_eq_add_neg x y
          rw [hsub]
          exact (euclideanNorm_add_le x (-y)).trans_eq (by rw [euclideanNorm_neg])
        have hx' : euclideanNorm x < L := hx
        have hy' : euclideanNorm y < L := hy
        linarith
      have hae_τD : ∀ᵐ x ∂τ, x ∈ D := by
        dsimp only [τ]
        have hnull : ((volume.restrict D).withDensity (fun y => ENNReal.ofReal (u y))) Dᶜ = 0 := by
          rw [withDensity_apply _ hD_meas.compl]
          have h0 : (volume.restrict D) Dᶜ = 0 := by
            rw [Measure.restrict_apply hD_meas.compl, Set.compl_inter_self, measure_empty]
          exact setLIntegral_measure_zero _ _ h0
        exact ae_iff.mpr hnull
      have hae_νD : ∀ᵐ x ∂ν, x ∈ D := Measure.ae_smul_measure (ae_restrict_mem hD_meas) _
      have hbad := transportCost_le_subplan (π := (0 : Measure (Vec d × Vec d)))
        (μ := τ) (ν := ν) (dist := euclid) (p := p) (D := 2 * L)
        hmass_τν (by simp; exact bot_le) (by simp; exact bot_le)
        euclid_nonneg_pair hp_pos.le (euclid_continuous_pair.measurable.pow_const p)
        hD_meas hae_τD hae_νD hdiam
      simp only [Measure.coe_zero, Pi.zero_apply, tsub_zero, integral_zero_measure, zero_add] at hbad
      have hmass_le : (τ Set.univ).toReal ≤ volume.real D / 2 := by
        rw [← hmass_μτ, Measure.restrict_apply_univ]
        have hmul : (μ D).toReal = aBall * volume.real D := (div_mul_cancel₀ _ hD_vol_pos.ne').symm
        rw [hmul]
        nlinarith [hD_vol_pos]
      have hle_bad : transportCost p euclid τ ν ≤ (2 * L) ^ p * (volume.real D / 2) :=
        hbad.trans (mul_le_mul_of_nonneg_left hmass_le (Real.rpow_nonneg (by positivity) p))
      linarith [hterm1_nn]
  have hstep3_rpow := Real.rpow_le_rpow
    (transportCost_nonneg p euclid_nonneg_pair _ _) hstep3 (inv_nonneg.mpr hp_pos.le)
  change (transportCost p euclid (μ.restrict D) ν) ^ p⁻¹ ≤ _
  linarith [htri, hstep12_rpow, hstep3_rpow]

/-- Expectation of `ballRepairMajorant` per unit volume tends to `0` as `n → ∞` for any fixed
`k > 0` and `η ∈ (0, 1]`. -/
theorem ball_density_repair_tendsto {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {W : Motion d Ω} {Y : ℕ → Ω → Vec d}
    (hd : 5 ≤ d) {p η : ℝ} (hp : 1 ≤ p) (hη0 : 0 < η) (hη1 : η ≤ 1)
    {k : ℕ} (hk : 0 < k) (hs : BrownianSample P W Y (ballInitial d)) :
    (∀ᶠ n : ℕ in atTop,
      Integrable (fun ω => ballRepairMajorant d k η (ballLength d n) p
        (blowUp (ballLength d n) (ballOccupation W Y n ω))) P) ∧
    Tendsto (fun n : ℕ =>
      ((∫ ω, ballRepairMajorant d k η (ballLength d n) p
          (blowUp (ballLength d n) (ballOccupation W Y n ω)) ∂P) /
        volume.real (openBallAt d (ballLength d n))) ^ p⁻¹) atTop (𝓝 0) := by
  have : IsProbabilityMeasure P := brownianSample_isProbabilityMeasure hs
  have hd3 : 3 ≤ d := by omega
  have hd0 : 0 < d := by omega
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
  let cVol : ℝ := (volume (unitBall d)).toReal
  have hcVol_pos : 0 < cVol :=
    ENNReal.toReal_pos (volume_unitBall_pos d).ne' (volume_unitBall_ne_top d)
  let Bball : ℝ := cVol ^ (-p) * ballRpowMomentConst d cVol p
  have hBball_nn : 0 ≤ Bball :=
    mul_nonneg (Real.rpow_nonneg hcVol_pos.le _) (ballRpowMomentConst_pos hd3 hcVol_pos.le p).le
  let m : ℕ := Nat.ceil (p / 2)
  have hm_ge : p / 2 ≤ (m : ℝ) := Nat.le_ceil (p / 2)
  let BtailBall : ℝ := (2 : ℝ) ^ (2 * m) * cVol ^ (-(2 * m : ℝ)) * ballHigherMomentConst d cVol m
  have hBtailBall_nn : 0 ≤ BtailBall :=
    mul_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg hcVol_pos.le _))
      (ballHigherMomentConst_pos hd3 hcVol_pos.le m).le
  let Cdecay : ℝ :=
    ballRepairConst d p *
      (ballRpowMomentConst d 1 p * ((2 : ℝ) / (k : ℝ)) ^ (-(((d : ℝ) - 2) / 2) * p) +
        genBp d p η + Bball) +
      (2 : ℝ) ^ p * (BtailBall / 2)
  have hCdecay_nn : 0 ≤ Cdecay := by
    have h1 := ballRepairConst_nonneg hd0 p
    have h2 := (ballRpowMomentConst_pos hd3 zero_le_one p).le
    have h3 : 0 ≤ ((2 : ℝ) / (k : ℝ)) ^ (-(((d : ℝ) - 2) / 2) * p) :=
      Real.rpow_nonneg (by positivity) _
    have h4 := genBp_nonneg hd3 p hη0
    dsimp only [Cdecay]
    exact add_nonneg (mul_nonneg h1 (add_nonneg (add_nonneg (mul_nonneg h2 h3) h4) hBball_nn))
      (mul_nonneg (Real.rpow_nonneg zero_le_two p) (div_nonneg hBtailBall_nn zero_le_two))
  have hcore : ∀ n : ℕ, 0 < n → max 1 ((k : ℝ) / 2) ≤ ballLength d n →
      let L := ballLength d n
      Integrable (fun ω => ballRepairMajorant d k η L p
        (blowUp L (ballOccupation W Y n ω))) P ∧
      (∫ ω, ballRepairMajorant d k η L p
          (blowUp L (ballOccupation W Y n ω)) ∂P) / volume.real (openBallAt d L) ≤
        Cdecay * L ^ (p * (1 - ((d : ℝ) - 2) / 2)) := by
    intro n hn hLge
    dsimp only
    let L := ballLength d n
    have hL1 : 1 ≤ L := (le_max_left 1 ((k : ℝ) / 2)).trans hLge
    have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one hL1
    have h2Lk_ge1 : 1 ≤ 2 * L / (k : ℝ) := by
      have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
      have hLk : (k : ℝ) / 2 ≤ L := (le_max_right 1 ((k : ℝ) / 2)).trans hLge
      rw [one_le_div hk_pos]
      linarith
    have h2L_ge1 : 1 ≤ 2 * L := by linarith
    let D := openBallAt d L
    let I := interiorGridIdx d k
    let B : (Fin d → Fin k) → Set (Vec d) := dilatedGridBox k L
    let wL := collarWeight d k η L
    let ζ := fun ω => blowUp L (ballOccupation W Y n ω)
    let μw := fun ω => (ζ ω).withDensity (fun z => ENNReal.ofReal (wL z))
    let Mw : ℝ := ∫ z in D, wL z
    let aBox : (Fin d → Fin k) → Ω → ℝ := fun i ω => (ζ ω (B i)).toReal / volume.real (B i)
    let aCol : Ω → ℝ := fun ω => (μw ω D).toReal / Mw
    let aBall : Ω → ℝ := fun ω => (ζ ω D).toReal / volume.real D
    have hvolD_eq : volume.real D = L ^ d * cVol := ball_dilated_volume hL_pos
    have hvolD_pos : 0 < volume.real D := openBall_volume_pos d hL_pos
    have hvolD_le : volume D ≤ ENNReal.ofReal (cVol * L ^ d) := by
      have hfinD := volume_openBallAt_ne_top_of_pos d hL_pos
      rw [← ENNReal.ofReal_toReal hfinD, ← measureReal_def, hvolD_eq, mul_comm]
    -- 1. Interior box moments
    have hbox_mom : ∀ i ∈ I,
        Integrable (fun ω => |aBox i ω - 1| ^ p) P ∧
        ∫ ω, |aBox i ω - 1| ^ p ∂P ≤
          ballRpowMomentConst d 1 p * ((2 : ℝ) / (k : ℝ)) ^ (-(((d : ℝ) - 2) / 2) * p) *
            L ^ (-(((d : ℝ) - 2) / 2) * p) := fun i hi => by
      let r : ℝ := 2 * L / (k : ℝ)
      have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one h2Lk_ge1
      have hrd_pos : 0 < r ^ d := pow_pos hr_pos d
      have hvolB : volume.real (B i) = r ^ d := box_real_volume _ hr_pos.le
      have hmom := ball_blowUp_box_rpow_moment_le hd3 hs hn h2Lk_ge1 hp
        (dilatedGridBox_subset_openBallAt hL_pos hi)
      have hEq : (fun ω => |aBox i ω - 1| ^ p) =
          fun ω => (r ^ d) ^ (-p) * |(ζ ω (B i)).toReal - r ^ d| ^ p := by
        funext ω
        dsimp only [aBox]
        rw [hvolB, show (ζ ω (B i)).toReal / r ^ d - 1 =
            ((ζ ω (B i)).toReal - r ^ d) / r ^ d by field_simp [hrd_pos.ne'],
          abs_div, abs_of_pos hrd_pos, Real.div_rpow (abs_nonneg _) hrd_pos.le,
          div_eq_mul_inv, ← Real.rpow_neg hrd_pos.le, mul_comm]
      rw [hEq]
      refine ⟨hmom.1.const_mul _, ?_⟩
      rw [integral_const_mul]
      have hstep := mul_le_mul_of_nonneg_left hmom.2 (Real.rpow_nonneg (pow_nonneg hr_pos.le d) (-p))
      refine hstep.trans_eq ?_
      rw [← Real.rpow_natCast r d, ← Real.rpow_mul hr_pos.le]
      have hr_split : r = (2 / (k : ℝ)) * L := by dsimp only [r]; ring
      calc
        r ^ ((d : ℝ) * -p) * (ballRpowMomentConst d 1 p * r ^ ((((d : ℝ) + 2) / 2) * p))
            = ballRpowMomentConst d 1 p * (r ^ ((d : ℝ) * -p) * r ^ ((((d : ℝ) + 2) / 2) * p)) := by ring
        _ = ballRpowMomentConst d 1 p * r ^ (-(((d : ℝ) - 2) / 2) * p) := by
              rw [← Real.rpow_add hr_pos]; congr 2; ring
        _ = ballRpowMomentConst d 1 p * ((2 : ℝ) / (k : ℝ)) ^ (-(((d : ℝ) - 2) / 2) * p) *
              L ^ (-(((d : ℝ) - 2) / 2) * p) := by
              rw [hr_split, Real.mul_rpow (by positivity) hL_pos.le]; ring
    -- 2. Collar ratio moment via `ball_collar_general_moments` on `cubeBox d L`
    have hcol_mom : Integrable (fun ω => |aCol ω - 1| ^ p) P ∧
        ∫ ω, |aCol ω - 1| ^ p ∂P ≤ genBp d p η * L ^ (-(((d : ℝ) - 2) / 2) * p) := by
      have hgen := ball_collar_general_moments (k := k) hd3 hp hη0 hη1 hs hn h2L_ge1
        (c := fun _ => -L) (r := 2 * L) subset_rfl
      have hM_eq : weightMass (collarPullWeight d k η L) (cubeBox d L) = Mw :=
        setIntegral_cubeBox_ballJac_eq hd0 hL_pos (measurable_collarWeight d k η L)
          (collarWeight_nonneg hη0 hη1)
      have hηC_eq : ∀ ω, collarPullback d k η L (ζ ω) (cubeBox d L) = μw ω D := fun ω => by
        unfold collarPullback
        rw [Measure.map_apply continuous_ballToCube.measurable (measurableSet_cubeBox d L),
          withDensity_apply _ (continuous_ballToCube.measurable (measurableSet_cubeBox d L)),
          Measure.restrict_restrict (continuous_ballToCube.measurable (measurableSet_cubeBox d L)),
          show ballToCube ⁻¹' cubeBox d L ∩ D = D by
            ext y; simp only [Set.mem_inter_iff, Set.mem_preimage, and_iff_right_iff_imp]
            intro hy; exact openCube_subset_cubeBox hL_pos ((ballToCube_mem_openCube_iff y L).mpr hy)]
        dsimp only [μw]
        rw [withDensity_apply _ (measurableSet_openBallAt d L)]
      have hrat_eq : (fun ω => |aCol ω - 1| ^ p) =
          fun ω => |weightedRatio (collarPullWeight d k η L) (cubeBox d L)
            (collarPullback d k η L (ζ ω)) - 1| ^ p := by
        funext ω
        dsimp only [aCol, weightedRatio]
        rw [hM_eq, hηC_eq ω]
      rw [hrat_eq]
      have hexp_neg : -(((d : ℝ) - 2) / 2) * p ≤ 0 := by
        have hd3R : (3 : ℝ) ≤ d := by exact_mod_cast hd3
        nlinarith
      have h2mon : (2 * L) ^ (-(((d : ℝ) - 2) / 2) * p) ≤ L ^ (-(((d : ℝ) - 2) / 2) * p) :=
        Real.rpow_le_rpow_of_nonpos hL_pos (by linarith) hexp_neg
      exact ⟨hgen.1, hgen.2.1.trans (mul_le_mul_of_nonneg_left h2mon (genBp_nonneg hd3 p hη0))⟩
    -- 3. Whole-ball ratio moment and low-mass tail
    have hball_mom : Integrable (fun ω => |aBall ω - 1| ^ p) P ∧
        ∫ ω, |aBall ω - 1| ^ p ∂P ≤ Bball * L ^ (-(((d : ℝ) - 2) / 2) * p) := by
      have hmom := ball_blowUp_rpow_moment_le hd3 hs hn (measurableSet_openBallAt d L) subset_rfl
        hcVol_pos.le hL1 hp hvolD_le
      have hEq : (fun ω => |aBall ω - 1| ^ p) =
          fun ω => (volume.real D) ^ (-p) * |(ζ ω D).toReal - volume.real D| ^ p := by
        funext ω
        dsimp only [aBall]
        rw [show (ζ ω D).toReal / volume.real D - 1 =
            ((ζ ω D).toReal - volume.real D) / volume.real D by field_simp [hvolD_pos.ne'],
          abs_div, abs_of_pos hvolD_pos, Real.div_rpow (abs_nonneg _) hvolD_pos.le,
          div_eq_mul_inv, ← Real.rpow_neg hvolD_pos.le, mul_comm]
      rw [hEq]
      refine ⟨hmom.1.const_mul _, ?_⟩
      rw [integral_const_mul]
      have hstep := mul_le_mul_of_nonneg_left hmom.2 (Real.rpow_nonneg hvolD_pos.le (-p))
      refine hstep.trans_eq ?_
      rw [hvolD_eq, Real.mul_rpow (pow_nonneg hL_pos.le d) hcVol_pos.le,
        ← Real.rpow_natCast L d, ← Real.rpow_mul hL_pos.le]
      dsimp only [Bball]
      calc
        L ^ ((d : ℝ) * -p) * cVol ^ (-p) * (ballRpowMomentConst d cVol p * L ^ ((((d : ℝ) + 2) / 2) * p))
            = cVol ^ (-p) * ballRpowMomentConst d cVol p *
                (L ^ ((d : ℝ) * -p) * L ^ ((((d : ℝ) + 2) / 2) * p)) := by ring
        _ = cVol ^ (-p) * ballRpowMomentConst d cVol p * L ^ (-(((d : ℝ) - 2) / 2) * p) := by
              rw [← Real.rpow_add hL_pos]; congr 2; ring
    have hball_bad :
        Integrable (fun ω => if aBall ω < 1 / 2 then (2 * L) ^ p * (volume.real D / 2) else 0) P ∧
        ∫ ω, (if aBall ω < 1 / 2 then (2 * L) ^ p * (volume.real D / 2) else 0) ∂P ≤
          (2 : ℝ) ^ p * (BtailBall / 2) * volume.real D * L ^ (p * (1 - ((d : ℝ) - 2) / 2)) := by
      have hpart := ball_partition_law hd3 hs hn
      let ζ' : Ω → Measure (Vec d) := hpart.meas.mk ζ
      have hζ'_meas : Measurable ζ' := hpart.meas.measurable_mk
      have hζ'_ae : ζ =ᵐ[P] ζ' := hpart.meas.ae_eq_mk
      let Sbad : Set Ω := {ω | aBall ω < 1 / 2}
      let Sbad' : Set Ω := {ω | (ζ' ω D).toReal / volume.real D < 1 / 2}
      have hSbad'_meas : MeasurableSet Sbad' :=
        measurableSet_lt
          (((ENNReal.measurable_toReal.comp (Measure.measurable_coe (measurableSet_openBallAt d L))).comp
            hζ'_meas).div_const _)
          measurable_const
      set Cbad : ℝ := (2 * L) ^ p * (volume.real D / 2)
      have hCbad_nn : 0 ≤ Cbad := mul_nonneg (Real.rpow_nonneg (by positivity) p) (by positivity)
      have hbad_ae : (fun ω => if aBall ω < 1 / 2 then Cbad else 0) =ᵐ[P]
          Sbad'.indicator (fun _ => Cbad) := by
        filter_upwards [hζ'_ae] with ω hω
        dsimp only [aBall]
        by_cases hlt : (ζ ω D).toReal / volume.real D < 1 / 2
        · have hlt' : (ζ' ω D).toReal / volume.real D < 1 / 2 := by rwa [← hω]
          simp only [Sbad', Set.mem_ofPred_eq, hlt, hlt', if_true, Set.indicator_of_mem]
        · have hlt' : ¬ (ζ' ω D).toReal / volume.real D < 1 / 2 := by rwa [← hω]
          simp only [Sbad', Set.mem_ofPred_eq, hlt, hlt', if_false, Set.indicator_of_notMem,
            not_false_eq_true]
      have hSbad_eq : P Sbad = P Sbad' := by
        refine measure_congr ?_
        change ∀ᵐ ω ∂P, (ω ∈ Sbad ↔ ω ∈ Sbad')
        filter_upwards [hζ'_ae] with ω hω
        simp only [Sbad, Sbad', aBall, Set.mem_ofPred_eq, hω]
      have htail_le : (P Sbad).toReal ≤ BtailBall * L ^ (-(((d : ℝ) - 2) / 2) * p) := by
        have hδ : 0 < volume.real D / 2 := half_pos hvolD_pos
        have hsub_ev : Sbad ⊆ {ω | volume.real D / 2 ≤ |(ζ ω D).toReal - volume.real D|} := by
          intro ω hω
          change (ζ ω D).toReal / volume.real D < 1 / 2 at hω
          change volume.real D / 2 ≤ |(ζ ω D).toReal - volume.real D|
          have hlt := (div_lt_iff₀ hvolD_pos).mp hω
          have hle : volume.real D / 2 ≤ -((ζ ω D).toReal - volume.real D) := by linarith
          exact hle.trans (neg_le_abs _)
        have hmono : (P Sbad).toReal ≤
            (P {ω | volume.real D / 2 ≤ |(ζ ω D).toReal - volume.real D|}).toReal :=
          ENNReal.toReal_mono (measure_ne_top P _) (measure_mono hsub_ev)
        have hdev := ball_blowUp_dev_prob_le hd3 hs hn (measurableSet_openBallAt d L) subset_rfl
          hcVol_pos.le hL1 hδ hvolD_le m
        have hdev_eq :
            ballHigherMomentConst d cVol m * L ^ ((d + 2) * m) / (volume.real D / 2) ^ (2 * m) =
              BtailBall * L ^ (-(((d - 2) * m : ℕ) : ℝ)) := by
          rw [hvolD_eq, div_pow, mul_pow, ← pow_mul, div_div_eq_mul_div]
          have hpow_cVol : cVol ^ (-(2 * m : ℝ)) = (cVol ^ (2 * m))⁻¹ := by
            rw [Real.rpow_neg hcVol_pos.le, ← Real.rpow_natCast cVol (2 * m)]
            push_cast; rfl
          have hd2 : 2 ≤ d := by omega
          have hsub_d : ((d - 2 : ℕ) : ℝ) = (d : ℝ) - 2 := Nat.cast_sub hd2
          have hexp : (((d + 2) * m : ℕ) : ℝ) - ((d * (2 * m) : ℕ) : ℝ) =
              -(((d - 2) * m : ℕ) : ℝ) := by
            push_cast; rw [hsub_d]; ring
          dsimp only [BtailBall]
          rw [hpow_cVol, ← Real.rpow_natCast L ((d + 2) * m), ← Real.rpow_natCast L (d * (2 * m)),
            ← hexp, Real.rpow_sub hL_pos]
          field_simp [pow_ne_zero (2 * m) hcVol_pos.ne',
            (Real.rpow_pos_of_pos hL_pos _).ne']
        have hexp_le : -(((d - 2) * m : ℕ) : ℝ) ≤ -(((d : ℝ) - 2) / 2) * p := by
          have hd2 : 2 ≤ d := by omega
          have hsub_d : ((d - 2 : ℕ) : ℝ) = (d : ℝ) - 2 := Nat.cast_sub hd2
          have hd_nn : (0 : ℝ) ≤ (d : ℝ) - 2 := by
            have hd3R : (3 : ℝ) ≤ d := by exact_mod_cast hd3
            linarith
          push_cast; rw [hsub_d]; nlinarith
        have hLmono : L ^ (-(((d - 2) * m : ℕ) : ℝ)) ≤ L ^ (-(((d : ℝ) - 2) / 2) * p) :=
          Real.rpow_le_rpow_of_exponent_le hL1 hexp_le
        calc
          (P Sbad).toReal
              ≤ ballHigherMomentConst d cVol m * L ^ ((d + 2) * m) / (volume.real D / 2) ^ (2 * m) :=
                hmono.trans hdev
          _ = BtailBall * L ^ (-(((d - 2) * m : ℕ) : ℝ)) := hdev_eq
          _ ≤ BtailBall * L ^ (-(((d : ℝ) - 2) / 2) * p) :=
                mul_le_mul_of_nonneg_left hLmono hBtailBall_nn
      refine ⟨((integrable_const Cbad).indicator hSbad'_meas).congr hbad_ae.symm, ?_⟩
      rw [integral_congr_ae hbad_ae, integral_indicator_const _ hSbad'_meas, smul_eq_mul,
        Measure.real, ← hSbad_eq]
      calc
        (P Sbad).toReal * Cbad
            ≤ (BtailBall * L ^ (-(((d : ℝ) - 2) / 2) * p)) * Cbad :=
              mul_le_mul_of_nonneg_right htail_le hCbad_nn
        _ = (2 : ℝ) ^ p * (BtailBall / 2) * volume.real D *
              (L ^ p * L ^ (-(((d : ℝ) - 2) / 2) * p)) := by
              dsimp only [Cbad]; rw [Real.mul_rpow zero_le_two hL_pos.le]; ring
        _ = (2 : ℝ) ^ p * (BtailBall / 2) * volume.real D * L ^ (p * (1 - ((d : ℝ) - 2) / 2)) := by
              rw [← Real.rpow_add hL_pos]; congr 2; ring
    -- Assemble integrability and expectation bound for `ballRepairMajorant`
    have hsum1_int : Integrable (fun ω => ∑ i ∈ I, volume.real (B i) * |aBox i ω - 1| ^ p) P :=
      integrable_finsetSum I fun i hi => (hbox_mom i hi).1.const_mul _
    have hcol_c_int : Integrable (fun ω => volume.real D * |aCol ω - 1| ^ p) P :=
      hcol_mom.1.const_mul _
    have hball_c_int : Integrable (fun ω => volume.real D * |aBall ω - 1| ^ p) P :=
      hball_mom.1.const_mul _
    have hsum12_int : Integrable (fun ω => (∑ i ∈ I, volume.real (B i) * |aBox i ω - 1| ^ p) +
        volume.real D * |aCol ω - 1| ^ p) P := hsum1_int.add hcol_c_int
    have hterm1_int : Integrable (fun ω => ballRepairConst d p * L ^ p *
        ((∑ i ∈ I, volume.real (B i) * |aBox i ω - 1| ^ p) +
          volume.real D * |aCol ω - 1| ^ p +
          volume.real D * |aBall ω - 1| ^ p)) P :=
      (hsum12_int.add hball_c_int).const_mul _
    refine ⟨hterm1_int.add hball_bad.1, ?_⟩
    rw [div_le_iff₀ hvolD_pos]
    unfold ballRepairMajorant
    dsimp only
    rw [integral_add hterm1_int hball_bad.1, integral_const_mul,
      integral_add hsum12_int hball_c_int, integral_add hsum1_int hcol_c_int,
      integral_finsetSum I fun i hi => (hbox_mom i hi).1.const_mul _]
    simp_rw [integral_const_mul]
    have hvol_sum_le : ∑ i ∈ I, volume.real (B i) ≤ volume.real D := by
      have hvolU : volume.real (interiorUnion d k L) = ∑ i ∈ I, volume.real (B i) := by
        unfold interiorUnion
        have hB_fin : ∀ i ∈ interiorGridIdx d k,
            (volume : Measure (Vec d)) (dilatedGridBox k L i) ≠ ∞ :=
          fun i _ => box_volume_finite _ _
        rw [measureReal_def, measure_biUnion_finset
          (fun i₁ _ i₂ _ hne => dilatedGridBox_disjoint hk hL_pos hne)
          (fun i _ => dilatedGridBox_measurable k L i),
          ENNReal.toReal_sum hB_fin]
        rfl
      rw [← hvolU]
      exact measureReal_mono (interiorUnion_subset_openBallAt hL_pos)
        (volume_openBallAt_ne_top_of_pos d hL_pos)
    have hbox_sum : ∑ i ∈ I, volume.real (B i) * ∫ ω, |aBox i ω - 1| ^ p ∂P ≤
        volume.real D * (ballRpowMomentConst d 1 p *
          ((2 : ℝ) / (k : ℝ)) ^ (-(((d : ℝ) - 2) / 2) * p) * L ^ (-(((d : ℝ) - 2) / 2) * p)) := by
      calc
        ∑ i ∈ I, volume.real (B i) * ∫ ω, |aBox i ω - 1| ^ p ∂P
            ≤ ∑ i ∈ I, volume.real (B i) * (ballRpowMomentConst d 1 p *
                ((2 : ℝ) / (k : ℝ)) ^ (-(((d : ℝ) - 2) / 2) * p) *
                  L ^ (-(((d : ℝ) - 2) / 2) * p)) :=
              Finset.sum_le_sum fun i hi =>
                mul_le_mul_of_nonneg_left (hbox_mom i hi).2 ENNReal.toReal_nonneg
        _ = (∑ i ∈ I, volume.real (B i)) * (ballRpowMomentConst d 1 p *
              ((2 : ℝ) / (k : ℝ)) ^ (-(((d : ℝ) - 2) / 2) * p) *
                L ^ (-(((d : ℝ) - 2) / 2) * p)) := by rw [← Finset.sum_mul]
        _ ≤ volume.real D * (ballRpowMomentConst d 1 p *
              ((2 : ℝ) / (k : ℝ)) ^ (-(((d : ℝ) - 2) / 2) * p) *
                L ^ (-(((d : ℝ) - 2) / 2) * p)) :=
              mul_le_mul_of_nonneg_right hvol_sum_le
                (mul_nonneg (mul_nonneg (ballRpowMomentConst_pos hd3 zero_le_one p).le
                  (Real.rpow_nonneg (by positivity) _)) (Real.rpow_nonneg hL_pos.le _))
    have hcol_part := mul_le_mul_of_nonneg_left hcol_mom.2 hvolD_pos.le
    have hball_part := mul_le_mul_of_nonneg_left hball_mom.2 hvolD_pos.le
    have hterm1_le :
        ballRepairConst d p * L ^ p *
          ((∑ i ∈ I, volume.real (B i) * ∫ ω, |aBox i ω - 1| ^ p ∂P) +
            volume.real D * ∫ ω, |aCol ω - 1| ^ p ∂P +
            volume.real D * ∫ ω, |aBall ω - 1| ^ p ∂P) ≤
          ballRepairConst d p *
            (ballRpowMomentConst d 1 p * ((2 : ℝ) / (k : ℝ)) ^ (-(((d : ℝ) - 2) / 2) * p) +
              genBp d p η + Bball) *
            L ^ (p * (1 - ((d : ℝ) - 2) / 2)) * volume.real D := by
      have hinner :
          (∑ i ∈ I, volume.real (B i) * ∫ ω, |aBox i ω - 1| ^ p ∂P) +
            volume.real D * ∫ ω, |aCol ω - 1| ^ p ∂P +
            volume.real D * ∫ ω, |aBall ω - 1| ^ p ∂P ≤
            volume.real D *
              (ballRpowMomentConst d 1 p * ((2 : ℝ) / (k : ℝ)) ^ (-(((d : ℝ) - 2) / 2) * p) +
                genBp d p η + Bball) *
              L ^ (-(((d : ℝ) - 2) / 2) * p) := by
        linarith
      calc
        ballRepairConst d p * L ^ p *
            ((∑ i ∈ I, volume.real (B i) * ∫ ω, |aBox i ω - 1| ^ p ∂P) +
              volume.real D * ∫ ω, |aCol ω - 1| ^ p ∂P +
              volume.real D * ∫ ω, |aBall ω - 1| ^ p ∂P)
            ≤ ballRepairConst d p * L ^ p *
                (volume.real D *
                  (ballRpowMomentConst d 1 p * ((2 : ℝ) / (k : ℝ)) ^ (-(((d : ℝ) - 2) / 2) * p) +
                    genBp d p η + Bball) *
                  L ^ (-(((d : ℝ) - 2) / 2) * p)) :=
              mul_le_mul_of_nonneg_left hinner
                (mul_nonneg (ballRepairConst_nonneg hd0 p) (Real.rpow_nonneg hL_pos.le p))
        _ = ballRepairConst d p *
              (ballRpowMomentConst d 1 p * ((2 : ℝ) / (k : ℝ)) ^ (-(((d : ℝ) - 2) / 2) * p) +
                genBp d p η + Bball) *
              (L ^ p * L ^ (-(((d : ℝ) - 2) / 2) * p)) * volume.real D := by ring
        _ = ballRepairConst d p *
              (ballRpowMomentConst d 1 p * ((2 : ℝ) / (k : ℝ)) ^ (-(((d : ℝ) - 2) / 2) * p) +
                genBp d p η + Bball) *
              L ^ (p * (1 - ((d : ℝ) - 2) / 2)) * volume.real D := by
              rw [← Real.rpow_add hL_pos]; congr 3; ring
    have hcomb :
        ballRepairConst d p *
            (ballRpowMomentConst d 1 p * ((2 : ℝ) / (k : ℝ)) ^ (-(((d : ℝ) - 2) / 2) * p) +
              genBp d p η + Bball) *
            L ^ (p * (1 - ((d : ℝ) - 2) / 2)) * volume.real D +
          (2 : ℝ) ^ p * (BtailBall / 2) * volume.real D * L ^ (p * (1 - ((d : ℝ) - 2) / 2)) =
        Cdecay * L ^ (p * (1 - ((d : ℝ) - 2) / 2)) * volume.real D := by
      dsimp only [Cdecay]; ring
    linarith [hterm1_le, hball_bad.2]
  constructor
  · filter_upwards [eventually_gt_atTop 0,
      (ballLength_tendsto hd3).eventually (eventually_ge_atTop (max 1 ((k : ℝ) / 2)))] with n hn hLge
    exact (hcore n hn hLge).1
  · have hexp_neg : 1 - ((d : ℝ) - 2) / 2 < 0 := by
      have hd5 : (5 : ℝ) ≤ d := by exact_mod_cast hd
      linarith
    have hupper_tend : Tendsto (fun n : ℕ =>
        Cdecay ^ p⁻¹ * (ballLength d n) ^ (1 - ((d : ℝ) - 2) / 2)) atTop (𝓝 0) := by
      have hrp := (tendsto_rpow_neg_atTop (neg_pos.mpr hexp_neg)).comp (ballLength_tendsto hd3)
      have hneg_eq : (fun n : ℕ => Cdecay ^ p⁻¹ * (ballLength d n) ^ (1 - ((d : ℝ) - 2) / 2)) =
          fun n => Cdecay ^ p⁻¹ * ((fun x : ℝ => x ^ (-(-(1 - ((d : ℝ) - 2) / 2)))) ∘ ballLength d) n := by
        funext n; simp
      rw [hneg_eq]
      simpa only [mul_zero] using hrp.const_mul (Cdecay ^ p⁻¹)
    refine squeeze_zero' ?_ ?_ hupper_tend
    · filter_upwards [eventually_gt_atTop 0] with n hn
      have hL_pos : 0 < ballLength d n :=
        Real.rpow_pos_of_pos (div_pos (by positivity) (capacity_pos hd3)) _
      exact Real.rpow_nonneg
        (div_nonneg (integral_nonneg fun ω => ballRepairMajorant_nonneg hd0 hL_pos _)
          (openBall_volume_pos d hL_pos).le) _
    · filter_upwards [eventually_gt_atTop 0,
        (ballLength_tendsto hd3).eventually (eventually_ge_atTop (max 1 ((k : ℝ) / 2)))] with n hn hLge
      have hL_pos : 0 < ballLength d n :=
        lt_of_lt_of_le zero_lt_one ((le_max_left 1 ((k : ℝ) / 2)).trans hLge)
      have hbd := (hcore n hn hLge).2
      have hnn : 0 ≤ (∫ ω, ballRepairMajorant d k η (ballLength d n) p
          (blowUp (ballLength d n) (ballOccupation W Y n ω)) ∂P) /
          volume.real (openBallAt d (ballLength d n)) :=
        div_nonneg (integral_nonneg fun ω => ballRepairMajorant_nonneg hd0 hL_pos _)
          (openBall_volume_pos d hL_pos).le
      refine (Real.rpow_le_rpow hnn hbd (inv_nonneg.mpr hp_pos.le)).trans_eq ?_
      rw [Real.mul_rpow hCdecay_nn (Real.rpow_nonneg hL_pos.le _),
        ← Real.rpow_mul hL_pos.le]
      congr 2
      field_simp [hp_pos.ne']

end BallDensityRepair

/-! ### Section 3: Main theorems `CommonField.ball_large_power_upper` and `large_power_upper_of_convex` -/

section BallLargePowerMain

variable {d : ℕ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  {W : Motion d Ω} {Y : ℕ → Ω → Vec d}

/-- Ball half of `CommonField.large_power_upper` (`Torus.Higher`) for EVERY dimension `5 ≤ d`
and EVERY convex exponent `1 ≤ p` (with no upper cutoff `p < (d - 2) / 2`). -/
theorem CommonField.ball_large_power_upper {R : ProbabilityMeasure (CellSpace d)}
    (u : CommonField R) (hd : 5 ≤ d) {p : ℝ} (hp : 1 ≤ p)
    (hs : BrownianSample P W Y (ballInitial d)) :
    TowerUpper d p (u.model.profile p) atTop (root p ∘ ballPerVolume p P W Y) := by
  have : IsProbabilityMeasure P := brownianSample_isProbabilityMeasure hs
  have hd3 : 3 ≤ d := by omega
  have hd0 : 0 < d := by omega
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hmaxp : max 1 p = p := max_eq_right hp
  have hgap_eq : gap d p = 1 - ((d : ℝ) - 2) / 2 := by
    unfold gap; rw [min_eq_right hp]
  have hgap_neg : gap d p < 0 := by
    rw [hgap_eq]
    have hd5 : (5 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  -- Step 1: Fix `ε > 0`; choose universal merge constant `A` (independent of `ε, M, η, k`)
  intro ε hε
  let mC : ℕ := Nat.ceil (p / 2)
  let Bp : ℝ := ballRpowMomentConst d 1 p
  let Btail : ℝ := (2 : ℝ) ^ (2 * mC) * ballHigherMomentConst d 1 mC
  have hBp_nn : 0 ≤ Bp := (ballRpowMomentConst_pos hd3 zero_le_one p).le
  have hBtail_nn : 0 ≤ Btail :=
    mul_nonneg (by positivity) (ballHigherMomentConst_pos hd3 zero_le_one mC).le
  let A : ℝ := weightedMergeConst d p 1 Bp Btail
  have hA_nn : 0 ≤ A := weightedMergeConst_nonneg d hp le_rfl hBp_nn hBtail_nn
  refine ⟨A, hA_nn, ?_⟩
  -- Step 2: Fix `η ∈ (0, 1]` and `k > 0` from `ball_collar_weighted_limsup` at tolerance `ε / 2`
  obtain ⟨η, k, hη0, hη1, hk_pos, _, hcollar_ev⟩ :=
    ball_collar_weighted_limsup hd hp (half_pos hε) hs
  obtain ⟨hrep_int_ev, hrep_tend⟩ :=
    ball_density_repair_tendsto hd hp hη0 hη1 hk_pos hs
  have hrep_ev := hrep_tend.eventually (gt_mem_nhds (half_pos hε))
  -- Step 3: Obtain rational box upper bounds from `CommonField.quarter_transport`
  obtain ⟨_, ht⟩ := u.quarter_transport hd3
  have hrat : BallRational u.model p P W Y := ht.ball_rational_any hd3 hp_pos (u.fine hd3) hs
  have hshell : ∀ᶠ n : ℕ in atTop,
      ∀ {r s : ℝ} {y : Vec d},
        0 < r → r ≤ s → box y s ⊆ openBallAt d (ballLength d n) →
        expectedCost P (fun ω => blowUp (ballLength d n) (ballOccupation W Y n ω))
          p euclid (box y s) ≤
          expectedCost P (fun ω => blowUp (ballLength d n) (ballOccupation W Y n ω))
            p euclid (box y r) +
          5 * (Real.sqrt d * s) ^ p * (s ^ d - r ^ d) := by
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn r s y hr hrs hsub
    exact (ball_partition_law hd3 hs hn).shell hd3 hp_pos euclid_nonneg_pair
      (fun _ _ => le_rfl) euclid_continuous_pair hr hrs hsub
  -- Step 4: For `M ≥ 1`, obtain `(m, q)` via `RationalBoxes.finite_max`
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with M hM1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one hM1
  have hδ : 0 < ε ^ p := Real.rpow_pos_of_pos hε p
  obtain ⟨m, q, hMm, _, hMq, hq2M, hlocal⟩ :=
    RationalBoxes.finite_max hrat hp_pos hM_pos hδ
      (fun r => Real.rpow_nonneg (u.model.profile_nonneg p r) _) hshell
  have hm_ge1 : 1 ≤ m := hM1.trans hMm
  have hm_pos : 0 < m := lt_of_lt_of_le zero_lt_one hm_ge1
  refine ⟨u.model.profile p q + ε, ?_⟩
  -- Step 5: For all sufficiently large `n`, synchronize all interior cubes `dilatedGridBox k L i`
  filter_upwards [hlocal, hcollar_ev, hrep_int_ev, hrep_ev, eventually_gt_atTop (0 : ℕ),
    (ballLength_tendsto hd3).eventually (eventually_ge_atTop (max 1 (m * (k : ℝ) / 2)))]
    with n hloc hcol_bd hrep_int hrep_bd hn hLbig
  let L : ℝ := ballLength d n
  have hL1 : 1 ≤ L := (le_max_left 1 _).trans hLbig
  have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one hL1
  have hR_ge_m : m ≤ 2 * L / (k : ℝ) := by
    have hkR : (0 : ℝ) < k := Nat.cast_pos.mpr hk_pos
    have h1 : m * (k : ℝ) / 2 ≤ L := (le_max_right 1 _).trans hLbig
    rw [le_div_iff₀ hkR]
    linarith
  let Rbox : ℝ := 2 * L / (k : ℝ)
  have hRbox_pos : 0 < Rbox := lt_of_lt_of_le hm_pos hR_ge_m
  -- Single dyadic depth `N` splitting EVERY interior cube `dilatedGridBox k L i` into side `s ∈ [m, 2 * m]`
  obtain ⟨N, hs_ge_m, hs_le_2m⟩ := exists_dyadic_scale hm_pos hR_ge_m
  let s : ℝ := Rbox / (2 : ℝ) ^ N
  have hs_pos : 0 < s := lt_of_lt_of_le hm_pos hs_ge_m
  have hs_ge1 : 1 ≤ s := hm_ge1.trans hs_ge_m
  let I := interiorGridIdx d k
  let B : (Fin d → Fin k) → Set (Vec d) := dilatedGridBox k L
  let corner : (Fin d → Fin k) → Vec d := boxSubCorner (fun _ => -L) (2 * L) k
  let ζ : Ω → Measure (Vec d) := fun ω => blowUp L (ballOccupation W Y n ω)
  let D := openBallAt d L
  have hvolD_pos : 0 < volume.real D := openBall_volume_pos d hL_pos
  have hvolD_rpow_pos : 0 < (volume.real D) ^ p⁻¹ := Real.rpow_pos_of_pos hvolD_pos p⁻¹
  have hvol_sum_le : ∑ i ∈ I, Rbox ^ d ≤ volume.real D := by
    have hvolU : volume.real (interiorUnion d k L) = ∑ i ∈ I, Rbox ^ d := by
      unfold interiorUnion
      have hB_fin : ∀ i ∈ interiorGridIdx d k,
          (volume : Measure (Vec d)) (dilatedGridBox k L i) ≠ ∞ :=
        fun i _ => box_volume_finite _ _
      rw [measureReal_def, measure_biUnion_finset
        (fun i₁ _ i₂ _ hne => dilatedGridBox_disjoint hk_pos hL_pos hne)
        (fun i _ => dilatedGridBox_measurable k L i),
        ENNReal.toReal_sum hB_fin]
      refine Finset.sum_congr rfl fun i _ => ?_
      change volume.real (box (corner i) Rbox) = Rbox ^ d
      exact box_real_volume _ hRbox_pos.le
    rw [← hvolU]
    exact measureReal_mono (interiorUnion_subset_openBallAt hL_pos)
      (volume_openBallAt_ne_top_of_pos d hL_pos)
  let C : ℕ → ℝ := fun l =>
    ((∑ i ∈ I, levelWeightedCost P ζ (fun _ => (1 : ℝ)) p (corner i) Rbox N l) /
      volume.real D) ^ p⁻¹
  have hC_eq : ∀ l, C l =
      (∑ i ∈ I, levelWeightedCost P ζ (fun _ => (1 : ℝ)) p (corner i) Rbox N l) ^ p⁻¹ /
        (volume.real D) ^ p⁻¹ := fun l => by
    dsimp only [C]
    have hnn : 0 ≤ ∑ i ∈ I, levelWeightedCost P ζ (fun _ => (1 : ℝ)) p (corner i) Rbox N l :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => integral_nonneg fun _ =>
        weightedCost_nonneg p euclid_nonneg_pair _ _ _
    exact Real.div_rpow hnn hvolD_pos.le p⁻¹
  have h0_le : C 0 ≤ u.model.profile p q + ε := by
    have hpiece : ∀ i ∈ I, ∀ α : Fin d → Fin (2 ^ N),
        ∫ ω, weightedCost p euclid (boxSub (corner i) Rbox (2 ^ N) α) (fun _ => (1 : ℝ)) (ζ ω) ∂P ≤
          (u.model.profile p q ^ p + ε ^ p) * s ^ d := by
      intro i hi α
      have hsub_B : boxSub (corner i) Rbox (2 ^ N) α ⊆ B i :=
        boxSub_subset hRbox_pos (pow_pos (by decide) _) α
      have hsub_D : boxSub (corner i) Rbox (2 ^ N) α ⊆ D :=
        hsub_B.trans (dilatedGridBox_subset_openBallAt hL_pos hi)
      have hs_eq : Rbox / ((2 ^ N : ℕ) : ℝ) = s := by simp [s]
      have hbox_eq : boxSub (corner i) Rbox (2 ^ N) α =
          box (boxSubCorner (corner i) Rbox (2 ^ N) α) s := by
        unfold boxSub; rw [hs_eq]
      simp_rw [weightedCost_one_eq_uniformCost]
      have hloc_i := hloc s hs_ge_m hs_le_2m (boxSubCorner (corner i) Rbox (2 ^ N) α)
        (by rwa [← hbox_eq])
      rw [hmaxp] at hloc_i
      rw [hbox_eq]
      exact hloc_i
    have hcard : ((Finset.univ : Finset (Fin d → Fin (2 ^ N))).card : ℝ) * s ^ d = Rbox ^ d := by
      simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
      dsimp only [s]
      rw [div_pow, mul_div_cancel₀ _ (pow_ne_zero d (pow_ne_zero N (two_ne_zero : (2 : ℝ) ≠ 0)))]
    have hsum0 : ∑ i ∈ I, levelWeightedCost P ζ (fun _ => (1 : ℝ)) p (corner i) Rbox N 0 ≤
        (u.model.profile p q ^ p + ε ^ p) * volume.real D := by
      have hcube : ∀ i ∈ I, levelWeightedCost P ζ (fun _ => (1 : ℝ)) p (corner i) Rbox N 0 ≤
          (u.model.profile p q ^ p + ε ^ p) * Rbox ^ d := fun i hi => by
        unfold levelWeightedCost
        simp only [Nat.sub_zero]
        calc
          ∑ α : Fin d → Fin (2 ^ N),
              ∫ ω, weightedCost p euclid (boxSub (corner i) Rbox (2 ^ N) α)
                (fun _ => (1 : ℝ)) (ζ ω) ∂P
              ≤ ∑ _α : Fin d → Fin (2 ^ N), (u.model.profile p q ^ p + ε ^ p) * s ^ d :=
                Finset.sum_le_sum fun α _ => hpiece i hi α
          _ = ((Finset.univ : Finset (Fin d → Fin (2 ^ N))).card : ℝ) *
                ((u.model.profile p q ^ p + ε ^ p) * s ^ d) := by
                rw [Finset.sum_const, nsmul_eq_mul]
          _ = (u.model.profile p q ^ p + ε ^ p) *
                (((Finset.univ : Finset (Fin d → Fin (2 ^ N))).card : ℝ) * s ^ d) := by ring
          _ = (u.model.profile p q ^ p + ε ^ p) * Rbox ^ d := by rw [hcard]
      calc
        ∑ i ∈ I, levelWeightedCost P ζ (fun _ => (1 : ℝ)) p (corner i) Rbox N 0
            ≤ ∑ i ∈ I, (u.model.profile p q ^ p + ε ^ p) * Rbox ^ d :=
              Finset.sum_le_sum hcube
        _ = (u.model.profile p q ^ p + ε ^ p) * ∑ i ∈ I, Rbox ^ d := by rw [← Finset.mul_sum]
        _ ≤ (u.model.profile p q ^ p + ε ^ p) * volume.real D :=
              mul_le_mul_of_nonneg_left hvol_sum_le
                (add_nonneg (Real.rpow_nonneg (u.model.profile_nonneg p q) p) hδ.le)
    have hdiv0 : (∑ i ∈ I, levelWeightedCost P ζ (fun _ => (1 : ℝ)) p (corner i) Rbox N 0) /
        volume.real D ≤ u.model.profile p q ^ p + ε ^ p :=
      (div_le_iff₀ hvolD_pos).mpr hsum0
    have h0_nn : 0 ≤ (∑ i ∈ I, levelWeightedCost P ζ (fun _ => (1 : ℝ)) p (corner i) Rbox N 0) /
        volume.real D :=
      div_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => integral_nonneg fun _ =>
        weightedCost_nonneg p euclid_nonneg_pair _ _ _) hvolD_pos.le
    have h1 := Real.rpow_le_rpow h0_nn hdiv0 (inv_nonneg.mpr hp_pos.le)
    have h2 := rpow_inv_add_le hp (Real.rpow_nonneg (u.model.profile_nonneg p q) p) hδ.le
    rw [Real.rpow_rpow_inv (u.model.profile_nonneg p q) hp_pos.ne',
      Real.rpow_rpow_inv hε.le hp_pos.ne'] at h2
    exact h1.trans h2
  refine ⟨q, N, C, hMq, hq2M, h0_le, h0_le, ?_, ?_⟩
  · -- Step `j < N`: synchronized dyadic merge across all interior cubes `i ∈ I`
    intro j hj
    let rj : ℝ := Rbox / (2 ^ (N - j) : ℕ)
    have hrj_pos : 0 < rj := div_pos hRbox_pos (by positivity)
    have hrj_ge : (2 : ℝ) ^ j * M ≤ rj := by
      have hrj_eq : rj = (2 : ℝ) ^ j * s := by
        dsimp only [rj, s]
        have hpow : (2 : ℝ) ^ j * (2 : ℝ) ^ (N - j) = (2 : ℝ) ^ N := by
          rw [← pow_add, Nat.add_sub_of_le hj.le]
        push_cast
        field_simp [pow_ne_zero (N - j) (two_ne_zero : (2 : ℝ) ≠ 0),
          pow_ne_zero N (two_ne_zero : (2 : ℝ) ≠ 0)]
        nlinarith [hpow]
      rw [hrj_eq]
      exact mul_le_mul_of_nonneg_left (hMm.trans hs_ge_m) (by positivity)
    have hstep_i : ∀ idx : {i : Fin d → Fin k // i ∈ I},
        (levelWeightedCost P ζ (fun _ => (1 : ℝ)) p (corner idx.1) Rbox N (j + 1)) ^ p⁻¹ ≤
          (levelWeightedCost P ζ (fun _ => (1 : ℝ)) p (corner idx.1) Rbox N j) ^ p⁻¹ +
            ((A * (Rbox ^ d) ^ p⁻¹ * rj ^ (1 - ((d : ℝ) - 2) / 2)) ^ p) ^ p⁻¹ := by
      intro idx
      have hDi := ball_dyadicRatioBound hd3 hp hs hn (c := corner idx.1) (R := Rbox)
        (dilatedGridBox_subset_openBallAt hL_pos idx.2) hs_ge1
      have hst := weighted_dyadic_step hd3 hp zero_lt_one le_rfl hRbox_pos hBp_nn hBtail_nn hj
        measurable_const (fun _ _ => le_rfl) (fun _ _ => by norm_num) hDi
      have hM_i : weightMass (fun _ => (1 : ℝ)) (box (corner idx.1) Rbox) = Rbox ^ d := by
        unfold weightMass
        rw [setIntegral_const, box_real_volume _ hRbox_pos.le, smul_eq_mul, mul_one]
      rw [hM_i] at hst
      have hnn_term : 0 ≤ A * (Rbox ^ d) ^ p⁻¹ * rj ^ (1 - ((d : ℝ) - 2) / 2) :=
        mul_nonneg (mul_nonneg hA_nn (Real.rpow_nonneg (pow_nonneg hRbox_pos.le d) _))
          (Real.rpow_nonneg hrj_pos.le _)
      rwa [Real.rpow_rpow_inv hnn_term hp_pos.ne']
    have hmink := finset_sum_rpow_inv_le_add hp
      (u := fun idx : {i : Fin d → Fin k // i ∈ I} =>
        levelWeightedCost P ζ (fun _ => (1 : ℝ)) p (corner idx.1) Rbox N (j + 1))
      (w := fun idx : {i : Fin d → Fin k // i ∈ I} =>
        levelWeightedCost P ζ (fun _ => (1 : ℝ)) p (corner idx.1) Rbox N j)
      (v := fun _ : {i : Fin d → Fin k // i ∈ I} =>
        (A * (Rbox ^ d) ^ p⁻¹ * rj ^ (1 - ((d : ℝ) - 2) / 2)) ^ p)
      (fun _ => Finset.sum_nonneg fun _ _ => integral_nonneg fun _ =>
        weightedCost_nonneg p euclid_nonneg_pair _ _ _)
      (fun _ => Finset.sum_nonneg fun _ _ => integral_nonneg fun _ =>
        weightedCost_nonneg p euclid_nonneg_pair _ _ _)
      (fun _ => Real.rpow_nonneg (mul_nonneg (mul_nonneg hA_nn
        (Real.rpow_nonneg (pow_nonneg hRbox_pos.le d) _)) (Real.rpow_nonneg hrj_pos.le _)) p)
      hstep_i
    have hattach_eq : ∀ l,
        ∑ idx : {i : Fin d → Fin k // i ∈ I},
            levelWeightedCost P ζ (fun _ => (1 : ℝ)) p (corner idx.1) Rbox N l =
          ∑ i ∈ I, levelWeightedCost P ζ (fun _ => (1 : ℝ)) p (corner i) Rbox N l := fun l =>
      Finset.sum_coe_sort I (fun i => levelWeightedCost P ζ (fun _ => (1 : ℝ)) p (corner i) Rbox N l)
    rw [hattach_eq (j + 1), hattach_eq j] at hmink
    have hterm_eq :
        (∑ _idx : {i : Fin d → Fin k // i ∈ I},
            (A * (Rbox ^ d) ^ p⁻¹ * rj ^ (1 - ((d : ℝ) - 2) / 2)) ^ p) ^ p⁻¹ =
          A * (∑ i ∈ I, Rbox ^ d) ^ p⁻¹ * rj ^ (1 - ((d : ℝ) - 2) / 2) := by
      have hterm_inner :
          (A * (Rbox ^ d) ^ p⁻¹ * rj ^ (1 - ((d : ℝ) - 2) / 2)) ^ p =
            (A * rj ^ (1 - ((d : ℝ) - 2) / 2)) ^ p * Rbox ^ d := by
        rw [show A * (Rbox ^ d) ^ p⁻¹ * rj ^ (1 - ((d : ℝ) - 2) / 2) =
            (A * rj ^ (1 - ((d : ℝ) - 2) / 2)) * (Rbox ^ d) ^ p⁻¹ by ring,
          Real.mul_rpow (mul_nonneg hA_nn (Real.rpow_nonneg hrj_pos.le _))
            (Real.rpow_nonneg (pow_nonneg hRbox_pos.le d) _),
          Real.rpow_inv_rpow (pow_nonneg hRbox_pos.le d) hp_pos.ne']
      simp_rw [hterm_inner, ← Finset.mul_sum]
      have hsum_R : ∑ _idx : {i : Fin d → Fin k // i ∈ I}, Rbox ^ d = ∑ i ∈ I, Rbox ^ d :=
        Finset.sum_coe_sort I (fun _ => Rbox ^ d)
      rw [hsum_R,
        Real.mul_rpow (Real.rpow_nonneg (mul_nonneg hA_nn (Real.rpow_nonneg hrj_pos.le _)) p)
          (Finset.sum_nonneg fun _ _ => pow_nonneg hRbox_pos.le d),
        Real.rpow_rpow_inv (mul_nonneg hA_nn (Real.rpow_nonneg hrj_pos.le _)) hp_pos.ne']
      ring
    rw [hterm_eq] at hmink
    rw [hC_eq (j + 1), hC_eq j]
    have hdiv := div_le_div_of_nonneg_right hmink hvolD_rpow_pos.le
    rw [add_div] at hdiv
    have hvol_ratio : (∑ i ∈ I, Rbox ^ d) ^ p⁻¹ / (volume.real D) ^ p⁻¹ ≤ 1 := by
      rw [div_le_one hvolD_rpow_pos]
      exact Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ => pow_nonneg hRbox_pos.le d)
        hvol_sum_le (inv_nonneg.mpr hp_pos.le)
    have hrpow_mono : rj ^ (1 - ((d : ℝ) - 2) / 2) ≤ ((2 : ℝ) ^ j * M) ^ gap d p := by
      rw [← hgap_eq]
      exact Real.rpow_le_rpow_of_nonpos (mul_pos (by positivity) hM_pos) hrj_ge hgap_neg.le
    have hcorr : A * (∑ i ∈ I, Rbox ^ d) ^ p⁻¹ * rj ^ (1 - ((d : ℝ) - 2) / 2) /
          (volume.real D) ^ p⁻¹ ≤ A * ((2 : ℝ) ^ j * M) ^ gap d p := by
      rw [show A * (∑ i ∈ I, Rbox ^ d) ^ p⁻¹ * rj ^ (1 - ((d : ℝ) - 2) / 2) /
          (volume.real D) ^ p⁻¹ =
          A * ((∑ i ∈ I, Rbox ^ d) ^ p⁻¹ / (volume.real D) ^ p⁻¹) *
            rj ^ (1 - ((d : ℝ) - 2) / 2) by ring]
      calc
        A * ((∑ i ∈ I, Rbox ^ d) ^ p⁻¹ / (volume.real D) ^ p⁻¹) *
            rj ^ (1 - ((d : ℝ) - 2) / 2)
            ≤ A * 1 * ((2 : ℝ) ^ j * M) ^ gap d p :=
              mul_le_mul (mul_le_mul_of_nonneg_left hvol_ratio hA_nn) hrpow_mono
                (Real.rpow_nonneg hrj_pos.le _) (mul_nonneg hA_nn zero_le_one)
        _ = A * ((2 : ℝ) ^ j * M) ^ gap d p := by ring
    exact hdiv.trans (add_le_add le_rfl hcorr)
  · -- Top level `j = N`: `root p (ballPerVolume p P W Y n) ≤ C N + ε`
    simp only [Function.comp_apply]
    have hroot : root p (ballPerVolume p P W Y n) = (ballPerVolume p P W Y n) ^ p⁻¹ := by
      simp [root, hmaxp]
    rw [hroot]
    let wL := collarWeight d k η L
    let μw := fun ω => (ζ ω).withDensity (fun y => ENNReal.ofReal (wL y))
    have hpart := ball_partition_law hd3 hs hn
    have hfin_ball : ∀ᵐ ω ∂P, ζ ω D ≠ ∞ := by
      have hmean : ∫⁻ ω, ζ ω D ∂P = volume D := hpart.mean (measurableSet_openBallAt d L) subset_rfl
      have hlt : ∫⁻ ω, ζ ω D ∂P < ∞ := by
        rw [hmean]
        exact lt_top_iff_ne_top.mpr (volume_openBallAt_ne_top_of_pos d hL_pos)
      exact (ae_lt_top' ((Measure.measurable_coe (measurableSet_openBallAt d L)).comp_aemeasurable
        hpart.meas) hlt.ne).mono fun _ h => h.ne
    -- Integrability of all 3 pieces
    have hvolD_ne0 : (volume : Measure (Vec d)) D ≠ 0 := by
      intro h0; rw [measureReal_def, h0, ENNReal.toReal_zero] at hvolD_pos; exact lt_irrefl 0 hvolD_pos
    have hint_ball : Integrable (fun ω => uniformCost p euclid D (ζ ω)) P :=
      hpart.cost (dist := euclid) (measurableSet_openBallAt d L) subset_rfl hvolD_ne0
        (openBallAt_subset_cubeBox hL_pos) hp_pos euclid_nonneg_pair euclid_continuous_pair
    have hint_box : ∀ i ∈ I, Integrable (fun ω => uniformCost p euclid (B i) (ζ ω)) P := fun i hi => by
      have hvolBi_ne0 : (volume : Measure (Vec d)) (B i) ≠ 0 := by
        change (volume : Measure (Vec d)) (box (corner i) Rbox) ≠ 0
        rw [box_volume]; exact pow_ne_zero _ (ENNReal.ofReal_pos.mpr hRbox_pos).ne'
      exact hpart.cost (dist := euclid) (dilatedGridBox_measurable k L i)
        (dilatedGridBox_subset_openBallAt hL_pos hi) hvolBi_ne0
        ((dilatedGridBox_subset_openBallAt hL_pos hi).trans (openBallAt_subset_cubeBox hL_pos))
        hp_pos euclid_nonneg_pair euclid_continuous_pair
    have hint_bulk : Integrable (fun ω => ∑ i ∈ I, uniformCost p euclid (B i) (ζ ω)) P :=
      integrable_finsetSum I hint_box
    have hint_col : Integrable (fun ω => weightedCost p euclid D wL (μw ω)) P :=
      integrable_ball_collar_weightedCost (k := k) hd3 hp hη0 hη1 hs hn
    -- Apply Minkowski `integral_rpow_inv_le_add` twice via auxiliary sum `S12 ω`
    let S12 : Ω → ℝ := fun ω =>
      (((∑ i ∈ I, uniformCost p euclid (B i) (ζ ω)) ^ p⁻¹ +
        (weightedCost p euclid D wL (μw ω)) ^ p⁻¹) ^ p)
    have hS12_nn : ∀ ω, 0 ≤ S12 ω := fun ω =>
      Real.rpow_nonneg (add_nonneg
        (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ => uniformCost_nonneg p euclid_nonneg_pair _ _) _)
        (Real.rpow_nonneg (weightedCost_nonneg p euclid_nonneg_pair _ _ _) _)) p
    have hS12_rpow : ∀ ω, (S12 ω) ^ p⁻¹ =
        (∑ i ∈ I, uniformCost p euclid (B i) (ζ ω)) ^ p⁻¹ +
          (weightedCost p euclid D wL (μw ω)) ^ p⁻¹ := fun ω =>
      Real.rpow_rpow_inv (add_nonneg
        (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ => uniformCost_nonneg p euclid_nonneg_pair _ _) _)
        (Real.rpow_nonneg (weightedCost_nonneg p euclid_nonneg_pair _ _ _) _)) hp_pos.ne'
    have hS12_int : Integrable S12 P := by
      have hdom : Integrable (fun ω => (2 : ℝ) ^ (p - 1) *
          ((∑ i ∈ I, uniformCost p euclid (B i) (ζ ω)) + weightedCost p euclid D wL (μw ω))) P :=
        (hint_bulk.add hint_col).const_mul _
      have hmeas_S12 : AEStronglyMeasurable S12 P :=
        (((hint_bulk.aestronglyMeasurable.aemeasurable.pow_const p⁻¹).add
          (hint_col.aestronglyMeasurable.aemeasurable.pow_const p⁻¹)).pow_const p).aestronglyMeasurable
      refine hdom.mono' hmeas_S12 (ae_of_all _ fun ω => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (hS12_nn ω)]
      have hbulk_nn : 0 ≤ ∑ i ∈ I, uniformCost p euclid (B i) (ζ ω) :=
        Finset.sum_nonneg fun _ _ => uniformCost_nonneg p euclid_nonneg_pair _ _
      have hcol_nn : 0 ≤ weightedCost p euclid D wL (μw ω) :=
        weightedCost_nonneg p euclid_nonneg_pair _ _ _
      have h2 := four_pow_rpow_add3_le hp
        (Real.rpow_nonneg hbulk_nn p⁻¹) (Real.rpow_nonneg hcol_nn p⁻¹) le_rfl
      -- Better: direct 2-term convexity bound `(a + b)^p ≤ 2^(p - 1) * (a^p + b^p)`
      have hconv := (convexOn_rpow hp).2
        (Set.mem_Ici.mpr (Real.rpow_nonneg hbulk_nn p⁻¹))
        (Set.mem_Ici.mpr (Real.rpow_nonneg hcol_nn p⁻¹))
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      simp only [smul_eq_mul] at hconv
      have hmul : (2 : ℝ) ^ p *
            (((∑ i ∈ I, uniformCost p euclid (B i) (ζ ω)) ^ p⁻¹ +
              (weightedCost p euclid D wL (μw ω)) ^ p⁻¹) / 2) ^ p ≤
          (2 : ℝ) ^ p *
            ((((∑ i ∈ I, uniformCost p euclid (B i) (ζ ω)) ^ p⁻¹) ^ p +
              ((weightedCost p euclid D wL (μw ω)) ^ p⁻¹) ^ p) / 2) := by
        refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg zero_le_two p)
        simpa only [show ∀ a b : ℝ, (1 / 2 : ℝ) * a + (1 / 2 : ℝ) * b = (a + b) / 2 by intros; ring]
          using hconv
      rw [Real.rpow_inv_rpow hbulk_nn hp_pos.ne', Real.rpow_inv_rpow hcol_nn hp_pos.ne'] at hmul
      have hlhs : (2 : ℝ) ^ p *
            (((∑ i ∈ I, uniformCost p euclid (B i) (ζ ω)) ^ p⁻¹ +
              (weightedCost p euclid D wL (μw ω)) ^ p⁻¹) / 2) ^ p = S12 ω := by
        rw [← Real.mul_rpow zero_le_two (by positivity)]
        dsimp only [S12]; congr 1; ring
      have hrhs : (2 : ℝ) ^ p *
            (((∑ i ∈ I, uniformCost p euclid (B i) (ζ ω)) + weightedCost p euclid D wL (μw ω)) / 2) =
          (2 : ℝ) ^ (p - 1) *
            ((∑ i ∈ I, uniformCost p euclid (B i) (ζ ω)) + weightedCost p euclid D wL (μw ω)) := by
        have h2eq : (2 : ℝ) ^ p / 2 = (2 : ℝ) ^ (p - 1) := by
          rw [Real.rpow_sub two_pos, Real.rpow_one]
        calc
          _ = ((2 : ℝ) ^ p / 2) *
                ((∑ i ∈ I, uniformCost p euclid (B i) (ζ ω)) + weightedCost p euclid D wL (μw ω)) := by ring
          _ = _ := by rw [h2eq]
      rwa [hlhs, hrhs] at hmul
    have hMink1 := integral_rpow_inv_le_add hp
      (fun ω => uniformCost_nonneg p euclid_nonneg_pair D (ζ ω))
      hS12_nn
      (fun ω => ballRepairMajorant_nonneg hd0 hL_pos (ζ ω))
      hint_ball hS12_int hrep_int
      (hfin_ball.mono fun ω hω => by
        rw [hS12_rpow ω]
        exact uniformCost_openBall_three_piece_le hd3 hk_pos hη0 hη1 hL_pos hp hω)
    have hMink2 := integral_rpow_inv_le_add hp
      hS12_nn
      (fun ω => Finset.sum_nonneg fun _ _ => uniformCost_nonneg p euclid_nonneg_pair _ _)
      (fun ω => weightedCost_nonneg p euclid_nonneg_pair _ _ _)
      hS12_int hint_bulk hint_col
      (ae_of_all _ fun ω => le_of_eq (hS12_rpow ω))
    have hMink_tot :
        (∫ ω, uniformCost p euclid D (ζ ω) ∂P) ^ p⁻¹ ≤
          (∑ i ∈ I, ∫ ω, uniformCost p euclid (B i) (ζ ω) ∂P) ^ p⁻¹ +
            (∫ ω, weightedCost p euclid D wL (μw ω) ∂P) ^ p⁻¹ +
            (∫ ω, ballRepairMajorant d k η L p (ζ ω) ∂P) ^ p⁻¹ := by
      rw [integral_finsetSum I hint_box] at hMink2
      linarith
    -- Divide by `(volume.real D) ^ p⁻¹` and identify the 3 pieces
    have hCN_eq : C N =
        ((∑ i ∈ I, ∫ ω, uniformCost p euclid (B i) (ζ ω) ∂P) / volume.real D) ^ p⁻¹ := by
      dsimp only [C, levelWeightedCost]
      rw [Nat.sub_self, pow_zero]
      have huniq : (Finset.univ : Finset (Fin d → Fin 1)) = {fun _ => 0} := by
        ext idx; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
        funext j; exact Fin.eq_zero (idx j)
      congr 1; congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [huniq, Finset.sum_singleton, boxSub_one_eq (corner i) Rbox (fun _ => 0)]
      simp_rw [weightedCost_one_eq_uniformCost]
      rfl
    have hdiv_all := div_le_div_of_nonneg_right hMink_tot hvolD_rpow_pos.le
    rw [add_div, add_div] at hdiv_all
    have hdiv_lhs : (ballPerVolume p P W Y n) ^ p⁻¹ =
        (∫ ω, uniformCost p euclid D (ζ ω) ∂P) ^ p⁻¹ / (volume.real D) ^ p⁻¹ := by
      unfold ballPerVolume
      dsimp only
      exact Real.div_rpow
        (integral_nonneg fun _ => uniformCost_nonneg p euclid_nonneg_pair _ _) hvolD_pos.le p⁻¹
    have hdiv_1 : (∑ i ∈ I, ∫ ω, uniformCost p euclid (B i) (ζ ω) ∂P) ^ p⁻¹ /
        (volume.real D) ^ p⁻¹ = C N := by
      rw [hCN_eq, Real.div_rpow (Finset.sum_nonneg fun _ _ => integral_nonneg fun _ =>
        uniformCost_nonneg p euclid_nonneg_pair _ _) hvolD_pos.le]
    have hdiv_2 : (∫ ω, weightedCost p euclid D wL (μw ω) ∂P) ^ p⁻¹ / (volume.real D) ^ p⁻¹ =
        ((∫ ω, weightedCost p euclid D wL (μw ω) ∂P) / volume.real D) ^ p⁻¹ :=
      (Real.div_rpow (integral_nonneg fun _ => weightedCost_nonneg p euclid_nonneg_pair _ _ _)
        hvolD_pos.le p⁻¹).symm
    have hdiv_3 : (∫ ω, ballRepairMajorant d k η L p (ζ ω) ∂P) ^ p⁻¹ / (volume.real D) ^ p⁻¹ =
        ((∫ ω, ballRepairMajorant d k η L p (ζ ω) ∂P) / volume.real D) ^ p⁻¹ :=
      (Real.div_rpow (integral_nonneg fun ω => ballRepairMajorant_nonneg hd0 hL_pos _)
        hvolD_pos.le p⁻¹).symm
    rw [← hdiv_lhs, hdiv_1, hdiv_2, hdiv_3] at hdiv_all
    linarith [hcol_bd, hrep_bd]

/-- Unconditional discharge of the ENTIRE `CommonField.large_power_upper p` obligation in
`Torus.Higher` for all `5 ≤ d` and all `1 ≤ p`! -/
theorem CommonField.large_power_upper_of_convex {R : ProbabilityMeasure (CellSpace d)}
    (u : CommonField R) (hd : 5 ≤ d) {p : ℝ} (hp : 1 ≤ p) :
    u.large_power_upper p :=
  ⟨u.ball_large_power_upper hd hp (canonical_brownianSample d (ballInitial d)),
   u.torus_large_power_upper hd hp (canonical_brownianSample d (phase d))⟩

end BallLargePowerMain

end

end SharpTorus
