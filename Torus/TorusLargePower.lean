module

public import Torus.WeightedDyadic
public import Torus.TorusHigherMoments
public import Torus.CommonPrices
public import Torus.RationalCosts
public import Torus.Compat

@[expose] public section

namespace SharpTorus

open Filter MeasureTheory ProbabilityTheory OMA.S_arxiv_2307_10325
open scoped NNReal ENNReal BigOperators Topology

noncomputable section

/-! ### Section 1: Exact `flatAt L = euclid` agreement on boxes of side `≤ L / 2` -/

section FlatEuclidBox

variable {d : ℕ}

/-- On any box of side `s ≤ L / 2`, the periodic metric `flatAt L` equals Euclidean distance
`euclid` identically. -/
lemma flatAt_eq_euclid_of_mem_box {L s : ℝ} {y x z : Vec d}
    (hsL : s ≤ L / 2) (hx : x ∈ box y s) (hz : z ∈ box y s) :
    flatAt L x z = euclid x z := by
  unfold flatAt euclid euclideanNorm
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  have hxj := mem_box.mp hx j
  have hzj := mem_box.mp hz j
  have habs : |x j - z j| ≤ s := by
    rw [abs_le]
    constructor <;> linarith
  have hmin : min |x j - z j| (L - |x j - z j|) = |x j - z j| :=
    min_eq_left (by linarith)
  simp only [Pi.sub_apply, hmin, sq_abs]

/-- Monotonicity of `uniformCost` with respect to the ground distance on a bounded box. -/
lemma uniformCost_mono_dist_box {y : Vec d} {s p : ℝ} {d₁ d₂ : Vec d → Vec d → ℝ}
    {μ : Measure (Vec d)} (hs : 0 < s) (hp : 0 < p) (hfin : μ (box y s) ≠ ∞)
    (h1 : ∀ a b, 0 ≤ d₁ a b) (h12 : ∀ a b, d₁ a b ≤ d₂ a b)
    (hc1 : Continuous (fun z : Vec d × Vec d => d₁ z.1 z.2))
    (hc2 : Continuous (fun z : Vec d × Vec d => d₂ z.1 z.2)) :
    uniformCost p d₁ (box y s) μ ≤ uniformCost p d₂ (box y s) μ := by
  unfold uniformCost
  let μS : Measure (Vec d) := μ.restrict (box y s)
  let νS : Measure (Vec d) := (μ (box y s) / volume (box y s)) • volume.restrict (box y s)
  have hvol0 : volume (box y s) ≠ 0 := by
    rw [box_volume]; exact pow_ne_zero _ (ENNReal.ofReal_pos.mpr hs).ne'
  have hmass : μS Set.univ = νS Set.univ := by
    simp only [μS, νS, Measure.restrict_apply_univ, Measure.smul_apply, smul_eq_mul,
      ENNReal.div_mul_cancel hvol0 (box_volume_finite y s)]
  let : IsFiniteMeasure μS := ⟨by simp [μS, lt_top_iff_ne_top.mpr hfin]⟩
  let : IsFiniteMeasure νS := ⟨hmass.symm.trans_lt (measure_lt_top _ _)⟩
  let Kset : Set (Vec d) := closedCubeAt y s
  have hK_cpt : IsCompact Kset := isCompact_univ_pi fun _ => isCompact_Icc
  have hS_sub_K : box y s ⊆ Kset := fun x hx j _ => ⟨(mem_box.mp hx j).1, (mem_box.mp hx j).2.le⟩
  obtain ⟨B, hB⟩ := (hK_cpt.prod hK_cpt).bddAbove_image hc2.continuousOn
  let D : ℝ := max B 0
  have hD_nn : 0 ≤ D := le_max_right B 0
  obtain ⟨ξ, hξ1, hξ2⟩ := finite_prod_coupling_marginals μS νS hmass
  refine le_csInf ⟨_, ξ, hξ1, hξ2, rfl⟩ ?_
  rintro r ⟨π, hπ1, hπ2, rfl⟩
  let : IsFiniteMeasure π :=
    ⟨by
      have hfst_u : π Set.univ = (Measure.map Prod.fst π) Set.univ := by
        rw [Measure.map_apply measurable_fst MeasurableSet.univ, Set.preimage_univ]
      rw [hfst_u, hπ1]
      exact measure_lt_top μS Set.univ⟩
  have h1K : ∀ᵐ z ∂π, z.1 ∈ Kset :=
    ((ae_map_iff measurable_fst.aemeasurable (box_measurable y s)).mp
      (hπ1.symm ▸ ae_restrict_mem (box_measurable y s))).mono fun _ hz => hS_sub_K hz
  have h2K : ∀ᵐ z ∂π, z.2 ∈ Kset :=
    ((ae_map_iff measurable_snd.aemeasurable (box_measurable y s)).mp
      (hπ2.symm ▸ Measure.ae_smul_measure (ae_restrict_mem (box_measurable y s)) _)).mono
      fun _ hz => hS_sub_K hz
  have hint2 : Integrable (fun z : Vec d × Vec d => d₂ z.1 z.2 ^ p) π := by
    refine (integrable_const (D ^ p)).mono'
      (hc2.rpow_const fun _ => Or.inr hp.le).aestronglyMeasurable ?_
    filter_upwards [h1K, h2K] with z hz1 hz2
    have hnn2 : 0 ≤ d₂ z.1 z.2 := (h1 z.1 z.2).trans (h12 z.1 z.2)
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hnn2 p)]
    exact Real.rpow_le_rpow hnn2 ((hB ⟨z, ⟨hz1, hz2⟩, rfl⟩).trans (le_max_left B 0)) hp.le
  have hint1 : Integrable (fun z : Vec d × Vec d => d₁ z.1 z.2 ^ p) π := by
    refine hint2.mono' (hc1.rpow_const fun _ => Or.inr hp.le).aestronglyMeasurable ?_
    filter_upwards with z
    have hnn1 : 0 ≤ d₁ z.1 z.2 := h1 z.1 z.2
    have hnn2 : 0 ≤ d₂ z.1 z.2 := hnn1.trans (h12 z.1 z.2)
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hnn1 p)]
    exact Real.rpow_le_rpow hnn1 (h12 z.1 z.2) hp.le
  have hle_int : ∫ z, d₁ z.1 z.2 ^ p ∂π ≤ ∫ z, d₂ z.1 z.2 ^ p ∂π :=
    integral_mono hint1 hint2 fun z => Real.rpow_le_rpow (h1 z.1 z.2) (h12 z.1 z.2) hp.le
  exact (transportCost_le_of_coupling p h1 hπ1 hπ2).trans hle_int

/-- Whenever `s ≤ L / 2` and `μ (box y s) ≠ ∞`, `uniformCost` on `box y s` is identical for
`euclid` and `flatAt L`. -/
lemma uniformCost_euclid_eq_flatAt_of_le_half {L s p : ℝ} {y : Vec d} {μ : Measure (Vec d)}
    (hs : 0 < s) (hsL : s ≤ L / 2) (hp : 0 < p) (hfin : μ (box y s) ≠ ∞) :
    uniformCost p euclid (box y s) μ = uniformCost p (flatAt L) (box y s) μ := by
  have hL_nn : 0 ≤ L := by linarith
  have hle1 : uniformCost p (flatAt L) (box y s) μ ≤ uniformCost p euclid (box y s) μ :=
    uniformCost_mono_dist_box hs hp hfin (fun _ _ => euclideanNorm_nonneg _)
      (fun a b => flatAt_le_euclid hL_nn a b) (continuous_flatAt L) euclid_continuous_pair
  have hle2 : uniformCost p euclid (box y s) μ ≤ uniformCost p (flatAt L) (box y s) μ := by
    unfold uniformCost
    let μS : Measure (Vec d) := μ.restrict (box y s)
    let νS : Measure (Vec d) := (μ (box y s) / volume (box y s)) • volume.restrict (box y s)
    have hvol0 : volume (box y s) ≠ 0 := by
      rw [box_volume]; exact pow_ne_zero _ (ENNReal.ofReal_pos.mpr hs).ne'
    have hmass : μS Set.univ = νS Set.univ := by
      simp only [μS, νS, Measure.restrict_apply_univ, Measure.smul_apply, smul_eq_mul,
        ENNReal.div_mul_cancel hvol0 (box_volume_finite y s)]
    let : IsFiniteMeasure μS := ⟨by simp [μS, lt_top_iff_ne_top.mpr hfin]⟩
    let : IsFiniteMeasure νS := ⟨hmass.symm.trans_lt (measure_lt_top _ _)⟩
    obtain ⟨ξ, hξ1, hξ2⟩ := finite_prod_coupling_marginals μS νS hmass
    refine le_csInf ⟨_, ξ, hξ1, hξ2, rfl⟩ ?_
    rintro r ⟨π, hπ1, hπ2, rfl⟩
    have h1 : ∀ᵐ z ∂π, z.1 ∈ box y s :=
      (ae_map_iff measurable_fst.aemeasurable (box_measurable y s)).mp
        (hπ1.symm ▸ ae_restrict_mem (box_measurable y s))
    have h2 : ∀ᵐ z ∂π, z.2 ∈ box y s :=
      (ae_map_iff measurable_snd.aemeasurable (box_measurable y s)).mp
        (hπ2.symm ▸ Measure.ae_smul_measure (ae_restrict_mem (box_measurable y s)) _)
    have hcongr : ∫ z, euclid z.1 z.2 ^ p ∂π = ∫ z, flatAt L z.1 z.2 ^ p ∂π := by
      refine integral_congr_ae ?_
      filter_upwards [h1, h2] with z hz1 hz2
      rw [flatAt_eq_euclid_of_mem_box hsL hz1 hz2]
    rw [← hcongr]
    exact transportCost_le_of_coupling p euclid_nonneg_pair hπ1 hπ2
  exact le_antisymm hle2 hle1

lemma expectedCost_euclid_eq_flatAt_of_le_half {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {μ : Ω → Measure (Vec d)} {L s p : ℝ} {y : Vec d}
    (hs : 0 < s) (hsL : s ≤ L / 2) (hp : 0 < p) (hfin : ∀ᵐ ω ∂P, μ ω (box y s) ≠ ∞) :
    expectedCost P μ p euclid (box y s) = expectedCost P μ p (flatAt L) (box y s) := by
  unfold expectedCost
  refine integral_congr_ae ?_
  filter_upwards [hfin] with ω hω
  exact uniformCost_euclid_eq_flatAt_of_le_half hs hsL hp hω

end FlatEuclidBox

/-! ### Section 2: `DyadicRatioBound` for blown-up torus occupation and `CommonField.torus_large_power_upper` -/

section TorusLargePower

variable {d : ℕ} {p : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  {W : Motion d Ω} {Y : ℕ → Ω → Vec d} {R : ProbabilityMeasure (CellSpace d)}

/-- Assemble `DyadicRatioBound` at unit weight `w ≡ 1` for the blown-up torus occupation from
`TorusHigherMoments`. -/
theorem torus_dyadicRatioBound (hd : 3 ≤ d) (hp : 1 ≤ p) {T : ℝ} (hT : 0 < T)
    (hs : BrownianSample P W Y (phase d)) {N : ℕ}
    (hs1 : 1 ≤ lengthAt d T / (2 ^ N : ℕ)) :
    DyadicRatioBound P
      (fun ω => blowUp (lengthAt d T) (torusOccupation W Y T ω))
      (fun _ => (1 : ℝ)) p (0 : Vec d) (lengthAt d T) N
      (torusRpowMomentConst d 1 p)
      ((2 : ℝ) ^ (2 * Nat.ceil (p / 2)) * torusHigherMomentConst d 1 (Nat.ceil (p / 2))) := by
  let L : ℝ := lengthAt d T
  have hL : 0 < L := Real.rpow_pos_of_pos hT _
  have hside_ge1 : ∀ j ≤ N, 1 ≤ L / (2 ^ (N - j) : ℕ) := fun j _ => by
    have hpow : ((2 ^ (N - j) : ℕ) : ℝ) ≤ ((2 ^ N : ℕ) : ℝ) := by
      exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.sub_le N j)
    have hpos : (0 : ℝ) < ((2 ^ (N - j) : ℕ) : ℝ) := by positivity
    exact hs1.trans (div_le_div_of_nonneg_left hL.le hpos hpow)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have hmeas_occ := brownianSample_aemeasurable_torusOccupation hs T
    have hmeas_map : Measurable (fun ν : Measure (Vec d) => blowUp L ν) :=
      Measure.measurable_of_measurable_coe _ fun s hs' => by
        unfold blowUp
        simp_rw [Measure.smul_apply, smul_eq_mul, Measure.map_apply (measurable_const_smul L) hs']
        exact measurable_const.mul (Measure.measurable_coe (hs'.preimage (measurable_const_smul L)))
    exact hmeas_map.comp_aemeasurable hmeas_occ
  · filter_upwards [ae_blowUp_torusOccupation_box_eq hd hT hs] with ω hω
    rw [hω]
    exact ENNReal.ofReal_ne_top
  · intro j hj i
    let rj : ℝ := L / (2 ^ (N - j) : ℕ)
    have hrj1 : 1 ≤ rj := hside_ge1 j hj
    have hrj_pos : 0 < rj := lt_of_lt_of_le zero_lt_one hrj1
    have hsub : boxSub (0 : Vec d) L (2 ^ (N - j)) i ⊆ box (0 : Vec d) L :=
      boxSub_subset (c := 0) hL (pow_pos (by decide) _) i
    have hM : weightMass (fun _ => (1 : ℝ)) (boxSub (0 : Vec d) L (2 ^ (N - j)) i) = rj ^ d := by
      unfold weightMass boxSub
      rw [setIntegral_const, box_real_volume _ hrj_pos.le, smul_eq_mul, mul_one]
    have hm := (torus_blowUp_box_rpow_moment_le hd hT hs hrj1 hp hsub).1
    have hrew :
        (fun ω => |weightedRatio (fun _ => (1 : ℝ)) (boxSub (0 : Vec d) L (2 ^ (N - j)) i)
          (blowUp L (torusOccupation W Y T ω)) - 1| ^ p) =
        fun ω => ((rj ^ d) ^ p)⁻¹ *
          |(blowUp L (torusOccupation W Y T ω) (boxSub (0 : Vec d) L (2 ^ (N - j)) i)).toReal -
            rj ^ d| ^ p := by
      funext ω
      unfold weightedRatio
      rw [hM]
      have hrd_pos : 0 < rj ^ d := pow_pos hrj_pos d
      have hdiv : (blowUp L (torusOccupation W Y T ω) (boxSub (0 : Vec d) L (2 ^ (N - j)) i)).toReal /
          rj ^ d - 1 =
          ((blowUp L (torusOccupation W Y T ω) (boxSub (0 : Vec d) L (2 ^ (N - j)) i)).toReal -
            rj ^ d) / rj ^ d := by
        field_simp [hrd_pos.ne']
      rw [hdiv, abs_div, abs_of_pos hrd_pos, Real.div_rpow (abs_nonneg _) hrd_pos.le p,
        div_eq_inv_mul]
    rw [hrew]
    exact hm.const_mul _
  · intro j hj i
    let rj : ℝ := L / (2 ^ (N - j) : ℕ)
    have hrj1 : 1 ≤ rj := hside_ge1 j hj
    have hrj_pos : 0 < rj := lt_of_lt_of_le zero_lt_one hrj1
    have hrd_pos : 0 < rj ^ d := pow_pos hrj_pos d
    have hsub : boxSub (0 : Vec d) L (2 ^ (N - j)) i ⊆ box (0 : Vec d) L :=
      boxSub_subset (c := 0) hL (pow_pos (by decide) _) i
    have hM : weightMass (fun _ => (1 : ℝ)) (boxSub (0 : Vec d) L (2 ^ (N - j)) i) = rj ^ d := by
      unfold weightMass boxSub
      rw [setIntegral_const, box_real_volume _ hrj_pos.le, smul_eq_mul, mul_one]
    have hmom := (torus_blowUp_box_rpow_moment_le hd hT hs hrj1 hp hsub).2
    have hrew :
        (fun ω => |weightedRatio (fun _ => (1 : ℝ)) (boxSub (0 : Vec d) L (2 ^ (N - j)) i)
          (blowUp L (torusOccupation W Y T ω)) - 1| ^ p) =
        fun ω => ((rj ^ d) ^ p)⁻¹ *
          |(blowUp L (torusOccupation W Y T ω) (boxSub (0 : Vec d) L (2 ^ (N - j)) i)).toReal -
            rj ^ d| ^ p := by
      funext ω
      unfold weightedRatio
      rw [hM]
      have hdiv : (blowUp L (torusOccupation W Y T ω) (boxSub (0 : Vec d) L (2 ^ (N - j)) i)).toReal /
          rj ^ d - 1 =
          ((blowUp L (torusOccupation W Y T ω) (boxSub (0 : Vec d) L (2 ^ (N - j)) i)).toReal -
            rj ^ d) / rj ^ d := by
        field_simp [hrd_pos.ne']
      rw [hdiv, abs_div, abs_of_pos hrd_pos, Real.div_rpow (abs_nonneg _) hrd_pos.le p,
        div_eq_inv_mul]
    rw [hrew, integral_const_mul]
    calc
      ((rj ^ d) ^ p)⁻¹ *
          ∫ ω, |(blowUp L (torusOccupation W Y T ω) (boxSub (0 : Vec d) L (2 ^ (N - j)) i)).toReal -
            rj ^ d| ^ p ∂P
          ≤ ((rj ^ d) ^ p)⁻¹ * (torusRpowMomentConst d 1 p * rj ^ ((((d : ℝ) + 2) / 2) * p)) :=
            mul_le_mul_of_nonneg_left hmom (inv_nonneg.mpr (Real.rpow_nonneg hrd_pos.le p))
      _ = torusRpowMomentConst d 1 p * rj ^ (-(((d : ℝ) - 2) / 2) * p) := by
            rw [← Real.rpow_natCast rj d, ← Real.rpow_mul hrj_pos.le, ← Real.rpow_neg hrj_pos.le,
              mul_left_comm, ← Real.rpow_add hrj_pos]
            congr 2
            ring
  · intro j hj i
    let rj : ℝ := L / (2 ^ (N - j) : ℕ)
    have hrj1 : 1 ≤ rj := hside_ge1 j hj
    have hrj_pos : 0 < rj := lt_of_lt_of_le zero_lt_one hrj1
    have hrd_pos : 0 < rj ^ d := pow_pos hrj_pos d
    have hsub : boxSub (0 : Vec d) L (2 ^ (N - j)) i ⊆ box (0 : Vec d) L :=
      boxSub_subset (c := 0) hL (pow_pos (by decide) _) i
    have hM : weightMass (fun _ => (1 : ℝ)) (boxSub (0 : Vec d) L (2 ^ (N - j)) i) = rj ^ d := by
      unfold weightMass boxSub
      rw [setIntegral_const, box_real_volume _ hrj_pos.le, smul_eq_mul, mul_one]
    have hset :
        {ω | weightedRatio (fun _ => (1 : ℝ)) (boxSub (0 : Vec d) L (2 ^ (N - j)) i)
          (blowUp L (torusOccupation W Y T ω)) < 1 / 2} =
        {ω | (blowUp L (torusOccupation W Y T ω) (boxSub (0 : Vec d) L (2 ^ (N - j)) i)).toReal <
          rj ^ d / 2} := by
      ext ω
      simp only [Set.mem_ofPred_eq, weightedRatio, hM, div_lt_iff₀ hrd_pos]
      ring_nf
    rw [hset]
    let m0 : ℕ := Nat.ceil (p / 2)
    have htail := torus_blowUp_box_low_mass_prob_le hd hT hs hrj1 hsub m0
    have hexp_le : -(((d - 2) * m0 : ℕ) : ℝ) ≤ -(((d : ℝ) - 2) / 2) * p := by
      have hm0 : p / 2 ≤ (m0 : ℝ) := Nat.le_ceil (p / 2)
      have hd2 : 2 ≤ d := by omega
      have hsub_d : ((d - 2 : ℕ) : ℝ) = (d : ℝ) - 2 := Nat.cast_sub hd2
      have hd_nn : (0 : ℝ) ≤ (d : ℝ) - 2 := by
        have : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
        linarith
      push_cast
      rw [hsub_d]
      nlinarith
    have hrpow_le : rj ^ (-(((d - 2) * m0 : ℕ) : ℝ)) ≤ rj ^ (-(((d : ℝ) - 2) / 2) * p) :=
      Real.rpow_le_rpow_of_exponent_le hrj1 hexp_le
    exact htail.trans (mul_le_mul_of_nonneg_left hrpow_le
      (mul_nonneg (by positivity) (torusHigherMomentConst_pos hd zero_le_one m0).le))

def torusMergeFactor (d : ℕ) (p : ℝ) :=
  weightedMergeConst d p 1 (torusRpowMomentConst d 1 p)
    ((2 : ℝ) ^ (2 * Nat.ceil (p / 2)) * torusHigherMomentConst d 1 (Nat.ceil (p / 2)))

theorem torusMergeFactor_nonneg (hd : 3 ≤ d) (hp : 1 ≤ p) : 0 ≤ torusMergeFactor d p :=
  weightedMergeConst_nonneg d hp le_rfl (torusRpowMomentConst_pos hd zero_le_one p).le
    (mul_nonneg (by positivity) (torusHigherMomentConst_pos hd zero_le_one _).le)

/-- Finite dyadic comparison. Both the free and prescribed bottom scales
use this statement. The reference side q may differ from the bottom scale. -/
theorem CommonField.torus_dyadic_comparison (u : CommonField R)
    (hd : 5 ≤ d) (hp : 1 ≤ p) (hs : BrownianSample P W Y (phase d))
    {M q ε T : ℝ} (hM1 : 1 ≤ M) (hε : 0 < ε) (hT : 0 < T) (N : ℕ)
    (hMs : M ≤ lengthAt d T / (2 : ℝ) ^ N)
    (hhalf : lengthAt d T / (2 : ℝ) ^ N ≤ lengthAt d T / 2)
    (hloc : ∀ a, box a (lengthAt d T / (2 : ℝ) ^ N) ⊆ box 0 (lengthAt d T) →
      expectedCost P (fun ω => blowUp (lengthAt d T) (torusOccupation W Y T ω)) p
        (flatAt (lengthAt d T)) (box a (lengthAt d T / (2 : ℝ) ^ N)) ≤
      (u.model.profile p q ^ max 1 p + ε ^ p) * (lengthAt d T / (2 : ℝ) ^ N) ^ d) :
    ∃ C : ℕ → ℝ, C 0 ≤ u.model.profile p q + ε ∧
      (∀ j, j < N → C (j+1) ≤ C j + torusMergeFactor d p * (2^j * M) ^ gap d p) ∧
      root p (torusPerVolume p P W Y T) ≤ C N + ε := by
  have : IsProbabilityMeasure P := brownianSample_isProbabilityMeasure hs
  have hd3 : 3 ≤ d := by omega
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hmaxp : max 1 p = p := max_eq_right hp
  have hgap_eq : gap d p = 1 - ((d : ℝ) - 2) / 2 := by unfold gap; rw [min_eq_right hp]
  have hgap_neg : gap d p < 0 := by
    rw [hgap_eq]
    have hd5 : (5 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  let Bp : ℝ := torusRpowMomentConst d 1 p
  let m0 : ℕ := Nat.ceil (p / 2)
  let Btail : ℝ := (2 : ℝ) ^ (2 * m0) * torusHigherMomentConst d 1 m0
  have hBp_nn : 0 ≤ Bp := (torusRpowMomentConst_pos hd3 zero_le_one p).le
  have hBtail_nn : 0 ≤ Btail := mul_nonneg (by positivity) (torusHigherMomentConst_pos hd3 zero_le_one m0).le
  let A : ℝ := weightedMergeConst d p 1 Bp Btail
  have hA_nn : 0 ≤ A := weightedMergeConst_nonneg d hp le_rfl hBp_nn hBtail_nn
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one hM1
  have hδ : 0 < ε ^ p := Real.rpow_pos_of_pos hε p
  let L : ℝ := lengthAt d T
  have hL_pos : 0 < L := Real.rpow_pos_of_pos hT _
  have hLd_pos : 0 < L ^ d := pow_pos hL_pos d
  let s : ℝ := L / (2 : ℝ) ^ N
  have hs_eq : L / (2 ^ N : ℕ) = s := by push_cast; rfl
  have hs1 : 1 ≤ s := hM1.trans hMs
  have hs_pos : 0 < s := zero_lt_one.trans_le hs1
  have hs_half : s ≤ L / 2 := hhalf
  let μT : Ω → Measure (Vec d) := fun ω => blowUp L (torusOccupation W Y T ω)
  let C : ℕ → ℝ := fun j => (levelWeightedCost P μT (fun _ => (1 : ℝ)) p 0 L N j / L ^ d) ^ p⁻¹
  have hD : DyadicRatioBound P μT (fun _ => (1 : ℝ)) p 0 L N Bp Btail :=
    torus_dyadicRatioBound hd3 hp hT hs (by rwa [hs_eq])
  refine ⟨C, ?_, ?_, ?_⟩
  · -- `C 0 ≤ G q + ε`
    have hpiece : ∀ i : Fin d → Fin (2 ^ N),
        ∫ ω, weightedCost p euclid (boxSub 0 L (2 ^ N) i) (fun _ => (1 : ℝ)) (μT ω) ∂P ≤
          (u.model.profile p q ^ p + ε ^ p) * s ^ d := by
      intro i
      have hsub : boxSub 0 L (2 ^ N) i ⊆ box 0 L :=
        boxSub_subset (c := 0) hL_pos (pow_pos (by decide) _) i
      have hbox_eq : boxSub 0 L (2 ^ N) i = box (boxSubCorner 0 L (2 ^ N) i) s := by
        unfold boxSub; rw [hs_eq]
      have hfin_i : ∀ᵐ ω ∂P, μT ω (boxSub 0 L (2 ^ N) i) ≠ ∞ :=
        hD.fin.mono fun ω hω => ne_top_of_le_ne_top hω (measure_mono hsub)
      have heq1 :
          ∫ ω, weightedCost p euclid (boxSub 0 L (2 ^ N) i) (fun _ => (1 : ℝ)) (μT ω) ∂P =
            expectedCost P μT p (flatAt L) (box (boxSubCorner 0 L (2 ^ N) i) s) := by
        simp_rw [weightedCost_one_eq_uniformCost]
        rw [hbox_eq] at hfin_i ⊢
        exact expectedCost_euclid_eq_flatAt_of_le_half hs_pos hs_half hp_pos hfin_i
      rw [heq1]
      have hloc_i := hloc (boxSubCorner 0 L (2 ^ N) i) (by rwa [← hbox_eq])
      rwa [hmaxp] at hloc_i
    have hcard : ((Finset.univ : Finset (Fin d → Fin (2 ^ N))).card : ℝ) * s ^ d = L ^ d := by
      simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
      dsimp only [s]
      rw [div_pow, mul_div_cancel₀ _ (pow_ne_zero d (pow_ne_zero N (two_ne_zero : (2 : ℝ) ≠ 0)))]
    have hlevel0 : levelWeightedCost P μT (fun _ => (1 : ℝ)) p 0 L N 0 / L ^ d ≤
        u.model.profile p q ^ p + ε ^ p := by
      rw [div_le_iff₀ hLd_pos]
      unfold levelWeightedCost
      simp only [Nat.sub_zero]
      calc
        ∑ i : Fin d → Fin (2 ^ N),
            ∫ ω, weightedCost p euclid (boxSub 0 L (2 ^ N) i) (fun _ => (1 : ℝ)) (μT ω) ∂P
            ≤ ∑ _i : Fin d → Fin (2 ^ N), (u.model.profile p q ^ p + ε ^ p) * s ^ d :=
              Finset.sum_le_sum fun i _ => hpiece i
        _ = ((Finset.univ : Finset (Fin d → Fin (2 ^ N))).card : ℝ) *
              ((u.model.profile p q ^ p + ε ^ p) * s ^ d) := by
              rw [Finset.sum_const, nsmul_eq_mul]
        _ = (u.model.profile p q ^ p + ε ^ p) *
              (((Finset.univ : Finset (Fin d → Fin (2 ^ N))).card : ℝ) * s ^ d) := by ring
        _ = (u.model.profile p q ^ p + ε ^ p) * L ^ d := by rw [hcard]
    have h0_nn : 0 ≤ levelWeightedCost P μT (fun _ => (1 : ℝ)) p 0 L N 0 / L ^ d :=
      div_nonneg (Finset.sum_nonneg fun i _ => integral_nonneg fun _ =>
        weightedCost_nonneg p euclid_nonneg_pair _ _ _) hLd_pos.le
    have h1 := Real.rpow_le_rpow h0_nn hlevel0 (inv_nonneg.mpr hp_pos.le)
    have h2 := rpow_inv_add_le hp (Real.rpow_nonneg (u.model.profile_nonneg p q) p) hδ.le
    rw [Real.rpow_rpow_inv (u.model.profile_nonneg p q) hp_pos.ne',
      Real.rpow_rpow_inv hε.le hp_pos.ne'] at h2
    exact h1.trans h2
  · -- Step `j < N`: `C (j + 1) ≤ C j + A * (2^j * M) ^ gap d p`
    intro j hj
    have hstep := weighted_dyadic_step hd3 hp zero_lt_one le_rfl hL_pos hBp_nn hBtail_nn hj
      measurable_const (fun _ _ => le_rfl) (fun _ _ => by norm_num) hD
    have hM_L : weightMass (fun _ => (1 : ℝ)) (box (0 : Vec d) L) = L ^ d := by
      unfold weightMass
      rw [setIntegral_const, box_real_volume 0 hL_pos.le, smul_eq_mul, mul_one]
    rw [hM_L] at hstep
    have hdiv_pos : 0 < (L ^ d) ^ p⁻¹ := Real.rpow_pos_of_pos hLd_pos p⁻¹
    have hC_eq : ∀ l, C l = (levelWeightedCost P μT (fun _ => (1 : ℝ)) p 0 L N l) ^ p⁻¹ /
        (L ^ d) ^ p⁻¹ := fun l => by
      dsimp only [C]
      have hl_nn : 0 ≤ levelWeightedCost P μT (fun _ => (1 : ℝ)) p 0 L N l :=
        Finset.sum_nonneg fun i _ => integral_nonneg fun _ =>
          weightedCost_nonneg p euclid_nonneg_pair _ _ _
      exact Real.div_rpow hl_nn hLd_pos.le p⁻¹
    rw [hC_eq (j + 1), hC_eq j]
    have hdiv_step := div_le_div_of_nonneg_right hstep hdiv_pos.le
    rw [add_div] at hdiv_step
    have hsimp :
        A * (L ^ d) ^ p⁻¹ * (L / (2 ^ (N - j) : ℕ)) ^ (1 - ((d : ℝ) - 2) / 2) / (L ^ d) ^ p⁻¹ =
          A * (L / (2 ^ (N - j) : ℕ)) ^ gap d p := by
      rw [← hgap_eq]
      field_simp [hdiv_pos.ne']
    rw [hsimp] at hdiv_step
    have hrj_ge : (2 : ℝ) ^ j * M ≤ L / (2 ^ (N - j) : ℕ) := by
      have hrj_eq : L / (2 ^ (N - j) : ℕ) = (2 : ℝ) ^ j * s := by
        dsimp only [s]
        have hpow : (2 : ℝ) ^ j * (2 : ℝ) ^ (N - j) = (2 : ℝ) ^ N := by
          rw [← pow_add, Nat.add_sub_of_le hj.le]
        push_cast
        field_simp [pow_ne_zero (N - j) (two_ne_zero : (2 : ℝ) ≠ 0),
          pow_ne_zero N (two_ne_zero : (2 : ℝ) ≠ 0)]
        nlinarith [hpow]
      rw [hrj_eq]
      exact mul_le_mul_of_nonneg_left hMs (by positivity)
    have hrpow_mono : (L / (2 ^ (N - j) : ℕ)) ^ gap d p ≤ ((2 : ℝ) ^ j * M) ^ gap d p :=
      Real.rpow_le_rpow_of_nonpos (mul_pos (by positivity) hM_pos) hrj_ge hgap_neg.le
    exact hdiv_step.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hrpow_mono hA_nn))
  · -- Top level `j = N`: `root p (torusPerVolume p P W Y T) ≤ C N + ε`
    have hroot : root p (torusPerVolume p P W Y T) = (torusPerVolume p P W Y T) ^ p⁻¹ := by
      simp [root, hmaxp]
    rw [hroot]
    have hCN_eq : C N = (expectedCost P μT p euclid (box 0 L) / L ^ d) ^ p⁻¹ := by
      dsimp only [C, levelWeightedCost]
      rw [Nat.sub_self, pow_zero]
      have huniq : (Finset.univ : Finset (Fin d → Fin 1)) = {fun _ => 0} := by
        ext i; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
        funext j; exact Fin.eq_zero (i j)
      rw [huniq, Finset.sum_singleton, boxSub_one_eq 0 L (fun _ => 0)]
      simp_rw [weightedCost_one_eq_uniformCost]
      rfl
    have hflat_le : expectedCost P μT p (flatAt L) (box 0 L) ≤ expectedCost P μT p euclid (box 0 L) := by
      unfold expectedCost
      have hpart := torus_partition_law hd3 hs hT
      have hvol0 : volume (box (0 : Vec d) L) ≠ 0 := by
        rw [box_volume]; exact pow_ne_zero _ (ENNReal.ofReal_pos.mpr hL_pos).ne'
      have hint_flat := hpart.cost (dist := flatAt L) (box_measurable 0 L) subset_rfl hvol0
        subset_rfl hp_pos (fun _ _ => euclideanNorm_nonneg _) (continuous_flatAt L)
      have hint_euc := hpart.cost (dist := euclid) (box_measurable 0 L) subset_rfl hvol0
        subset_rfl hp_pos euclid_nonneg_pair euclid_continuous_pair
      refine integral_mono_ae hint_flat hint_euc ?_
      filter_upwards [hD.fin] with ω hω
      exact uniformCost_mono_dist_box hL_pos hp_pos hω (fun _ _ => euclideanNorm_nonneg _)
        (fun a b => flatAt_le_euclid hL_pos.le a b) (continuous_flatAt L) euclid_continuous_pair
    have hper_eq : torusPerVolume p P W Y T = expectedCost P μT p (flatAt L) (box 0 L) / L ^ d := by
      unfold torusPerVolume expectedCost
      dsimp only
      rw [box_real_volume 0 hL_pos.le]
    have hper_le : torusPerVolume p P W Y T ≤ expectedCost P μT p euclid (box 0 L) / L ^ d := by
      rw [hper_eq]
      exact div_le_div_of_nonneg_right hflat_le hLd_pos.le
    have hper_nn : 0 ≤ torusPerVolume p P W Y T := by
      rw [hper_eq]
      exact div_nonneg (integral_nonneg fun _ => uniformCost_nonneg p
        (fun _ _ => euclideanNorm_nonneg _) _ _) hLd_pos.le
    have hrpow_le := Real.rpow_le_rpow hper_nn hper_le (inv_nonneg.mpr hp_pos.le)
    rw [← hCN_eq] at hrpow_le
    linarith

/-- The torus half of `CommonField.large_power_upper` (`Higher.lean`) for all `5 ≤ d` and `1 ≤ p`
(without any `p < (d - 2) / 2` restriction). -/
theorem CommonField.torus_large_power_upper (u : CommonField R)
    (hd : 5 ≤ d) (hp : 1 ≤ p) (hs : BrownianSample P W Y (phase d)) :
    TowerUpper d p (u.model.profile p) atTop (root p ∘ torusPerVolume p P W Y) := by
  have : IsProbabilityMeasure P := brownianSample_isProbabilityMeasure hs
  have hd3 : 3 ≤ d := by omega
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
  obtain ⟨_, htr⟩ := u.quarter_transport hd3
  have hrat : TorusRational id u.model p P W Y := htr.torus_rational_real hd3 hp_pos (u.fine hd3) hs
  intro ε hε
  refine ⟨torusMergeFactor d p, torusMergeFactor_nonneg hd3 hp, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with M hM1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one hM1
  have hδ : 0 < ε ^ p := Real.rpow_pos_of_pos hε p
  obtain ⟨m, q, hMm, hm2M, hMq, hq2M, hlocal⟩ :=
    RationalBoxes.finite_max hrat hp_pos hM_pos hδ
      (fun r => Real.rpow_nonneg (u.model.profile_nonneg p r) _)
      (by
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
        have hL : 0 < lengthAt d T := Real.rpow_pos_of_pos hT _
        intro r s y
        exact (torus_partition_law hd3 hs hT).shell hd3 hp_pos (fun _ _ => euclideanNorm_nonneg _)
          (flatAt_le_euclid hL.le) (continuous_flatAt _))
  have hm1 : 1 ≤ m := hM1.trans hMm
  have hm_pos : 0 < m := lt_of_lt_of_le zero_lt_one hm1
  refine ⟨u.model.profile p q + ε, ?_⟩
  filter_upwards [hlocal, (lengthAt_tendsto hd3).eventually (eventually_ge_atTop (4 * m)),
    eventually_gt_atTop (0 : ℝ)] with T hloc hL4m hT
  let L : ℝ := lengthAt d T
  obtain ⟨N, hs_ge_m, hs_le_2m⟩ := exists_dyadic_scale hm_pos (by linarith : m ≤ L)
  let s : ℝ := L / (2 : ℝ) ^ N
  have hsmall : s ≤ L / 2 := by linarith
  obtain ⟨C, h0, hj, he⟩ := u.torus_dyadic_comparison hd hp hs (q := q) hM1 hε hT N
    (hMm.trans hs_ge_m) hsmall (hloc s hs_ge_m hs_le_2m)
  exact ⟨q, N, C, hMq, hq2M, h0, h0, hj, he⟩

end TorusLargePower

end

end SharpTorus
