module

public import Torus.TorusLargePower
public import Torus.SymmetricCost
public import Torus.Compat

@[expose] public section

/-! Uniform bounds for all admissible torus powers, including real
horizons, and extraction at the full lower limit. -/

namespace SharpTorus
open Finset MeasureTheory ProbabilityTheory Filter OMA.S_arxiv_2307_10325 OMA.R_arxiv_2307_10325_R1
open scoped ENNReal NNReal Topology
noncomputable section

variable {d : ℕ} {R : ProbabilityMeasure (CellSpace d)} {p : ℝ} {Ω : Type}
  [MeasurableSpace Ω] {P : Measure Ω} {W : Motion d Ω} {Y : ℕ → Ω → Vec d}

def torusUniformConst (d : ℕ) (p : ℝ) :=
  weightedBlockConst d p 1 (torusRpowMomentConst d 1 p)
    ((2 : ℝ) ^ (2 * Nat.ceil (p / 2)) * torusHigherMomentConst d 1 (Nat.ceil (p / 2)))

theorem torus_convex_bound (hd : 5 ≤ d) (hp : 1 ≤ p)
    (h : BrownianSample P W Y (phase d)) {T : ℝ} (ht : 1 ≤ T) :
    torusSeq p P W Y T ≤ torusUniformConst d p := by
  have := brownianSample_isProbabilityMeasure h
  have hd3 : 3 ≤ d := by omega
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd3
  have ht' := zero_lt_one.trans_le ht
  have hp' := zero_lt_one.trans_le hp
  let L := lengthAt d T
  have hl : 1 ≤ L := Real.one_le_rpow ht (one_div_nonneg.mpr (by linarith))
  have hl' := zero_lt_one.trans_le hl
  obtain ⟨N,h1,h2⟩ := exists_dyadic_scale zero_lt_one hl
  have hn : 1 ≤ L / (2 ^ N : ℕ) := by simpa using h1
  have hn' : L / (2 ^ N : ℕ) ≤ 2 := by simpa using h2
  have hx := torus_dyadicRatioBound hd3 hp ht' h hn
  have hb := weighted_block_estimate hd hp zero_lt_one (le_refl (1 : ℝ))
    (torusRpowMomentConst_pos hd3 zero_le_one p).le
    (mul_nonneg (by positivity) (torusHigherMomentConst_pos hd3 zero_le_one _).le) hn hn'
    measurable_const (fun _ _ ↦ le_rfl) (fun _ _ ↦ by norm_num) hx
  have he : weightMass (fun _ ↦ (1 : ℝ)) (box (0 : Vec d) L) = L ^ d := by
    simp [weightMass,box_real_volume _ hl'.le]
  simp_rw [weightedCost_one_eq_uniformCost] at hb
  change _ ≤ torusUniformConst d p * weightMass _ (box (0 : Vec d) L) at hb
  rw [he] at hb
  rw [← torus_volume_formula hd3 h p ht',torusPerVolume]
  change (∫ ω, uniformCost p (flatAt L) (box 0 L) (blowUp L (torusOccupation W Y T ω)) ∂P) /
    volume.real (box 0 L) ≤ _
  rw [box_real_volume _ hl'.le]
  refine (div_le_iff₀ (pow_pos hl' d)).mpr (le_trans ?_ hb)
  have htower := torus_partition_law hd3 h ht'
  have hv : volume (box (0 : Vec d) L) ≠ 0 := by
    rw [box_volume]
    exact pow_ne_zero _ (ENNReal.ofReal_pos.mpr hl').ne'
  refine integral_mono_ae
    (htower.cost (dist := flatAt L) (box_measurable 0 L) subset_rfl hv subset_rfl hp'
      (fun _ _ ↦ euclideanNorm_nonneg _) (continuous_flatAt L))
    (htower.cost (dist := euclid) (box_measurable 0 L) subset_rfl hv subset_rfl hp'
      euclid_nonneg_pair euclid_continuous_pair) ?_
  filter_upwards [hx.fin] with ω hω
  exact uniformCost_mono_dist_box hl' hp' hω (fun _ _ ↦ euclideanNorm_nonneg _)
    (flatAt_le_euclid hl'.le) (continuous_flatAt L) euclid_continuous_pair

theorem Allowed.convex_or_gap (hd : Allowed d p) :
    (5 ≤ d ∧ 1 ≤ p) ∨ p < ((d : ℝ)-2)/2 := by
  rcases hd with ⟨_,hg⟩ | he
  · exact Or.inr hg
  by_cases hp : 1 ≤ p
  · exact Or.inl ⟨he,hp⟩
  have h : (5 : ℝ) ≤ d := by exact_mod_cast he
  right
  linarith

theorem torus_bounds_all (hd : Allowed d p) (hp : 0 < p) :
    ∃ c C : ℝ, 0 < c ∧ ∀ {A : Type} [MeasurableSpace A] {U : Measure A}
      {V : Motion d A} {Z : ℕ → A → Vec d}, BrownianSample U V Z (phase d) →
      ∀ {T : ℝ}, 1 ≤ T → c ≤ torusSeq p U V Z T ∧ torusSeq p U V Z T ≤ C := by
  obtain ⟨c,hc,h⟩ := torus_positive hd.dim
  rcases hd.convex_or_gap with ⟨hd',hp'⟩ | hg
  · refine ⟨c^p/8,torusUniformConst d p,by positivity,?_⟩
    exact fun hs _ ht ↦ ⟨h hs hp ht,torus_convex_bound hd' hp' hs ht⟩
  · obtain ⟨K,_,hk⟩ := torus_uniform_upper hd.dim hp hg
    refine ⟨c^p/8,K,by positivity,?_⟩
    exact fun hs _ ht ↦ ⟨h hs hp ht,hk hs ht⟩

theorem CommonField.torus_energy_all (u : CommonField R) (hd : Allowed d p) (hp : 0 < p)
    (h : BrownianSample P W Y (phase d)) :
    FieldTransport u.model p (liminf (torusSeq p P W Y) atTop) := by
  obtain ⟨_,_,_,hu⟩ := torus_bounds_all hd hp
  exact u.torus_energy hd.dim hp h (isBoundedUnder_of_eventually_le
    ((eventually_ge_atTop (1 : ℝ)).mono fun _ ht ↦ (hu h ht).2)).isCoboundedUnder_ge

theorem CommonField.torus_levels_all (u : CommonField R) (hd : Allowed d p) (hp : 0 < p)
    (h : BrownianSample P W Y (phase d)) :
    TowerUpper d p (u.model.profile p) atTop (root p ∘ torusPerVolume p P W Y) := by
  rcases hd.convex_or_gap with ⟨hd',hp'⟩ | hg
  · exact u.torus_large_power_upper hd' hp' h
  · exact u.torus_levels hd hp hg h

end
end SharpTorus
