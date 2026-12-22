module

public import Torus.CommonLocal
public import Mathlib.Analysis.Calculus.MeanValue
public import Torus.Compat

@[expose] public section

namespace SharpTorus

open Filter MeasureTheory ProbabilityTheory OMA.S_arxiv_2307_10325
open scoped NNReal ENNReal BigOperators Topology

noncomputable section

/-! ### Section 1: Elementary MVT Lipschitz bound for `t ↦ t ^ p` and closed-box diameter -/

lemma rpow_sub_rpow_le_of_le {p x y B : ℝ} (hp : 1 ≤ p)
    (hx0 : 0 ≤ x) (hxy : x ≤ y) (hyB : y ≤ B) :
    y ^ p - x ^ p ≤ p * B ^ (p - 1) * (y - x) := by
  by_cases heq : x = y
  · subst heq; simp
  · have hlt : x < y := lt_of_le_of_ne hxy heq
    have hp0 : 0 ≤ p := by linarith
    have hf_cont : ContinuousOn (fun t : ℝ => t ^ p) (Set.Icc x y) :=
      (Real.continuous_rpow_const hp0).continuousOn
    have hf_deriv : ∀ t ∈ Set.Ioo x y, HasDerivAt (fun t : ℝ => t ^ p) (p * t ^ (p - 1)) t :=
      fun t ht => Real.hasDerivAt_rpow_const (Or.inl (lt_of_le_of_lt hx0 ht.1).ne')
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ => t ^ p)
      (fun t : ℝ => p * t ^ (p - 1)) hlt hf_cont hf_deriv
    have hξ0 : 0 < ξ := lt_of_le_of_lt hx0 hξ.1
    have hξB : ξ ≤ B := hξ.2.le.trans hyB
    have hpow_le : ξ ^ (p - 1) ≤ B ^ (p - 1) :=
      Real.rpow_le_rpow hξ0.le hξB (by linarith)
    have hsub_pos : 0 < y - x := sub_pos.mpr hlt
    have heq_sub : y ^ p - x ^ p = p * ξ ^ (p - 1) * (y - x) := by
      rw [hslope, div_mul_cancel₀ _ hsub_pos.ne']
    rw [heq_sub]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hpow_le hp0) hsub_pos.le

lemma abs_rpow_sub_rpow_le {p a b B : ℝ} (hp : 1 ≤ p)
    (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) (haB : a ≤ B) (hbB : b ≤ B) :
    |a ^ p - b ^ p| ≤ p * B ^ (p - 1) * |a - b| := by
  have hp0 : 0 ≤ p := by linarith
  rcases le_total a b with hab | hba
  · have hpow : a ^ p ≤ b ^ p := Real.rpow_le_rpow ha0 hab hp0
    rw [abs_sub_comm (a ^ p) (b ^ p), abs_of_nonneg (sub_nonneg.mpr hpow),
      abs_sub_comm a b, abs_of_nonneg (sub_nonneg.mpr hab)]
    exact rpow_sub_rpow_le_of_le hp ha0 hab hbB
  · have hpow : b ^ p ≤ a ^ p := Real.rpow_le_rpow hb0 hba hp0
    rw [abs_of_nonneg (sub_nonneg.mpr hpow), abs_of_nonneg (sub_nonneg.mpr hba)]
    exact rpow_sub_rpow_le_of_le hp hb0 hba haB

lemma closedBox_diameter {d : ℕ} (c : Vec d) {R : ℝ} (hR : 0 ≤ R)
    {x y : Vec d} (hx : x ∈ closedBox c R) (hy : y ∈ closedBox c R) :
    euclid x y ≤ Real.sqrt d * R := by
  unfold euclid euclideanNorm
  have hterm : ∀ i : Fin d, (x i - y i) ^ 2 ≤ R ^ 2 := fun i => by
    have hxi := mem_closedBox.mp hx i
    have hyi := mem_closedBox.mp hy i
    rw [sq_le_sq, abs_of_nonneg hR, abs_le]
    constructor <;> linarith
  calc
    Real.sqrt (∑ i : Fin d, (x i - y i) ^ 2)
        ≤ Real.sqrt (∑ _i : Fin d, R ^ 2) := Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => hterm i)
    _ = Real.sqrt ((d : ℝ) * R ^ 2) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ = Real.sqrt d * R := by
          rw [Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq hR]

/-! ### Section 2: Deterministic and expected mesh approximation for `p ≥ 1` -/

/-- Deterministic mesh approximation for all `p ≥ 1`, with error linear in `(μ (box c R)).toReal`. -/
theorem uniformCost_meshCost_approx_ge_one {d : ℕ} {ι : Type} [Fintype ι]
    {c : Vec d} {R δ p : ℝ} {A : ι → Set (Vec d)} {u : ι → Vec d}
    {μ : Measure (Vec d)} [IsFiniteMeasure μ]
    (hR : 0 < R) (hδ : 0 ≤ δ) (hp1 : 1 ≤ p)
    (hA : ∀ i, MeasurableSet (A i))
    (hdisj : Pairwise fun i j => Disjoint (A i) (A j))
    (hcover : box c R = ⋃ i, A i)
    (hu : Function.Injective u)
    (huK : ∀ i, u i ∈ closedBox c R)
    (hrep : ∀ i, ∀ x ∈ A i, euclid x (u i) ≤ δ) :
    |uniformCost p euclid (box c R) μ -
      meshCost p u (cellVolumes A (box c R)) (cellMass μ A)| ≤
      2 * p * (Real.sqrt d * R) ^ (p - 1) * δ * (μ (box c R)).toReal := by
  have hp : 0 < p := lt_of_lt_of_le zero_lt_one hp1
  let S : Set (Vec d) := box c R
  let K : Set (Vec d) := closedBox c R
  have hSmeas : MeasurableSet S := box_measurable c R
  have hKmeas : MeasurableSet K := closedBox_measurable c R
  have hKcompact : IsCompact K := isCompact_closedBox c R
  have hvoltop : volume S ≠ ∞ := by simpa [S] using box_volume_finite c R
  have hvolreal : volume.real S = R ^ d := by simpa [S] using box_real_volume c hR.le
  have hvolpos : 0 < volume.real S := by rw [hvolreal]; exact pow_pos hR d
  have hvol0 : volume S ≠ 0 := by
    intro hzero
    have : volume.real S = 0 := by rw [measureReal_def, hzero, ENNReal.toReal_zero]
    linarith
  have hq_nonneg : ∀ j : ι, 0 ≤ cellVolumes A S j :=
    fun j => cellVolumes_nonneg A measureReal_nonneg j
  have hqsum : ∑ j : ι, cellVolumes A S j = 1 :=
    cellVolumes_sum hA hdisj (by simpa [S] using hcover) (ne_of_gt hvolpos) hvoltop
  have hAS : ∀ i : ι, A i ⊆ S := fun i => by
    rw [show S = ⋃ i, A i by simpa [S] using hcover]
    exact Set.subset_iUnion A i
  let q : ι → ℝ := cellVolumes A S
  let m : ι → ℝ := cellMass μ A
  let M : ℝ := (μ S).toReal
  have hM_nn : 0 ≤ M := ENNReal.toReal_nonneg
  let w : ι → ℝ := fun j => M * q j
  let ν : Measure (Vec d) := uniformTarget μ S
  let σ : Measure (Vec d) := atomicMeasure u m
  let τ : Measure (Vec d) := atomicMeasure u w
  have hm_nonneg : ∀ i : ι, 0 ≤ m i := fun i => cellMass_nonneg μ A i
  have hw_nonneg : ∀ j : ι, 0 ≤ w j := fun j => mul_nonneg hM_nn (hq_nonneg j)
  have hσfin : IsFiniteMeasure σ := atomicMeasure_isFiniteMeasure u m
  have hτfin : IsFiniteMeasure τ := atomicMeasure_isFiniteMeasure u w
  have hνfin : IsFiniteMeasure ν := uniformTarget_isFiniteMeasure (μ := μ) hvol0 hvoltop
  have hmuniv : ∑ i : ι, m i = M := by
    simpa [m, M] using cellMass_sum (μ := μ) hA hdisj (by simpa [S] using hcover)
  have hμSuniv : (μ.restrict S) Set.univ = μ S := by simp
  have hσuniv : σ Set.univ = μ S := by
    dsimp only [σ]
    rw [atomicMeasure_univ u hm_nonneg, hmuniv, ENNReal.ofReal_toReal (measure_lt_top μ S).ne]
  have hwsum : ∑ j : ι, w j = M := by
    dsimp only [w]
    rw [← Finset.mul_sum, hqsum, mul_one]
  have hτuniv : τ Set.univ = μ S := by
    dsimp only [τ]
    rw [atomicMeasure_univ u hw_nonneg, hwsum, ENNReal.ofReal_toReal (measure_lt_top μ S).ne]
  have hνuniv : ν Set.univ = μ S := uniformTarget_apply_univ (μ := μ) (S := S) hvol0 hvoltop
  have hνrest : ν.restrict S = ν :=
    Measure.restrict_eq_self_of_ae_mem (uniformTarget_ae_support hSmeas)
  have hνS : ν S = μ S := by
    have h := congrArg (fun (ρ : Measure (Vec d)) => ρ Set.univ) hνrest
    simp only [Measure.restrict_apply_univ] at h
    exact h.trans hνuniv
  have hσμ_le : transportCost p euclid (μ.restrict S) σ ≤ δ ^ p * M := by
    dsimp only [σ]
    have hfst : Measure.map Prod.fst (partitionCoupling μ A u) = μ.restrict S := by
      simpa [Measure.fst] using
        partitionCoupling_fst (A := A) (S := S) μ u hA hdisj (by simpa [S] using hcover)
    have hsnd : Measure.map Prod.snd (partitionCoupling μ A u) = atomicMeasure u m := by
      simpa [Measure.snd, m] using partitionCoupling_snd μ A u
    exact (transportCost_le_of_coupling p (fun x y => euclid_nonneg x y) hfst hsnd).trans
      (partitionCoupling_integral_le μ hA hdisj (by simpa [S] using hcover) hrep hδ hp)
  have hντ_le : transportCost p euclid ν τ ≤ δ ^ p * M := by
    dsimp only [τ]
    have hcell : cellMass ν A = w := by
      funext i
      dsimp only [ν, w, q, M]
      exact cellMass_uniformTarget (hA i) (hAS i)
    have hfst : Measure.map Prod.fst (partitionCoupling ν A u) = ν := by
      have h := partitionCoupling_fst (A := A) (S := S) ν u hA hdisj (by simpa [S] using hcover)
      exact (show (partitionCoupling ν A u).fst = ν from h.trans hνrest)
    have hsnd : Measure.map Prod.snd (partitionCoupling ν A u) = atomicMeasure u w := by
      simpa [Measure.snd, hcell] using partitionCoupling_snd ν A u
    have hint := partitionCoupling_integral_le (ρ := ν) hA hdisj (by simpa [S] using hcover) hrep hδ hp
    have hνSbox : ν (box c R) = μ S := by simpa [S] using hνS
    rw [hνSbox] at hint
    exact (transportCost_le_of_coupling p (fun x y => euclid_nonneg x y) hfst hsnd).trans hint
  have hsym_euclid : (fun x y : Vec d => euclid y x) = euclid := funext fun x => funext fun y => euclid_comm y x
  have hσμ_le' : transportCost p euclid σ (μ.restrict S) ≤ δ ^ p * M := by
    have hswap := transportCost_swap (p := p) (dist := euclid)
      (euclid_pow_measurable hp.le) σ (μ.restrict S)
    rw [hswap, hsym_euclid]
    exact hσμ_le
  have hτν_le : transportCost p euclid τ ν ≤ δ ^ p * M := by
    have hswap := transportCost_swap (p := p) (dist := euclid)
      (euclid_pow_measurable hp.le) τ ν
    rw [hswap, hsym_euclid]
    exact hντ_le
  have hμSK : ∀ᵐ x ∂(μ.restrict S), x ∈ K := by
    filter_upwards [ae_restrict_mem hSmeas] with x hx
    exact box_subset_closedBox c R (by simpa [S] using hx)
  have hσK : ∀ᵐ x ∂σ, x ∈ K := by
    simpa [σ, K] using ae_atomicMeasure_mem (u := u) (K := closedBox c R) huK m
  have hτK : ∀ᵐ x ∂τ, x ∈ K := by
    simpa [τ, K] using ae_atomicMeasure_mem (u := u) (K := closedBox c R) huK w
  have hνK : ∀ᵐ x ∂ν, x ∈ K := by
    filter_upwards [uniformTarget_ae_support (μ := μ) hSmeas] with x hx
    exact box_subset_closedBox c R (by simpa [S] using hx)
  let N : ℝ≥0 := ⟨M, hM_nn⟩
  have hNμS : (μ.restrict S).real Set.univ ≤ N := by
    dsimp only [N, M]; rw [measureReal_def, hμSuniv]; exact le_rfl
  have hNσ : σ.real Set.univ ≤ N := by
    dsimp only [N, M]; rw [measureReal_def, hσuniv]; exact le_rfl
  have hmesh : meshCost p u q m = transportCost p euclid σ τ := by
    have hmass : massVec m = m := funext fun i => abs_of_nonneg (hm_nonneg i)
    have htarget : targetVec q m = w := by
      funext j
      dsimp only [targetVec, massVec, w]
      have hsum_abs : ∑ i : ι, |m i| = M := by
        calc
          ∑ i : ι, |m i| = ∑ i : ι, m i := Finset.sum_congr rfl fun i _ => abs_of_nonneg (hm_nonneg i)
          _ = M := hmuniv
      rw [hsum_abs]
    rw [meshCost_eq_atomicMeshCost hu p hq_nonneg hqsum m]
    dsimp only [atomicMeshCost, σ, τ]
    rw [hmass, htarget]
    rfl
  -- Root-cost triangle inequalities for `1 ≤ p` (`root p x = x ^ p⁻¹`).
  have hroot_eq : ∀ x : ℝ, root p x = x ^ p⁻¹ := fun x => by
    simp [root, max_eq_right hp1]
  have hroot_δM : root p (δ ^ p * M) = δ * M ^ p⁻¹ := by
    rw [hroot_eq, Real.mul_rpow (Real.rpow_nonneg hδ p) hM_nn, Real.rpow_rpow_inv hδ hp.ne']
  have hroot_mono : ∀ {x y : ℝ}, 0 ≤ x → x ≤ y → root p x ≤ root p y := fun hx hxy => by
    rw [hroot_eq, hroot_eq]
    exact Real.rpow_le_rpow hx hxy (inv_nonneg.mpr hp.le)
  have htri1 := root_transportCost_triangle (K := K) (p := p) (dist := euclid)
    (μ := μ.restrict S) (η := σ) (ν := ν) (N := N) hKcompact hp euclid_continuous euclid_nonneg
    euclid_triangle hμSK hσK hνK (hμSuniv.trans hσuniv.symm) (hσuniv.trans hνuniv.symm) hNμS
  have htri2 := root_transportCost_triangle (K := K) (p := p) (dist := euclid)
    (μ := σ) (η := τ) (ν := ν) (N := N) hKcompact hp euclid_continuous euclid_nonneg
    euclid_triangle hσK hτK hνK (hσuniv.trans hτuniv.symm) (hτuniv.trans hνuniv.symm) hNσ
  have htri3 := root_transportCost_triangle (K := K) (p := p) (dist := euclid)
    (μ := σ) (η := μ.restrict S) (ν := τ) (N := N) hKcompact hp euclid_continuous euclid_nonneg
    euclid_triangle hσK hμSK hτK (hσuniv.trans hμSuniv.symm) (hμSuniv.trans hτuniv.symm) hNσ
  have htri4 := root_transportCost_triangle (K := K) (p := p) (dist := euclid)
    (μ := μ.restrict S) (η := ν) (ν := τ) (N := N) hKcompact hp euclid_continuous euclid_nonneg
    euclid_triangle hμSK hνK hτK (hμSuniv.trans hνuniv.symm) (hνuniv.trans hτuniv.symm) hNμS
  have h1 : root p (transportCost p euclid (μ.restrict S) σ) ≤ δ * M ^ p⁻¹ :=
    (hroot_mono (transportCost_nonneg p euclid_nonneg _ _) hσμ_le).trans_eq hroot_δM
  have h2 : root p (transportCost p euclid τ ν) ≤ δ * M ^ p⁻¹ :=
    (hroot_mono (transportCost_nonneg p euclid_nonneg _ _) hτν_le).trans_eq hroot_δM
  have h3 : root p (transportCost p euclid σ (μ.restrict S)) ≤ δ * M ^ p⁻¹ :=
    (hroot_mono (transportCost_nonneg p euclid_nonneg _ _) hσμ_le').trans_eq hroot_δM
  have h4 : root p (transportCost p euclid ν τ) ≤ δ * M ^ p⁻¹ :=
    (hroot_mono (transportCost_nonneg p euclid_nonneg _ _) hντ_le).trans_eq hroot_δM
  let a : ℝ := (uniformCost p euclid S μ) ^ p⁻¹
  let b : ℝ := (meshCost p u q m) ^ p⁻¹
  have hu_nn : 0 ≤ uniformCost p euclid S μ := uniformCost_nonneg p euclid_nonneg S μ
  have hm_nn : 0 ≤ meshCost p u q m := meshCost_nonneg p u q m
  have ha0 : 0 ≤ a := Real.rpow_nonneg hu_nn _
  have hb0 : 0 ≤ b := Real.rpow_nonneg hm_nn _
  have hab_diff : |a - b| ≤ 2 * δ * M ^ p⁻¹ := by
    have ha_eq : root p (transportCost p euclid (μ.restrict S) ν) = a := hroot_eq _
    have hb_eq : root p (transportCost p euclid σ τ) = b := by
      rw [← hmesh]; exact hroot_eq _
    rw [abs_le]
    constructor <;> linarith
  -- Diameter bounds on `a` and `b` via `transportCost_le_subplan` with `π = 0`.
  let D : ℝ := Real.sqrt d * R
  have hD_nn : 0 ≤ D := mul_nonneg (Real.sqrt_nonneg d) hR.le
  have hu_diam : uniformCost p euclid S μ ≤ D ^ p * M := by
    have H := transportCost_le_subplan (π := (0 : Measure (Vec d × Vec d)))
      (μ := μ.restrict S) (ν := ν) (S := K) (D := D) (p := p) (dist := euclid)
      (hμSuniv.trans hνuniv.symm)
      (by rw [Measure.fst_zero]; exact Measure.zero_le _)
      (by rw [Measure.snd_zero]; exact Measure.zero_le _)
      euclid_nonneg hp.le (euclid_pow_measurable hp.le) hKmeas hμSK hνK
      (fun x hx y hy => closedBox_diameter c hR.le hx hy)
    change transportCost p euclid (μ.restrict S) ν ≤ D ^ p * M
    simpa [hμSuniv, M] using H
  have hm_diam : meshCost p u q m ≤ D ^ p * M := by
    rw [hmesh]
    have H := transportCost_le_subplan (π := (0 : Measure (Vec d × Vec d)))
      (μ := σ) (ν := τ) (S := K) (D := D) (p := p) (dist := euclid)
      (hσuniv.trans hτuniv.symm)
      (by rw [Measure.fst_zero]; exact Measure.zero_le _)
      (by rw [Measure.snd_zero]; exact Measure.zero_le _)
      euclid_nonneg hp.le (euclid_pow_measurable hp.le) hKmeas hσK hτK
      (fun x hx y hy => closedBox_diameter c hR.le hx hy)
    simpa [hσuniv, M] using H
  have hroot_DM : (D ^ p * M) ^ p⁻¹ = D * M ^ p⁻¹ := by
    rw [Real.mul_rpow (Real.rpow_nonneg hD_nn p) hM_nn, Real.rpow_rpow_inv hD_nn hp.ne']
  have haB : a ≤ D * M ^ p⁻¹ :=
    (Real.rpow_le_rpow hu_nn hu_diam (inv_nonneg.mpr hp.le)).trans_eq hroot_DM
  have hbB : b ≤ D * M ^ p⁻¹ :=
    (Real.rpow_le_rpow hm_nn hm_diam (inv_nonneg.mpr hp.le)).trans_eq hroot_DM
  have hmvt := abs_rpow_sub_rpow_le hp1 ha0 hb0 haB hbB
  rw [show a ^ p = uniformCost p euclid S μ from Real.rpow_inv_rpow hu_nn hp.ne',
    show b ^ p = meshCost p u q m from Real.rpow_inv_rpow hm_nn hp.ne'] at hmvt
  have hB_nn : 0 ≤ D * M ^ p⁻¹ := mul_nonneg hD_nn (Real.rpow_nonneg hM_nn _)
  have hstep : |uniformCost p euclid S μ - meshCost p u q m| ≤
      p * (D * M ^ p⁻¹) ^ (p - 1) * (2 * δ * M ^ p⁻¹) :=
    hmvt.trans (mul_le_mul_of_nonneg_left hab_diff
      (mul_nonneg hp.le (Real.rpow_nonneg hB_nn _)))
  refine hstep.trans_eq ?_
  by_cases hM0 : M = 0
  · have hM0' : (μ (box c R)).toReal = 0 := hM0
    rw [hM0, hM0', Real.zero_rpow (inv_ne_zero hp.ne')]
    ring
  · have hM_pos : 0 < M := lt_of_le_of_ne hM_nn (Ne.symm hM0)
    rw [Real.mul_rpow hD_nn (Real.rpow_nonneg hM_nn _), ← Real.rpow_mul hM_pos.le]
    have hpow_comb : M ^ (p⁻¹ * (p - 1)) * M ^ p⁻¹ = M := by
      rw [← Real.rpow_add hM_pos]
      have hexp : p⁻¹ * (p - 1) + p⁻¹ = 1 := by field_simp [hp.ne']; ring
      rw [hexp, Real.rpow_one]
    calc
      p * (D ^ (p - 1) * M ^ (p⁻¹ * (p - 1))) * (2 * δ * M ^ p⁻¹)
          = 2 * p * D ^ (p - 1) * δ * (M ^ (p⁻¹ * (p - 1)) * M ^ p⁻¹) := by ring
      _ = 2 * p * D ^ (p - 1) * δ * M := by rw [hpow_comb]

lemma uniformCost_meshCost_approx_of_mass_ne_top_ge_one {d : ℕ} {ι : Type} [Fintype ι]
    {c : Vec d} {R δ p : ℝ} {A : ι → Set (Vec d)} {u : ι → Vec d}
    {μ : Measure (Vec d)}
    (hR : 0 < R) (hδ : 0 ≤ δ) (hp1 : 1 ≤ p)
    (hA : ∀ i, MeasurableSet (A i))
    (hdisj : Pairwise fun i j => Disjoint (A i) (A j))
    (hcover : box c R = ⋃ i, A i)
    (hu : Function.Injective u)
    (huK : ∀ i, u i ∈ closedBox c R)
    (hrep : ∀ i, ∀ x ∈ A i, euclid x (u i) ≤ δ)
    (hμS : μ (box c R) ≠ ∞) :
    |uniformCost p euclid (box c R) μ -
      meshCost p u (cellVolumes A (box c R)) (cellMass μ A)| ≤
      2 * p * (Real.sqrt d * R) ^ (p - 1) * δ * (μ (box c R)).toReal := by
  let S : Set (Vec d) := box c R
  have hAS : ∀ i, A i ⊆ S := fun i => by
    rw [show S = ⋃ i, A i by simpa [S] using hcover]
    exact Set.subset_iUnion A i
  have : IsFiniteMeasure (μ.restrict S) := ⟨by rw [Measure.restrict_apply_univ]; exact hμS.lt_top⟩
  have h := uniformCost_meshCost_approx_ge_one (μ := μ.restrict S)
    hR hδ hp1 hA hdisj hcover hu huK hrep
  have huni : uniformCost p euclid (box c R) (μ.restrict S) = uniformCost p euclid (box c R) μ := by
    simpa [S] using uniformCost_restrict_self p S μ
  have hcell : cellMass (μ.restrict S) A = cellMass μ A := by
    simpa [S] using cellMass_restrict_of_subset (μ := μ) hA hAS
  have htot : ((μ.restrict S) (box c R)).toReal = (μ (box c R)).toReal := by
    congr 1; simp [S]
  rwa [huni, hcell, htot] at h

/-- Expected mesh approximation for arbitrary fixed powers `p ≥ 1` and locally finite random
measures of unit mean on `box c R`. -/
theorem expectedCost_meshCost_approx_ge_one {d : ℕ} {ι : Type} [Fintype ι]
    {c : Vec d} {R δ p : ℝ} {A : ι → Set (Vec d)} {u : ι → Vec d}
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : Ω → Measure (Vec d)}
    (hR : 0 < R) (hδ : 0 ≤ δ) (hp1 : 1 ≤ p)
    (hA : ∀ i, MeasurableSet (A i))
    (hdisj : Pairwise fun i j => Disjoint (A i) (A j))
    (hcover : box c R = ⋃ i, A i)
    (hu : Function.Injective u)
    (huK : ∀ i, u i ∈ closedBox c R)
    (hrep : ∀ i, ∀ x ∈ A i, euclid x (u i) ≤ δ)
    (hμ : AEMeasurable μ P)
    (hmean : (∫⁻ ω, μ ω (box c R) ∂P) = volume (box c R)) :
    |expectedCost P μ p euclid (box c R) -
      ∫ ω, meshCost p u (cellVolumes A (box c R)) (cellMass (μ ω) A) ∂P| ≤
      2 * p * (Real.sqrt d * R) ^ (p - 1) * δ * R ^ d := by
  have hp : 0 < p := lt_of_lt_of_le zero_lt_one hp1
  let S : Set (Vec d) := box c R
  have hSmeas : MeasurableSet S := box_measurable c R
  have hvolreal : volume.real S = R ^ d := by simpa [S] using box_real_volume c hR.le
  have hvolpos : 0 < volume.real S := by rw [hvolreal]; exact pow_pos hR d
  have hvol0 : volume S ≠ 0 := by
    intro hzero
    have : volume.real S = 0 := by rw [measureReal_def, hzero, ENNReal.toReal_zero]
    linarith
  have hmeas_mass : AEMeasurable (fun ω => μ ω (box c R)) P :=
    (Measure.measurable_coe hSmeas).comp_aemeasurable hμ
  have hlin_ne : (∫⁻ ω, μ ω (box c R) ∂P) ≠ ∞ := by
    rw [hmean]; exact box_volume_finite c R
  have hae_fin : ∀ᵐ ω ∂P, μ ω (box c R) ≠ ∞ :=
    (ae_lt_top' hmeas_mass hlin_ne).mono fun _ h => h.ne
  have hmass_int : Integrable (fun ω => (μ ω (box c R)).toReal) P :=
    integrable_toReal_of_lintegral_ne_top hmeas_mass hlin_ne
  have hint_unif : Integrable (fun ω => uniformCost p euclid (box c R) (μ ω)) P :=
    integrable_uniformCost_of_mass (K := closedBox c R) (S := box c R) (dist := euclid)
      (isCompact_closedBox c R) hSmeas (box_subset_closedBox c R) hvol0 hp
      euclid_continuous euclid_nonneg hμ hae_fin hmass_int
  have hint_mesh : Integrable
      (fun ω => meshCost p u (cellVolumes A (box c R)) (cellMass (μ ω) A)) P :=
    integrable_meshCost_cellMass hR hA hdisj hcover hμ hmean
  let K_err : ℝ := 2 * p * (Real.sqrt d * R) ^ (p - 1) * δ
  have hae_point : ∀ᵐ ω ∂P,
      |uniformCost p euclid (box c R) (μ ω) -
        meshCost p u (cellVolumes A (box c R)) (cellMass (μ ω) A)| ≤
        K_err * (μ ω (box c R)).toReal := by
    filter_upwards [hae_fin] with ω hfin
    exact uniformCost_meshCost_approx_of_mass_ne_top_ge_one (μ := μ ω)
      hR hδ hp1 hA hdisj hcover hu huK hrep hfin
  have hmass_eq : ∫ ω, (μ ω (box c R)).toReal ∂P = R ^ d := by
    rw [integral_toReal hmeas_mass (ae_lt_top' hmeas_mass hlin_ne), hmean]
    simpa [measureReal_def] using box_real_volume c hR.le
  calc
    |expectedCost P μ p euclid (box c R) -
        ∫ ω, meshCost p u (cellVolumes A (box c R)) (cellMass (μ ω) A) ∂P|
        = |∫ ω, (uniformCost p euclid (box c R) (μ ω) -
            meshCost p u (cellVolumes A (box c R)) (cellMass (μ ω) A)) ∂P| := by
          unfold expectedCost; rw [integral_sub hint_unif hint_mesh]
    _ ≤ ∫ ω, |uniformCost p euclid (box c R) (μ ω) -
            meshCost p u (cellVolumes A (box c R)) (cellMass (μ ω) A)| ∂P :=
          abs_integral_le_integral_abs
    _ ≤ ∫ ω, K_err * (μ ω (box c R)).toReal ∂P :=
          integral_mono_ae (hint_unif.sub hint_mesh).abs (hmass_int.const_mul K_err) hae_point
    _ = K_err * R ^ d := by rw [integral_const_mul, hmass_eq]

/-! ### Section 3: Unified `p > 0` mesh error, ball/torus local box limits, and field profile price -/

/-- Unified mesh approximation factor for all `p > 0`. -/
def meshErrFactor (d : ℕ) (p R δ : ℝ) : ℝ :=
  if p ≤ 1 then 2 * δ ^ p else 2 * p * (Real.sqrt d * R) ^ (p - 1) * δ

lemma meshErrFactor_nonneg (d : ℕ) {p R δ : ℝ} (hp : 0 < p) (hR : 0 ≤ R) (hδ : 0 ≤ δ) :
    0 ≤ meshErrFactor d p R δ := by
  unfold meshErrFactor
  split_ifs
  · exact mul_nonneg (by norm_num) (Real.rpow_nonneg hδ p)
  · exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hp.le)
      (Real.rpow_nonneg (mul_nonneg (Real.sqrt_nonneg d) hR) _)) hδ

lemma exists_mesh_radius_rel (d : ℕ) {p R η : ℝ} (hp : 0 < p) (hR : 0 < R) (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ meshErrFactor d p R δ ≤ η := by
  by_cases hp1 : p ≤ 1
  · let x : ℝ := η / 2
    have hx : 0 < x := half_pos hη
    refine ⟨x ^ p⁻¹, Real.rpow_pos_of_pos hx _, ?_⟩
    unfold meshErrFactor
    rw [if_pos hp1, Real.rpow_inv_rpow hx.le hp.ne']
    dsimp only [x]
    linarith
  · push Not at hp1
    let C : ℝ := 2 * p * (Real.sqrt d * R) ^ (p - 1)
    have hC_nn : 0 ≤ C := by
      dsimp only [C]
      exact mul_nonneg (mul_nonneg (by norm_num) hp.le)
        (Real.rpow_nonneg (mul_nonneg (Real.sqrt_nonneg d) hR.le) _)
    let δ : ℝ := η / (C + 1)
    have hδ : 0 < δ := div_pos hη (by linarith)
    refine ⟨δ, hδ, ?_⟩
    unfold meshErrFactor
    rw [if_neg hp1.not_ge]
    change C * δ ≤ η
    dsimp only [δ]
    calc
      C * (η / (C + 1)) = (C / (C + 1)) * η := by ring
      _ ≤ 1 * η := mul_le_mul_of_nonneg_right ((div_le_one (by linarith)).mpr (by linarith)) hη.le
      _ = η := one_mul η

lemma exists_mesh_radius_any (d : ℕ) {p R ε : ℝ} (hp : 0 < p) (hR : 0 < R) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ meshErrFactor d p R δ * R ^ d ≤ ε := by
  have hRd : 0 < R ^ d := pow_pos hR d
  obtain ⟨δ, hδ, hle⟩ := exists_mesh_radius_rel d hp hR (div_pos hε hRd)
  exact ⟨δ, hδ, (mul_le_mul_of_nonneg_right hle hRd.le).trans_eq (div_mul_cancel₀ ε hRd.ne')⟩

/-- Unified expected mesh approximation valid for ALL `p > 0` (`0 < p ≤ 1` and `1 ≤ p`). -/
theorem expectedCost_meshCost_approx_any {d : ℕ} {ι : Type} [Fintype ι]
    {c : Vec d} {R δ p : ℝ} {A : ι → Set (Vec d)} {u : ι → Vec d}
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : Ω → Measure (Vec d)}
    (hR : 0 < R) (hδ : 0 ≤ δ) (hp : 0 < p)
    (hA : ∀ i, MeasurableSet (A i))
    (hdisj : Pairwise fun i j => Disjoint (A i) (A j))
    (hcover : box c R = ⋃ i, A i)
    (hu : Function.Injective u)
    (huK : ∀ i, u i ∈ closedBox c R)
    (hrep : ∀ i, ∀ x ∈ A i, euclid x (u i) ≤ δ)
    (hμ : AEMeasurable μ P)
    (hmean : (∫⁻ ω, μ ω (box c R) ∂P) = volume (box c R)) :
    |expectedCost P μ p euclid (box c R) -
      ∫ ω, meshCost p u (cellVolumes A (box c R)) (cellMass (μ ω) A) ∂P| ≤
      meshErrFactor d p R δ * R ^ d := by
  unfold meshErrFactor
  split_ifs with hp1
  · exact expectedCost_meshCost_approx hR hδ hp hp1 hA hdisj hcover hu huK hrep hμ hmean
  · push Not at hp1
    exact expectedCost_meshCost_approx_ge_one hR hδ hp1.le hA hdisj hcover hu huK hrep hμ hmean

variable {d : ℕ} {p b r δ ε : ℝ} {M : CellModel d}
  {Ω Ξ : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ]
  {P : Measure Ω} {W : Motion d Ω} {Y : ℕ → Ω → Vec d}
  {Q : Measure Ξ} {V : Motion d Ξ} {X : ℕ → Ξ → Vec d}
  {μ : Ω → Measure (Vec d)}

theorem BoxMesh.mean_error_any [IsProbabilityMeasure P] (D : BoxMesh d r δ) (a : Vec d)
    (hr : 0 < r) (hδ : 0 ≤ δ) (hp : 0 < p)
    (hm : AEMeasurable μ P) (he : (∫⁻ ω, μ ω (box a r) ∂P) = volume (box a r)) :
    |expectedCost P μ p euclid (box a r) - D.mean P μ p a| ≤
      meshErrFactor d p r δ * r ^ d := by
  have H := expectedCost_meshCost_approx_any hr hδ hp (D.atCorner_meas a)
    (D.atCorner_disj a) (D.atCorner_cover a) (D.atCorner_inj a)
    (D.atCorner_point a) (D.atCorner_near a) hm he
  rwa [D.atCorner_weights] at H

theorem BoxMesh.ball_approx_any (D : BoxMesh d r δ) (hd : 3 ≤ d) (hr : 0 < r)
    (hδ : 0 < δ) (hp : 0 < p)
    {U : ProbabilityMeasure (Fin D.size → ℝ)} (hU : IsWindowLimit (massTests D.cell) U)
    (hε : 0 < ε) : BallBoxApprox d p r (D.limitCost p U) (meshErrFactor d p r δ * r ^ d + ε) := by
  intro Ω' _ P' W' Y' hS
  have : IsProbabilityMeasure P' := brownianSample_isProbabilityMeasure hS
  filter_upwards [D.uniform hd hr hS hU p hε, eventually_gt_atTop 0] with n hn hn'
  intro a ha
  have hl := ball_partition_law hd hS hn'
  have H := D.mean_error_any a hr hδ.le hp hl.meas (hl.mean (box_measurable a r) ha)
  exact (abs_sub_le _ _ _).trans_lt (add_lt_add_of_le_of_lt H (hn a ha))

/-- Local box limit for the ball for ALL powers `p > 0` (`0 < p ≤ 1` and `1 ≤ p`), with the same
`ballBoxValue d p r`. -/
theorem ball_box_limit_any (hd : 3 ≤ d) (hr : 0 < r) (hp : 0 < p) :
    Tendsto (referenceBoxCost d p r) atTop (𝓝 (ballBoxValue d p r)) ∧
    ∀ ε : ℝ, 0 < ε → BallBoxApprox d p r (ballBoxValue d p r) ε := by
  apply ball_box_value_of_approx hd hr
  intro ε hε
  obtain ⟨δ, hδ, hle⟩ := exists_mesh_radius_any d hp hr (half_pos hε)
  obtain ⟨D⟩ := exists_box_mesh d hr hδ
  obtain ⟨U, hU, _⟩ := exists_unique_mass_law hd hr D.meas D.subset
  have H : BallBoxApprox d p r (D.limitCost p U) (meshErrFactor d p r δ * r ^ d + ε / 2) :=
    D.ball_approx_any hd hr hδ hp hU (half_pos hε)
  refine ⟨D.limitCost p U, fun hS => ?_⟩
  filter_upwards [H hS] with n hn
  intro a ha
  exact (hn a ha).trans_le (by linarith)

theorem uniform_ball_box_limit_any (hd : 3 ≤ d) (hr : 0 < r) (hp : 0 < p)
    (hS : BrownianSample P W Y (ballInitial d)) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ a, box a r ⊆ openBallAt d (ballLength d n) →
      |expectedCost P (fun ω => blowUp (ballLength d n) (ballOccupation W Y n ω))
        p euclid (box a r) - ballBoxValue d p r| < ε :=
  (ball_box_limit_any hd hr hp).2 ε hε hS

theorem BoxMesh.price_error_any (D : BoxMesh d r δ) (hd : 3 ≤ d) (hr : 0 < r)
    (hδ : 0 < δ) (hp : 0 < p)
    {U : ProbabilityMeasure (Fin D.size → ℝ)} (hU : IsWindowLimit (massTests D.cell) U) :
    |ballBoxValue d p r - D.limitCost p U| ≤ meshErrFactor d p r δ * r ^ d := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have H : BallBoxApprox d p r (D.limitCost p U) (meshErrFactor d p r δ * r ^ d + ε) :=
    D.ball_approx_any hd hr hδ hp hU hε
  have h := H.reference hd hr
  have hl := ((ball_box_limit_any hd hr hp).1.sub_const (D.limitCost p U)).abs
  exact le_of_tendsto hl (h.mono fun _ hw => hw.le)

/-- Uniform local box limit on integer-sided tori for ALL powers `p > 0` (`0 < p ≤ 1` and `1 ≤ p`). -/
theorem GridMeshPrices.local_limit_any (hj : GridMeshPrices p P W Y)
    (hd : 3 ≤ d) (hp : 0 < p) (hr : 0 < r)
    (hs : BrownianSample P W Y (phase d)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ a, box a r ⊆ box 0 (n : ℝ) →
      |expectedCost P (fun ω => blowUp n (torusOccupation W Y (gridTime d n) ω))
        p (flatAt n) (box a r) - ballBoxValue d p r| < ε := by
  have : IsProbabilityMeasure P := brownianSample_isProbabilityMeasure hs
  have he : 0 < ε / 3 := by positivity
  obtain ⟨δ, hδ, hle⟩ := exists_mesh_radius_any d hp hr he
  obtain ⟨D⟩ := exists_box_mesh d hr hδ
  obtain ⟨U, hU, _⟩ := exists_unique_mass_law hd hr D.meas D.subset
  have hb : |D.limitCost p U - ballBoxValue d p r| ≤ ε / 3 := by
    rw [abs_sub_comm]
    exact (D.price_error_any hd hr hδ hp hU).trans hle
  filter_upwards [hj r hr δ hδ D U hU _ he, eventually_gt_atTop 0,
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (2 * r))] with n hn hn' hL
  intro a ha
  have htime := zero_lt_one.trans_le (gridTime_one (d := d) hn')
  have hl := torus_partition_law hd hs htime
  dsimp only at hl
  rw [lengthAt_gridTime hd] at hl
  have H := (D.mean_error_any a hr hδ.le hp hl.meas (hl.mean (box_measurable _ _) ha)).trans hle
  have H' := (abs_sub_le _ _ _).trans_lt (add_lt_add_of_le_of_lt H (hn a ha))
  have H'' := (abs_sub_le _ _ _).trans_lt (add_lt_add_of_lt_of_le H' hb)
  rw [show ε / 3 + ε / 3 + ε / 3 = ε by ring] at H''
  unfold expectedCost
  simp_rw [uniformCost_on_box _ _ a hL]
  exact H''

theorem uniform_torus_box_limit_any (hd : 3 ≤ d) (hr : 0 < r) (hp : 0 < p)
    (ht : BrownianSample Q V X (phase d)) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ a, box a r ⊆ box 0 (n : ℝ) →
      |expectedCost Q (fun ω => blowUp n (torusOccupation V X (gridTime d n) ω))
        p (flatAt n) (box a r) - ballBoxValue d p r| < ε :=
  (grid_mesh_prices hd ht p).local_limit_any hd hp hr ht hε

/-- Common local box prices for ball and integer-sided torus for ALL powers `p > 0`. -/
theorem common_local_price_any (hd : 3 ≤ d) (hr : 0 < r) (hp : 0 < p)
    (hs : BrownianSample P W Y (ballInitial d)) (ht : BrownianSample Q V X (phase d))
    (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n k : ℕ, N ≤ n → N ≤ k → ∀ a b : Vec d,
      box a r ⊆ openBallAt d (ballLength d n) → box b r ⊆ box 0 (k : ℝ) →
      |expectedCost P (fun ω => blowUp (ballLength d n) (ballOccupation W Y n ω))
        p euclid (box a r) -
        expectedCost Q (fun ω => blowUp k (torusOccupation V X (gridTime d k) ω))
        p (flatAt k) (box b r)| < ε := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp (uniform_ball_box_limit_any hd hr hp hs (half_pos hε))
  obtain ⟨K, hK⟩ := eventually_atTop.mp (uniform_torus_box_limit_any hd hr hp ht (half_pos hε))
  refine ⟨max N K, ?_⟩
  intro n k hn' hk' a b ha hb
  have hn := hN n ((le_max_left _ _).trans hn')
  have hk := hK k ((le_max_right _ _).trans hk')
  have H := hk b hb
  rw [abs_sub_comm] at H
  exact (abs_sub_le _ _ _).trans_lt ((add_lt_add (hn a ha) H).trans_eq (add_halves ε))

/-- Field-profile identification for ALL powers `p > 0` (`0 < p ≤ 1` and `1 ≤ p`),
requiring `FieldTransport M t b` at an arbitrary power `t` independent of `p`. -/
theorem FieldTransport.box_price_any {t : ℝ} (ht : FieldTransport M t b)
    (hd : 3 ≤ d) (hp : 0 < p) (hr : 0 < r)
    (hmatch : ∀ δ : ℝ, 0 < δ → ∃ D : BoxMesh d r δ,
      MassMoments (M.P.prod (phase d)) (assembled M.a M.τ M.ν) D.cell) :
    ballBoxValue d p r =
      expectedCost (M.P.prod (phase d)) (assembled M.a M.τ M.ν) p euclid (box 0 r) := by
  obtain ⟨hm, he⟩ := ht.intensity
  refine sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm ?_ (abs_nonneg _)))
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨δ, hδ, hle⟩ := exists_mesh_radius_any d hp hr (half_pos hε)
  obtain ⟨D, hD⟩ := hmatch δ hδ
  obtain ⟨U, hU, hcost⟩ := D.field_limit hr hm hD p
  have ha := (D.price_error_any hd hr hδ hp hU).trans hle
  have hb := (D.mean_error_any 0 hr hδ.le hp hm (he _ (box_measurable _ _))).trans hle
  rw [hcost] at ha
  rw [abs_sub_comm] at hb
  exact (abs_sub_le _ _ _).trans ((add_le_add ha hb).trans_eq (by ring))

theorem FieldTransport.profile_price_any {t : ℝ} (ht : FieldTransport M t b)
    (hd : 3 ≤ d) (hp : 0 < p) (hM : M.FineMassIdentities)
    (q : ℚ) (hq : 0 < (q : ℝ)) :
    ballBoxValue d p q = M.profile p q ^ max 1 p * (q : ℝ) ^ d := by
  rw [ht.box_price_any hd hp hq (hM q hq), CellModel.profile, if_pos hq, root]
  have hnonneg : 0 ≤ (∫ w, uniformCost p euclid (box 0 (q : ℝ)) (assembled M.a M.τ M.ν w)
      ∂M.P.prod (phase d)) / (q : ℝ) ^ d :=
    div_nonneg (integral_nonneg fun _ => uniformCost_nonneg p euclid_nonneg _ _) (by positivity)
  have hmax_pos : 0 < max 1 p := lt_max_of_lt_left zero_lt_one
  rw [Real.rpow_inv_rpow hnonneg hmax_pos.ne', div_mul_cancel₀ _ (by positivity)]
  rfl

theorem FieldTransport.ball_rational_any {t : ℝ} (ht : FieldTransport M t b)
    (hd : 3 ≤ d) (hp : 0 < p) (hM : M.FineMassIdentities)
    (hs : BrownianSample P W Y (ballInitial d)) :
    BallRational M p P W Y := by
  intro q hq ε hε
  have hpos : 0 < ε * (q : ℝ) ^ d := mul_pos hε (pow_pos hq d)
  filter_upwards [uniform_ball_box_limit_any hd hq hp hs hpos] with n hn
  intro a ha
  have H := (abs_lt.mp (hn a ha)).2
  rw [ht.profile_price_any hd hp hM q hq] at H
  rw [add_mul]
  exact (sub_lt_iff_lt_add'.mp H).le

theorem GridMeshPrices.grid_boxes_any {t : ℝ} (hj : GridMeshPrices p P W Y)
    (hd : 3 ≤ d) (hp : 0 < p)
    (hs : BrownianSample P W Y (phase d))
    (ht : FieldTransport M t b) (hm : M.FineMassIdentities) :
    GridBoxes M p P W Y := by
  intro q hq ε hε
  have hpos : 0 < ε * (q : ℝ) ^ d := mul_pos hε (pow_pos hq d)
  filter_upwards [hj.local_limit_any hd hp hq hs hpos] with n hn
  intro a ha
  have H := (abs_lt.mp (hn a ha)).2
  rw [ht.profile_price_any hd hp hm q hq] at H
  rw [add_mul]
  exact (sub_lt_iff_lt_add'.mp H).le

end

end SharpTorus
