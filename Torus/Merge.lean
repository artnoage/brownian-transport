module

public import Torus.Residual
public import Torus.Compat

@[expose] public section

/-! One-level merging for `0 < p ≤ 1` (indeed the same scaling proof works
for all `p > 0`).

Routes ranked:
1. **Scaled subplan plus `transportCost_le_subplan` (used).**  For each child
   `A i`, take an almost-minimal coupling from `μ.restrict (A i)` to its
   uniform reference `(μ(A i)/volume(A i)) • volume.restrict (A i)`, and scale
   it by `s i = min (density_i) (parent density) / density_i`.  The sum of the
   scaled couplings is a subplan of a coupling to the parent uniform
   reference; `transportCost_le_subplan` charges its missing mass at the
   parent diameter, and the missing mass is bounded by the sum of absolute
   child mass deviations from the reference volume.
2. **Triangle inequality for `transportCost` followed by a residual coupling.**
   Equivalent, but requires noting `root p = id` for `p ≤ 1` and constructing
   the residual common/excess/deficit coupling separately.
3. **Direct diameter bound on the parent.**  Only gives `D^p` times the whole
   parent mass, losing the child-cost and deviation terms.

All statements are for arbitrary finite measures, not only probability
measures, so they apply to finite restrictions including pieces of ball
boundaries. -/

namespace SharpTorus
open MeasureTheory OMA.S_arxiv_2307_10325
open scoped ENNReal NNReal BigOperators

noncomputable section

variable {d : ℕ} {p : ℝ} {dist : Vec d → Vec d → ℝ} {μ : Measure (Vec d)}
  [IsFiniteMeasure μ]

/-- The uniform reference measure on a set `S` with the same total mass as
`μ` on `S`. -/
def uniformTarget (μ : Measure (Vec d)) (S : Set (Vec d)) : Measure (Vec d) :=
  (μ S / volume S) • volume.restrict S

omit [IsFiniteMeasure μ] in
lemma uniformTarget_apply_univ {S : Set (Vec d)}
    (hvol0 : volume S ≠ 0) (hvoltop : volume S ≠ ∞) :
    uniformTarget μ S Set.univ = μ S := by
  unfold uniformTarget
  rw [Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul]
  exact ENNReal.div_mul_cancel hvol0 hvoltop

lemma uniformTarget_isFiniteMeasure {S : Set (Vec d)}
    (hvol0 : volume S ≠ 0) (hvoltop : volume S ≠ ∞) :
    IsFiniteMeasure (uniformTarget μ S) := by
  have hrest : IsFiniteMeasure (volume.restrict S) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.mpr hvoltop⟩
  have hlam : μ S / volume S ≠ ∞ :=
    ENNReal.div_ne_top (measure_lt_top μ S).ne hvol0
  exact Measure.smul_finite (volume.restrict S) hlam

omit [IsFiniteMeasure μ] in
lemma uniformTarget_ae_support {S : Set (Vec d)} (hS : MeasurableSet S) :
    ∀ᵐ x ∂uniformTarget μ S, x ∈ S := by
  unfold uniformTarget
  exact Measure.ae_smul_measure (ae_restrict_mem hS) _

omit [IsFiniteMeasure μ] in
lemma uniformCost_eq_target (S : Set (Vec d)) :
    uniformCost p dist S μ =
      transportCost p dist (μ.restrict S) (uniformTarget μ S) := rfl

omit [IsFiniteMeasure μ] in
lemma restrict_sum_partition {ι : Type*} [Fintype ι] {S : Set (Vec d)}
    {A : ι → Set (Vec d)} (hA : ∀ i, MeasurableSet (A i))
    (hdisj : Pairwise fun i j => Disjoint (A i) (A j)) (hcover : S = ⋃ i, A i) :
    ∑ i, μ.restrict (A i) = μ.restrict S := by
  rw [hcover, ← Measure.sum_fintype]
  exact (Measure.restrict_iUnion hdisj hA).symm

/-- A finite-measure coupling exists with cost arbitrarily close to the
`uniformCost` infimum. -/
lemma exists_coupling_cost_lt_uniformCost {S : Set (Vec d)}
    (hvol0 : volume S ≠ 0) (hvoltop : volume S ≠ ∞)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ π : Measure (Vec d × Vec d),
      π.fst = μ.restrict S ∧ π.snd = uniformTarget μ S ∧
      ∫ z, dist z.1 z.2 ^ p ∂π < uniformCost p dist S μ + ε := by
  have hfin : IsFiniteMeasure (uniformTarget μ S) :=
    uniformTarget_isFiniteMeasure (μ := μ) hvol0 hvoltop
  have hmass : (μ.restrict S) Set.univ = (uniformTarget μ S) Set.univ := by
    rw [uniformTarget_apply_univ hvol0 hvoltop]
    simp
  obtain ⟨ξ, hξfst, hξsnd⟩ :=
    finite_prod_coupling_marginals (μ.restrict S) (uniformTarget μ S) hmass
  let T : Set ℝ := {r | ∃ π : Measure (Vec d × Vec d),
    π.fst = μ.restrict S ∧ π.snd = uniformTarget μ S ∧
      r = ∫ z, dist z.1 z.2 ^ p ∂π}
  have hne : T.Nonempty := ⟨_, ξ, hξfst, hξsnd, rfl⟩
  have hlt : sInf T < uniformCost p dist S μ + ε := by
    rw [uniformCost, transportCost]
    exact lt_add_of_pos_right _ hε
  obtain ⟨r, ⟨π, hπfst, hπsnd, rfl⟩, hr⟩ := exists_lt_of_csInf_lt hne hlt
  exact ⟨π, hπfst, hπsnd, hr⟩

omit [IsFiniteMeasure μ] in
lemma integrable_cost_of_restrict_marginals {S A : Set (Vec d)}
    (hS : MeasurableSet S) (hA : MeasurableSet A) (hAS : A ⊆ S)
    (hn : ∀ x y, 0 ≤ dist x y) (hp : 0 ≤ p)
    (hm : Measurable (fun z : Vec d × Vec d ↦ dist z.1 z.2 ^ p))
    {D : ℝ} (hb : ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ D)
    {c : ℝ≥0∞} {π : Measure (Vec d × Vec d)} [IsFiniteMeasure π]
    (hfst : π.fst = μ.restrict A) (hsnd : π.snd = c • volume.restrict A) :
    Integrable (fun z : Vec d × Vec d ↦ dist z.1 z.2 ^ p) π := by
  have hμae : ∀ᵐ x ∂π.fst, x ∈ S := by
    rw [hfst]
    exact (ae_restrict_mem hA).mono fun x hx => hAS hx
  have hνae : ∀ᵐ x ∂π.snd, x ∈ S := by
    rw [hsnd]
    exact Measure.ae_smul_measure ((ae_restrict_mem hA).mono fun x hx => hAS hx) c
  have hbound := subplan_distance_bound hS hμae hνae (le_rfl : π.fst ≤ π.fst)
    (le_rfl : π.snd ≤ π.snd) hb
  exact subplan_cost_integrable hn hp hm hbound

lemma childTarget_isFiniteMeasure {A : Set (Vec d)}
    (hvol0 : volume A ≠ 0) (hvoltop : volume A ≠ ∞) :
    IsFiniteMeasure ((μ A / volume A) • volume.restrict A) := by
  have hrest : IsFiniteMeasure (volume.restrict A) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.mpr hvoltop⟩
  have hq : μ A / volume A ≠ ∞ :=
    ENNReal.div_ne_top (measure_lt_top μ A).ne hvol0
  exact Measure.smul_finite (volume.restrict A) hq

lemma scale_factor_le_one (a b : ℝ≥0∞) : min a b / a ≤ 1 := by
  by_cases ha0 : a = 0
  · simp [ha0]
  by_cases hat : a = ∞
  · simp [hat]
  rw [ENNReal.div_le_iff ha0 hat]
  simpa only [one_mul] using min_le_left a b

lemma scale_factor_mul_mass (a b v : ℝ≥0∞) (hat : a ≠ ∞) :
    (min a b / a) * (a * v) = min (a * v) (b * v) := by
  rw [← mul_assoc]
  have hdiv : min a b / a * a = min a b :=
    ENNReal.div_mul_cancel' (by intro h; simp [h]) (by intro h; exact absurd h hat)
  rw [hdiv]
  exact (min_mul_mul_right a b v).symm

lemma scale_factor_mul_density {a b : ℝ≥0∞} (ha0 : a ≠ 0) (hat : a ≠ ∞) :
    (min a b / a) * a = min a b :=
  ENNReal.div_mul_cancel ha0 hat

lemma fst_finset_sum {ι : Type*} [Fintype ι]
    (π : ι → Measure (Vec d × Vec d)) :
    (∑ i, π i).fst = ∑ i, (π i).fst := by
  rw [Measure.fst, Measure.map_finset_sum' measurable_fst.aemeasurable]
  rfl

lemma snd_finset_sum {ι : Type*} [Fintype ι]
    (π : ι → Measure (Vec d × Vec d)) :
    (∑ i, π i).snd = ∑ i, (π i).snd := by
  rw [Measure.snd, Measure.map_finset_sum' measurable_snd.aemeasurable]
  rfl

lemma sum_smul_finset_apply {ι : Type*} [Fintype ι]
    (c : ι → ℝ≥0∞) (ν : ι → Measure (Vec d)) (s : Set (Vec d)) :
    (∑ i, c i • ν i) s = ∑ i, c i * ν i s := by
  rw [Measure.finsetSum_apply]
  simp [Measure.smul_apply]

lemma smul_sum_finset {ι : Type*} [Fintype ι]
    (c : ℝ≥0∞) (ν : ι → Measure (Vec d)) :
    c • (∑ i, ν i) = ∑ i, c • ν i := by
  ext s
  rw [Measure.smul_apply, sum_smul_finset_apply]
  simp [Finset.mul_sum]

/-- One-level merging bound for arbitrary finite measures on a measurable
parent partitioned into finitely many measurable children.  The proof does
not use sublinearity, so it holds for all `0 < p` (in particular
`0 < p ≤ 1`). -/
theorem uniformCost_merge_le {ι : Type*} [Fintype ι]
    {S : Set (Vec d)} {A : ι → Set (Vec d)}
    (hS : MeasurableSet S) (hA : ∀ i, MeasurableSet (A i))
    (hdisj : Pairwise fun i j => Disjoint (A i) (A j))
    (hcover : S = ⋃ i, A i)
    (hvolS0 : volume S ≠ 0) (hvolStop : volume S ≠ ∞)
    (hvolA0 : ∀ i, volume (A i) ≠ 0) (hvolAtop : ∀ i, volume (A i) ≠ ∞)
    (hn : ∀ x y, 0 ≤ dist x y) (hp : 0 < p)
    (hcmeas : Measurable (fun z : Vec d × Vec d ↦ dist z.1 z.2 ^ p))
    {D : ℝ} (hD : 0 ≤ D)
    (hb : ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ D) :
    uniformCost p dist S μ ≤
      (∑ i, uniformCost p dist (A i) μ) +
        D ^ p * ∑ i,
          |(μ (A i)).toReal - (μ S / volume S * volume (A i)).toReal| := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hAS : ∀ i, A i ⊆ S := fun i => by
    rw [hcover]
    exact Set.subset_iUnion A i
  let lam : ℝ≥0∞ := μ S / volume S
  let cA : ι → ℝ≥0∞ := fun i => μ (A i) / volume (A i)
  let s : ι → ℝ≥0∞ := fun i => min (cA i) lam / cA i
  have hctop : ∀ i, cA i ≠ ∞ := fun i =>
    ENNReal.div_ne_top (measure_lt_top μ (A i)).ne (hvolA0 i)
  have hs_le_one : ∀ i, s i ≤ 1 := fun i => scale_factor_le_one (cA i) lam
  have hs_ne_top : ∀ i, s i ≠ ∞ := by
    intro i
    by_cases hc0 : cA i = 0
    · simp [s, hc0]
    · have hmin : min (cA i) lam < ∞ :=
        lt_of_le_of_lt (min_le_left _ _) (lt_top_iff_ne_top.mpr (hctop i))
      exact ENNReal.div_ne_top hmin.ne hc0
  have hsc : ∀ i, s i * cA i = min (cA i) lam := by
    intro i
    simpa using scale_factor_mul_mass (cA i) lam 1 (hctop i)
  have hsm : ∀ i, s i * μ (A i) = min (μ (A i)) (lam * volume (A i)) := by
    intro i
    have hp_eq : cA i * volume (A i) = μ (A i) :=
      ENNReal.div_mul_cancel (hvolA0 i) (hvolAtop i)
    have h := scale_factor_mul_mass (cA i) lam (volume (A i)) (hctop i)
    rwa [hp_eq] at h
  let δ : ℝ := ε / ((Fintype.card ι : ℝ) + 1)
  have hδ : 0 < δ := by
    have hcnonneg : (0 : ℝ) ≤ (Fintype.card ι : ℝ) := Nat.cast_nonneg _
    exact div_pos hε (by linarith)
  have hchoose : ∀ i, ∃ π : Measure (Vec d × Vec d),
      π.fst = μ.restrict (A i) ∧
      π.snd = uniformTarget μ (A i) ∧
      ∫ z, dist z.1 z.2 ^ p ∂π < uniformCost p dist (A i) μ + δ := by
    intro i
    exact exists_coupling_cost_lt_uniformCost (μ := μ) (p := p) (dist := dist)
      (S := A i) (hvolA0 i) (hvolAtop i) (ε := δ) hδ
  choose π hπfst hπsnd hπcost using hchoose
  have hπfin : ∀ i, IsFiniteMeasure (π i) := by
    intro i
    constructor
    rw [← Measure.fst_univ, hπfst i, Measure.restrict_apply_univ]
    exact measure_lt_top μ (A i)
  have hπuniv : ∀ i, π i Set.univ = μ (A i) := by
    intro i
    rw [← Measure.fst_univ, hπfst i, Measure.restrict_apply_univ]
  let σ : ι → Measure (Vec d × Vec d) := fun i => s i • π i
  have hσfin : ∀ i, IsFiniteMeasure (σ i) := by
    intro i
    let : IsFiniteMeasure (π i) := hπfin i
    exact Measure.smul_finite (π i) (hs_ne_top i)
  let πsub : Measure (Vec d × Vec d) := ∑ i, σ i
  have hσfst : ∀ i, (σ i).fst = s i • μ.restrict (A i) := by
    intro i
    change (s i • π i).fst = s i • μ.restrict (A i)
    rw [Measure.fst, Measure.map_smul _ measurable_fst.aemeasurable]
    change s i • (π i).fst = s i • μ.restrict (A i)
    rw [hπfst i]
  have hσsnd : ∀ i, (σ i).snd = min (cA i) lam • volume.restrict (A i) := by
    intro i
    change (s i • π i).snd = min (cA i) lam • volume.restrict (A i)
    rw [Measure.snd, Measure.map_smul _ measurable_snd.aemeasurable]
    change s i • (π i).snd = min (cA i) lam • volume.restrict (A i)
    rw [hπsnd i]
    ext t
    simp only [uniformTarget, cA, Measure.smul_apply, smul_eq_mul]
    rw [← hsc i]
    ring
  have hπsub_fst : πsub.fst = ∑ i, s i • μ.restrict (A i) := by
    change (∑ i, σ i).fst = ∑ i, s i • μ.restrict (A i)
    rw [fst_finset_sum]
    simp_rw [hσfst]
  have hπsub_snd : πsub.snd =
      ∑ i, min (cA i) lam • volume.restrict (A i) := by
    change (∑ i, σ i).snd = ∑ i, min (cA i) lam • volume.restrict (A i)
    rw [snd_finset_sum]
    simp_rw [hσsnd]
  have hπsub_fst_le : πsub.fst ≤ μ.restrict S := by
    rw [hπsub_fst]
    calc
      ∑ i, s i • μ.restrict (A i) ≤ ∑ i, μ.restrict (A i) := by
        apply Finset.sum_le_sum
        intro i _ t
        rw [Measure.smul_apply]
        exact mul_le_of_le_one_left' (hs_le_one i)
      _ = μ.restrict S := restrict_sum_partition (μ := μ) hA hdisj hcover
  have hπsub_snd_le : πsub.snd ≤ uniformTarget μ S := by
    rw [hπsub_snd]
    calc
      ∑ i, min (cA i) lam • volume.restrict (A i) ≤
          ∑ i, lam • volume.restrict (A i) := by
        apply Finset.sum_le_sum
        intro i _ t
        rw [Measure.smul_apply, Measure.smul_apply]
        exact mul_le_mul' (min_le_right _ _) le_rfl
      _ = lam • ∑ i, volume.restrict (A i) := by
        rw [smul_sum_finset]
      _ = lam • volume.restrict S := by
        rw [restrict_sum_partition (μ := volume) hA hdisj hcover]
      _ = uniformTarget μ S := rfl
  have hsrc_univ : (μ.restrict S) Set.univ = μ S := by simp
  have hπsub_univ : πsub Set.univ =
      ∑ i, min (μ (A i)) (lam * volume (A i)) := by
    change (∑ i, s i • π i) Set.univ = ∑ i, min (μ (A i)) (lam * volume (A i))
    rw [Measure.finsetSum_apply]
    apply Finset.sum_congr rfl
    intro i _
    rw [Measure.smul_apply, smul_eq_mul, hπuniv i, hsm i]
  have hsrc_sum : μ S = ∑ i, μ (A i) := by
    have h := congrArg (fun m : Measure (Vec d) => m Set.univ)
      (restrict_sum_partition (μ := μ) hA hdisj hcover)
    simpa [Measure.finsetSum_apply] using h.symm
  have hπsub_fin : IsFiniteMeasure πsub := by
    change IsFiniteMeasure (∑ i, s i • π i)
    constructor
    rw [Measure.finsetSum_apply, ENNReal.sum_lt_top]
    intro i _
    rw [Measure.smul_apply, smul_eq_mul, hπuniv i]
    exact ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr (hs_ne_top i))
      (measure_lt_top μ (A i))
  have hπsub_univ_le : πsub Set.univ ≤ (μ.restrict S) Set.univ := by
    have h := hπsub_fst_le Set.univ
    rw [Measure.fst_apply MeasurableSet.univ] at h
    simpa using h
  have hsrcfin : (μ.restrict S) Set.univ ≠ ∞ := by
    rw [hsrc_univ]
    exact (measure_lt_top μ S).ne
  have hmiss_toReal_le :
      ((μ.restrict S) Set.univ - πsub Set.univ).toReal ≤
        ∑ i, |(μ (A i)).toReal - (lam * volume (A i)).toReal| := by
    rw [ENNReal.toReal_sub_of_le hπsub_univ_le hsrcfin]
    have hsrc_toReal : ((μ.restrict S) Set.univ).toReal =
        ∑ i, (μ (A i)).toReal := by
      rw [hsrc_univ, hsrc_sum, ENNReal.toReal_sum]
      intro i _
      exact (measure_lt_top μ (A i)).ne
    have hsub_toReal : (πsub Set.univ).toReal =
        ∑ i, (min (μ (A i)) (lam * volume (A i))).toReal := by
      rw [hπsub_univ, ENNReal.toReal_sum]
      intro i _
      exact (lt_of_le_of_lt (min_le_left _ _) (measure_lt_top μ (A i))).ne
    rw [hsrc_toReal, hsub_toReal, ← Finset.sum_sub_distrib]
    apply Finset.sum_le_sum
    intro i _
    have hpfin : μ (A i) ≠ ∞ := (measure_lt_top μ (A i)).ne
    have hreff : lam * volume (A i) ≠ ∞ :=
      ENNReal.mul_ne_top
        (ENNReal.div_ne_top (measure_lt_top μ S).ne hvolS0) (hvolAtop i)
    rw [ENNReal.toReal_min hpfin hreff]
    by_cases hle : (μ (A i)).toReal ≤ (lam * volume (A i)).toReal
    · rw [min_eq_left hle, sub_self]
      exact abs_nonneg _
    · have hlt : (lam * volume (A i)).toReal < (μ (A i)).toReal :=
        lt_of_not_ge hle
      rw [min_eq_right (le_of_lt hlt),
        abs_of_nonneg (sub_nonneg.mpr (le_of_lt hlt))]
  have hsubint : ∀ i, Integrable (fun z : Vec d × Vec d ↦ dist z.1 z.2 ^ p) (σ i) := by
    intro i
    let : IsFiniteMeasure (π i) := hπfin i
    have hπint : Integrable (fun z : Vec d × Vec d ↦ dist z.1 z.2 ^ p) (π i) := by
      exact integrable_cost_of_restrict_marginals hS (hA i) (hAS i) hn hp.le hcmeas hb
        (hπfst i) (by simpa [uniformTarget] using hπsnd i)
    exact hπint.smul_measure (hs_ne_top i)
  have hsubcost_eq : ∫ z, dist z.1 z.2 ^ p ∂πsub =
      ∑ i, ∫ z, dist z.1 z.2 ^ p ∂σ i := by
    change ∫ z, dist z.1 z.2 ^ p ∂(∑ i, σ i) =
      ∑ i, ∫ z, dist z.1 z.2 ^ p ∂σ i
    simpa using integral_finsetSum_measure (f := fun z : Vec d × Vec d =>
      dist z.1 z.2 ^ p) (μ := σ) (s := Finset.univ)
      (fun i _ => hsubint i)
  have hσcost_le : ∀ i, ∫ z, dist z.1 z.2 ^ p ∂σ i ≤
      uniformCost p dist (A i) μ + δ := by
    intro i
    let : IsFiniteMeasure (π i) := hπfin i
    have hI : 0 ≤ ∫ z, dist z.1 z.2 ^ p ∂π i :=
      integral_nonneg fun z => Real.rpow_nonneg (hn z.1 z.2) p
    have hsi : (s i).toReal ≤ 1 := by
      have h := ENNReal.toReal_mono ENNReal.one_ne_top (hs_le_one i)
      simpa using h
    calc
      ∫ z, dist z.1 z.2 ^ p ∂σ i
        = (s i).toReal * ∫ z, dist z.1 z.2 ^ p ∂π i := by
          change ∫ z, dist z.1 z.2 ^ p ∂(s i • π i) =
            (s i).toReal * ∫ z, dist z.1 z.2 ^ p ∂π i
          rw [integral_smul_measure, smul_eq_mul]
      _ ≤ 1 * ∫ z, dist z.1 z.2 ^ p ∂π i :=
          mul_le_mul_of_nonneg_right hsi hI
      _ = ∫ z, dist z.1 z.2 ^ p ∂π i := one_mul _
      _ ≤ uniformCost p dist (A i) μ + δ := le_of_lt (hπcost i)
  have hsubcost_le : ∫ z, dist z.1 z.2 ^ p ∂πsub ≤
      (∑ i, uniformCost p dist (A i) μ) + ε := by
    rw [hsubcost_eq]
    have hsumle : ∑ i, ∫ z, dist z.1 z.2 ^ p ∂σ i ≤
        ∑ i, (uniformCost p dist (A i) μ + δ) :=
      Finset.sum_le_sum fun i _ => hσcost_le i
    have hsum_eq : (∑ i, (uniformCost p dist (A i) μ + δ)) =
        (∑ i, uniformCost p dist (A i) μ) + ∑ _ : ι, δ := by
      rw [Finset.sum_add_distrib]
    have hδsum : ∑ _ : ι, (δ : ℝ) = (Fintype.card ι : ℝ) * δ := by
      simp
    have hδle : (Fintype.card ι : ℝ) * δ ≤ ε := by
      have hcard : (0 : ℝ) < (Fintype.card ι : ℝ) + 1 := by positivity
      have hfrac : (Fintype.card ι : ℝ) / ((Fintype.card ι : ℝ) + 1) ≤ 1 := by
        rw [div_le_one hcard]
        have h0 : (0 : ℝ) ≤ (Fintype.card ι : ℝ) := by positivity
        linarith
      calc
        (Fintype.card ι : ℝ) * δ =
            ε * ((Fintype.card ι : ℝ) / ((Fintype.card ι : ℝ) + 1)) := by
              have hδdef : δ = ε / ((Fintype.card ι : ℝ) + 1) := rfl
              rw [hδdef]
              field_simp [ne_of_gt hcard]
        _ ≤ ε * 1 := mul_le_mul_of_nonneg_left hfrac hε.le
        _ = ε := mul_one ε
    calc
      ∑ i, ∫ z, dist z.1 z.2 ^ p ∂σ i
        ≤ ∑ i, (uniformCost p dist (A i) μ + δ) := hsumle
      _ = (∑ i, uniformCost p dist (A i) μ) + (Fintype.card ι : ℝ) * δ := by
          rw [hsum_eq, hδsum]
      _ ≤ (∑ i, uniformCost p dist (A i) μ) + ε := by
          linarith
  have hmass_eq : (μ.restrict S) Set.univ = (uniformTarget μ S) Set.univ := by
    rw [uniformTarget_apply_univ hvolS0 hvolStop]
    exact hsrc_univ
  have hfinT : IsFiniteMeasure (uniformTarget μ S) :=
    uniformTarget_isFiniteMeasure (μ := μ) hvolS0 hvolStop
  have hsubplan := transportCost_le_subplan
    (μ := μ.restrict S) (ν := uniformTarget μ S) (π := πsub)
    (dist := dist) (p := p) (D := D) hmass_eq hπsub_fst_le hπsub_snd_le
    hn hp.le hcmeas hS (ae_restrict_mem hS) (uniformTarget_ae_support hS) hb
  have hDpow : 0 ≤ D ^ p := Real.rpow_nonneg hD p
  have hDmiss : D ^ p * ((μ.restrict S) Set.univ - πsub Set.univ).toReal ≤
      D ^ p * ∑ i, |(μ (A i)).toReal - (lam * volume (A i)).toReal| :=
    mul_le_mul_of_nonneg_left hmiss_toReal_le hDpow
  calc
    uniformCost p dist S μ
      ≤ (∫ z, dist z.1 z.2 ^ p ∂πsub) +
          D ^ p * ((μ.restrict S) Set.univ - πsub Set.univ).toReal := by
        rw [uniformCost_eq_target]
        exact hsubplan
    _ ≤ ((∑ i, uniformCost p dist (A i) μ) + ε) +
          D ^ p * ∑ i, |(μ (A i)).toReal - (lam * volume (A i)).toReal| :=
        add_le_add hsubcost_le hDmiss
    _ = (∑ i, uniformCost p dist (A i) μ) +
          D ^ p * ∑ i, |(μ (A i)).toReal - (μ S / volume S * volume (A i)).toReal| + ε := by
        ring

end
end SharpTorus
