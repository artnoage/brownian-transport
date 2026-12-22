module

public import Torus.Charge
public import Torus.Merge
public import Torus.GlueTriangle
public import Torus.MeshCost
public import Torus.Compat

@[expose] public section

/-!
# Deterministic mesh approximation of a box transport cost

Routes ranked before formalizing the approximation:

1. **Partition pushforward couplings + rooted triangle inequality (adopted).**
   Push each cell of the partition to its representative.  The two
   near-diagonal couplings between a measure (or the uniform reference
   measure) on the box and its cell-atomic pushforward cost at most
   `δ ^ p * total mass`.  For `0 < p ≤ 1`, `root p` is the identity, and the
   rooted triangle inequality from `Torus.GlueTriangle` bounds both directions
   by twice that error.  The atomic cost equals `meshCost` by
   `Torus.MeshCost`.
2. **Pushforward of an optimal coupling.**  This gives the upper bound
   `meshCost ≤ uniformCost + 2 δ^p total` directly, but not the reverse
   inequality without also building the reverse near-diagonal couplings.
3. **Direct lifting of couplings cell by cell.**  Equivalent to the triangle
   route but needs explicit product decompositions on every pair of cells.
-/

namespace SharpTorus
open MeasureTheory Filter Topology OMA.S_arxiv_2307_10325
open scoped ENNReal NNReal Topology
noncomputable section

variable {d : ℕ} {ι : Type} [Fintype ι]

/-- Closed axis-parallel box used as the compact support container. -/
def closedBox (c : Vec d) (R : ℝ) : Set (Vec d) :=
  Set.pi Set.univ (fun i : Fin d => Set.Icc (c i) (c i + R))

lemma mem_closedBox {c x : Vec d} {R : ℝ} :
    x ∈ closedBox c R ↔ ∀ i : Fin d, c i ≤ x i ∧ x i ≤ c i + R := by
  rw [closedBox, Set.mem_pi]
  simp only [Set.mem_univ, true_implies, Set.mem_Icc]

lemma box_subset_closedBox (c : Vec d) (R : ℝ) : box c R ⊆ closedBox c R := by
  intro x hx
  rw [mem_closedBox]
  intro i
  have hi := (mem_box.mp hx i)
  exact ⟨hi.1, le_of_lt hi.2⟩

lemma closedBox_measurable (c : Vec d) (R : ℝ) :
    MeasurableSet (closedBox c R) :=
  MeasurableSet.pi Set.countable_univ fun _ _ => measurableSet_Icc

lemma isCompact_closedBox (c : Vec d) (R : ℝ) :
    IsCompact (closedBox c R) :=
  isCompact_univ_pi fun _ => isCompact_Icc

/-- Normalized reference volumes of a finite partition of `S`. -/
def cellVolumes (A : ι → Set (Vec d)) (S : Set (Vec d)) : ι → ℝ :=
  fun i => volume.real (A i) / volume.real S

/-- Actual real masses of the cells under a finite input measure. -/
def cellMass (μ : Measure (Vec d)) (A : ι → Set (Vec d)) : ι → ℝ :=
  fun i => (μ (A i)).toReal

omit [Fintype ι] in
lemma cellVolumes_nonneg (A : ι → Set (Vec d)) {S : Set (Vec d)}
    (hS : 0 ≤ volume.real S) (i : ι) :
    0 ≤ cellVolumes A S i :=
  div_nonneg measureReal_nonneg hS

omit [Fintype ι] in
lemma cellMass_nonneg (μ : Measure (Vec d)) (A : ι → Set (Vec d)) (i : ι) :
    0 ≤ cellMass μ A i :=
  ENNReal.toReal_nonneg

lemma cellVolumes_sum {A : ι → Set (Vec d)} {S : Set (Vec d)}
    (hA : ∀ i, MeasurableSet (A i))
    (hdisj : Pairwise fun i j => Disjoint (A i) (A j))
    (hcover : S = ⋃ i, A i)
    (hvol0 : volume.real S ≠ 0) (hvoltop : volume S ≠ ∞) :
    ∑ i, cellVolumes A S i = 1 := by
  have hvolSpos : 0 < volume.real S :=
    lt_of_le_of_ne measureReal_nonneg (Ne.symm hvol0)
  have hAiS : ∀ i, A i ⊆ S := fun i => by
    rw [hcover]
    exact Set.subset_iUnion A i
  have hvolAi : ∀ i, volume (A i) ≠ ∞ := fun i =>
    measure_ne_top_of_subset (hAiS i) hvoltop
  have hsum : volume.real S = ∑ i, volume.real (A i) := by
    rw [hcover]
    exact measureReal_iUnion_fintype hdisj hA hvolAi
  calc
    ∑ i, cellVolumes A S i = (∑ i, volume.real (A i)) / volume.real S := by
      rw [Finset.sum_div]
      rfl
    _ = volume.real S / volume.real S := by rw [← hsum]
    _ = 1 := by field_simp [hvol0]

lemma cellMass_sum {μ : Measure (Vec d)} [IsFiniteMeasure μ]
    {A : ι → Set (Vec d)} {S : Set (Vec d)}
    (hA : ∀ i, MeasurableSet (A i))
    (hdisj : Pairwise fun i j => Disjoint (A i) (A j))
    (hcover : S = ⋃ i, A i) :
    ∑ i, cellMass μ A i = (μ S).toReal := by
  have hsum : μ.real S = ∑ i, μ.real (A i) := by
    rw [hcover]
    exact measureReal_iUnion_fintype hdisj hA
      (fun i => (measure_lt_top μ (A i)).ne)
  simpa [cellMass, measureReal_def] using hsum.symm

/-- Coupling that sends every point of each cell to its representative while
keeping the original point in the first coordinate. -/
def partitionCoupling (ρ : Measure (Vec d)) (A : ι → Set (Vec d))
    (u : ι → Vec d) : Measure (Vec d × Vec d) :=
  ∑ i, Measure.map (fun x : Vec d => (x, u i)) (ρ.restrict (A i))

lemma measurable_pair_id_const (a : Vec d) :
    Measurable (fun x : Vec d => (x, a)) := by
  fun_prop

lemma fst_map_id_pair (ρ : Measure (Vec d)) (a : Vec d) :
    (Measure.map (fun x : Vec d => (x, a)) ρ).fst = ρ := by
  rw [Measure.fst, Measure.map_map measurable_fst (measurable_pair_id_const a)]
  have hcomp : (Prod.fst ∘ (fun x : Vec d => (x, a))) = id := rfl
  rw [hcomp, Measure.map_id]

lemma snd_map_id_pair (ρ : Measure (Vec d)) (a : Vec d) :
    (Measure.map (fun x : Vec d => (x, a)) ρ).snd =
      ρ Set.univ • Measure.dirac a := by
  rw [Measure.snd, Measure.map_map measurable_snd (measurable_pair_id_const a)]
  have hcomp : (Prod.snd ∘ (fun x : Vec d => (x, a))) = (fun _ : Vec d => a) := rfl
  rw [hcomp, Measure.map_const]

lemma partitionCoupling_fst (ρ : Measure (Vec d))
    {A : ι → Set (Vec d)} {S : Set (Vec d)} (u : ι → Vec d)
    (hA : ∀ i, MeasurableSet (A i))
    (hdisj : Pairwise fun i j => Disjoint (A i) (A j))
    (hcover : S = ⋃ i, A i) :
    (partitionCoupling ρ A u).fst = ρ.restrict S := by
  unfold partitionCoupling
  rw [fst_finset_measure_sum]
  simp_rw [fst_map_id_pair]
  exact restrict_sum_partition hA hdisj hcover

lemma partitionCoupling_snd (ρ : Measure (Vec d)) [IsFiniteMeasure ρ]
    (A : ι → Set (Vec d)) (u : ι → Vec d) :
    (partitionCoupling ρ A u).snd = atomicMeasure u (cellMass ρ A) := by
  unfold partitionCoupling
  rw [snd_finset_measure_sum]
  simp_rw [snd_map_id_pair]
  dsimp [atomicMeasure, cellMass]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  rw [Measure.restrict_apply_univ]
  exact (ENNReal.ofReal_toReal (measure_ne_top ρ (A i))).symm

lemma continuous_euclid_pow {p : ℝ} (hp : 0 ≤ p) :
    Continuous (fun z : Vec d × Vec d => euclid z.1 z.2 ^ p) :=
  (Real.continuous_rpow_const hp).comp
    (continuous_euclideanNorm.comp (continuous_fst.sub continuous_snd))

lemma partitionCoupling_integral_le (ρ : Measure (Vec d)) [IsFiniteMeasure ρ]
    {A : ι → Set (Vec d)} {S : Set (Vec d)} {u : ι → Vec d} {δ p : ℝ}
    (hA : ∀ i, MeasurableSet (A i))
    (hdisj : Pairwise fun i j => Disjoint (A i) (A j))
    (hcover : S = ⋃ i, A i)
    (hrep : ∀ i, ∀ x ∈ A i, euclid x (u i) ≤ δ)
    (_hδ : 0 ≤ δ) (hp : 0 < p) :
    ∫ z : Vec d × Vec d, euclid z.1 z.2 ^ p ∂(partitionCoupling ρ A u)
      ≤ δ ^ p * (ρ S).toReal := by
  let f : Vec d × Vec d → ℝ := fun z => euclid z.1 z.2 ^ p
  have hcont : Continuous f := continuous_euclid_pow hp.le
  have hφ : ∀ i : ι, Measurable (fun x : Vec d => (x, u i)) :=
    fun i => measurable_pair_id_const (u i)
  have hcomp_int : ∀ i : ι, Integrable
      (fun x : Vec d => euclid x (u i) ^ p) (ρ.restrict (A i)) := by
    intro i
    have hci : Continuous (fun x : Vec d => euclid x (u i) ^ p) := by
      unfold euclid
      exact (Real.continuous_rpow_const hp.le).comp
        (continuous_euclideanNorm.comp (continuous_id.sub continuous_const))
    refine Integrable.of_bound hci.aestronglyMeasurable (δ ^ p) ?_
    filter_upwards [ae_restrict_mem (hA i)] with x hx
    simp only [euclid]
    rw [Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg (euclideanNorm_nonneg (x - u i)) p)]
    exact Real.rpow_le_rpow (euclideanNorm_nonneg (x - u i)) (hrep i x hx) hp.le
  have hmap_int : ∀ i : ι, Integrable f
      (Measure.map (fun x : Vec d => (x, u i)) (ρ.restrict (A i))) := by
    intro i
    refine (integrable_map_measure hcont.aestronglyMeasurable
      (hφ i).aemeasurable).mpr ?_
    simpa [Function.comp_def, f, euclid] using hcomp_int i
  have hterm_le : ∀ i : ι,
      ∫ z : Vec d × Vec d, f z
          ∂(Measure.map (fun x : Vec d => (x, u i)) (ρ.restrict (A i)))
        ≤ δ ^ p * (ρ (A i)).toReal := by
    intro i
    have hint : ∫ z : Vec d × Vec d, f z
          ∂(Measure.map (fun x : Vec d => (x, u i)) (ρ.restrict (A i))) =
        ∫ x : Vec d, euclid x (u i) ^ p ∂(ρ.restrict (A i)) := by
      rw [integral_map (hφ i).aemeasurable hcont.aestronglyMeasurable]
    calc
      ∫ z : Vec d × Vec d, f z
          ∂(Measure.map (fun x : Vec d => (x, u i)) (ρ.restrict (A i)))
          = ∫ x : Vec d, euclid x (u i) ^ p ∂(ρ.restrict (A i)) := hint
      _ ≤ δ ^ p * (ρ (A i)).toReal := by
        have hconst_int : Integrable (fun _ : Vec d => δ ^ p)
            (ρ.restrict (A i)) := integrable_const _
        calc
          ∫ x : Vec d, euclid x (u i) ^ p ∂(ρ.restrict (A i))
              ≤ ∫ _x : Vec d, δ ^ p ∂(ρ.restrict (A i)) := by
            refine integral_mono_of_nonneg ?_ hconst_int ?_
            · filter_upwards with x
              exact Real.rpow_nonneg (euclideanNorm_nonneg (x - u i)) p
            · filter_upwards [ae_restrict_mem (hA i)] with x hx
              exact Real.rpow_le_rpow (euclideanNorm_nonneg (x - u i))
                (hrep i x hx) hp.le
          _ = δ ^ p * (ρ (A i)).toReal := by
            rw [integral_const]
            simp [Measure.real, smul_eq_mul, mul_comm]
  unfold partitionCoupling
  rw [integral_finsetSum_measure (fun i _ => hmap_int i)]
  calc
    ∑ i : ι, ∫ z : Vec d × Vec d, f z
          ∂(Measure.map (fun x : Vec d => (x, u i)) (ρ.restrict (A i)))
        ≤ ∑ i : ι, δ ^ p * (ρ (A i)).toReal :=
      Finset.sum_le_sum fun i _ => hterm_le i
    _ = δ ^ p * ∑ i : ι, (ρ (A i)).toReal := by rw [← Finset.mul_sum]
    _ = δ ^ p * (ρ S).toReal := by
      have hsum : ∑ i : ι, (ρ (A i)).toReal = (ρ S).toReal := by
        simpa [cellMass] using cellMass_sum (μ := ρ) hA hdisj hcover
      rw [hsum]


lemma atomicMeasure_isFiniteMeasure (u : ι → Vec d) (a : ι → ℝ) :
    IsFiniteMeasure (atomicMeasure u a) := by
  unfold atomicMeasure
  have : ∀ i : ι, IsFiniteMeasure
      (ENNReal.ofReal (a i) • Measure.dirac (u i)) :=
    fun i => Measure.smul_finite (Measure.dirac (u i)) ENNReal.ofReal_ne_top
  infer_instance

lemma euclid_nonneg (x y : Vec d) : 0 ≤ euclid x y :=
  euclideanNorm_nonneg (x - y)

lemma euclid_continuous : Continuous (fun z : Vec d × Vec d => euclid z.1 z.2) :=
  continuous_euclideanNorm.comp (continuous_fst.sub continuous_snd)

lemma euclid_comm (x y : Vec d) : euclid x y = euclid y x := by
  unfold euclid
  rw [show x - y = -(y - x) by abel, euclideanNorm_neg]

lemma euclid_triangle (x y z : Vec d) :
    euclid x z ≤ euclid x y + euclid y z := by
  unfold euclid
  have hsub : x - z = (x - y) + (y - z) := by abel
  rw [hsub]
  have hnorm : euclideanNorm ((x - y) + (y - z)) =
      ‖WithLp.toLp 2 ((x - y) + (y - z))‖ := norm_identification _
  have hnorm1 : euclideanNorm (x - y) = ‖WithLp.toLp 2 (x - y)‖ := norm_identification _
  have hnorm2 : euclideanNorm (y - z) = ‖WithLp.toLp 2 (y - z)‖ := norm_identification _
  rw [hnorm, hnorm1, hnorm2]
  have hadd : WithLp.toLp 2 ((x - y) + (y - z)) =
      WithLp.toLp 2 (x - y) + WithLp.toLp 2 (y - z) := rfl
  rw [hadd]
  exact norm_add_le _ _

omit [Fintype ι] in
lemma cellMass_uniformTarget {μ : Measure (Vec d)} [IsFiniteMeasure μ]
    {A : ι → Set (Vec d)} {S : Set (Vec d)} {i : ι}
    (hA : MeasurableSet (A i)) (hAiS : A i ⊆ S) :
    cellMass (uniformTarget μ S) A i =
      (μ S).toReal * cellVolumes A S i := by
  unfold cellMass cellVolumes uniformTarget
  have hmeasure : ((μ S / volume S) • volume.restrict S) (A i) =
      (μ S / volume S) * volume (A i) := by
    rw [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply hA,
      Set.inter_eq_left.mpr hAiS]
  rw [hmeasure]
  simp only [ENNReal.toReal_mul, ENNReal.toReal_div, measureReal_def]
  ring

lemma ae_atomicMeasure_mem {K : Set (Vec d)} {u : ι → Vec d}
    (huK : ∀ i, u i ∈ K) (a : ι → ℝ) :
    ∀ᵐ x ∂atomicMeasure u a, x ∈ K := by
  have hzero : atomicMeasure u a Kᶜ = 0 := by
    unfold atomicMeasure
    rw [Measure.finsetSum_apply]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [Measure.smul_apply, Measure.dirac_apply]
    simp [huK i]
  exact ae_iff.mpr hzero

lemma transportCost_triangle_le_of_le_one {K : Set (Vec d)}
    {p : ℝ} (hK : IsCompact K) (hp : 0 < p) (hp1 : p ≤ 1)
    {μ η ν : Measure (Vec d)} [IsFiniteMeasure μ] [IsFiniteMeasure η]
    [IsFiniteMeasure ν] {N : ℝ≥0}
    (hμK : ∀ᵐ x ∂μ, x ∈ K) (hηK : ∀ᵐ x ∂η, x ∈ K)
    (hνK : ∀ᵐ x ∂ν, x ∈ K)
    (hμη : μ Set.univ = η Set.univ) (hην : η Set.univ = ν Set.univ)
    (hN : μ.real Set.univ ≤ N) :
    transportCost p euclid μ ν ≤
      transportCost p euclid μ η + transportCost p euclid η ν := by
  have h := root_transportCost_triangle (K := K) (p := p) (dist := euclid)
    (μ := μ) (η := η) (ν := ν) (N := N) hK hp euclid_continuous euclid_nonneg
    euclid_triangle hμK hηK hνK hμη hην hN
  simpa [root, max_eq_left hp1] using h


theorem uniformCost_meshCost_approx
    {c : Vec d} {R δ p : ℝ} {A : ι → Set (Vec d)} {u : ι → Vec d}
    {μ : Measure (Vec d)} [IsFiniteMeasure μ]
    (hR : 0 < R) (hδ : 0 ≤ δ) (hp : 0 < p) (hp1 : p ≤ 1)
    (hA : ∀ i, MeasurableSet (A i))
    (hdisj : Pairwise fun i j => Disjoint (A i) (A j))
    (hcover : box c R = ⋃ i, A i)
    (hu : Function.Injective u)
    (huK : ∀ i, u i ∈ closedBox c R)
    (hrep : ∀ i, ∀ x ∈ A i, euclid x (u i) ≤ δ) :
    |uniformCost p euclid (box c R) μ -
      meshCost p u (cellVolumes A (box c R)) (cellMass μ A)|
      ≤ 2 * δ ^ p * (μ (box c R)).toReal := by
  let S : Set (Vec d) := box c R
  let K : Set (Vec d) := closedBox c R
  have hSmeas : MeasurableSet S := box_measurable c R
  have hKmeas : MeasurableSet K := closedBox_measurable c R
  have hKcompact : IsCompact K := isCompact_closedBox c R
  have hvoltop : volume S ≠ ∞ := by simpa [S] using box_volume_finite c R
  have hvolreal : volume.real S = R ^ d := by
    simpa [S] using box_real_volume c hR.le
  have hvolpos : 0 < volume.real S := by
    rw [hvolreal]
    exact pow_pos hR d
  have hvol0 : volume S ≠ 0 := by
    intro hzero
    have : volume.real S = 0 := by
      rw [measureReal_def, hzero, ENNReal.toReal_zero]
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
  let w : ι → ℝ := fun j => (μ S).toReal * q j
  let ν : Measure (Vec d) := uniformTarget μ S
  let σ : Measure (Vec d) := atomicMeasure u m
  let τ : Measure (Vec d) := atomicMeasure u w
  have hm_nonneg : ∀ i : ι, 0 ≤ m i := fun i => cellMass_nonneg μ A i
  have hw_nonneg : ∀ j : ι, 0 ≤ w j := fun j =>
    mul_nonneg ENNReal.toReal_nonneg (by
      dsimp [q]
      exact cellVolumes_nonneg A (measureReal_nonneg) j)
  have hqsum' : ∑ j : ι, q j = 1 := by simpa [q] using hqsum
  have hσfin : IsFiniteMeasure σ := atomicMeasure_isFiniteMeasure u m
  have hτfin : IsFiniteMeasure τ := atomicMeasure_isFiniteMeasure u w
  have hνfin : IsFiniteMeasure ν := uniformTarget_isFiniteMeasure (μ := μ) hvol0 hvoltop
  have hmuniv : ∑ i : ι, m i = (μ S).toReal := by
    simpa [m] using cellMass_sum (μ := μ) hA hdisj (by simpa [S] using hcover)
  have hμSuniv : (μ.restrict S) Set.univ = μ S := by
    simp
  have hσuniv : σ Set.univ = μ S := by
    dsimp [σ]
    rw [atomicMeasure_univ u hm_nonneg, hmuniv,
      ENNReal.ofReal_toReal (measure_lt_top μ S).ne]
  have hwsum : ∑ j : ι, w j = (μ S).toReal := by
    dsimp [w]
    rw [← Finset.mul_sum, hqsum', mul_one]
  have hτuniv : τ Set.univ = μ S := by
    dsimp [τ]
    rw [atomicMeasure_univ u hw_nonneg, hwsum,
      ENNReal.ofReal_toReal (measure_lt_top μ S).ne]
  have hνuniv : ν Set.univ = μ S :=
    uniformTarget_apply_univ (μ := μ) (S := S) hvol0 hvoltop
  have hνrest : ν.restrict S = ν :=
    Measure.restrict_eq_self_of_ae_mem (uniformTarget_ae_support hSmeas)
  have hνS : ν S = μ S := by
    have h := congrArg (fun (ρ : Measure (Vec d)) => ρ Set.univ) hνrest
    simp only [Measure.restrict_apply_univ] at h
    exact h.trans hνuniv
  have hσμ_le : transportCost p euclid (μ.restrict S) σ ≤ δ ^ p * (μ S).toReal := by
    dsimp [σ]
    have hfst : Measure.map Prod.fst (partitionCoupling μ A u) = μ.restrict S := by
      simpa [Measure.fst] using
        partitionCoupling_fst (A := A) (S := S) μ u hA hdisj (by simpa [S] using hcover)
    have hsnd : Measure.map Prod.snd (partitionCoupling μ A u) = atomicMeasure u m := by
      simpa [Measure.snd, m] using partitionCoupling_snd μ A u
    exact (transportCost_le_of_coupling p (fun x y => euclid_nonneg x y) hfst hsnd).trans
      (partitionCoupling_integral_le μ hA hdisj (by simpa [S] using hcover)
        hrep hδ hp)
  have hντ_le : transportCost p euclid ν τ ≤ δ ^ p * (μ S).toReal := by
    dsimp [τ]
    have hcell : cellMass ν A = w := by
      funext i
      dsimp [ν, w, q]
      exact cellMass_uniformTarget (hA i) (hAS i)
    have hfst : Measure.map Prod.fst (partitionCoupling ν A u) = ν := by
      have h := partitionCoupling_fst (A := A) (S := S) ν u hA hdisj
        (by simpa [S] using hcover)
      have h2 : (partitionCoupling ν A u).fst = ν := h.trans hνrest
      simpa [Measure.fst] using h2
    have hsnd : Measure.map Prod.snd (partitionCoupling ν A u) = atomicMeasure u w := by
      simpa [Measure.snd, hcell] using partitionCoupling_snd ν A u
    have hint := partitionCoupling_integral_le (ρ := ν) hA hdisj
      (by simpa [S] using hcover) hrep hδ hp
    have hνSbox : ν (box c R) = μ S := by simpa [S] using hνS
    have hint' : ∫ z : Vec d × Vec d, euclid z.1 z.2 ^ p
        ∂(partitionCoupling ν A u) ≤ δ ^ p * (μ S).toReal := by
      simpa [hνSbox] using hint
    exact (transportCost_le_of_coupling p (fun x y => euclid_nonneg x y) hfst hsnd).trans hint'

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
  let N : ℝ≥0 := ⟨(μ S).toReal, ENNReal.toReal_nonneg⟩
  have hrealμS : (μ.restrict S).real Set.univ = (μ S).toReal := by
    rw [measureReal_def, hμSuniv]
  have hrealσ : σ.real Set.univ = (μ S).toReal := by
    rw [measureReal_def, hσuniv]
  have hrealν : ν.real Set.univ = (μ S).toReal := by
    rw [measureReal_def, hνuniv]
  have hrealτ : τ.real Set.univ = (μ S).toReal := by
    rw [measureReal_def, hτuniv]
  have hNμS : (μ.restrict S).real Set.univ ≤ N := by
    dsimp [N]
    rw [hrealμS]
    rfl
  have hNσ : σ.real Set.univ ≤ N := by
    dsimp [N]
    rw [hrealσ]
    rfl
  have hmesh : meshCost p u q m = transportCost p euclid σ τ := by
    have hq_nonneg' : ∀ j : ι, 0 ≤ q j := by simpa [q] using hq_nonneg
    have hmass : massVec m = m := by
      funext i
      dsimp [massVec, m]
      exact abs_of_nonneg (cellMass_nonneg μ A i)
    have htarget : targetVec q m = w := by
      funext j
      dsimp [targetVec, massVec, w]
      have hsum_abs : ∑ i : ι, |m i| = (μ S).toReal := by
        calc
          ∑ i : ι, |m i| = ∑ i : ι, m i :=
            Finset.sum_congr rfl fun i _ => abs_of_nonneg (hm_nonneg i)
          _ = (μ S).toReal := hmuniv
      rw [hsum_abs]
    rw [meshCost_eq_atomicMeshCost hu p hq_nonneg' hqsum' m]
    dsimp [atomicMeshCost, σ, τ]
    rw [hmass, htarget]
    rfl
  have hsym_euclid : (fun x y : Vec d => euclid y x) = euclid := by
    funext x y
    exact euclid_comm y x
  have hσμ_le' : transportCost p euclid σ (μ.restrict S) ≤
      δ ^ p * (μ S).toReal := by
    have hswap := transportCost_swap (p := p) (dist := euclid)
      (euclid_pow_measurable hp.le) σ (μ.restrict S)
    rw [hswap, hsym_euclid]
    exact hσμ_le
  have hτν_le : transportCost p euclid τ ν ≤ δ ^ p * (μ S).toReal := by
    have hswap := transportCost_swap (p := p) (dist := euclid)
      (euclid_pow_measurable hp.le) τ ν
    rw [hswap, hsym_euclid]
    exact hντ_le
  have htri1 : transportCost p euclid (μ.restrict S) ν ≤
      transportCost p euclid (μ.restrict S) σ + transportCost p euclid σ ν :=
    transportCost_triangle_le_of_le_one hKcompact hp hp1 hμSK hσK hνK
      (hμSuniv.trans hσuniv.symm) (hσuniv.trans hνuniv.symm) hNμS
  have htri2 : transportCost p euclid σ ν ≤
      transportCost p euclid σ τ + transportCost p euclid τ ν :=
    transportCost_triangle_le_of_le_one hKcompact hp hp1 hσK hτK hνK
      (hσuniv.trans hτuniv.symm) (hτuniv.trans hνuniv.symm) hNσ
  have htri3 : transportCost p euclid σ τ ≤
      transportCost p euclid σ (μ.restrict S) +
        transportCost p euclid (μ.restrict S) τ :=
    transportCost_triangle_le_of_le_one hKcompact hp hp1 hσK hμSK hτK
      (hσuniv.trans hμSuniv.symm) (hμSuniv.trans hτuniv.symm) hNσ
  have htri4 : transportCost p euclid (μ.restrict S) τ ≤
      transportCost p euclid (μ.restrict S) ν + transportCost p euclid ν τ :=
    transportCost_triangle_le_of_le_one hKcompact hp hp1 hμSK hνK hτK
      (hμSuniv.trans hνuniv.symm) (hνuniv.trans hτuniv.symm) hNμS
  have hWunif_le : transportCost p euclid (μ.restrict S) ν ≤
      transportCost p euclid σ τ + 2 * δ ^ p * (μ S).toReal := by
    linarith [htri1, htri2, hσμ_le, hτν_le]
  have hWστ_le : transportCost p euclid σ τ ≤
      transportCost p euclid (μ.restrict S) ν + 2 * δ ^ p * (μ S).toReal := by
    linarith [htri3, htri4, hσμ_le', hντ_le]
  have hA_le : uniformCost p euclid S μ ≤
      meshCost p u q m + 2 * δ ^ p * (μ S).toReal := by
    have hu : uniformCost p euclid S μ =
        transportCost p euclid (μ.restrict S) ν := rfl
    rw [hu, hmesh]
    exact hWunif_le
  have hB_le : meshCost p u q m ≤
      uniformCost p euclid S μ + 2 * δ ^ p * (μ S).toReal := by
    have hu : uniformCost p euclid S μ =
        transportCost p euclid (μ.restrict S) ν := rfl
    rw [hmesh, hu]
    exact hWστ_le
  change |uniformCost p euclid S μ - meshCost p u q m| ≤
    2 * δ ^ p * (μ S).toReal
  rw [abs_le]
  constructor <;> linarith


end
end SharpTorus
