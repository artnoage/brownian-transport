module

public import Torus.Charge
public import Torus.Cube
public import Torus.CubeFiber
public import Torus.Clip
public import Torus.GlueTriangle
public import Torus.Compat

@[expose] public section

namespace SharpTorus

open MeasureTheory Filter OMA.S_arxiv_2307_10325
open scoped Interval ENNReal NNReal BigOperators

noncomputable section

/-! ### Section 0: Cubes, density measures, and structural `transportCost` lemmas -/

/-- Closed cube `[0, r]^d` in `Vec d`. -/
def closedCube (d : ℕ) (r : ℝ) : Set (Vec d) :=
  Set.univ.pi fun _ : Fin d => Set.Icc (0 : ℝ) r

/-- Translated closed cube `∏ i, [c i, c i + r]` in `Vec d`. -/
def closedCubeAt {d : ℕ} (c : Vec d) (r : ℝ) : Set (Vec d) :=
  Set.univ.pi fun i : Fin d => Set.Icc (c i) (c i + r)

lemma isCompact_closedCube (d : ℕ) (r : ℝ) : IsCompact (closedCube d r) :=
  isCompact_univ_pi fun _ => isCompact_Icc

lemma measurableSet_closedCube (d : ℕ) (r : ℝ) : MeasurableSet (closedCube d r) :=
  MeasurableSet.pi Set.countable_univ fun _ _ => measurableSet_Icc

lemma isCompact_closedCubeAt {d : ℕ} (c : Vec d) (r : ℝ) : IsCompact (closedCubeAt c r) :=
  isCompact_univ_pi fun _ => isCompact_Icc

lemma measurableSet_closedCubeAt {d : ℕ} (c : Vec d) (r : ℝ) : MeasurableSet (closedCubeAt c r) :=
  MeasurableSet.pi Set.countable_univ fun _ _ => measurableSet_Icc

lemma volume_restrict_closedCube (d : ℕ) (r : ℝ) :
    (volume : Measure (Vec d)).restrict (closedCube d r) =
      Measure.pi (fun _ : Fin d => (volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) r)) := by
  rw [volume_pi, closedCube, Measure.restrict_pi_pi]

lemma volume_closedCube (d : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    (volume : Measure (Vec d)) (closedCube d r) = ENNReal.ofReal (r ^ d) := by
  rw [volume_pi, closedCube, Measure.pi_pi]
  simp [Real.volume_Icc, ENNReal.ofReal_pow hr]

lemma volume_closedCube_ne_top (d : ℕ) (r : ℝ) :
    (volume : Measure (Vec d)) (closedCube d r) ≠ ∞ := by
  rw [volume_pi, closedCube, Measure.pi_pi]
  refine ENNReal.prod_ne_top fun _ _ => ?_
  rw [Real.volume_Icc]
  exact ENNReal.ofReal_ne_top

lemma volume_real_closedCube (d : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    (volume : Measure (Vec d)).real (closedCube d r) = r ^ d := by
  rw [measureReal_def, volume_closedCube d hr, ENNReal.toReal_ofReal (pow_nonneg hr d)]

instance isFiniteMeasure_volume_closedCube (d : ℕ) (r : ℝ) :
    IsFiniteMeasure ((volume : Measure (Vec d)).restrict (closedCube d r)) :=
  ⟨by rw [Measure.restrict_apply_univ]; exact (volume_closedCube_ne_top d r).lt_top⟩

lemma volume_restrict_box_eq_closedCubeAt {d : ℕ} (c : Vec d) (r : ℝ) :
    (volume : Measure (Vec d)).restrict (box c r) =
      (volume : Measure (Vec d)).restrict (closedCubeAt c r) := by
  rw [volume_pi, box, closedCubeAt, Measure.restrict_pi_pi, Measure.restrict_pi_pi]
  congr 1
  funext i
  exact Measure.restrict_congr_set Ico_ae_eq_Icc

lemma closedCube_diameter {d : ℕ} {r : ℝ} (hr : 0 ≤ r)
    {x y : Vec d} (hx : x ∈ closedCube d r) (hy : y ∈ closedCube d r) :
    euclid x y ≤ Real.sqrt d * r := by
  have hcoord : ∀ i : Fin d, ((x - y) i) ^ 2 ≤ r ^ 2 := by
    intro i
    have hxi := hx i trivial
    have hyi := hy i trivial
    rw [Pi.sub_apply, sq_le_sq]
    exact (abs_le.mpr ⟨by linarith [hxi.1, hyi.2], by linarith [hxi.2, hyi.1]⟩).trans
      (le_abs_self r)
  have hsum : ∑ i : Fin d, ((x - y) i) ^ 2 ≤ (d : ℝ) * r ^ 2 := by
    simpa using Finset.sum_le_sum (s := Finset.univ) fun i _ => hcoord i
  unfold euclid euclideanNorm
  exact (Real.sqrt_le_sqrt hsum).trans_eq (by rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hr])

lemma euclid_continuous_pair {d : ℕ} :
    Continuous (fun z : Vec d × Vec d => euclid z.1 z.2) :=
  continuous_euclideanNorm.comp (continuous_fst.sub continuous_snd)

lemma euclid_nonneg_pair {d : ℕ} (x y : Vec d) : 0 ≤ euclid x y :=
  euclideanNorm_nonneg (x - y)

lemma euclid_triangle_pair {d : ℕ} (x y z : Vec d) :
    euclid x z ≤ euclid x y + euclid y z := by
  simp only [euclid, norm_identification]
  have h : WithLp.toLp 2 (x - z) = WithLp.toLp 2 (x - y) + WithLp.toLp 2 (y - z) := by
    ext i; simp [sub_add_sub_cancel]
  rw [h]
  exact norm_add_le _ _

/-- Density measure `u(x) dx` restricted to `closedCube d r = [0, r]^d`. -/
def cubeDensity (d : ℕ) (r : ℝ) (u : Vec d → ℝ) : Measure (Vec d) :=
  ((volume : Measure (Vec d)).restrict (closedCube d r)).withDensity
    (fun x => ENNReal.ofReal (u x))

/-- Density measure `u(x) dx` restricted to `box c r`. -/
def boxDensity {d : ℕ} (c : Vec d) (r : ℝ) (u : Vec d → ℝ) : Measure (Vec d) :=
  ((volume : Measure (Vec d)).restrict (box c r)).withDensity
    (fun x => ENNReal.ofReal (u x))

lemma cubeDensity_univ {d : ℕ} {r : ℝ} {u : Vec d → ℝ}
    (hu_nn : ∀ x ∈ closedCube d r, 0 ≤ u x)
    (hu_int : IntegrableOn u (closedCube d r)) :
    cubeDensity d r u Set.univ = ENNReal.ofReal (∫ x in closedCube d r, u x) := by
  unfold cubeDensity
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hae : 0 ≤ᵐ[(volume : Measure (Vec d)).restrict (closedCube d r)] u := by
    filter_upwards [ae_restrict_mem (measurableSet_closedCube d r)] with x hx
    exact hu_nn x hx
  exact (ofReal_integral_eq_lintegral_ofReal hu_int hae).symm

lemma cubeDensity_isFiniteMeasure {d : ℕ} {r : ℝ} {u : Vec d → ℝ}
    (hu_nn : ∀ x ∈ closedCube d r, 0 ≤ u x)
    (hu_int : IntegrableOn u (closedCube d r)) :
    IsFiniteMeasure (cubeDensity d r u) :=
  ⟨by rw [cubeDensity_univ hu_nn hu_int]; exact ENNReal.ofReal_lt_top⟩

lemma cubeDensity_ae_mem (d : ℕ) (r : ℝ) (u : Vec d → ℝ) :
    ∀ᵐ x ∂(cubeDensity d r u), x ∈ closedCube d r := by
  rw [ae_iff]
  change cubeDensity d r u (closedCube d r)ᶜ = 0
  unfold cubeDensity
  rw [withDensity_apply _ (measurableSet_closedCube d r).compl,
    Measure.restrict_restrict (measurableSet_closedCube d r).compl,
    Set.compl_inter_self, setLIntegral_empty]

lemma cubeDensity_congr_ae {d : ℕ} {r : ℝ} {u v : Vec d → ℝ}
    (h : u =ᵐ[(volume : Measure (Vec d)).restrict (closedCube d r)] v) :
    cubeDensity d r u = cubeDensity d r v := by
  unfold cubeDensity
  refine withDensity_congr_ae ?_
  filter_upwards [h] with x hx
  rw [hx]

lemma cubeDensity_add {d : ℕ} {r : ℝ} {u v : Vec d → ℝ}
    (hu : Measurable u)
    (hu_nn : ∀ x ∈ closedCube d r, 0 ≤ u x)
    (hv_nn : ∀ x ∈ closedCube d r, 0 ≤ v x) :
    cubeDensity d r (fun x => u x + v x) = cubeDensity d r u + cubeDensity d r v := by
  unfold cubeDensity
  have hcongr : (fun x => ENNReal.ofReal (u x + v x)) =ᵐ[(volume : Measure (Vec d)).restrict
      (closedCube d r)]
      (fun x => ENNReal.ofReal (u x) + ENNReal.ofReal (v x)) := by
    filter_upwards [ae_restrict_mem (measurableSet_closedCube d r)] with x hx
    exact ENNReal.ofReal_add (hu_nn x hx) (hv_nn x hx)
  rw [withDensity_congr_ae hcongr]
  exact withDensity_add_left (ENNReal.measurable_ofReal.comp hu) _

lemma cubeDensity_const_univ (d : ℕ) {r b : ℝ} (hr : 0 ≤ r) (hb : 0 ≤ b) :
    cubeDensity d r (fun _ => b) Set.univ = ENNReal.ofReal (b * r ^ d) := by
  rw [cubeDensity_univ (fun _ _ => hb) (integrableOn_const (volume_closedCube_ne_top d r)),
    setIntegral_const, volume_real_closedCube d hr, smul_eq_mul, mul_comm]

/-- Any finite measure supported on `K ×ˢ K` (compact `K`) makes `euclid z.1 z.2 ^ p` integrable. -/
lemma integrable_euclid_pow_of_compact_support {d : ℕ} {K : Set (Vec d)} {p : ℝ}
    {π : Measure (Vec d × Vec d)} [IsFiniteMeasure π]
    (hK : IsCompact K) (hp : 0 ≤ p)
    (hsupp : ∀ᵐ z ∂π, z ∈ K ×ˢ K) :
    Integrable (fun z : Vec d × Vec d => euclid z.1 z.2 ^ p) π := by
  obtain ⟨B, hB⟩ := (hK.prod hK).bddAbove_image euclid_continuous_pair.continuousOn
  let C : ℝ := max B 0
  have hcost_cont : Continuous (fun z : Vec d × Vec d => euclid z.1 z.2 ^ p) :=
    euclid_continuous_pair.rpow_const fun _ => Or.inr hp
  refine (integrable_const (C ^ p)).mono' hcost_cont.aestronglyMeasurable ?_
  filter_upwards [hsupp] with z hz
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (euclid_nonneg_pair z.1 z.2) p)]
  have hle : euclid z.1 z.2 ≤ C :=
    (hB (Set.mem_image_of_mem (fun w : Vec d × Vec d => euclid w.1 w.2) hz)).trans (le_max_left B 0)
  exact Real.rpow_le_rpow (euclid_nonneg_pair z.1 z.2) hle hp

/-- Keeping a common finite measure `lam` fixed on the diagonal never increases `transportCost`
between finite measures supported on a compact set `K`. -/
lemma transportCost_add_left_le {d : ℕ} {K : Set (Vec d)} {p : ℝ}
    {lam μ ν : Measure (Vec d)}
    [IsFiniteMeasure lam] [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hK : IsCompact K) (hp : 0 < p)
    (hμK : ∀ᵐ x ∂μ, x ∈ K) (hνK : ∀ᵐ x ∂ν, x ∈ K)
    (hmass : μ Set.univ = ν Set.univ) :
    transportCost p euclid (lam + μ) (lam + ν) ≤ transportCost p euclid μ ν := by
  let N : ℝ≥0 := ⟨μ.real Set.univ, ENNReal.toReal_nonneg⟩
  obtain ⟨π, hπcap, hπfst, hπsnd, hπobj⟩ :=
    minimum_transportCost (K := K) (p := p) (dist := euclid) (μ := μ) (ν := ν) (N := N)
      hK hp euclid_continuous_pair euclid_nonneg_pair hμK hνK hmass le_rfl
  let πdiag : Measure (Vec d × Vec d) := Measure.map (fun x : Vec d => (x, x)) lam
  have hdiag_meas : Measurable (fun x : Vec d => (x, x)) := measurable_id.prodMk measurable_id
  have hdiag_fst : Measure.map Prod.fst πdiag = lam := by
    unfold πdiag
    rw [Measure.map_map measurable_fst hdiag_meas]
    exact Measure.map_id
  have hdiag_snd : Measure.map Prod.snd πdiag = lam := by
    unfold πdiag
    rw [Measure.map_map measurable_snd hdiag_meas]
    exact Measure.map_id
  let πTot : Measure (Vec d × Vec d) := πdiag + (π : Measure (Vec d × Vec d))
  have hπTot_fst : Measure.map Prod.fst πTot = lam + μ := by
    unfold πTot
    rw [Measure.map_add _ _ measurable_fst, hdiag_fst]
    exact congrArg (lam + ·) hπfst
  have hπTot_snd : Measure.map Prod.snd πTot = lam + ν := by
    unfold πTot
    rw [Measure.map_add _ _ measurable_snd, hdiag_snd]
    exact congrArg (lam + ·) hπsnd
  have hcost_cont : Continuous (fun z : Vec d × Vec d => euclid z.1 z.2 ^ p) :=
    euclid_continuous_pair.rpow_const fun _ => Or.inr hp.le
  have hdiag_zero : (fun z : Vec d × Vec d => euclid z.1 z.2 ^ p) =ᵐ[πdiag] (fun _ => (0 : ℝ)) := by
    unfold πdiag
    refine (ae_map_iff hdiag_meas.aemeasurable
      (measurableSet_eq_fun hcost_cont.measurable measurable_const)).mpr ?_
    refine Eventually.of_forall fun x => ?_
    change euclid x x ^ p = 0
    have h0 : euclid x x = 0 := by simp [euclid, euclideanNorm]
    rw [h0, Real.zero_rpow hp.ne']
  have hint_diag : Integrable (fun z : Vec d × Vec d => euclid z.1 z.2 ^ p) πdiag := by
    have : IsFiniteMeasure πdiag :=
      ⟨by rw [Measure.map_apply hdiag_meas MeasurableSet.univ]; exact measure_lt_top lam Set.univ⟩
    exact (integrable_const (0 : ℝ)).congr hdiag_zero.symm
  have hdiag_int : ∫ z, euclid z.1 z.2 ^ p ∂πdiag = 0 := by
    rw [integral_congr_ae hdiag_zero, integral_zero]
  have hint_π : Integrable (fun z : Vec d × Vec d => euclid z.1 z.2 ^ p)
      (π : Measure (Vec d × Vec d)) := by
    have hsupp : ∀ᵐ z ∂(π : Measure (Vec d × Vec d)), z ∈ K ×ˢ K :=
      ae_iff.mpr ((π.null_iff_toMeasure_null (K ×ˢ K)ᶜ).mp hπcap.2)
    exact integrable_euclid_pow_of_compact_support hK hp.le hsupp
  have hle := transportCost_le_of_coupling p euclid_nonneg_pair hπTot_fst hπTot_snd
  refine hle.trans ?_
  unfold πTot
  rw [integral_add_measure hint_diag hint_π, hdiag_int, zero_add]
  exact le_of_eq (by simpa [objective] using hπobj)

/-- Finite sum of optimal couplings on a compact set gives subadditivity of `transportCost`. -/
lemma transportCost_finset_sum_le {d : ℕ} {ι : Type*} [Fintype ι] {K : Set (Vec d)} {p : ℝ}
    {μ ν : ι → Measure (Vec d)}
    [∀ i, IsFiniteMeasure (μ i)] [∀ i, IsFiniteMeasure (ν i)]
    (hK : IsCompact K) (hp : 0 < p)
    (hμK : ∀ i, ∀ᵐ x ∂(μ i), x ∈ K) (hνK : ∀ i, ∀ᵐ x ∂(ν i), x ∈ K)
    (hmass : ∀ i, μ i Set.univ = ν i Set.univ) :
    transportCost p euclid (∑ i : ι, μ i) (∑ i : ι, ν i) ≤
      ∑ i : ι, transportCost p euclid (μ i) (ν i) := by
  have hex : ∀ i : ι, ∃ π : Measure (Vec d × Vec d),
      Measure.map Prod.fst π = μ i ∧ Measure.map Prod.snd π = ν i ∧
      Integrable (fun z : Vec d × Vec d => euclid z.1 z.2 ^ p) π ∧
      (∫ z, euclid z.1 z.2 ^ p ∂π) = transportCost p euclid (μ i) (ν i) := by
    intro i
    let N : ℝ≥0 := ⟨(μ i).real Set.univ, ENNReal.toReal_nonneg⟩
    obtain ⟨π, hπcap, hπfst, hπsnd, hπobj⟩ :=
      minimum_transportCost (K := K) (p := p) (dist := euclid) (μ := μ i) (ν := ν i) (N := N)
        hK hp euclid_continuous_pair euclid_nonneg_pair (hμK i) (hνK i) (hmass i) le_rfl
    have hsupp : ∀ᵐ z ∂(π : Measure (Vec d × Vec d)), z ∈ K ×ˢ K :=
      ae_iff.mpr ((π.null_iff_toMeasure_null (K ×ˢ K)ᶜ).mp hπcap.2)
    refine ⟨(π : Measure (Vec d × Vec d)), hπfst, hπsnd,
      integrable_euclid_pow_of_compact_support hK hp.le hsupp, by simpa [objective] using hπobj⟩
  choose π hπfst hπsnd hπint hπobj using hex
  let πTot : Measure (Vec d × Vec d) := ∑ i : ι, π i
  have hπTot_fst : Measure.map Prod.fst πTot = ∑ i : ι, μ i := by
    unfold πTot
    rw [Measure.map_finset_sum measurable_fst.aemeasurable]
    exact Finset.sum_congr rfl fun i _ => hπfst i
  have hπTot_snd : Measure.map Prod.snd πTot = ∑ i : ι, ν i := by
    unfold πTot
    rw [Measure.map_finset_sum measurable_snd.aemeasurable]
    exact Finset.sum_congr rfl fun i _ => hπsnd i
  refine (transportCost_le_of_coupling p euclid_nonneg_pair hπTot_fst hπTot_snd).trans_eq ?_
  unfold πTot
  rw [integral_finsetSum_measure (fun i _ => hπint i)]
  exact Finset.sum_congr rfl fun i _ => hπobj i

/-- Euclidean `transportCost` is invariant under simultaneous translation `x ↦ c + x`. -/
lemma transportCost_translate_euclid {d : ℕ} (p : ℝ) (hp : 0 ≤ p) (c : Vec d)
    (μ ν : Measure (Vec d)) :
    transportCost p euclid (Measure.map (fun x => c + x) μ) (Measure.map (fun x => c + x) ν) =
      transportCost p euclid μ ν := by
  have hadd : ∀ a : Vec d, Measurable (fun x : Vec d => a + x) :=
    fun _ => measurable_const.add measurable_id
  have hstep : ∀ (a : Vec d) (ξ η : Measure (Vec d)),
      transportCost p euclid (Measure.map (fun x => a + x) ξ) (Measure.map (fun x => a + x) η) ≤
        transportCost p euclid ξ η := by
    intro a ξ η
    have hcost_cont : Continuous (fun z : Vec d × Vec d => euclid z.1 z.2 ^ p) :=
      euclid_continuous_pair.rpow_const fun _ => Or.inr hp
    have hpair : Measurable (fun z : Vec d × Vec d => (a + z.1, a + z.2)) :=
      (measurable_const.add measurable_fst).prodMk (measurable_const.add measurable_snd)
    unfold transportCost
    by_cases hne : ({r : ℝ | ∃ π : Measure (Vec d × Vec d),
        Measure.map Prod.fst π = ξ ∧ Measure.map Prod.snd π = η ∧
        r = ∫ z, euclid z.1 z.2 ^ p ∂π}).Nonempty
    · refine le_csInf hne ?_
      rintro r ⟨π, hfst, hsnd, rfl⟩
      let πTot := Measure.map (fun z : Vec d × Vec d => (a + z.1, a + z.2)) π
      have hπTot_fst : Measure.map Prod.fst πTot = Measure.map (fun x => a + x) ξ := by
        unfold πTot
        rw [Measure.map_map measurable_fst hpair, ← hfst,
          Measure.map_map (hadd a) measurable_fst]
        rfl
      have hπTot_snd : Measure.map Prod.snd πTot = Measure.map (fun x => a + x) η := by
        unfold πTot
        rw [Measure.map_map measurable_snd hpair, ← hsnd,
          Measure.map_map (hadd a) measurable_snd]
        rfl
      have hint : ∫ z, euclid z.1 z.2 ^ p ∂πTot = ∫ z, euclid z.1 z.2 ^ p ∂π := by
        unfold πTot
        rw [integral_map hpair.aemeasurable hcost_cont.aestronglyMeasurable]
        refine integral_congr_ae (Eventually.of_forall fun z => ?_)
        change euclid (a + z.1) (a + z.2) ^ p = euclid z.1 z.2 ^ p
        have hsub : (a + z.1) - (a + z.2) = z.1 - z.2 := by abel
        simp only [euclid, hsub]
      exact (transportCost_le_of_coupling p euclid_nonneg_pair hπTot_fst hπTot_snd).trans_eq hint
    · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sInf_empty]
      -- If no coupling of `(ξ, η)` exists, no coupling of their translates exists either.
      have hne' : {r : ℝ | ∃ π : Measure (Vec d × Vec d),
          Measure.map Prod.fst π = Measure.map (fun x => a + x) ξ ∧
          Measure.map Prod.snd π = Measure.map (fun x => a + x) η ∧
          r = ∫ z, euclid z.1 z.2 ^ p ∂π} = ∅ := by
        ext r; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨π, hfst, hsnd, _⟩
        have hpair' : Measurable (fun z : Vec d × Vec d => (-a + z.1, -a + z.2)) :=
          (measurable_const.add measurable_fst).prodMk (measurable_const.add measurable_snd)
        let π' := Measure.map (fun z : Vec d × Vec d => (-a + z.1, -a + z.2)) π
        have h1 : Measure.map Prod.fst π' = ξ := by
          unfold π'
          rw [Measure.map_map measurable_fst hpair',
            show Prod.fst ∘ (fun z : Vec d × Vec d => (-a + z.1, -a + z.2)) =
              (fun x => -a + x) ∘ Prod.fst by rfl,
            ← Measure.map_map (hadd (-a)) measurable_fst, hfst,
            Measure.map_map (hadd (-a)) (hadd a)]
          have hid : (fun x : Vec d => -a + x) ∘ (fun x : Vec d => a + x) = id := by
            funext x; simp
          rw [hid, Measure.map_id]
        have h2 : Measure.map Prod.snd π' = η := by
          unfold π'
          rw [Measure.map_map measurable_snd hpair',
            show Prod.snd ∘ (fun z : Vec d × Vec d => (-a + z.1, -a + z.2)) =
              (fun x => -a + x) ∘ Prod.snd by rfl,
            ← Measure.map_map (hadd (-a)) measurable_snd, hsnd,
            Measure.map_map (hadd (-a)) (hadd a)]
          have hid : (fun x : Vec d => -a + x) ∘ (fun x : Vec d => a + x) = id := by
            funext x; simp
          rw [hid, Measure.map_id]
        have : (∫ z, euclid z.1 z.2 ^ p ∂π') ∈
            {r : ℝ | ∃ π : Measure (Vec d × Vec d),
              Measure.map Prod.fst π = ξ ∧ Measure.map Prod.snd π = η ∧
              r = ∫ z, euclid z.1 z.2 ^ p ∂π} := ⟨π', h1, h2, rfl⟩
        rw [Set.not_nonempty_iff_eq_empty.mp hne] at this
        exact this
      rw [hne', Real.sInf_empty]
  refine le_antisymm (hstep c μ ν) ?_
  have hback := hstep (-c) (Measure.map (fun x => c + x) μ) (Measure.map (fun x => c + x) ν)
  have hcancel : ∀ ξ : Measure (Vec d),
      Measure.map (fun x => -c + x) (Measure.map (fun x => c + x) ξ) = ξ := fun ξ => by
    rw [Measure.map_map (hadd (-c)) (hadd c)]
    have hid : (fun x : Vec d => -c + x) ∘ (fun x : Vec d => c + x) = id := by funext x; simp
    rw [hid, Measure.map_id]
  rwa [hcancel μ, hcancel ν] at hback

/-- Measurable equivalence `Vec d × ℝ ≃ᵐ Vec (d + 1)` realizing `cubeInsert d`. -/
def cubeInsertEquiv (d : ℕ) : (Vec d × ℝ) ≃ᵐ Vec (d + 1) :=
  (MeasurableEquiv.prodComm).trans
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) 0).symm

lemma cubeInsertEquiv_apply (d : ℕ) (z : Vec d × ℝ) :
    cubeInsertEquiv d z = cubeInsert d z := by
  funext j
  refine Fin.cases ?_ ?_ j
  · simp [cubeInsertEquiv, cubeInsert, MeasurableEquiv.prodComm]
  · intro i
    simp [cubeInsertEquiv, cubeInsert, MeasurableEquiv.prodComm]

lemma measurePreserving_cubeInsert (d : ℕ) (r : ℝ) :
    MeasurePreserving (cubeInsert d)
      (fiberBase ((volume : Measure (Vec d)).restrict (closedCube d r)) r)
      ((volume : Measure (Vec (d + 1))).restrict (closedCube (d + 1) r)) := by
  let μ₁ : Measure ℝ := (volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) r)
  let ρ : Measure (Vec d) := (volume : Measure (Vec d)).restrict (closedCube d r)
  have hswap : MeasurePreserving Prod.swap (ρ.prod μ₁) (μ₁.prod ρ) := Measure.measurePreserving_swap
  have hpi : MeasurePreserving
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) 0).symm
      (μ₁.prod ρ)
      ((volume : Measure (Vec (d + 1))).restrict (closedCube (d + 1) r)) := by
    rw [volume_restrict_closedCube (d + 1) r]
    change MeasurePreserving
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) 0).symm
      (μ₁.prod ((volume : Measure (Vec d)).restrict (closedCube d r)))
      (Measure.pi (fun _ : Fin (d + 1) => μ₁))
    rw [volume_restrict_closedCube d r]
    exact (measurePreserving_piFinSuccAbove (fun _ : Fin (d + 1) => μ₁) 0).symm
  have hcomp : MeasurePreserving (cubeInsertEquiv d) (fiberBase ρ r)
      ((volume : Measure (Vec (d + 1))).restrict (closedCube (d + 1) r)) :=
    hpi.comp hswap
  have hfun : (cubeInsertEquiv d : Vec d × ℝ → Vec (d + 1)) = cubeInsert d :=
    funext (cubeInsertEquiv_apply d)
  rwa [hfun] at hcomp

lemma cubeFiberSource_eq_cubeDensity {d : ℕ} {r : ℝ} {u : Vec (d + 1) → ℝ}
    {G : Vec d × ℝ → ℝ} (hu : Measurable u)
    (hG_eq : G =ᵐ[fiberBase ((volume : Measure (Vec d)).restrict (closedCube d r)) r]
      fun p => u (cubeInsert d p)) :
    cubeFiberSource G ((volume : Measure (Vec d)).restrict (closedCube d r)) r =
      cubeDensity (d + 1) r u := by
  let ρ : Measure (Vec d) := (volume : Measure (Vec d)).restrict (closedCube d r)
  have hmp := measurePreserving_cubeInsert d r
  unfold cubeFiberSource fiberSource
  have hwd : (fiberBase ρ r).withDensity (fun p => ENNReal.ofReal (G p)) =
      (fiberBase ρ r).withDensity (fun p => ENNReal.ofReal (u (cubeInsert d p))) := by
    refine withDensity_congr_ae ?_
    filter_upwards [hG_eq] with p hp
    rw [hp]
  rw [hwd]
  ext s hs
  rw [Measure.map_apply (measurable_cubeInsert d) hs,
    withDensity_apply _ ((measurable_cubeInsert d) hs),
    cubeDensity, withDensity_apply _ hs]
  have hmap := setLIntegral_map hs (ENNReal.measurable_ofReal.comp hu) (measurable_cubeInsert d)
    (μ := fiberBase ρ r)
  rw [hmp.map_eq] at hmap
  exact hmap.symm

lemma cubeFiberTarget_eq_map_prod {d : ℕ} {r : ℝ} {G : Vec d × ℝ → ℝ}
    (hG : Measurable G)
    (hv_nn : ∀ x ∈ closedCube d r, 0 ≤ fiberAverage G r x)
    (hv_int : IntegrableOn (fiberAverage G r) (closedCube d r)) :
    cubeFiberTarget G ((volume : Measure (Vec d)).restrict (closedCube d r)) r =
      Measure.map (cubeInsert d)
        ((cubeDensity d r (fiberAverage G r)).prod
          ((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) r))) := by
  let ρ : Measure (Vec d) := (volume : Measure (Vec d)).restrict (closedCube d r)
  let μ₁ : Measure ℝ := (volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) r)
  let v : Vec d → ℝ := fiberAverage G r
  have hv_meas : Measurable v := fiberAverage_measurable hG r
  have hv_enn : Measurable (fun x : Vec d => ENNReal.ofReal (v x)) :=
    ENNReal.measurable_ofReal.comp hv_meas
  have hprod : (fiberBase ρ r).withDensity (fun p => ENNReal.ofReal (v p.1)) =
      (cubeDensity d r v).prod μ₁ := by
    have : IsFiniteMeasure (cubeDensity d r v) := cubeDensity_isFiniteMeasure hv_nn hv_int
    have : IsFiniteMeasure μ₁ :=
      ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc]; exact ENNReal.ofReal_lt_top⟩
    have : IsFiniteMeasure ((fiberBase ρ r).withDensity (fun p => ENNReal.ofReal (v p.1))) := by
      refine ⟨?_⟩
      unfold fiberBase
      rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
        lintegral_prod (f := fun p : Vec d × ℝ => ENNReal.ofReal (v p.1))
          (hv_enn.comp measurable_fst).aemeasurable]
      simp_rw [lintegral_const]
      rw [lintegral_mul_const _ hv_enn]
      have h1 : (∫⁻ x, ENNReal.ofReal (v x) ∂ρ) < ∞ := by
        have hu := cubeDensity_univ hv_nn hv_int
        unfold cubeDensity at hu
        rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at hu
        change (∫⁻ x, ENNReal.ofReal (v x) ∂ρ) = ENNReal.ofReal (∫ x in closedCube d r, v x) at hu
        rw [hu]
        exact ENNReal.ofReal_lt_top
      exact ENNReal.mul_lt_top h1 (measure_lt_top μ₁ Set.univ)
    apply Measure.ext_prod
    intro A B hA hB
    unfold fiberBase cubeDensity
    rw [withDensity_apply _ (hA.prod hB),
      setLIntegral_prod (f := fun p : Vec d × ℝ => ENNReal.ofReal (v p.1))
        (hv_enn.comp measurable_fst).aemeasurable,
      Measure.prod_prod, withDensity_apply _ hA]
    simp_rw [setLIntegral_const]
    rw [lintegral_mul_const _ hv_enn]
  unfold cubeFiberTarget fiberTarget
  exact congrArg (Measure.map (cubeInsert d)) hprod

lemma euclideanNorm_cubeInsert_same_tail {d : ℕ} (x y : Vec d) (t : ℝ) :
    euclid (cubeInsert d (x, t)) (cubeInsert d (y, t)) = euclid x y := by
  unfold euclid euclideanNorm
  rw [Fin.sum_univ_succ]
  simp [cubeInsert]

/-- Lifting any coupling on `Vec d` diagonally across `[0, r]` multiplies its cost by `r`. -/
lemma transportCost_lift_cubeInsert {d : ℕ} {r p : ℝ} (hr : 0 < r) (hp : 0 ≤ p)
    {μ ν : Measure (Vec d)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hmass : μ Set.univ = ν Set.univ) :
    transportCost p euclid
        (Measure.map (cubeInsert d) (μ.prod ((volume : Measure ℝ).restrict (Set.Icc 0 r))))
        (Measure.map (cubeInsert d) (ν.prod ((volume : Measure ℝ).restrict (Set.Icc 0 r)))) ≤
      r * transportCost p euclid μ ν := by
  let μ₁ : Measure ℝ := (volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) r)
  have hμ₁_univ : μ₁ Set.univ = ENNReal.ofReal r := by
    simp [μ₁, Real.volume_Icc]
  have : IsFiniteMeasure μ₁ := ⟨by rw [hμ₁_univ]; exact ENNReal.ofReal_lt_top⟩
  have hne : ({c : ℝ | ∃ π : Measure (Vec d × Vec d),
      Measure.map Prod.fst π = μ ∧ Measure.map Prod.snd π = ν ∧
      c = ∫ z, euclid z.1 z.2 ^ p ∂π}).Nonempty := by
    obtain ⟨π, h1, h2⟩ := finite_prod_coupling_marginals μ ν hmass
    exact ⟨∫ z, euclid z.1 z.2 ^ p ∂π, π, h1, h2, rfl⟩
  rw [← div_le_iff₀' hr]
  refine le_csInf hne ?_
  rintro c ⟨π, hfst, hsnd, rfl⟩
  rw [div_le_iff₀' hr]
  have : IsFiniteMeasure π := ⟨by
    have hπu : π Set.univ = μ Set.univ := by
      rw [← hfst, Measure.map_apply measurable_fst MeasurableSet.univ]; rfl
    rw [hπu]
    exact measure_lt_top μ Set.univ⟩
  let Φ : (Vec d × Vec d) × ℝ → Vec (d + 1) × Vec (d + 1) :=
    fun q => (cubeInsert d (q.1.1, q.2), cubeInsert d (q.1.2, q.2))
  have hΦ_meas : Measurable Φ :=
    ((measurable_cubeInsert d).comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).prodMk
      ((measurable_cubeInsert d).comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
  let πTot : Measure (Vec (d + 1) × Vec (d + 1)) := Measure.map Φ (π.prod μ₁)
  have hπTot_fst : Measure.map Prod.fst πTot = Measure.map (cubeInsert d) (μ.prod μ₁) := by
    unfold πTot
    rw [Measure.map_map measurable_fst hΦ_meas,
      show Prod.fst ∘ Φ = cubeInsert d ∘ Prod.map Prod.fst id by funext q; rfl,
      ← Measure.map_map (measurable_cubeInsert d) (measurable_fst.prodMap measurable_id),
      ← Measure.map_prod_map π μ₁ measurable_fst measurable_id, hfst, Measure.map_id]
  have hπTot_snd : Measure.map Prod.snd πTot = Measure.map (cubeInsert d) (ν.prod μ₁) := by
    unfold πTot
    rw [Measure.map_map measurable_snd hΦ_meas,
      show Prod.snd ∘ Φ = cubeInsert d ∘ Prod.map Prod.snd id by funext q; rfl,
      ← Measure.map_map (measurable_cubeInsert d) (measurable_snd.prodMap measurable_id),
      ← Measure.map_prod_map π μ₁ measurable_snd measurable_id, hsnd, Measure.map_id]
  have hcost_cont : Continuous (fun z : Vec (d + 1) × Vec (d + 1) => euclid z.1 z.2 ^ p) :=
    euclid_continuous_pair.rpow_const fun _ => Or.inr hp
  have hint : ∫ z, euclid z.1 z.2 ^ p ∂πTot = r * ∫ z, euclid z.1 z.2 ^ p ∂π := by
    unfold πTot
    rw [integral_map hΦ_meas.aemeasurable hcost_cont.aestronglyMeasurable]
    have hpt : (fun q : (Vec d × Vec d) × ℝ => euclid (Φ q).1 (Φ q).2 ^ p) =
        fun q => euclid q.1.1 q.1.2 ^ p * (1 : ℝ) := by
      funext q
      dsimp only [Φ]
      rw [euclideanNorm_cubeInsert_same_tail, mul_one]
    rw [hpt, integral_prod_mul (f := fun z : Vec d × Vec d => euclid z.1 z.2 ^ p)
      (g := fun _ : ℝ => (1 : ℝ)), integral_const, measureReal_def, hμ₁_univ,
      ENNReal.toReal_ofReal hr.le, smul_eq_mul, mul_one, mul_comm]
  exact (transportCost_le_of_coupling p euclid_nonneg_pair hπTot_fst hπTot_snd).trans_eq hint

/-- Per-coordinate constant factor `(2 ^ (2 * p - 1)) ^ p⁻¹` in §1 of the auxiliary estimates. -/
def cubeStepFactor (p : ℝ) : ℝ :=
  (2 ^ (2 * p - 1)) ^ p⁻¹

lemma cubeStepFactor_nonneg (p : ℝ) : 0 ≤ cubeStepFactor p :=
  Real.rpow_nonneg (Real.rpow_nonneg (by norm_num) _) _

/-- Constant-reference cube repair (the auxiliary estimates §1) on `closedCube d r = [0, r]^d`
in root-cost form, proved by induction on the dimension `d`. -/
theorem cube_constant_reference_root_le :
    ∀ (d : ℕ) {r b p : ℝ} (_hr : 0 < r) (_hb : 0 < b) (_hp : 1 ≤ p)
      {u : Vec d → ℝ} (_hu : Measurable u)
      (_hu_nn : ∀ x ∈ closedCube d r, 0 ≤ u x)
      (_hu_int : IntegrableOn u (closedCube d r))
      (_hLp : IntegrableOn (fun x => |u x - b| ^ p) (closedCube d r))
      (_hmass : ∫ x in closedCube d r, u x = b * r ^ d),
      root p (transportCost p euclid (cubeDensity d r u) (cubeDensity d r (fun _ => b))) ≤
        (d : ℝ) * cubeStepFactor p * r * b ^ (p⁻¹ - 1) *
          (∫ x in closedCube d r, |u x - b| ^ p) ^ p⁻¹
  | 0, r, b, p, hr, hb, hp, u, _hu, hu_nn, hu_int, _hLp, hmass => by
      have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
      have := cubeDensity_isFiniteMeasure hu_nn hu_int
      have := cubeDensity_isFiniteMeasure (d := 0) (r := r) (u := fun _ => b)
        (fun _ _ => hb.le) (integrableOn_const (volume_closedCube_ne_top 0 r))
      have htot : cubeDensity 0 r u Set.univ = cubeDensity 0 r (fun _ => b) Set.univ := by
        rw [cubeDensity_univ hu_nn hu_int, hmass, cubeDensity_const_univ 0 hr.le hb.le]
      have h0 : transportCost p euclid (cubeDensity 0 r u) (cubeDensity 0 r (fun _ => b)) = 0 := by
        refine le_antisymm ?_ (transportCost_nonneg p euclid_nonneg_pair _ _)
        have hdiam := transportCost_le_diameter_finite p htot euclid_nonneg_pair hp_pos.le
          (R := 0) (fun x y => by simp [euclid, euclideanNorm])
        simpa [Real.zero_rpow hp_pos.ne'] using hdiam
      rw [h0, root, max_eq_right hp, Real.zero_rpow (inv_ne_zero hp_pos.ne')]
      simp
  | d + 1, r, b, p, hr, hb, hp, u, hu, hu_nn, hu_int, hLp, hmass => by
      have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
      let ρ : Measure (Vec d) := (volume : Measure (Vec d)).restrict (closedCube d r)
      let μ₁ : Measure ℝ := (volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) r)
      have hmp := measurePreserving_cubeInsert d r
      have hemb := (cubeInsertEquiv d).measurableEmbedding
      have hemb_fun : MeasurableEmbedding (cubeInsert d) := by
        simpa only [show (cubeInsertEquiv d : Vec d × ℝ → Vec (d + 1)) = cubeInsert d from
          funext (cubeInsertEquiv_apply d)] using hemb
      -- Pull back `u` and `|u - b|^p` to `fiberBase ρ r`.
      have hu_pull_int : Integrable (fun z : Vec d × ℝ => u (cubeInsert d z)) (fiberBase ρ r) :=
        (hmp.integrable_comp_emb hemb_fun).mpr hu_int
      have hLp_pull_int : Integrable (fun z : Vec d × ℝ => |u (cubeInsert d z) - b| ^ p)
          (fiberBase ρ r) :=
        (hmp.integrable_comp_emb hemb_fun).mpr hLp
      -- Define the explicitly measurable good-fiber set `Good ⊆ Vec d`.
      let F₁ : Vec d → ℝ≥0∞ := fun x =>
        ∫⁻ t in Set.Icc (0 : ℝ) r, ENNReal.ofReal (u (cubeInsert d (x, t)))
      let F₂ : Vec d → ℝ≥0∞ := fun x =>
        ∫⁻ t in Set.Icc (0 : ℝ) r, ENNReal.ofReal (|u (cubeInsert d (x, t)) - b| ^ p)
      have hF₁_meas : Measurable F₁ :=
        (ENNReal.measurable_ofReal.comp (hu.comp (measurable_cubeInsert d))).lintegral_prod_right'
      have hF₂_meas : Measurable F₂ :=
        (ENNReal.measurable_ofReal.comp
          (((Real.continuous_rpow_const hp_pos.le).comp
            (continuous_abs.comp (continuous_id.sub continuous_const))).measurable.comp
              (hu.comp (measurable_cubeInsert d)))).lintegral_prod_right'
      let Good : Set (Vec d) := {x | F₁ x < ∞ ∧ F₂ x < ∞}
      have hGood_meas : MeasurableSet Good :=
        (measurableSet_lt hF₁_meas measurable_const).inter
          (measurableSet_lt hF₂_meas measurable_const)
      have hGood_ae : ∀ᵐ x ∂ρ, x ∈ Good := by
        have hF₁_lt : (∫⁻ x, F₁ x ∂ρ) < ∞ := by
          dsimp only [F₁]
          rw [← lintegral_prod (f := fun z : Vec d × ℝ => ENNReal.ofReal (u (cubeInsert d z)))
            (ENNReal.measurable_ofReal.comp (hu.comp (measurable_cubeInsert d))).aemeasurable]
          change (∫⁻ z : Vec d × ℝ, ENNReal.ofReal (u (cubeInsert d z)) ∂(fiberBase ρ r)) < ∞
          have hnn : 0 ≤ᵐ[fiberBase ρ r] fun z => u (cubeInsert d z) := by
            have hae := hmp.quasiMeasurePreserving.ae (ae_restrict_mem (measurableSet_closedCube (d + 1) r))
            filter_upwards [hae] with z hz
            exact hu_nn (cubeInsert d z) hz
          rw [← ofReal_integral_eq_lintegral_ofReal hu_pull_int hnn]
          exact ENNReal.ofReal_lt_top
        have hF₂_lt : (∫⁻ x, F₂ x ∂ρ) < ∞ := by
          dsimp only [F₂]
          rw [← lintegral_prod
            (f := fun z : Vec d × ℝ => ENNReal.ofReal (|u (cubeInsert d z) - b| ^ p))
            (ENNReal.measurable_ofReal.comp
              (((Real.continuous_rpow_const hp_pos.le).comp
                (continuous_abs.comp (continuous_id.sub continuous_const))).measurable.comp
                  (hu.comp (measurable_cubeInsert d)))).aemeasurable]
          change (∫⁻ z : Vec d × ℝ, ENNReal.ofReal (|u (cubeInsert d z) - b| ^ p)
            ∂(fiberBase ρ r)) < ∞
          rw [← ofReal_integral_eq_lintegral_ofReal hLp_pull_int
            (Eventually.of_forall fun _ => Real.rpow_nonneg (abs_nonneg _) p)]
          exact ENNReal.ofReal_lt_top
        filter_upwards [ae_lt_top hF₁_meas hF₁_lt.ne, ae_lt_top hF₂_meas hF₂_lt.ne] with x h1 h2
        exact ⟨h1, h2⟩
      -- Define the clean measurable fiber density `G : Vec d × ℝ → ℝ` supported on `[0, r]`.
      let G : Vec d × ℝ → ℝ := fun z =>
        if z.2 ∈ Set.Icc (0 : ℝ) r then
          if z.1 ∈ Good then max (u (cubeInsert d z)) 0 else b
        else 0
      have hG_meas : Measurable G := by
        refine Measurable.ite (measurable_snd measurableSet_Icc) ?_ measurable_const
        exact Measurable.ite (measurable_fst hGood_meas)
          ((hu.comp (measurable_cubeInsert d)).max measurable_const) measurable_const
      have hG_nn : ∀ z, 0 ≤ G z := fun z => by
        dsimp only [G]
        split_ifs
        · exact le_max_right _ _
        · exact hb.le
        · exact le_rfl
      have hG_eq_ae : G =ᵐ[fiberBase ρ r] fun z => u (cubeInsert d z) := by
        have hmem_z : ∀ᵐ z ∂(fiberBase ρ r), z.1 ∈ Good ∧ z.2 ∈ Set.Icc (0 : ℝ) r ∧
            cubeInsert d z ∈ closedCube (d + 1) r := by
          have h1 : ∀ᵐ z ∂(fiberBase ρ r), z.1 ∈ Good :=
            Measure.quasiMeasurePreserving_fst.ae hGood_ae
          have h2 : ∀ᵐ z ∂(fiberBase ρ r), z.2 ∈ Set.Icc (0 : ℝ) r :=
            Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Icc)
          have h3 : ∀ᵐ z ∂(fiberBase ρ r), cubeInsert d z ∈ closedCube (d + 1) r :=
            hmp.quasiMeasurePreserving.ae (ae_restrict_mem (measurableSet_closedCube (d + 1) r))
          filter_upwards [h1, h2, h3] with z hz1 hz2 hz3
          exact ⟨hz1, hz2, hz3⟩
        filter_upwards [hmem_z] with z ⟨hz1, hz2, hz3⟩
        dsimp only [G]
        rw [if_pos hz2, if_pos hz1, max_eq_left (hu_nn _ hz3)]
      have hG_fiber : ∀ x : Vec d, Integrable (fun t : ℝ => G (x, t)) volume := by
        intro x
        have hmeas_t : Measurable (fun t : ℝ => G (x, t)) :=
          hG_meas.comp (measurable_const.prodMk measurable_id)
        refine ⟨hmeas_t.aestronglyMeasurable, ?_⟩
        rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun t => hG_nn (x, t))]
        by_cases hx : x ∈ Good
        · have hrew : (fun t : ℝ => ENNReal.ofReal (G (x, t))) =
              (Set.Icc (0 : ℝ) r).indicator
                (fun t => ENNReal.ofReal (u (cubeInsert d (x, t)))) := by
            funext t
            by_cases ht : t ∈ Set.Icc (0 : ℝ) r
            · simp only [G, if_pos ht, if_pos hx, Set.indicator_of_mem ht]
              by_cases hu0 : 0 ≤ u (cubeInsert d (x, t))
              · rw [max_eq_left hu0]
              · push Not at hu0
                rw [max_eq_right hu0.le, ENNReal.ofReal_zero, ENNReal.ofReal_of_nonpos hu0.le]
            · dsimp only [G]
              rw [if_neg ht, Set.indicator_of_notMem ht, ENNReal.ofReal_zero]
          rw [hrew, lintegral_indicator measurableSet_Icc]
          exact hx.1
        · have hrew : (fun t : ℝ => ENNReal.ofReal (G (x, t))) =
              (Set.Icc (0 : ℝ) r).indicator (fun _ => ENNReal.ofReal b) := by
            funext t
            dsimp only [G]
            by_cases ht : t ∈ Set.Icc (0 : ℝ) r
            · rw [if_pos ht, if_neg hx, Set.indicator_of_mem ht]
            · rw [if_neg ht, Set.indicator_of_notMem ht, ENNReal.ofReal_zero]
          rw [hrew, lintegral_indicator measurableSet_Icc, setLIntegral_const, Real.volume_Icc]
          exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
      have hG_fiber_Lp : ∀ x : Vec d,
          IntegrableOn (fun t : ℝ => |G (x, t) - b| ^ p) (Set.Icc 0 r) volume := by
        intro x
        have hmeas_t : Measurable (fun t : ℝ => |G (x, t) - b| ^ p) :=
          ((Real.continuous_rpow_const hp_pos.le).comp
            (continuous_abs.comp (continuous_id.sub continuous_const))).measurable.comp
              (hG_meas.comp (measurable_const.prodMk measurable_id))
        refine ⟨hmeas_t.aestronglyMeasurable, ?_⟩
        rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ =>
          Real.rpow_nonneg (abs_nonneg _) p)]
        by_cases hx : x ∈ Good
        · have hle : ∀ t ∈ Set.Icc (0 : ℝ) r,
              ENNReal.ofReal (|G (x, t) - b| ^ p) ≤
                ENNReal.ofReal (|u (cubeInsert d (x, t)) - b| ^ p) := by
            intro t ht
            simp only [G, if_pos ht, if_pos hx]
            refine ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (abs_nonneg _) ?_ hp_pos.le)
            by_cases hu0 : 0 ≤ u (cubeInsert d (x, t))
            · rw [max_eq_left hu0]
            · push Not at hu0
              rw [max_eq_right hu0.le, zero_sub, abs_neg, abs_of_pos hb,
                abs_of_neg (by linarith)]
              linarith
          exact (setLIntegral_mono_ae' measurableSet_Icc
            (Eventually.of_forall fun t ht => hle t ht)).trans_lt hx.2
        · have h0 : ∀ t ∈ Set.Icc (0 : ℝ) r, ENNReal.ofReal (|G (x, t) - b| ^ p) = 0 := by
            intro t ht
            dsimp only [G]
            rw [if_pos ht, if_neg hx, sub_self, abs_zero, Real.zero_rpow hp_pos.ne',
              ENNReal.ofReal_zero]
          rw [setLIntegral_congr_fun measurableSet_Icc h0, lintegral_zero]
          exact ENNReal.zero_lt_top
      have hG_int : Integrable G (fiberBase ρ r) := hu_pull_int.congr hG_eq_ae.symm
      have hGLp_eq_ae : (fun z : Vec d × ℝ => |G z - b| ^ p) =ᵐ[fiberBase ρ r]
          fun z => |u (cubeInsert d z) - b| ^ p := by
        filter_upwards [hG_eq_ae] with z hz; rw [hz]
      have hGLp_int : Integrable (fun z : Vec d × ℝ => |G z - b| ^ p) (fiberBase ρ r) :=
        hLp_pull_int.congr hGLp_eq_ae.symm
      -- Step 1: Coordinate-0 repair via `CubeFiber.transportCost_cubeFiber_le_reference`.
      let I : ℝ := ∫ x in closedCube (d + 1) r, |u x - b| ^ p
      have hI_nn : 0 ≤ I := setIntegral_nonneg (measurableSet_closedCube (d + 1) r)
        fun _ _ => Real.rpow_nonneg (abs_nonneg _) p
      have hI_eq : ∫ z : Vec d × ℝ, |G z - b| ^ p ∂(fiberBase ρ r) = I := by
        rw [integral_congr_ae hGLp_eq_ae]
        exact hmp.integral_comp hemb_fun fun x => |u x - b| ^ p
      have hsrc_eq : cubeFiberSource G ρ r = cubeDensity (d + 1) r u :=
        cubeFiberSource_eq_cubeDensity hu hG_eq_ae
      have hstep1_cost :
          transportCost p euclid (cubeDensity (d + 1) r u) (cubeFiberTarget G ρ r) ≤
            2 ^ (2 * p - 1) * r ^ p * b ^ (1 - p) * I := by
        rw [← hsrc_eq, ← hI_eq]
        exact transportCost_cubeFiber_le_reference hG_meas hG_nn hG_fiber hr hb hp
          hG_fiber_Lp hG_int hGLp_int
      have hroot_eq : ∀ x : ℝ, root p x = x ^ p⁻¹ := fun x => by
        simp [root, max_eq_right hp]
      have hstep1 :
          root p (transportCost p euclid (cubeDensity (d + 1) r u) (cubeFiberTarget G ρ r)) ≤
            cubeStepFactor p * r * b ^ (p⁻¹ - 1) * I ^ p⁻¹ := by
        rw [hroot_eq]
        have hle := Real.rpow_le_rpow (transportCost_nonneg p euclid_nonneg_pair _ _)
          hstep1_cost (inv_nonneg.mpr hp_pos.le)
        refine hle.trans_eq ?_
        rw [Real.mul_rpow (mul_nonneg (mul_nonneg (Real.rpow_nonneg (by norm_num) _)
            (Real.rpow_nonneg hr.le _)) (Real.rpow_nonneg hb.le _)) hI_nn,
          Real.mul_rpow (mul_nonneg (Real.rpow_nonneg (by norm_num) _)
            (Real.rpow_nonneg hr.le _)) (Real.rpow_nonneg hb.le _),
          Real.mul_rpow (Real.rpow_nonneg (by norm_num) _) (Real.rpow_nonneg hr.le _),
          Real.rpow_rpow_inv hr.le hp_pos.ne', ← Real.rpow_mul hb.le]
        have hexp : (1 - p) * p⁻¹ = p⁻¹ - 1 := by field_simp [hp_pos.ne']
        rw [hexp]
        rfl
      -- Step 2: Apply the `d`-dimensional IH to `v := fiberAverage G r` and lift across `[0, r]`.
      let v : Vec d → ℝ := fiberAverage G r
      have hv_meas : Measurable v := fiberAverage_measurable hG_meas r
      have hv_nn : ∀ x : Vec d, 0 ≤ v x := fun x =>
        div_nonneg (setIntegral_nonneg measurableSet_Icc fun t _ => hG_nn (x, t)) hr.le
      have hv_int : IntegrableOn v (closedCube d r) := by
        have htot_int : Integrable (fiberTotal G r) ρ := hG_int.integral_prod_left
        exact htot_int.div_const r
      have hv_mass : ∫ x in closedCube d r, v x = b * r ^ d := by
        have hFub := integral_prod (μ := ρ) (ν := μ₁) G hG_int
        have hG_tot : ∫ z, G z ∂(fiberBase ρ r) = b * r ^ (d + 1) := by
          rw [integral_congr_ae hG_eq_ae, hmp.integral_comp hemb_fun u, hmass]
        have hdiv : ∫ x in closedCube d r, v x = (∫ z, G z ∂(fiberBase ρ r)) / r := by
          change (∫ x, (∫ t, G (x, t) ∂μ₁) / r ∂ρ) = (∫ z, G z ∂(ρ.prod μ₁)) / r
          rw [integral_div, hFub]
        rw [hdiv, hG_tot, pow_succ]
        field_simp [hr.ne']
      have hv_Jensen_pt : ∀ x : Vec d,
          r * |v x - b| ^ p ≤ ∫ t in Set.Icc (0 : ℝ) r, |G (x, t) - b| ^ p := by
        intro x
        have heq_avg : v x = lineAverage (fun t => G (x, t)) r := by
          unfold v fiberAverage fiberTotal lineAverage
          rw [lineCumulative_eq_setIntegral hr.le]
        rw [heq_avg]
        exact average_sub_rpow_le (hG_fiber x) hr hp (hG_fiber_Lp x)
      have hinner_int : Integrable (fun x : Vec d =>
          ∫ t in Set.Icc (0 : ℝ) r, |G (x, t) - b| ^ p) ρ := by
        have h := hGLp_int.integral_prod_left
        simpa [fiberBase] using h
      have hv_Lp_int : IntegrableOn (fun x : Vec d => |v x - b| ^ p) (closedCube d r) := by
        have hmeas_vLp : Measurable (fun x : Vec d => |v x - b| ^ p) :=
          ((Real.continuous_rpow_const hp_pos.le).comp
            (continuous_abs.comp (continuous_id.sub continuous_const))).measurable.comp hv_meas
        refine (hinner_int.const_mul r⁻¹).mono_nonneg hmeas_vLp.aestronglyMeasurable
          (Eventually.of_forall fun _ => Real.rpow_nonneg (abs_nonneg _) p)
          (Eventually.of_forall fun x => ?_)
        rw [← div_eq_inv_mul, le_div_iff₀' hr]
        exact hv_Jensen_pt x
      have hv_Jensen_int : r * (∫ x in closedCube d r, |v x - b| ^ p) ≤ I := by
        rw [← integral_const_mul]
        calc
          ∫ x in closedCube d r, r * |v x - b| ^ p
              ≤ ∫ x, (∫ t in Set.Icc (0 : ℝ) r, |G (x, t) - b| ^ p) ∂ρ :=
                integral_mono (hv_Lp_int.const_mul r) hinner_int hv_Jensen_pt
          _ = ∫ z : Vec d × ℝ, |G z - b| ^ p ∂(fiberBase ρ r) :=
                (integral_prod (μ := ρ) (ν := μ₁) (fun z => |G z - b| ^ p) hGLp_int).symm
          _ = I := hI_eq
      have hIH := cube_constant_reference_root_le d hr hb hp hv_meas (fun x _ => hv_nn x)
        hv_int hv_Lp_int hv_mass
      have : IsFiniteMeasure (cubeDensity d r v) :=
        cubeDensity_isFiniteMeasure (fun x _ => hv_nn x) hv_int
      have : IsFiniteMeasure (cubeDensity d r (fun _ => b)) :=
        cubeDensity_isFiniteMeasure (fun _ _ => hb.le)
          (integrableOn_const (volume_closedCube_ne_top d r))
      have hv_tot : cubeDensity d r v Set.univ = cubeDensity d r (fun _ => b) Set.univ := by
        rw [cubeDensity_univ (fun x _ => hv_nn x) hv_int, hv_mass,
          cubeDensity_const_univ d hr.le hb.le]
      have hconst_prod : cubeDensity (d + 1) r (fun _ => b) =
          Measure.map (cubeInsert d) ((cubeDensity d r (fun _ => b)).prod μ₁) := by
        have hconst_avg : fiberAverage (fun _ : Vec d × ℝ => b) r = fun _ => b := by
          funext x
          unfold fiberAverage fiberTotal
          rw [setIntegral_const, Real.volume_real_Icc_of_le hr.le, sub_zero, smul_eq_mul,
            mul_div_cancel_left₀ b hr.ne']
        have h1 := cubeFiberTarget_eq_map_prod (d := d) (r := r)
          (G := fun _ : Vec d × ℝ => b) measurable_const
          (by rw [hconst_avg]; exact fun _ _ => hb.le)
          (by rw [hconst_avg]; exact integrableOn_const (volume_closedCube_ne_top d r))
        rw [hconst_avg] at h1
        have h2 := cubeFiberSource_eq_cubeDensity (d := d) (r := r) (u := fun _ => b)
          (G := fun _ : Vec d × ℝ => b) measurable_const EventuallyEq.rfl
        rw [← h1, ← h2]
        unfold cubeFiberTarget fiberTarget cubeFiberSource fiberSource
        rw [hconst_avg]
      have hstep2_cost :
          transportCost p euclid (cubeFiberTarget G ρ r) (cubeDensity (d + 1) r (fun _ => b)) ≤
            r * transportCost p euclid (cubeDensity d r v) (cubeDensity d r (fun _ => b)) := by
        rw [cubeFiberTarget_eq_map_prod hG_meas (fun x _ => hv_nn x) hv_int, hconst_prod]
        exact transportCost_lift_cubeInsert hr hp_pos.le hv_tot
      have hstep2 :
          root p (transportCost p euclid (cubeFiberTarget G ρ r)
              (cubeDensity (d + 1) r (fun _ => b))) ≤
            (d : ℝ) * cubeStepFactor p * r * b ^ (p⁻¹ - 1) * I ^ p⁻¹ := by
        rw [hroot_eq]
        have hle := Real.rpow_le_rpow (transportCost_nonneg p euclid_nonneg_pair _ _)
          hstep2_cost (inv_nonneg.mpr hp_pos.le)
        rw [Real.mul_rpow hr.le (transportCost_nonneg p euclid_nonneg_pair _ _)] at hle
        have hle' : transportCost p euclid (cubeFiberTarget G ρ r)
            (cubeDensity (d + 1) r (fun _ => b)) ^ p⁻¹ ≤
            r ^ p⁻¹ * root p (transportCost p euclid (cubeDensity d r v)
              (cubeDensity d r (fun _ => b))) := by
          rw [hroot_eq]; exact hle
        have hIH' := mul_le_mul_of_nonneg_left hIH (Real.rpow_nonneg hr.le p⁻¹)
        have hIv_nn : 0 ≤ ∫ x in closedCube d r, |v x - b| ^ p :=
          setIntegral_nonneg (measurableSet_closedCube d r) fun _ _ =>
            Real.rpow_nonneg (abs_nonneg _) p
        have hpow_J : r ^ p⁻¹ * (∫ x in closedCube d r, |v x - b| ^ p) ^ p⁻¹ ≤ I ^ p⁻¹ := by
          rw [← Real.mul_rpow hr.le hIv_nn]
          exact Real.rpow_le_rpow (mul_nonneg hr.le hIv_nn) hv_Jensen_int (inv_nonneg.mpr hp_pos.le)
        have hcoeff_nn : 0 ≤ (d : ℝ) * cubeStepFactor p * r * b ^ (p⁻¹ - 1) :=
          mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg d) (cubeStepFactor_nonneg p)) hr.le)
            (Real.rpow_nonneg hb.le _)
        calc
          transportCost p euclid (cubeFiberTarget G ρ r) (cubeDensity (d + 1) r (fun _ => b)) ^ p⁻¹
              ≤ r ^ p⁻¹ * root p (transportCost p euclid (cubeDensity d r v)
                  (cubeDensity d r (fun _ => b))) := hle'
          _ ≤ r ^ p⁻¹ * ((d : ℝ) * cubeStepFactor p * r * b ^ (p⁻¹ - 1) *
                  (∫ x in closedCube d r, |v x - b| ^ p) ^ p⁻¹) := hIH'
          _ = ((d : ℝ) * cubeStepFactor p * r * b ^ (p⁻¹ - 1)) *
                (r ^ p⁻¹ * (∫ x in closedCube d r, |v x - b| ^ p) ^ p⁻¹) := by ring
          _ ≤ ((d : ℝ) * cubeStepFactor p * r * b ^ (p⁻¹ - 1)) * I ^ p⁻¹ :=
                mul_le_mul_of_nonneg_left hpow_J hcoeff_nn
      -- Combine Step 1 and Step 2 via `root_transportCost_triangle` on `closedCube (d + 1) r`.
      have : IsFiniteMeasure (cubeDensity (d + 1) r u) :=
        cubeDensity_isFiniteMeasure hu_nn hu_int
      have : IsFiniteMeasure (cubeDensity (d + 1) r (fun _ => b)) :=
        cubeDensity_isFiniteMeasure (fun _ _ => hb.le)
          (integrableOn_const (volume_closedCube_ne_top (d + 1) r))
      have hμ₁_univ : μ₁ Set.univ = ENNReal.ofReal r := by simp [μ₁, Real.volume_Icc]
      have : IsFiniteMeasure μ₁ := ⟨by rw [hμ₁_univ]; exact ENNReal.ofReal_lt_top⟩
      have hmid_univ : cubeFiberTarget G ρ r Set.univ = ENNReal.ofReal (b * r ^ (d + 1)) := by
        rw [cubeFiberTarget_eq_map_prod hG_meas (fun x _ => hv_nn x) hv_int,
          Measure.map_apply (measurable_cubeInsert d) MeasurableSet.univ,
          show cubeInsert d ⁻¹' Set.univ = Set.univ ×ˢ Set.univ by ext; simp,
          Measure.prod_prod, hv_tot, cubeDensity_const_univ d hr.le hb.le, hμ₁_univ,
          ← ENNReal.ofReal_mul (mul_nonneg hb.le (pow_nonneg hr.le d)), pow_succ]
        congr 1; ring
      have : IsFiniteMeasure (cubeFiberTarget G ρ r) :=
        ⟨by rw [hmid_univ]; exact ENNReal.ofReal_lt_top⟩
      have hmid_ae : ∀ᵐ x ∂(cubeFiberTarget G ρ r), x ∈ closedCube (d + 1) r := by
        rw [cubeFiberTarget_eq_map_prod hG_meas (fun x _ => hv_nn x) hv_int]
        refine (ae_map_iff (measurable_cubeInsert d).aemeasurable
          (measurableSet_closedCube (d + 1) r)).mpr ?_
        have h1 : ∀ᵐ p ∂((cubeDensity d r v).prod μ₁), p.1 ∈ closedCube d r :=
          Measure.quasiMeasurePreserving_fst.ae (cubeDensity_ae_mem d r v)
        have h2 : ∀ᵐ p ∂((cubeDensity d r v).prod μ₁), p.2 ∈ Set.Icc (0 : ℝ) r :=
          Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Icc)
        filter_upwards [h1, h2] with p hp1 hp2
        intro j _
        refine Fin.cases ?_ ?_ j
        · simpa [cubeInsert] using hp2
        · intro i; simpa [cubeInsert] using hp1 i trivial
      have hu_univ : cubeDensity (d + 1) r u Set.univ = ENNReal.ofReal (b * r ^ (d + 1)) := by
        rw [cubeDensity_univ hu_nn hu_int, hmass]
      have hb_univ : cubeDensity (d + 1) r (fun _ => b) Set.univ =
          ENNReal.ofReal (b * r ^ (d + 1)) := cubeDensity_const_univ (d + 1) hr.le hb.le
      let N : ℝ≥0 := ⟨(cubeDensity (d + 1) r u).real Set.univ, ENNReal.toReal_nonneg⟩
      have htri := root_transportCost_triangle (K := closedCube (d + 1) r) (p := p) (dist := euclid)
        (μ := cubeDensity (d + 1) r u) (η := cubeFiberTarget G ρ r)
        (ν := cubeDensity (d + 1) r (fun _ => b)) (N := N)
        (isCompact_closedCube (d + 1) r) hp_pos euclid_continuous_pair euclid_nonneg_pair
        euclid_triangle_pair (cubeDensity_ae_mem (d + 1) r u) hmid_ae
        (cubeDensity_ae_mem (d + 1) r (fun _ => b))
        (hu_univ.trans hmid_univ.symm) (hmid_univ.trans hb_univ.symm) le_rfl
      calc
        root p (transportCost p euclid (cubeDensity (d + 1) r u)
            (cubeDensity (d + 1) r (fun _ => b)))
            ≤ root p (transportCost p euclid (cubeDensity (d + 1) r u) (cubeFiberTarget G ρ r)) +
              root p (transportCost p euclid (cubeFiberTarget G ρ r)
                (cubeDensity (d + 1) r (fun _ => b))) := htri
        _ ≤ cubeStepFactor p * r * b ^ (p⁻¹ - 1) * I ^ p⁻¹ +
              (d : ℝ) * cubeStepFactor p * r * b ^ (p⁻¹ - 1) * I ^ p⁻¹ :=
                add_le_add hstep1 hstep2
        _ = ((d + 1 : ℕ) : ℝ) * cubeStepFactor p * r * b ^ (p⁻¹ - 1) * I ^ p⁻¹ := by
              push_cast; ring

/-- Constant-reference cube repair (the auxiliary estimates §1) on `closedCube d r = [0, r]^d`. -/
theorem transportCost_cube_constant_reference {d : ℕ} {r b p : ℝ}
    (hr : 0 < r) (hb : 0 < b) (hp : 1 ≤ p)
    {u : Vec d → ℝ} (hu : Measurable u)
    (hu_nn : ∀ x ∈ closedCube d r, 0 ≤ u x)
    (hu_int : IntegrableOn u (closedCube d r))
    (hLp : IntegrableOn (fun x => |u x - b| ^ p) (closedCube d r))
    (hmass : ∫ x in closedCube d r, u x = b * r ^ d) :
    transportCost p euclid (cubeDensity d r u) (cubeDensity d r (fun _ => b)) ≤
      (d : ℝ) ^ p * 2 ^ (2 * p - 1) * r ^ p * b ^ (1 - p) *
        ∫ x in closedCube d r, |u x - b| ^ p := by
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hroot := cube_constant_reference_root_le d hr hb hp hu hu_nn hu_int hLp hmass
  have hcost_nn : 0 ≤ transportCost p euclid (cubeDensity d r u) (cubeDensity d r (fun _ => b)) :=
    transportCost_nonneg p euclid_nonneg_pair _ _
  have hI_nn : 0 ≤ ∫ x in closedCube d r, |u x - b| ^ p :=
    setIntegral_nonneg (measurableSet_closedCube d r) fun _ _ => Real.rpow_nonneg (abs_nonneg _) p
  have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hcost_nn _)
    (by simpa [root, max_eq_right hp] using hroot) hp_pos.le
  rw [Real.rpow_inv_rpow hcost_nn hp_pos.ne'] at hpow
  refine hpow.trans_eq ?_
  rw [Real.mul_rpow (mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg d)
      (cubeStepFactor_nonneg p)) hr.le) (Real.rpow_nonneg hb.le _)) (Real.rpow_nonneg hI_nn _),
    Real.mul_rpow (mul_nonneg (mul_nonneg (Nat.cast_nonneg d) (cubeStepFactor_nonneg p)) hr.le)
      (Real.rpow_nonneg hb.le _),
    Real.mul_rpow (mul_nonneg (Nat.cast_nonneg d) (cubeStepFactor_nonneg p)) hr.le,
    Real.mul_rpow (Nat.cast_nonneg d) (cubeStepFactor_nonneg p),
    cubeStepFactor, Real.rpow_inv_rpow (Real.rpow_nonneg (by norm_num) _) hp_pos.ne',
    Real.rpow_inv_rpow hI_nn hp_pos.ne', ← Real.rpow_mul hb.le]
  have hexp : (p⁻¹ - 1) * p = 1 - p := by field_simp [hp_pos.ne']
  rw [hexp]

/-- Explicit dimensional-power constant in Eq. (1) of the auxiliary estimates. -/
def cubeRepairConst (d : ℕ) (p : ℝ) : ℝ :=
  ((2 ^ (p - 1) * (Real.sqrt d) ^ p) ^ p⁻¹ + (d : ℝ) * cubeStepFactor p) ^ p

lemma cubeRepairConst_nonneg (d : ℕ) (p : ℝ) : 0 ≤ cubeRepairConst d p :=
  Real.rpow_nonneg (add_nonneg (Real.rpow_nonneg (mul_nonneg (Real.rpow_nonneg (by norm_num) _)
    (Real.rpow_nonneg (Real.sqrt_nonneg d) _)) _)
    (mul_nonneg (Nat.cast_nonneg d) (cubeStepFactor_nonneg p))) p

/-- Variable-reference density repair on `closedCube d r = [0, r]^d` (the auxiliary estimates
Eq. (1)): only the reference density `v` needs a positive lower bound `v ≥ b > 0`. -/
theorem transportCost_cube_repair {d : ℕ} {r b p : ℝ}
    (hr : 0 < r) (hb : 0 < b) (hp : 1 ≤ p)
    {u v : Vec d → ℝ} (hu : Measurable u) (hv : Measurable v)
    (hu_nn : ∀ x ∈ closedCube d r, 0 ≤ u x)
    (hv_ge : ∀ x ∈ closedCube d r, b ≤ v x)
    (hu_int : IntegrableOn u (closedCube d r))
    (hv_int : IntegrableOn v (closedCube d r))
    (hLp : IntegrableOn (fun x => |u x - v x| ^ p) (closedCube d r))
    (hmass : ∫ x in closedCube d r, u x = ∫ x in closedCube d r, v x) :
    transportCost p euclid (cubeDensity d r u) (cubeDensity d r v) ≤
      cubeRepairConst d p * r ^ p * b ^ (1 - p) *
        ∫ x in closedCube d r, |u x - v x| ^ p := by
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
  let μ : Measure (Vec d) := (volume : Measure (Vec d)).restrict (closedCube d r)
  let h : Vec d → ℝ := fun x => u x - v x
  have hh_meas : Measurable h := hu.sub hv
  have hh_int : Integrable h μ := hu_int.sub hv_int
  have hpos_int : Integrable (clipPos h) μ := clipPos_integrable hh_int
  have hneg_int : Integrable (clipNeg h) μ := clipNeg_integrable hh_int
  have hpos_eq_neg : ∫ x, clipPos h x ∂μ = ∫ x, clipNeg h x ∂μ := by
    have hsub : ∫ x, (clipPos h x - clipNeg h x) ∂μ = 0 := by
      simp_rw [clipPos_sub_clipNeg]
      change ∫ x in closedCube d r, (u x - v x) = 0
      rw [integral_sub hu_int hv_int, hmass, sub_self]
    rw [integral_sub hpos_int hneg_int] at hsub
    linarith
  have hH_nn : 0 ≤ ∫ x, clipPos h x ∂μ := integral_nonneg fun x => clipPos_nonneg h x
  have hI_nn : 0 ≤ ∫ x in closedCube d r, |u x - v x| ^ p :=
    setIntegral_nonneg (measurableSet_closedCube d r) fun _ _ => Real.rpow_nonneg (abs_nonneg _) p
  -- Case 1: `H = ∫ h⁺ = 0`, so `u = v` a.e. on `closedCube d r` and cost is `0`.
  by_cases hH0 : ∫ x, clipPos h x ∂μ = 0
  · have hpos_ae : clipPos h =ᵐ[μ] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun x => clipPos_nonneg h x) hpos_int).mp hH0
    have hneg_ae : clipNeg h =ᵐ[μ] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun x => clipNeg_nonneg h x) hneg_int).mp
        (hpos_eq_neg.symm.trans hH0)
    have huv_ae : u =ᵐ[μ] v := by
      filter_upwards [hpos_ae, hneg_ae] with x hx1 hx2
      have hdiff := clipPos_sub_clipNeg h x
      change clipPos h x - clipNeg h x = u x - v x at hdiff
      simp only [Pi.zero_apply] at hx1 hx2
      linarith
    have hdens : cubeDensity d r u = cubeDensity d r v := cubeDensity_congr_ae huv_ae
    rw [hdens]
    have : IsFiniteMeasure (cubeDensity d r v) :=
      cubeDensity_isFiniteMeasure (fun x hx => hb.le.trans (hv_ge x hx)) hv_int
    have hzero : transportCost p euclid (cubeDensity d r v) (cubeDensity d r v) = 0 := by
      refine le_antisymm ?_ (transportCost_nonneg p euclid_nonneg_pair _ _)
      let πdiag := Measure.map (fun x : Vec d => (x, x)) (cubeDensity d r v)
      have hdm : Measurable (fun x : Vec d => (x, x)) := measurable_id.prodMk measurable_id
      have h1 : Measure.map Prod.fst πdiag = cubeDensity d r v := by
        unfold πdiag; rw [Measure.map_map measurable_fst hdm]; exact Measure.map_id
      have h2 : Measure.map Prod.snd πdiag = cubeDensity d r v := by
        unfold πdiag; rw [Measure.map_map measurable_snd hdm]; exact Measure.map_id
      have hle := transportCost_le_of_coupling p euclid_nonneg_pair h1 h2
      have hcost_cont : Continuous (fun z : Vec d × Vec d => euclid z.1 z.2 ^ p) :=
        euclid_continuous_pair.rpow_const fun _ => Or.inr hp_pos.le
      rw [integral_map hdm.aemeasurable hcost_cont.aestronglyMeasurable] at hle
      have h0 : (fun x : Vec d => euclid x x ^ p) = fun _ => (0 : ℝ) := by
        funext x; simp [euclid, euclideanNorm, Real.zero_rpow hp_pos.ne']
      simpa [h0] using hle
    rw [hzero]
    exact mul_nonneg (mul_nonneg (mul_nonneg (cubeRepairConst_nonneg d p)
      (Real.rpow_nonneg hr.le p)) (Real.rpow_nonneg hb.le _)) hI_nn
  -- Case 2: `H = ∫ h⁺ > 0`, apply the clipping decomposition from `Clip.lean`.
  · have hH_pos : 0 < ∫ x, clipPos h x ∂μ := lt_of_le_of_ne hH_nn (Ne.symm hH0)
    let θ : ℝ := clipTheta μ h b
    let h0 : Vec d → ℝ := clipH0 μ h b
    have hθ_nn : 0 ≤ θ := clipTheta_nonneg hh_int hb hpos_eq_neg hH_pos
    have hθ_le1 : θ ≤ 1 := clipTheta_le_one hh_int hb hpos_eq_neg hH_pos
    have hh0_ge : ∀ x, -b / 2 ≤ h0 x := clipH0_ge_neg_half hh_int hb hpos_eq_neg hH_pos
    have hh0_abs : ∀ x, |h0 x| ≤ |h x| := clipH0_abs_le_abs_h hh_int hb hpos_eq_neg hH_pos
    have hh0_int_zero : ∫ x, h0 x ∂μ = 0 := clipH0_integral_zero hh_int hb hpos_eq_neg hH_pos
    have hpos_meas : Measurable (clipPos h) := hh_meas.max measurable_const
    have hneg_meas : Measurable (clipNeg h) := hh_meas.neg.max measurable_const
    have hell_meas : Measurable (clipEll h b) := hneg_meas.min measurable_const
    have hexcess_meas : Measurable (clipExcess h b) :=
      (hneg_meas.sub measurable_const).max measurable_const
    have hh0_meas : Measurable h0 := (measurable_const.mul hpos_meas).sub hell_meas
    have hh0_int : Integrable h0 μ :=
      (hpos_int.const_mul θ).sub (clipEll_integrable hh_int hb)
    have hexcess_int : Integrable (clipExcess h b) μ := clipExcess_integrable hh_int b
    let vh0 : Vec d → ℝ := fun x => v x + h0 x
    have hvh0_meas : Measurable vh0 := hv.add hh0_meas
    have hvh0_nn : ∀ x ∈ closedCube d r, 0 ≤ vh0 x := fun x hx => by
      dsimp only [vh0]; linarith [hv_ge x hx, hh0_ge x, hb]
    have hvh0_int : IntegrableOn vh0 (closedCube d r) := hv_int.add hh0_int
    have hvh0_mass : ∫ x in closedCube d r, vh0 x = ∫ x in closedCube d r, v x := by
      change ∫ x, (v x + h0 x) ∂μ = ∫ x, v x ∂μ
      rw [integral_add hv_int hh0_int, hh0_int_zero, add_zero]
    -- Step 2a: Move `u` to `v + h0` by keeping their common part `min u (v + h0)` on the diagonal.
    let w : Vec d → ℝ := fun x => min (u x) (vh0 x)
    let rem1 : Vec d → ℝ := fun x => (1 - θ) * clipPos h x
    let rem2 : Vec d → ℝ := clipExcess h b
    have hw_meas : Measurable w := hu.min hvh0_meas
    have hw_nn : ∀ x ∈ closedCube d r, 0 ≤ w x := fun x hx => le_min (hu_nn x hx) (hvh0_nn x hx)
    have hw_int : IntegrableOn w (closedCube d r) := by
      refine (hu_int.add hvh0_int).mono_nonneg hw_meas.aestronglyMeasurable ?_ ?_
      · filter_upwards [ae_restrict_mem (measurableSet_closedCube d r)] with x hx
        exact hw_nn x hx
      · filter_upwards [ae_restrict_mem (measurableSet_closedCube d r)] with x hx
        exact (min_le_left (u x) (vh0 x)).trans (le_add_of_nonneg_right (hvh0_nn x hx))
    have hrem1_nn : ∀ x, 0 ≤ rem1 x := fun x => mul_nonneg (sub_nonneg.mpr hθ_le1) (clipPos_nonneg h x)
    have hrem2_nn : ∀ x, 0 ≤ rem2 x := fun x => clipExcess_nonneg h b x
    have hu_split : ∀ x, u x = w x + rem1 x := by
      intro x
      dsimp only [w, vh0, h0, rem1, clipH0, θ]
      by_cases hx : 0 ≤ h x
      · have hneg0 : clipNeg h x = 0 := max_eq_right (by linarith)
        have hell0 : clipEll h b x = 0 := by
          unfold clipEll; rw [hneg0, min_eq_left (by linarith)]
        have hpos_eq : clipPos h x = u x - v x := max_eq_left hx
        have hle : v x + (clipTheta μ h b * clipPos h x - clipEll h b x) ≤ u x := by
          rw [hell0, sub_zero, hpos_eq]
          nlinarith [hθ_le1, show 0 ≤ u x - v x from hx]
        rw [min_eq_right hle, hell0, sub_zero, hpos_eq]; ring
      · push Not at hx
        change u x - v x < 0 at hx
        have hpos0 : clipPos h x = 0 := max_eq_right hx.le
        have hneg_eq : clipNeg h x = v x - u x := by
          unfold clipNeg; dsimp only [h]; rw [max_eq_left (by linarith)]; ring
        have hell_le : clipEll h b x ≤ v x - u x := by
          rw [← hneg_eq]; exact clipEll_le_neg h b x
        have hle : u x ≤ v x + (clipTheta μ h b * clipPos h x - clipEll h b x) := by
          rw [hpos0, mul_zero, zero_sub]; linarith
        rw [min_eq_left hle, hpos0, mul_zero, add_zero]
    have hvh0_split : ∀ x, vh0 x = w x + rem2 x := by
      intro x
      dsimp only [w, vh0, h0, rem2, clipH0, θ]
      by_cases hx : 0 ≤ h x
      · have hneg0 : clipNeg h x = 0 := max_eq_right (by linarith)
        have hell0 : clipEll h b x = 0 := by
          unfold clipEll; rw [hneg0, min_eq_left (by linarith)]
        have hex0 : clipExcess h b x = 0 := by
          rw [clipExcess_eq_sub, hneg0, hell0, sub_self]
        have hpos_eq : clipPos h x = u x - v x := max_eq_left hx
        have hle : v x + (clipTheta μ h b * clipPos h x - clipEll h b x) ≤ u x := by
          rw [hell0, sub_zero, hpos_eq]
          nlinarith [hθ_le1, show 0 ≤ u x - v x from hx]
        rw [min_eq_right hle, hex0, add_zero]
      · push Not at hx
        change u x - v x < 0 at hx
        have hpos0 : clipPos h x = 0 := max_eq_right hx.le
        have hneg_eq : clipNeg h x = v x - u x := by
          unfold clipNeg; dsimp only [h]; rw [max_eq_left (by linarith)]; ring
        have hell_le : clipEll h b x ≤ v x - u x := by
          rw [← hneg_eq]; exact clipEll_le_neg h b x
        have hle : u x ≤ v x + (clipTheta μ h b * clipPos h x - clipEll h b x) := by
          rw [hpos0, mul_zero, zero_sub]; linarith
        rw [min_eq_left hle, clipExcess_eq_sub, hneg_eq, hpos0, mul_zero, zero_sub]; ring
    have hrem1_int : IntegrableOn rem1 (closedCube d r) := hpos_int.const_mul (1 - θ)
    have hrem_mass : ∫ x in closedCube d r, rem1 x = ∫ x in closedCube d r, rem2 x := by
      change ∫ x, (1 - θ) * clipPos h x ∂μ = ∫ x, clipExcess h b x ∂μ
      rw [integral_const_mul, clipMass_eq hh_int hb hpos_eq_neg hH_pos]
    have : IsFiniteMeasure (cubeDensity d r w) := cubeDensity_isFiniteMeasure hw_nn hw_int
    have : IsFiniteMeasure (cubeDensity d r rem1) :=
      cubeDensity_isFiniteMeasure (fun x _ => hrem1_nn x) hrem1_int
    have : IsFiniteMeasure (cubeDensity d r rem2) :=
      cubeDensity_isFiniteMeasure (fun x _ => hrem2_nn x) hexcess_int
    have hrem_univ : cubeDensity d r rem1 Set.univ = cubeDensity d r rem2 Set.univ := by
      rw [cubeDensity_univ (fun x _ => hrem1_nn x) hrem1_int,
        cubeDensity_univ (fun x _ => hrem2_nn x) hexcess_int, hrem_mass]
    have hu_dens : cubeDensity d r u = cubeDensity d r w + cubeDensity d r rem1 := by
      rw [← cubeDensity_add hw_meas hw_nn (fun x _ => hrem1_nn x)]
      exact congrArg (cubeDensity d r) (funext hu_split)
    have hvh0_dens : cubeDensity d r vh0 = cubeDensity d r w + cubeDensity d r rem2 := by
      rw [← cubeDensity_add hw_meas hw_nn (fun x _ => hrem2_nn x)]
      exact congrArg (cubeDensity d r) (funext hvh0_split)
    have hclip_Lp : ∫ x in closedCube d r, rem2 x ≤
        (2 / b) ^ (p - 1) * ∫ x in closedCube d r, |u x - v x| ^ p :=
      clipExcess_integral_le_Lp hb hp hLp
    have hrem_diam : transportCost p euclid (cubeDensity d r rem1) (cubeDensity d r rem2) ≤
        (Real.sqrt d * r) ^ p * ∫ x in closedCube d r, rem2 x := by
      have hsub := transportCost_le_subplan (π := (0 : Measure (Vec d × Vec d)))
        (μ := cubeDensity d r rem1) (ν := cubeDensity d r rem2)
        (S := closedCube d r) (D := Real.sqrt d * r) (p := p) (dist := euclid)
        hrem_univ (by rw [Measure.fst_zero]; exact Measure.zero_le _)
        (by rw [Measure.snd_zero]; exact Measure.zero_le _)
        euclid_nonneg_pair hp_pos.le
        (euclid_continuous_pair.rpow_const fun _ => Or.inr hp_pos.le).measurable
        (measurableSet_closedCube d r) (cubeDensity_ae_mem d r rem1)
        (cubeDensity_ae_mem d r rem2)
        (fun x hx y hy => closedCube_diameter hr.le hx hy)
      have htot_real : ((cubeDensity d r rem1) Set.univ).toReal = ∫ x in closedCube d r, rem2 x := by
        rw [hrem_univ, cubeDensity_univ (fun x _ => hrem2_nn x) hexcess_int,
          ENNReal.toReal_ofReal (setIntegral_nonneg (measurableSet_closedCube d r) fun x _ => hrem2_nn x)]
      simpa [htot_real] using hsub
    have hstepA_cost : transportCost p euclid (cubeDensity d r u) (cubeDensity d r vh0) ≤
        (2 ^ (p - 1) * (Real.sqrt d) ^ p) * r ^ p * b ^ (1 - p) *
          ∫ x in closedCube d r, |u x - v x| ^ p := by
      have hkeep := transportCost_add_left_le (lam := cubeDensity d r w)
        (μ := cubeDensity d r rem1) (ν := cubeDensity d r rem2)
        (isCompact_closedCube d r) hp_pos (cubeDensity_ae_mem d r rem1)
        (cubeDensity_ae_mem d r rem2) hrem_univ
      rw [← hu_dens, ← hvh0_dens] at hkeep
      have h1 := (hkeep.trans hrem_diam).trans
        (mul_le_mul_of_nonneg_left hclip_Lp (Real.rpow_nonneg (mul_nonneg (Real.sqrt_nonneg d) hr.le) p))
      refine h1.trans_eq ?_
      rw [Real.mul_rpow (Real.sqrt_nonneg d) hr.le, Real.div_rpow (by norm_num) hb.le,
        div_eq_mul_inv, ← Real.rpow_neg hb.le, show -(p - 1) = 1 - p by ring]
      ring
    -- Step 2b: Move `v + h0` to `v` by keeping `v - b ≥ 0` on the diagonal and repairing `b + h0 → b`.
    let vb : Vec d → ℝ := fun x => v x - b
    let bh0 : Vec d → ℝ := fun x => b + h0 x
    have hvb_meas : Measurable vb := hv.sub measurable_const
    have hvb_nn : ∀ x ∈ closedCube d r, 0 ≤ vb x := fun x hx => sub_nonneg.mpr (hv_ge x hx)
    have hvb_int : IntegrableOn vb (closedCube d r) :=
      hv_int.sub (integrableOn_const (volume_closedCube_ne_top d r))
    have hbh0_meas : Measurable bh0 := measurable_const.add hh0_meas
    have hbh0_nn : ∀ x ∈ closedCube d r, 0 ≤ bh0 x := fun x _ => by
      dsimp only [bh0]; linarith [hh0_ge x, hb]
    have hbh0_int : IntegrableOn bh0 (closedCube d r) :=
      (integrableOn_const (volume_closedCube_ne_top d r)).add hh0_int
    have hbh0_mass : ∫ x in closedCube d r, bh0 x = b * r ^ d := by
      change ∫ x, (b + h0 x) ∂μ = b * r ^ d
      rw [integral_add (integrable_const b) hh0_int,
        hh0_int_zero, add_zero, integral_const, measureReal_def,
        show μ Set.univ = (volume : Measure (Vec d)) (closedCube d r) by simp [μ],
        volume_closedCube d hr.le, ENNReal.toReal_ofReal (pow_nonneg hr.le d), smul_eq_mul,
        mul_comm]
    have hbh0_Lp_int : IntegrableOn (fun x => |bh0 x - b| ^ p) (closedCube d r) := by
      have hmeas_bLp : Measurable (fun x => |bh0 x - b| ^ p) :=
        ((Real.continuous_rpow_const hp_pos.le).comp
          (continuous_abs.comp (continuous_id.sub continuous_const))).measurable.comp hbh0_meas
      refine hLp.mono_nonneg hmeas_bLp.aestronglyMeasurable
        (Eventually.of_forall fun _ => Real.rpow_nonneg (abs_nonneg _) p)
        (Eventually.of_forall fun x => ?_)
      have hsub : bh0 x - b = h0 x := by dsimp only [bh0]; ring
      rw [hsub]
      exact Real.rpow_le_rpow (abs_nonneg _) (hh0_abs x) hp_pos.le
    have hbh0_Lp_le : ∫ x in closedCube d r, |bh0 x - b| ^ p ≤
        ∫ x in closedCube d r, |u x - v x| ^ p := by
      refine integral_mono hbh0_Lp_int hLp fun x => ?_
      have hsub : bh0 x - b = h0 x := by dsimp only [bh0]; ring
      rw [hsub]
      exact Real.rpow_le_rpow (abs_nonneg _) (hh0_abs x) hp_pos.le
    have : IsFiniteMeasure (cubeDensity d r vb) := cubeDensity_isFiniteMeasure hvb_nn hvb_int
    have : IsFiniteMeasure (cubeDensity d r bh0) := cubeDensity_isFiniteMeasure hbh0_nn hbh0_int
    have : IsFiniteMeasure (cubeDensity d r (fun _ => b)) :=
      cubeDensity_isFiniteMeasure (fun _ _ => hb.le)
        (integrableOn_const (volume_closedCube_ne_top d r))
    have hbh0_univ : cubeDensity d r bh0 Set.univ = cubeDensity d r (fun _ => b) Set.univ := by
      rw [cubeDensity_univ hbh0_nn hbh0_int, hbh0_mass, cubeDensity_const_univ d hr.le hb.le]
    have hvh0_dens2 : cubeDensity d r vh0 = cubeDensity d r vb + cubeDensity d r bh0 := by
      rw [← cubeDensity_add hvb_meas hvb_nn hbh0_nn]
      refine congrArg (cubeDensity d r) (funext fun x => ?_)
      dsimp only [vh0, vb, bh0]; ring
    have hv_dens2 : cubeDensity d r v = cubeDensity d r vb + cubeDensity d r (fun _ => b) := by
      rw [← cubeDensity_add hvb_meas hvb_nn (fun _ _ => hb.le)]
      refine congrArg (cubeDensity d r) (funext fun x => ?_)
      dsimp only [vb]; ring
    have hstepB_keep := transportCost_add_left_le (lam := cubeDensity d r vb)
      (μ := cubeDensity d r bh0) (ν := cubeDensity d r (fun _ => b))
      (isCompact_closedCube d r) hp_pos (cubeDensity_ae_mem d r bh0)
      (cubeDensity_ae_mem d r (fun _ => b)) hbh0_univ
    rw [← hvh0_dens2, ← hv_dens2] at hstepB_keep
    have hstepB_const := cube_constant_reference_root_le d hr hb hp hbh0_meas hbh0_nn hbh0_int
      hbh0_Lp_int hbh0_mass
    -- Combine Step 2a and Step 2b via `root_transportCost_triangle`.
    have : IsFiniteMeasure (cubeDensity d r u) := cubeDensity_isFiniteMeasure hu_nn hu_int
    have : IsFiniteMeasure (cubeDensity d r vh0) := cubeDensity_isFiniteMeasure hvh0_nn hvh0_int
    have : IsFiniteMeasure (cubeDensity d r v) :=
      cubeDensity_isFiniteMeasure (fun x hx => hb.le.trans (hv_ge x hx)) hv_int
    have hu_univ : cubeDensity d r u Set.univ = cubeDensity d r vh0 Set.univ := by
      rw [cubeDensity_univ hu_nn hu_int, cubeDensity_univ hvh0_nn hvh0_int, hvh0_mass, hmass]
    have hvh0_univ : cubeDensity d r vh0 Set.univ = cubeDensity d r v Set.univ := by
      rw [cubeDensity_univ hvh0_nn hvh0_int,
        cubeDensity_univ (fun x hx => hb.le.trans (hv_ge x hx)) hv_int, hvh0_mass]
    let N : ℝ≥0 := ⟨(cubeDensity d r u).real Set.univ, ENNReal.toReal_nonneg⟩
    have htri := root_transportCost_triangle (K := closedCube d r) (p := p) (dist := euclid)
      (μ := cubeDensity d r u) (η := cubeDensity d r vh0) (ν := cubeDensity d r v) (N := N)
      (isCompact_closedCube d r) hp_pos euclid_continuous_pair euclid_nonneg_pair
      euclid_triangle_pair (cubeDensity_ae_mem d r u) (cubeDensity_ae_mem d r vh0)
      (cubeDensity_ae_mem d r v) hu_univ hvh0_univ le_rfl
    have hroot_eq : ∀ x : ℝ, root p x = x ^ p⁻¹ := fun x => by simp [root, max_eq_right hp]
    let I : ℝ := ∫ x in closedCube d r, |u x - v x| ^ p
    have hstepA_root :
        root p (transportCost p euclid (cubeDensity d r u) (cubeDensity d r vh0)) ≤
          (2 ^ (p - 1) * (Real.sqrt d) ^ p) ^ p⁻¹ * r * b ^ (p⁻¹ - 1) * I ^ p⁻¹ := by
      rw [hroot_eq]
      have hle := Real.rpow_le_rpow (transportCost_nonneg p euclid_nonneg_pair _ _)
        hstepA_cost (inv_nonneg.mpr hp_pos.le)
      refine hle.trans_eq ?_
      have hC_nn : 0 ≤ 2 ^ (p - 1) * (Real.sqrt d) ^ p :=
        mul_nonneg (Real.rpow_nonneg (by norm_num) _) (Real.rpow_nonneg (Real.sqrt_nonneg d) _)
      have hexp : (1 - p) * p⁻¹ = p⁻¹ - 1 := by field_simp [hp_pos.ne']
      rw [Real.mul_rpow (mul_nonneg (mul_nonneg hC_nn (Real.rpow_nonneg hr.le _))
          (Real.rpow_nonneg hb.le _)) hI_nn,
        Real.mul_rpow (mul_nonneg hC_nn (Real.rpow_nonneg hr.le _)) (Real.rpow_nonneg hb.le _),
        Real.mul_rpow hC_nn (Real.rpow_nonneg hr.le _),
        Real.rpow_rpow_inv hr.le hp_pos.ne', ← Real.rpow_mul hb.le, hexp]
    have hstepB_root :
        root p (transportCost p euclid (cubeDensity d r vh0) (cubeDensity d r v)) ≤
          (d : ℝ) * cubeStepFactor p * r * b ^ (p⁻¹ - 1) * I ^ p⁻¹ := by
      have h1 : root p (transportCost p euclid (cubeDensity d r vh0) (cubeDensity d r v)) ≤
          root p (transportCost p euclid (cubeDensity d r bh0) (cubeDensity d r (fun _ => b))) := by
        rw [hroot_eq, hroot_eq]
        exact Real.rpow_le_rpow (transportCost_nonneg p euclid_nonneg_pair _ _) hstepB_keep
          (inv_nonneg.mpr hp_pos.le)
      have h2 := h1.trans hstepB_const
      have hI_bh0_nn : 0 ≤ ∫ x in closedCube d r, |bh0 x - b| ^ p :=
        setIntegral_nonneg (measurableSet_closedCube d r) fun _ _ => Real.rpow_nonneg (abs_nonneg _) p
      have hcoeff_nn : 0 ≤ (d : ℝ) * cubeStepFactor p * r * b ^ (p⁻¹ - 1) :=
        mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg d) (cubeStepFactor_nonneg p)) hr.le)
          (Real.rpow_nonneg hb.le _)
      exact h2.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow hI_bh0_nn hbh0_Lp_le (inv_nonneg.mpr hp_pos.le)) hcoeff_nn)
    have hroot_tot :
        (transportCost p euclid (cubeDensity d r u) (cubeDensity d r v)) ^ p⁻¹ ≤
          ((2 ^ (p - 1) * (Real.sqrt d) ^ p) ^ p⁻¹ + (d : ℝ) * cubeStepFactor p) *
            r * b ^ (p⁻¹ - 1) * I ^ p⁻¹ := by
      rw [← hroot_eq]
      exact (htri.trans (add_le_add hstepA_root hstepB_root)).trans_eq (by ring)
    have hcost_nn : 0 ≤ transportCost p euclid (cubeDensity d r u) (cubeDensity d r v) :=
      transportCost_nonneg p euclid_nonneg_pair _ _
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hcost_nn _) hroot_tot hp_pos.le
    rw [Real.rpow_inv_rpow hcost_nn hp_pos.ne'] at hpow
    refine hpow.trans_eq ?_
    have hK_nn : 0 ≤ (2 ^ (p - 1) * (Real.sqrt d) ^ p) ^ p⁻¹ + (d : ℝ) * cubeStepFactor p :=
      add_nonneg (Real.rpow_nonneg (mul_nonneg (Real.rpow_nonneg (by norm_num) _)
        (Real.rpow_nonneg (Real.sqrt_nonneg d) _)) _)
        (mul_nonneg (Nat.cast_nonneg d) (cubeStepFactor_nonneg p))
    have hexp2 : (p⁻¹ - 1) * p = 1 - p := by field_simp [hp_pos.ne']
    rw [Real.mul_rpow (mul_nonneg (mul_nonneg hK_nn hr.le) (Real.rpow_nonneg hb.le _))
        (Real.rpow_nonneg hI_nn _),
      Real.mul_rpow (mul_nonneg hK_nn hr.le) (Real.rpow_nonneg hb.le _),
      Real.mul_rpow hK_nn hr.le, Real.rpow_inv_rpow hI_nn hp_pos.ne',
      ← Real.rpow_mul hb.le, hexp2]
    rfl

/-! ### Section 3: Translation to arbitrary half-open boxes `box c r` -/

lemma volume_restrict_closedCube_map_add {d : ℕ} (c : Vec d) (r : ℝ) :
    Measure.map (fun x : Vec d => c + x)
        ((volume : Measure (Vec d)).restrict (closedCube d r)) =
      (volume : Measure (Vec d)).restrict (box c r) := by
  rw [volume_restrict_box_eq_closedCubeAt c r]
  have hpre : (fun x : Vec d => c + x) ⁻¹' closedCubeAt c r = closedCube d r := by
    ext x
    simp only [Set.mem_preimage, closedCubeAt, closedCube, Set.mem_pi, Set.mem_univ,
      Set.mem_Icc, Pi.add_apply, forall_const]
    exact forall_congr' fun i => ⟨fun ⟨h1, h2⟩ => ⟨by linarith, by linarith⟩,
      fun ⟨h1, h2⟩ => ⟨by linarith, by linarith⟩⟩
  have hmp : MeasurePreserving (fun x : Vec d => c + x) volume volume :=
    measurePreserving_add_left volume c
  have hres := hmp.restrict_preimage (measurableSet_closedCubeAt c r)
  rw [hpre] at hres
  exact hres.map_eq

lemma boxDensity_eq_map_cubeDensity {d : ℕ} (c : Vec d) (r : ℝ) {u : Vec d → ℝ}
    (hu : Measurable u) :
    boxDensity c r u =
      Measure.map (fun x : Vec d => c + x) (cubeDensity d r (fun x => u (c + x))) := by
  have hadd : Measurable (fun x : Vec d => c + x) := measurable_const.add measurable_id
  ext s hs
  rw [Measure.map_apply hadd hs, boxDensity, cubeDensity,
    withDensity_apply _ hs, withDensity_apply _ (hadd hs)]
  have hmap := setLIntegral_map hs (ENNReal.measurable_ofReal.comp hu) hadd
    (μ := (volume : Measure (Vec d)).restrict (closedCube d r))
  rw [volume_restrict_closedCube_map_add c r] at hmap
  exact hmap

/-- Variable-reference density repair (the auxiliary estimates Eq. (1)) on ANY half-open cube
`box c r`. -/
theorem transportCost_box_repair {d : ℕ} {c : Vec d} {r b p : ℝ}
    (hr : 0 < r) (hb : 0 < b) (hp : 1 ≤ p)
    {u v : Vec d → ℝ} (hu : Measurable u) (hv : Measurable v)
    (hu_nn : ∀ x ∈ box c r, 0 ≤ u x)
    (hv_ge : ∀ x ∈ box c r, b ≤ v x)
    (hu_int : IntegrableOn u (box c r))
    (hv_int : IntegrableOn v (box c r))
    (hLp : IntegrableOn (fun x => |u x - v x| ^ p) (box c r))
    (hmass : ∫ x in box c r, u x = ∫ x in box c r, v x) :
    transportCost p euclid (boxDensity c r u) (boxDensity c r v) ≤
      cubeRepairConst d p * r ^ p * b ^ (1 - p) *
        ∫ x in box c r, |u x - v x| ^ p := by
  classical
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hmp : MeasurePreserving (fun x : Vec d => c + x)
      ((volume : Measure (Vec d)).restrict (closedCube d r))
      ((volume : Measure (Vec d)).restrict (box c r)) :=
    ⟨measurable_const.add measurable_id, volume_restrict_closedCube_map_add c r⟩
  have hemb : MeasurableEmbedding (fun x : Vec d => c + x) :=
    (MeasurableEquiv.addLeft c).measurableEmbedding
  -- Replace `u, v` on the null boundary of `closedCube d r` so pointwise bounds hold everywhere
  -- on `closedCube d r`.
  let u' : Vec d → ℝ := fun x => if c + x ∈ box c r then u (c + x) else b
  let v' : Vec d → ℝ := fun x => if c + x ∈ box c r then v (c + x) else b
  have hadd : Measurable (fun x : Vec d => c + x) := measurable_const.add measurable_id
  have hu'_meas : Measurable u' :=
    Measurable.ite (hadd (box_measurable c r)) (hu.comp hadd) measurable_const
  have hv'_meas : Measurable v' :=
    Measurable.ite (hadd (box_measurable c r)) (hv.comp hadd) measurable_const
  have hae_box : ∀ᵐ x ∂((volume : Measure (Vec d)).restrict (closedCube d r)),
      c + x ∈ box c r :=
    hmp.quasiMeasurePreserving.ae (ae_restrict_mem (box_measurable c r))
  have hu'_ae : u' =ᵐ[(volume : Measure (Vec d)).restrict (closedCube d r)]
      fun x => u (c + x) := by
    filter_upwards [hae_box] with x hx; simp [u', hx]
  have hv'_ae : v' =ᵐ[(volume : Measure (Vec d)).restrict (closedCube d r)]
      fun x => v (c + x) := by
    filter_upwards [hae_box] with x hx; simp [v', hx]
  have hu'_nn : ∀ x ∈ closedCube d r, 0 ≤ u' x := fun x _ => by
    dsimp only [u']; split_ifs with hx
    · exact hu_nn _ hx
    · exact hb.le
  have hv'_ge : ∀ x ∈ closedCube d r, b ≤ v' x := fun x _ => by
    dsimp only [v']; split_ifs with hx
    · exact hv_ge _ hx
    · exact le_rfl
  have hu'_int : IntegrableOn u' (closedCube d r) :=
    ((hmp.integrable_comp_emb hemb).mpr hu_int).congr hu'_ae.symm
  have hv'_int : IntegrableOn v' (closedCube d r) :=
    ((hmp.integrable_comp_emb hemb).mpr hv_int).congr hv'_ae.symm
  have hLp'_ae : (fun x => |u' x - v' x| ^ p) =ᵐ[(volume : Measure (Vec d)).restrict
      (closedCube d r)] fun x => |u (c + x) - v (c + x)| ^ p := by
    filter_upwards [hu'_ae, hv'_ae] with x hx1 hx2; rw [hx1, hx2]
  have hLp'_int : IntegrableOn (fun x => |u' x - v' x| ^ p) (closedCube d r) :=
    ((hmp.integrable_comp_emb hemb).mpr hLp).congr hLp'_ae.symm
  have hmass' : ∫ x in closedCube d r, u' x = ∫ x in closedCube d r, v' x := by
    rw [integral_congr_ae hu'_ae, integral_congr_ae hv'_ae,
      hmp.integral_comp hemb u, hmp.integral_comp hemb v, hmass]
  have hLp_eq : ∫ x in closedCube d r, |u' x - v' x| ^ p =
      ∫ x in box c r, |u x - v x| ^ p := by
    rw [integral_congr_ae hLp'_ae]
    exact hmp.integral_comp hemb fun x => |u x - v x| ^ p
  have hcost_eq : transportCost p euclid (boxDensity c r u) (boxDensity c r v) =
      transportCost p euclid (cubeDensity d r u') (cubeDensity d r v') := by
    rw [boxDensity_eq_map_cubeDensity c r hu, boxDensity_eq_map_cubeDensity c r hv,
      transportCost_translate_euclid p hp_pos.le c,
      cubeDensity_congr_ae hu'_ae.symm, cubeDensity_congr_ae hv'_ae.symm]
  rw [hcost_eq, ← hLp_eq]
  exact transportCost_cube_repair hr hb hp hu'_meas hv'_meas hu'_nn hv'_ge hu'_int hv'_int
    hLp'_int hmass'

/-- Constant-reference density repair (the auxiliary estimates §1) on ANY half-open cube `box c r`,
expressed directly in terms of `uniformCost p euclid (box c r) (boxDensity c r u)`. -/
theorem uniformCost_boxDensity_repair {d : ℕ} {c : Vec d} {r b p : ℝ}
    (hr : 0 < r) (hb : 0 < b) (hp : 1 ≤ p)
    {u : Vec d → ℝ} (hu : Measurable u)
    (hu_nn : ∀ x ∈ box c r, 0 ≤ u x)
    (hu_int : IntegrableOn u (box c r))
    (hLp : IntegrableOn (fun x => |u x - b| ^ p) (box c r))
    (hmass : ∫ x in box c r, u x = b * r ^ d) :
    uniformCost p euclid (box c r) (boxDensity c r u) ≤
      (d : ℝ) ^ p * 2 ^ (2 * p - 1) * r ^ p * b ^ (1 - p) *
        ∫ x in box c r, |u x - b| ^ p := by
  classical
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hbox_rest : (boxDensity c r u).restrict (box c r) = boxDensity c r u := by
    unfold boxDensity
    rw [restrict_withDensity (box_measurable c r), Measure.restrict_restrict_of_subset le_rfl]
  have hbox_mass : boxDensity c r u (box c r) = ENNReal.ofReal (b * r ^ d) := by
    unfold boxDensity
    rw [withDensity_apply _ (box_measurable c r), Measure.restrict_restrict_of_subset le_rfl]
    have hae : 0 ≤ᵐ[(volume : Measure (Vec d)).restrict (box c r)] u := by
      filter_upwards [ae_restrict_mem (box_measurable c r)] with x hx; exact hu_nn x hx
    rw [← ofReal_integral_eq_lintegral_ofReal hu_int hae, hmass]
  have htarget :
      (boxDensity c r u (box c r) / volume (box c r)) • volume.restrict (box c r) =
        boxDensity c r (fun _ => b) := by
    rw [hbox_mass, box_volume, ← ENNReal.ofReal_pow hr.le,
      ENNReal.ofReal_mul hb.le,
      ENNReal.mul_div_cancel_right (ENNReal.ofReal_pos.mpr (pow_pos hr d)).ne' ENNReal.ofReal_ne_top]
    unfold boxDensity
    rw [withDensity_const]
  have hmp : MeasurePreserving (fun x : Vec d => c + x)
      ((volume : Measure (Vec d)).restrict (closedCube d r))
      ((volume : Measure (Vec d)).restrict (box c r)) :=
    ⟨measurable_const.add measurable_id, volume_restrict_closedCube_map_add c r⟩
  have hemb : MeasurableEmbedding (fun x : Vec d => c + x) :=
    (MeasurableEquiv.addLeft c).measurableEmbedding
  have hadd : Measurable (fun x : Vec d => c + x) := measurable_const.add measurable_id
  let u' : Vec d → ℝ := fun x => if c + x ∈ box c r then u (c + x) else b
  have hu'_meas : Measurable u' :=
    Measurable.ite (hadd (box_measurable c r)) (hu.comp hadd) measurable_const
  have hae_box : ∀ᵐ x ∂((volume : Measure (Vec d)).restrict (closedCube d r)),
      c + x ∈ box c r :=
    hmp.quasiMeasurePreserving.ae (ae_restrict_mem (box_measurable c r))
  have hu'_ae : u' =ᵐ[(volume : Measure (Vec d)).restrict (closedCube d r)]
      fun x => u (c + x) := by
    filter_upwards [hae_box] with x hx; simp [u', hx]
  have hu'_nn : ∀ x ∈ closedCube d r, 0 ≤ u' x := fun x _ => by
    dsimp only [u']; split_ifs with hx
    · exact hu_nn _ hx
    · exact hb.le
  have hu'_int : IntegrableOn u' (closedCube d r) :=
    ((hmp.integrable_comp_emb hemb).mpr hu_int).congr hu'_ae.symm
  have hLp'_ae : (fun x => |u' x - b| ^ p) =ᵐ[(volume : Measure (Vec d)).restrict
      (closedCube d r)] fun x => |u (c + x) - b| ^ p := by
    filter_upwards [hu'_ae] with x hx; rw [hx]
  have hLp'_int : IntegrableOn (fun x => |u' x - b| ^ p) (closedCube d r) :=
    ((hmp.integrable_comp_emb hemb).mpr hLp).congr hLp'_ae.symm
  have hmass' : ∫ x in closedCube d r, u' x = b * r ^ d := by
    rw [integral_congr_ae hu'_ae, hmp.integral_comp hemb u, hmass]
  have hLp_eq : ∫ x in closedCube d r, |u' x - b| ^ p = ∫ x in box c r, |u x - b| ^ p := by
    rw [integral_congr_ae hLp'_ae]
    exact hmp.integral_comp hemb fun x => |u x - b| ^ p
  have huni_eq : uniformCost p euclid (box c r) (boxDensity c r u) =
      transportCost p euclid (cubeDensity d r u') (cubeDensity d r (fun _ => b)) := by
    unfold uniformCost
    rw [hbox_rest, htarget, boxDensity_eq_map_cubeDensity c r hu,
      boxDensity_eq_map_cubeDensity c r measurable_const,
      transportCost_translate_euclid p hp_pos.le c,
      cubeDensity_congr_ae hu'_ae.symm]
  rw [huni_eq, ← hLp_eq]
  exact transportCost_cube_constant_reference hr hb hp hu'_meas hu'_nn hu'_int hLp'_int hmass'

end

end SharpTorus
