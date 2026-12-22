module

public import Torus.MeshApprox
public import Torus.Expected
public import Torus.MeanMerge
public import Torus.Compat

@[expose] public section

/-!
# Expected mesh approximation for locally finite random inputs

Routes ranked before formalizing the expectation statement:

1. **Pointwise restriction to the box + deterministic approximation + dominated
   integration (adopted).**  From `∫⁻ μ ω (box c R) = volume (box c R) < ∞`
   we get `μ ω (box c R) < ∞` almost everywhere.  On that full-measure set,
   restrict `μ ω` to the box, apply `uniformCost_meshCost_approx` to the
   restricted finite measure, and integrate the resulting pointwise bound.
   Integrability of `uniformCost` follows from `integrable_uniformCost_of_mass`;
   integrability of the mesh cost follows from its linear growth bound.
2. **Random truncation of the measures.**  Replace `μ ω` by a finite truncation
   outside the box before applying the deterministic theorem.  This gives the
   same bound but requires an additional measurable truncation layer.
3. **Work directly with `lintegral` and real nonnegative parts.**  Equivalent
   bookkeeping, but still needs the same a.e. finiteness and integrability
   lemmas; it does not shorten the proof.
-/

namespace SharpTorus
open MeasureTheory Filter Topology OMA.S_arxiv_2307_10325
open scoped ENNReal NNReal Topology
noncomputable section

variable {d : ℕ} {ι : Type} [Fintype ι]

lemma cellMass_sum_of_ne_top {μ : Measure (Vec d)}
    {A : ι → Set (Vec d)} {S : Set (Vec d)}
    (hA : ∀ i, MeasurableSet (A i))
    (hdisj : Pairwise fun i j => Disjoint (A i) (A j))
    (hcover : S = ⋃ i, A i) (hfin : μ S ≠ ∞) :
    ∑ i, cellMass μ A i = (μ S).toReal := by
  have hAS : ∀ i, A i ⊆ S := fun i => by
    rw [hcover]
    exact Set.subset_iUnion A i
  have hsum : μ.real S = ∑ i, μ.real (A i) := by
    rw [hcover]
    exact measureReal_iUnion_fintype hdisj hA
      (fun i => measure_ne_top_of_subset (hAS i) hfin)
  simpa [cellMass, measureReal_def] using hsum.symm

lemma uniformCost_restrict_self (p : ℝ) (S : Set (Vec d))
    (ρ : Measure (Vec d)) :
    uniformCost p euclid S (ρ.restrict S) = uniformCost p euclid S ρ := by
  unfold uniformCost
  have hrest : (ρ.restrict S).restrict S = ρ.restrict S := by
    rw [Measure.restrict_restrict_of_subset (μ := ρ) (s := S) (t := S) le_rfl]
  have hmeas : (ρ.restrict S) S = ρ S := by
    simp
  rw [hrest, hmeas]

omit [Fintype ι] in
lemma cellMass_restrict_of_subset {μ : Measure (Vec d)}
    {A : ι → Set (Vec d)} {S : Set (Vec d)}
    (hA : ∀ i, MeasurableSet (A i)) (hAS : ∀ i, A i ⊆ S) :
    cellMass (μ.restrict S) A = cellMass μ A := by
  funext i
  dsimp [cellMass]
  rw [Measure.restrict_apply (hA i), Set.inter_eq_left.mpr (hAS i)]

lemma uniformCost_meshCost_approx_of_mass_ne_top
    {c : Vec d} {R δ p : ℝ} {A : ι → Set (Vec d)} {u : ι → Vec d}
    {μ : Measure (Vec d)}
    (hR : 0 < R) (hδ : 0 ≤ δ) (hp : 0 < p) (hp1 : p ≤ 1)
    (hA : ∀ i, MeasurableSet (A i))
    (hdisj : Pairwise fun i j => Disjoint (A i) (A j))
    (hcover : box c R = ⋃ i, A i)
    (hu : Function.Injective u)
    (huK : ∀ i, u i ∈ closedBox c R)
    (hrep : ∀ i, ∀ x ∈ A i, euclid x (u i) ≤ δ)
    (hμS : μ (box c R) ≠ ∞) :
    |uniformCost p euclid (box c R) μ -
      meshCost p u (cellVolumes A (box c R)) (cellMass μ A)|
      ≤ 2 * δ ^ p * (μ (box c R)).toReal := by
  let S : Set (Vec d) := box c R
  have hSmeas : MeasurableSet S := box_measurable c R
  have hAS : ∀ i, A i ⊆ S := fun i => by
    rw [show S = ⋃ i, A i by simpa [S] using hcover]
    exact Set.subset_iUnion A i
  let _ : IsFiniteMeasure (μ.restrict S) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hμS.lt_top⟩
  have h := uniformCost_meshCost_approx (μ := μ.restrict S)
    hR hδ hp hp1 hA hdisj hcover hu huK hrep
  have huni : uniformCost p euclid (box c R) (μ.restrict S) =
      uniformCost p euclid (box c R) μ := by
    simpa [S] using uniformCost_restrict_self p S μ
  have hcell : cellMass (μ.restrict S) A = cellMass μ A := by
    simpa [S] using cellMass_restrict_of_subset (μ := μ) hA hAS
  have htot : ((μ.restrict S) (box c R)).toReal = (μ (box c R)).toReal := by
    congr 1
    simp [S]
  rw [huni, hcell, htot] at h
  exact h

lemma integrable_meshCost_cellMass {c : Vec d} {R p : ℝ}
    {A : ι → Set (Vec d)} {u : ι → Vec d}
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : Ω → Measure (Vec d)}
    (hR : 0 < R)
    (hA : ∀ i, MeasurableSet (A i))
    (hdisj : Pairwise fun i j => Disjoint (A i) (A j))
    (hcover : box c R = ⋃ i, A i)
    (hμ : AEMeasurable μ P)
    (hmean : (∫⁻ ω, μ ω (box c R) ∂P) = volume (box c R)) :
    Integrable (fun ω => meshCost p u (cellVolumes A (box c R))
      (cellMass (μ ω) A)) P := by
  let S : Set (Vec d) := box c R
  let q : ι → ℝ := cellVolumes A S
  have hSmeas : MeasurableSet S := box_measurable c R
  have hvoltop : volume S ≠ ∞ := by simpa [S] using box_volume_finite c R
  have hvolreal : volume.real S = R ^ d := by
    simpa [S] using box_real_volume c hR.le
  have hvolpos : 0 < volume.real S := by
    rw [hvolreal]
    exact pow_pos hR d
  have hcoverS : S = ⋃ i, A i := by simpa [S] using hcover
  have hq_nonneg : ∀ j : ι, 0 ≤ q j := by
    intro j
    dsimp [q]
    exact cellVolumes_nonneg A measureReal_nonneg j
  have hqsum : ∑ j : ι, q j = 1 := by
    dsimp [q]
    exact cellVolumes_sum hA hdisj hcoverS (ne_of_gt hvolpos) hvoltop
  have hmeas_mass : AEMeasurable (fun ω => μ ω S) P := by
    exact (Measure.measurable_coe hSmeas).comp_aemeasurable hμ
  have hlin_ne : (∫⁻ ω, μ ω S ∂P) ≠ ∞ := by
    have h : (∫⁻ ω, μ ω S ∂P) = volume S := by simpa [S] using hmean
    rw [h]
    simpa [S] using box_volume_finite c R
  have hae_fin : ∀ᵐ ω ∂P, μ ω S ≠ ∞ := by
    filter_upwards [ae_lt_top' hmeas_mass hlin_ne] with ω hω
    exact hω.ne
  have hmass_int : Integrable (fun ω => (μ ω S).toReal) P :=
    integrable_toReal_of_lintegral_ne_top hmeas_mass hlin_ne
  have hcell_ae : AEMeasurable (fun ω => cellMass (μ ω) A) P := by
    refine AEMeasurable.of_eval ?_
    intro i
    have hcoord : AEMeasurable (fun ω => μ ω (A i)) P :=
      (Measure.measurable_coe (hA i)).comp_aemeasurable hμ
    exact hcoord.ennreal_toReal
  have hcost_ae : AEMeasurable
      (fun ω => meshCost p u q (cellMass (μ ω) A)) P := by
    have hcont : Continuous (fun x : ι → ℝ => meshCost p u q x) :=
      continuous_meshCost p u hq_nonneg hqsum
    exact hcont.measurable.comp_aemeasurable hcell_ae
  have hbound_ae : ∀ᵐ ω ∂P,
      ‖meshCost p u q (cellMass (μ ω) A)‖ ≤
        meshBound u p * (1 + (μ ω S).toReal) := by
    filter_upwards [hae_fin] with ω hfin
    rw [Real.norm_eq_abs, abs_of_nonneg (meshCost_nonneg p u q (cellMass (μ ω) A))]
    have hsum_abs : ∑ i : ι, |cellMass (μ ω) A i| = (μ ω S).toReal := by
      rw [← cellMass_sum_of_ne_top (μ := μ ω) (S := S) hA hdisj hcoverS hfin]
      exact Finset.sum_congr rfl fun i _ =>
        abs_of_nonneg (cellMass_nonneg (μ ω) A i)
    calc
      meshCost p u q (cellMass (μ ω) A)
          ≤ meshBound u p * (1 + ∑ i : ι, |cellMass (μ ω) A i|) :=
            meshCost_linear_le p u hq_nonneg hqsum (cellMass (μ ω) A)
      _ = meshBound u p * (1 + (μ ω S).toReal) := by rw [hsum_abs]
  have hb_int : Integrable
      (fun ω => meshBound u p * (1 + (μ ω S).toReal)) P := by
    have h1 : Integrable (fun ω => (1 : ℝ) + (μ ω S).toReal) P :=
      (integrable_const (1 : ℝ)).add hmass_int
    exact h1.const_mul (meshBound u p)
  have hint : Integrable (fun ω => meshCost p u q (cellMass (μ ω) A)) P :=
    hb_int.mono' hcost_ae.aestronglyMeasurable hbound_ae
  simpa [q, S] using hint


theorem expectedCost_meshCost_approx
    {c : Vec d} {R δ p : ℝ} {A : ι → Set (Vec d)} {u : ι → Vec d}
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : Ω → Measure (Vec d)}
    (hR : 0 < R) (hδ : 0 ≤ δ) (hp : 0 < p) (hp1 : p ≤ 1)
    (hA : ∀ i, MeasurableSet (A i))
    (hdisj : Pairwise fun i j => Disjoint (A i) (A j))
    (hcover : box c R = ⋃ i, A i)
    (hu : Function.Injective u)
    (huK : ∀ i, u i ∈ closedBox c R)
    (hrep : ∀ i, ∀ x ∈ A i, euclid x (u i) ≤ δ)
    (hμ : AEMeasurable μ P)
    (hmean : (∫⁻ ω, μ ω (box c R) ∂P) = volume (box c R)) :
    |expectedCost P μ p euclid (box c R) -
      ∫ ω, meshCost p u (cellVolumes A (box c R)) (cellMass (μ ω) A) ∂P|
      ≤ 2 * δ ^ p * R ^ d := by
  let S : Set (Vec d) := box c R
  let q : ι → ℝ := cellVolumes A S
  have hSmeas : MeasurableSet S := box_measurable c R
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
  have hcoverS : S = ⋃ i, A i := by simpa [S] using hcover
  have hAS : ∀ i, A i ⊆ S := fun i => by
    rw [hcoverS]
    exact Set.subset_iUnion A i
  have hq_nonneg : ∀ j : ι, 0 ≤ q j := by
    intro j
    dsimp [q]
    exact cellVolumes_nonneg A measureReal_nonneg j
  have hqsum : ∑ j : ι, q j = 1 := by
    dsimp [q]
    exact cellVolumes_sum hA hdisj hcoverS (ne_of_gt hvolpos) hvoltop
  have hmeas_mass : AEMeasurable (fun ω => μ ω S) P :=
    (Measure.measurable_coe hSmeas).comp_aemeasurable hμ
  have hlin_ne : (∫⁻ ω, μ ω S ∂P) ≠ ∞ := by
    have h : (∫⁻ ω, μ ω S ∂P) = volume S := by simpa [S] using hmean
    rw [h]
    simpa [S] using box_volume_finite c R
  have hae_fin : ∀ᵐ ω ∂P, μ ω S ≠ ∞ := by
    filter_upwards [ae_lt_top' hmeas_mass hlin_ne] with ω hω
    exact hω.ne
  have hmass_int : Integrable (fun ω => (μ ω S).toReal) P :=
    integrable_toReal_of_lintegral_ne_top hmeas_mass hlin_ne
  have hae_fin_box : ∀ᵐ ω ∂P, μ ω (box c R) ≠ ∞ := by
    simpa [S] using hae_fin
  have hmass_int_box : Integrable (fun ω => (μ ω (box c R)).toReal) P := by
    simpa [S] using hmass_int
  have hKcompact : IsCompact (closedBox c R) := isCompact_closedBox c R
  have hsub : box c R ⊆ closedBox c R := box_subset_closedBox c R
  have hint_unif : Integrable
      (fun ω => uniformCost p euclid (box c R) (μ ω)) P :=
    integrable_uniformCost_of_mass (K := closedBox c R) (S := box c R)
      (dist := euclid) hKcompact hSmeas hsub
      (by simpa [S] using hvol0) hp euclid_continuous euclid_nonneg hμ
      hae_fin_box hmass_int_box
  have hint_mesh : Integrable
      (fun ω => meshCost p u (cellVolumes A (box c R))
        (cellMass (μ ω) A)) P :=
    integrable_meshCost_cellMass hR hA hdisj hcover hμ hmean
  have hae_point : ∀ᵐ ω ∂P,
      |uniformCost p euclid (box c R) (μ ω) -
        meshCost p u (cellVolumes A (box c R)) (cellMass (μ ω) A)|
        ≤ 2 * δ ^ p * (μ ω (box c R)).toReal := by
    filter_upwards [hae_fin_box] with ω hfin
    exact uniformCost_meshCost_approx_of_mass_ne_top (μ := μ ω)
      hR hδ hp hp1 hA hdisj hcover hu huK hrep hfin
  have hint_diff : Integrable
      (fun ω => uniformCost p euclid (box c R) (μ ω) -
        meshCost p u (cellVolumes A (box c R)) (cellMass (μ ω) A)) P :=
    hint_unif.sub hint_mesh
  have hint_abs : Integrable
      (fun ω => |uniformCost p euclid (box c R) (μ ω) -
        meshCost p u (cellVolumes A (box c R)) (cellMass (μ ω) A)|) P :=
    hint_diff.abs
  have hint_err : Integrable
      (fun ω => 2 * δ ^ p * (μ ω (box c R)).toReal) P :=
    hmass_int_box.const_mul (2 * δ ^ p)
  have hpoint_int :
      ∫ ω, |uniformCost p euclid (box c R) (μ ω) -
        meshCost p u (cellVolumes A (box c R)) (cellMass (μ ω) A)| ∂P
        ≤ ∫ ω, 2 * δ ^ p * (μ ω (box c R)).toReal ∂P :=
    integral_mono_ae hint_abs hint_err hae_point
  have hmeas_box : AEMeasurable (fun ω => μ ω (box c R)) P := by
    simpa [S] using hmeas_mass
  have hlin_box : (∫⁻ ω, μ ω (box c R) ∂P) ≠ ∞ := by
    rw [hmean]
    exact box_volume_finite c R
  have hmass_eq : ∫ ω, (μ ω (box c R)).toReal ∂P = R ^ d := by
    rw [integral_toReal hmeas_box (ae_lt_top' hmeas_box hlin_box)]
    rw [hmean]
    simpa [measureReal_def] using box_real_volume c hR.le
  have hbound_int :
      ∫ ω, 2 * δ ^ p * (μ ω (box c R)).toReal ∂P = 2 * δ ^ p * R ^ d := by
    rw [integral_const_mul, hmass_eq]
  have h_abs_int :
      |expectedCost P μ p euclid (box c R) -
        ∫ ω, meshCost p u (cellVolumes A (box c R))
          (cellMass (μ ω) A) ∂P|
        ≤ ∫ ω, |uniformCost p euclid (box c R) (μ ω) -
          meshCost p u (cellVolumes A (box c R))
            (cellMass (μ ω) A)| ∂P := by
    unfold expectedCost
    have hsub_int :
        ∫ ω, (uniformCost p euclid (box c R) (μ ω) -
          meshCost p u (cellVolumes A (box c R))
            (cellMass (μ ω) A)) ∂P =
          (∫ ω, uniformCost p euclid (box c R) (μ ω) ∂P) -
            ∫ ω, meshCost p u (cellVolumes A (box c R))
              (cellMass (μ ω) A) ∂P :=
      integral_sub hint_unif hint_mesh
    rw [← hsub_int]
    exact abs_integral_le_integral_abs
  calc
    |expectedCost P μ p euclid (box c R) -
        ∫ ω, meshCost p u (cellVolumes A (box c R))
          (cellMass (μ ω) A) ∂P|
        ≤ ∫ ω, |uniformCost p euclid (box c R) (μ ω) -
          meshCost p u (cellVolumes A (box c R))
            (cellMass (μ ω) A)| ∂P := h_abs_int
    _ ≤ ∫ ω, 2 * δ ^ p * (μ ω (box c R)).toReal ∂P := hpoint_int
    _ = 2 * δ ^ p * R ^ d := hbound_int

end
end SharpTorus
