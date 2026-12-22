module

public import Torus.MeanMerge
public import Torus.Price
public import Torus.Compat

@[expose] public section

/-! Scale induction with an additive cost allowance on the pieces. The
allowance can represent the coarse-cell cost and a boundary term. -/

namespace SharpTorus
open MeasureTheory Filter OMA.S_arxiv_2307_10325
open scoped ENNReal
noncomputable section

variable {d : ℕ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  {μ : Ω → Measure (Vec d)} {D U : Set (Vec d)} {v p r R M : ℝ} {x : Vec d}
  {dist : Vec d → Vec d → ℝ} {F : ℝ → ℝ} {b : Set (Vec d) → ℝ}

def AdditiveOnPieces (b : Set (Vec d) → ℝ) : Prop :=
  ∀ {ι : Type} [Fintype ι] {S : Set (Vec d)} {A : ι → Set (Vec d)},
    (∀ i, MeasurableSet (A i)) → (Pairwise fun i j ↦ Disjoint (A i) (A j)) →
    S = ⋃ i, A i → volume S ≠ ∞ → ∑ i, b (A i) = b S

def CostStep (d : ℕ) (p v M : ℝ) (F : ℝ → ℝ) : Prop :=
  ∀ r : ℝ, M ≤ r → (2:ℝ)^d * F r + (Real.sqrt d * (2*r)) ^ p *
    (2 * Real.sqrt (v * (2:ℝ)^d * (2*r)^d) * r) ≤ F (2*r)

theorem PartitionLaw.double (h : PartitionLaw P μ D v) (hp : 0 < p) (hv : 0 ≤ v) (hr : 0 < r)
    (hn : ∀ a b, 0 ≤ dist a b) (he : ∀ a b, dist a b ≤ euclideanNorm (a-b))
    (hc : Continuous (fun z : Vec d × Vec d ↦ dist z.1 z.2)) (hu : IsOpen U)
    (hb : AdditiveOnPieces b) (hF : 0 ≤ F r) (ht : CostStep d p v M F) (hr' : M ≤ r)
    (hs : U ∩ box x (2*r) ⊆ D) (hw : volume (U ∩ box x (2*r)) ≠ 0)
    (ih : ∀ y, U ∩ box y r ⊆ D → volume (U ∩ box y r) ≠ 0 →
      expectedCost P μ p dist (U ∩ box y r) ≤ b (U ∩ box y r) + F r) :
    expectedCost P μ p dist (U ∩ box x (2*r)) ≤ b (U ∩ box x (2*r)) + F (2*r) := by
  obtain ⟨ι,fi,a,hcard,h0,hd,hcover⟩ := bisect_open_box hu x hr
  let S := U ∩ box x (2*r)
  let A (i : ι) := U ∩ box (a i) r
  have ha (i : ι) : MeasurableSet (A i) := hu.measurableSet.inter (box_measurable _ _)
  have hc' : S = ⋃ i, A i := hcover
  have hav (i : ι) : volume (A i) ≤ ENNReal.ofReal (r ^ d) := by
    refine (measure_mono (Set.inter_subset_right (s := U) (t := box (a i) r))).trans_eq ?_
    rw [box_volume, ENNReal.ofReal_pow hr.le]
  have hsub : S ⊆ box x (2*r) := Set.inter_subset_right
  have hfin := box_volume_finite x (2*r)
  have hvol : volume.real S ≤ (2*r)^d :=
    (measureReal_mono hsub hfin).trans_eq (box_real_volume _ (by positivity))
  have hcard' : (Fintype.card ι : ℝ) ≤ (2 : ℝ)^d := by exact_mod_cast hcard
  refine (h.merge hp hr hn he hc (hu.measurableSet.inter (box_measurable _ _)) hs hw
    hsub ha hd hc' h0 hav).trans ?_
  refine le_trans ?_ (add_le_add_right (ht r hr') (b S))
  rw [← add_assoc]
  apply add_le_add
  · have hs' (i : ι) : A i ⊆ S := by rw [hc']; exact Set.subset_iUnion _ _
    have hi (i : ι) := ih (a i) ((hs' i).trans hs) (h0 i)
    refine (Finset.sum_le_sum fun i _ ↦ hi i).trans ?_
    rw [Finset.sum_add_distrib, hb ha hd hc' (measure_ne_top_of_subset hsub hfin),
      Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hcard' hF)
  · gcongr

theorem PartitionLaw.scales (h : PartitionLaw P μ D v) (hp : 0 < p) (hv : 0 ≤ v)
    (hn : ∀ a b, 0 ≤ dist a b) (he : ∀ a b, dist a b ≤ euclideanNorm (a-b))
    (hc : Continuous (fun z : Vec d × Vec d ↦ dist z.1 z.2)) (hu : IsOpen U)
    (hb : AdditiveOnPieces b) (hM : 0 < M) (hF : ∀ r, M ≤ r → 0 ≤ F r)
    (ht : CostStep d p v M F)
    (hbase : ∀ r, M ≤ r → r ≤ 2*M → ∀ y, U ∩ box y r ⊆ D → volume (U ∩ box y r) ≠ 0 →
      expectedCost P μ p dist (U ∩ box y r) ≤ b (U ∩ box y r) + F r)
    (hR : M ≤ R) (hs : U ∩ box x R ⊆ D) (hw : volume (U ∩ box x R) ≠ 0) :
    expectedCost P μ p dist (U ∩ box x R) ≤ b (U ∩ box x R) + F R := by
  obtain ⟨n,hn'⟩ := exists_nat_gt (R/M)
  have hbound : R ≤ (n + 2 : ℝ) * M := by linarith [(div_lt_iff₀ hM).mp hn']
  clear hn'
  induction n generalizing R x with
  | zero =>
    simp only [Nat.cast_zero, zero_add] at hbound
    exact hbase _ hR hbound _ hs hw
  | succ n ih =>
    by_cases hsmall : R ≤ 2*M
    · exact hbase _ hR hsmall _ hs hw
    obtain ⟨r,rfl⟩ : ∃ r : ℝ, R = 2*r := ⟨R/2, by ring⟩
    have hr : M ≤ r := by linarith
    have hbr : r ≤ (n + 2 : ℝ) * M := by
      rw [Nat.cast_succ] at hbound
      nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hM.le]
    exact h.double hp hv (hM.trans_le hr) hn he hc hu hb (hF r hr) ht hr hs hw
      (fun _ hs' hw' ↦ ih hr hs' hw' hbr)

end
end SharpTorus
