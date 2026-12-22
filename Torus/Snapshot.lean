module

public import Torus.Tubes
public import Torus.Caught
public import Torus.Compat

@[expose] public section

/-! Finite covers of all the sampled trajectories. The radius is doubled
while the centers stay fixed. -/

namespace SharpTorus
open MeasureTheory OMA.S_arxiv_2307_10325 Filter
open scoped ENNReal
noncomputable section

variable {d n i : ℕ} {S : Set (Vec d)} {φ : Vec d → Vec d} {dist : Vec d → Vec d → ℝ}
  {α r H : ℝ} {X : ℕ → ℝ → Vec d}

def snapshots (X : ℕ → ℝ → Vec d) (n : ℕ) (H δ : ℝ)
    (j : Fin n × Fin (⌊H / δ⌋₊ + 1)) := X j.1 (j.2 * δ)

def Tubes.forest (U : Tubes S φ dist) (X : ℕ → ℝ → Vec d) (n : ℕ) (H δ u : ℝ) :=
  ⋃ j, U.region (snapshots X n H δ j) u

theorem Tubes.measurable_forest (U : Tubes S φ dist) {δ u : ℝ} :
    MeasurableSet (U.forest X n H δ u) :=
  MeasurableSet.iUnion fun _ ↦ U.meas _ _

theorem Tubes.forest_count (U : Tubes S φ dist) {δ : ℝ} (hr : 0 < r)
    (h : (n : ℝ) * ((⌊H / δ⌋₊ : ℝ) + 1) * (4*r)^d ≤ (volume S).toReal / 8) :
    volume.restrict S (U.forest X n H δ (2*r)) ≤ ENNReal.ofReal ((volume S).toReal / 8) := by
  refine (measure_iUnion_fintype_le _ _).trans ?_
  refine (Finset.sum_le_sum fun i _ ↦ U.count (snapshots X n H δ i) _ hr).trans ?_
  refine le_trans ?_ (ENNReal.ofReal_le_ofReal h)
  rw [ENNReal.ofReal_mul (show 0 ≤ (n : ℝ) * ((⌊H / δ⌋₊ : ℝ) + 1) by positivity),
    ENNReal.ofReal_mul (Nat.cast_nonneg n), ENNReal.ofReal_add (Nat.cast_nonneg _) zero_le_one]
  simp [nsmul_eq_mul]

theorem Tubes.forest_enlarge (U : Tubes S φ dist) {δ : ℝ} (x y : Vec d)
    (hx : x ∈ S) (hy : y ∈ S) (hu : x ∈ U.forest X n H δ r) (hd : dist x y < r) :
    y ∈ U.forest X n H δ (2*r) := by
  obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hu
  exact Set.mem_iUnion.mpr ⟨j, U.enlarge _ _ _ _ hx hy hj hd⟩

theorem Tubes.caught_le (U : Tubes S φ dist) (hS : MeasurableSet S) (hφ : Measurable φ)
    (hr : 0 < r) (ha : 0 < α) (hi : i < n) (hm : Measurable (X i))
    {I : Set ℝ} (hI : Set.Icc (0 : ℝ) H ⊆ I) :
    caught (φ ⁻¹' S) r α H (X i) ≤
      ((volume.restrict I).map (φ ∘ X i)).restrict S (U.forest X n H (α*r^2) r) := by
  let δ := α * r ^ 2
  have hδ : 0 < δ := by unfold δ; positivity
  let A := U.forest X n H δ r
  have hA : MeasurableSet A := U.measurable_forest
  have hF : Measurable ((A ∩ S).indicator (1 : Vec d → ℝ≥0∞)) :=
    measurable_const.indicator (hA.inter hS)
  rw [Measure.restrict_apply hA, ← lintegral_indicator_one (hA.inter hS),
    lintegral_map hF (hφ.comp hm)]
  refine le_trans ?_ (lintegral_mono' (Measure.restrict_mono hI le_rfl) (fun _ ↦ le_rfl))
  refine lintegral_mono_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  dsimp only [Function.comp_apply]
  by_cases hh : (X i t, X i (tick δ t)) ∈ inRange (φ ⁻¹' S) r
  · have hj : ⌊t / δ⌋₊ < ⌊H / δ⌋₊ + 1 :=
      Nat.lt_succ_of_le (Nat.floor_mono (div_le_div_of_nonneg_right ht.2 hδ.le))
    have hmem : φ (X i t) ∈ A ∩ S := ⟨Set.mem_iUnion.mpr
      ⟨(⟨i,hi⟩,⟨⌊t/δ⌋₊,hj⟩), U.cover _ _ _ hh.2⟩, hh.1⟩
    rw [Set.indicator_of_mem hh, Set.indicator_of_mem hmem]
    exact le_rfl
  · rw [Set.indicator_of_notMem hh]
    exact bot_le

end
end SharpTorus
