module

public import Torus.Snapshot
public import Torus.GridSize
public import Torus.Compat

@[expose] public section

/-! The grid captures a quarter of expected mass even for the finite horizon
inside the ball. Centers may depend on the entire sample. -/

namespace SharpTorus
open MeasureTheory Filter OMA.S_arxiv_2307_10325
open scoped ENNReal
noncomputable section

variable {d n : ℕ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  {W : Motion d Ω} {Y : ℕ → Ω → Vec d} {μ : Measure (Vec d)}
  {A : Set (Vec d)} {r α H V T : ℝ}

def tracks (W : Motion d Ω) (Y : ℕ → Ω → Vec d) (ω : Ω) (i : ℕ) := path W Y i ω

theorem tracks_measurable (hS : BrownianSample P W Y μ) :
    ∀ᵐ ω ∂P, ∀ i, Measurable (tracks W Y ω i) := by
  filter_upwards [ae_all_iff.mpr (path_version_eq hS)] with ω hw
  intro i
  rw [tracks, ← hw i]
  exact (measurable_path_dyadicVersion hS i).comp (measurable_id.prodMk measurable_const)

theorem expected_capture (hS : BrownianSample P W Y μ) (i : ℕ)
    (hr : 0 < r) (ha : 0 < α) (hA : MeasurableSet A) (hv : 0 ≤ V)
    (hh : ENNReal.ofReal (V/2) ≤ ∫⁻ t in Set.Icc (0 : ℝ) H, ∫⁻ ω,
      A.indicator (1 : Vec d → ℝ≥0∞) (path W Y i ω t) ∂P)
    (hl : (d : ℝ) * α * H ≤ V / 4) :
    ENNReal.ofReal (V/4) ≤ ∫⁻ ω, caught A r α H (path W Y i ω) ∂P := by
  apply ENNReal.le_of_add_le_add_right (ENNReal.ofReal_ne_top (r := V/4))
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), show V/4 + V/4 = V/2 by ring]
  exact hh.trans ((caught_loss hS i hr ha hA H).trans
    (add_le_add le_rfl (ENNReal.ofReal_le_ofReal hl)))

def ballCatch (W : Motion d Ω) (Y : ℕ → Ω → Vec d) (n : ℕ) (r α H : ℝ) (ω : Ω) :=
  ∑ i ∈ Finset.range n, caught (unitBall d) r α H (path W Y i ω)

def torusCatch (W : Motion d Ω) (Y : ℕ → Ω → Vec d) (T r α : ℝ) (ω : Ω) :=
  caught Set.univ r α T (path W Y 0 ω)

def meanBall (d : ℕ) := (volume (unitBall d)).toReal / ballCapacity d

theorem meanBall_pos (hd : 3 ≤ d) : 0 < meanBall d :=
  div_pos (ENNReal.toReal_pos (volume_unitBall_pos d).ne' (volume_unitBall_ne_top d)) (capacity_pos hd)

theorem ball_capture (hd : 3 ≤ d) (hs : BrownianSample P W Y (ballInitial d))
    (hr : 0 < r) (ha : 0 < α)
    (hh : ∀ i, ENNReal.ofReal (meanBall d / 2) ≤ ∫⁻ t in Set.Icc (0 : ℝ) H, ∫⁻ ω,
      (unitBall d).indicator (1 : Vec d → ℝ≥0∞) (path W Y i ω t) ∂P)
    (hl : (d : ℝ) * α * H ≤ meanBall d / 4) (n : ℕ) :
    ENNReal.ofReal (ballMass d n / 4) ≤ ∫⁻ ω, ballCatch W Y n r α H ω ∂P := by
  unfold ballCatch
  rw [lintegral_finsetSum' _ (fun i _ ↦
    (caught_expectation hs i (measurableSet_unitBall d) r α H).1)]
  refine le_trans ?_ (Finset.sum_le_sum fun i _ ↦
    expected_capture hs i hr ha (measurableSet_unitBall d) (meanBall_pos hd).le (hh i) hl)
  have he : ballMass d n / 4 = n * (meanBall d / 4) := by
    unfold ballMass meanBall
    ring
  rw [he, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  simp

theorem torus_capture (hs : BrownianSample P W Y (phase d)) (ht : 0 < T)
    (hr : 0 < r) (ha : 0 < α) (hl : (d : ℝ) * α ≤ 1 / 4) :
    ENNReal.ofReal (T/4) ≤ ∫⁻ ω, torusCatch W Y T r α ω ∂P := by
  have := brownianSample_isProbabilityMeasure hs
  refine expected_capture hs 0 hr ha MeasurableSet.univ ht.le ?_ ?_
  · simpa [Real.volume_Icc] using ENNReal.ofReal_le_ofReal (show T/2 ≤ T by linarith)
  · nlinarith [mul_le_mul_of_nonneg_right hl ht.le]

theorem ball_caught_le (hs : BrownianSample P W Y (ballInitial d)) (hr : 0 < r)
    (ha : 0 < α) (n : ℕ) (H : ℝ) :
    ∀ᵐ ω ∂P, ballCatch W Y n r α H ω ≤ (ballOccupation W Y n ω).restrict (unitBall d)
      ((plainTubes (unitBall d)).forest (tracks W Y ω) n H (α*r^2) r) := by
  filter_upwards [tracks_measurable hs] with ω hw
  rw [Measure.restrict_apply (Tubes.measurable_forest _), ballOccupation, Measure.finsetSum_apply]
  refine Finset.sum_le_sum fun i hi ↦ ?_
  have h := (plainTubes (unitBall d)).caught_le (measurableSet_unitBall d) measurable_id
    hr ha (Finset.mem_range.mp hi) (hw i) (show Set.Icc (0 : ℝ) H ⊆ Set.Ici 0 from Set.Icc_subset_Ici_self)
  rw [Measure.restrict_apply (Tubes.measurable_forest _)] at h
  exact h

theorem torus_caught_le (hs : BrownianSample P W Y (phase d)) (hr : 0 < r)
    (ha : 0 < α) (T : ℝ) :
    ∀ᵐ ω ∂P, torusCatch W Y T r α ω ≤ (torusOccupation W Y T ω).restrict (fundamentalCube d)
      ((wrappedTubes d).forest (tracks W Y ω) 1 T (α*r^2) r) := by
  filter_upwards [tracks_measurable hs] with ω hw
  have h := (wrappedTubes d).caught_le (measurableSet_fundamentalCube d) (measurable_wrapCube d)
    hr ha zero_lt_one (hw 0) (Set.Subset.rfl (s := Set.Icc (0 : ℝ) T))
  have he : wrapCube ⁻¹' fundamentalCube d = Set.univ :=
    Set.eq_univ_of_forall (fun x ↦ wrapCube_mem_fundamentalCube x)
  rw [he] at h
  exact h

end
end SharpTorus
