module

public import Torus.Observe
public import Torus.BallFirstMoment
public import Torus.Compat

@[expose] public section

/-! Exact normalization for the two sample laws. On the torus the use of an
integer number of cells smaller than the rescaling length only reduces cost. -/

namespace SharpTorus
open MeasureTheory OMA.S_arxiv_2307_10325 Filter
open scoped ENNReal
noncomputable section

variable {d : ℕ} {M : CellModel d} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  {W : Motion d Ω} {Y : ℕ → Ω → Vec d} {e : Ω → M.E} {k : Vec d → M.K}
  {p : ℝ} {n : ℕ} {T : ℝ} {m : ℕ}

theorem length_cost {x : ℝ} (hd : 3 ≤ d) (hx : 0 < x) (p c : ℝ) :
    lengthAt d x ^ p * c / x = c / x ^ exponent d p := by
  let L := lengthAt d x
  have hl : 0 < L := Real.rpow_pos_of_pos hx _
  have ht : L ^ 2 * x = L ^ d := time_eq_volume hd hx
  have h : L ^ (p + 2) * c / L ^ d = _ := rescaled_cost hd hx p c
  rw [← ht, Real.rpow_add hl, Real.rpow_two] at h
  rw [← h]
  change L ^ p * c / x = _
  field_simp

def ballMass (d n : ℕ) := (n : ℝ) / ballCapacity d * (volume (unitBall d)).toReal
def ballLength (d n : ℕ) := lengthAt d (n / ballCapacity d)
def meshCount (d : ℕ) (T : ℝ) := ⌊lengthAt d T⌋₊

theorem ball_recorded (hd : 3 ≤ d) (hp : 0 < p) (hS : BrownianSample P W Y (ballInitial d))
    (hn : 0 < n) (he : Measurable e) (hk : Measurable k)
    (hk' : ∀ u ∈ fundamentalCube d, M.a (k u) = u) :
    Recorded M p (seenUniform P (ballOccupation W Y n) (unitBall d)
        (observe M k e (ballLength d n)) (ballMass d n))
      (seenTarget P (ballOccupation W Y n) (unitBall d)
        (observe M k e (ballLength d n)) (ballMass d n)) (ballSeq p P W Y n) := by
  have hx : 0 < (n : ℝ) / ballCapacity d := div_pos (by positivity) (capacity_pos hd)
  have hl : 0 < ballLength d n := Real.rpow_pos_of_pos hx _
  have hu : (unitBall d).Nonempty := ⟨0, by simp [unitBall, euclideanNorm]⟩
  have hv : 0 < ballMass d n := mul_pos hx (ENNReal.toReal_pos
    ((isOpen_unitBall d).measure_pos volume hu).ne' (volume_unitBall_ne_top d))
  have hV : (∫⁻ ω, ballOccupation W Y n ω (unitBall d) ∂P) = ENNReal.ofReal (ballMass d n) := by
    rw [ballOccupation_first_moment_unitBall hd hS, ballMass, ENNReal.ofReal_mul hx.le,
      ENNReal.ofReal_toReal (volume_unitBall_ne_top d)]
  have H := record_optimizer hp hl (isCompact_univ_pi fun _ ↦ isCompact_Icc)
    (measurableSet_unitBall d) (unitBall_subset_cube d)
    (continuous_euclideanNorm.comp (continuous_fst.sub continuous_snd))
    (fun x y ↦ euclideanNorm_nonneg (x-y)) (ball_optimizer hp hd hS n)
    (ae_ballOccupation_unitBall_ne_top hd hS n) (integrable_ball_cost hp hd hS n)
    hv hV (measurable_observe he hk _) (measurable_labEdge he hk _ measurable_fst)
    (fun ω x _ y _ ↦ ball_labEdge hk' hl p ω x y)
  unfold ballLength ballMass at H
  rw [← div_div, length_cost hd hx, div_div] at H
  exact H

theorem meshCount_bounds (hd : 3 ≤ d) (ht : 1 ≤ T) :
    0 < (meshCount d T : ℝ) ∧ (meshCount d T : ℝ) ≤ lengthAt d T := by
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have h : 1 ≤ lengthAt d T := Real.one_le_rpow ht (by apply one_div_nonneg.mpr; linarith)
  exact ⟨by exact_mod_cast Nat.floor_pos.mpr h, Nat.floor_le (zero_le_one.trans h)⟩

theorem torus_recorded [IsProbabilityMeasure P] (hd : 3 ≤ d) (hp : 0 < p)
    (hS : BrownianSample P W Y (phase d)) (ht : 1 ≤ T)
    (he : Measurable e) (hk : Measurable k) (hk' : ∀ u ∈ fundamentalCube d, M.a (k u) = u)
    (hper : CellPeriodic M (meshCount d T) e) :
    Recorded M p (seenUniform P (torusOccupation W Y T) (fundamentalCube d)
        (observe M k e (meshCount d T)) T)
      (seenTarget P (torusOccupation W Y T) (fundamentalCube d)
        (observe M k e (meshCount d T)) T) (torusSeq p P W Y T) := by
  obtain ⟨hm,hm'⟩ := meshCount_bounds hd ht
  have ht' := zero_lt_one.trans_le ht
  have hs : MeasurableSet (fundamentalCube d) := box_fundamental ▸ box_measurable (0 : Vec d) 1
  have hsub : fundamentalCube d ⊆ Set.univ.pi (fun _ : Fin d ↦ Set.Icc (0 : ℝ) 1) :=
    fun _ h i _ ↦ ⟨(h i).1, (h i).2.le⟩
  have hV : (∫⁻ ω, torusOccupation W Y T ω (fundamentalCube d) ∂P) = ENNReal.ofReal T := by
    rw [lintegral_congr_ae (ae_torusOccupation_fundamentalCube_eq_of_sample hS T)]
    simp
  obtain ⟨θ,h₁,h₂,hi,hb⟩ := record_optimizer hp hm (isCompact_univ_pi fun _ ↦ isCompact_Icc)
    hs hsub continuous_flatDistance flatDistance_nonneg (torus_optimizer hp hS T)
    (ae_torusOccupation_fundamentalCube_ne_top hS T) (integrable_torus_cost hp hS T)
    ht' hV (measurable_observe he hk _) (measurable_labEdge he hk _ measurable_shortestLift)
    (torus_labEdge hk' hm hper p)
  refine ⟨θ,h₁,h₂,hi,hb.trans ?_⟩
  unfold torusSeq
  rw [← length_cost hd ht']
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hm.le hm' hp.le)
    (integral_nonneg fun _ ↦ uniformCost_nonneg p flatDistance_nonneg _ _)) ht'.le

end
end SharpTorus
