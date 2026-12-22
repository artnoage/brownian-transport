module

public import Torus.RationalCosts
public import Torus.Compat

@[expose] public section

/-! At the times n^(d-2) the observation scale is exactly n. In particular
the finite torus is tiled by the same cells that encode its marks. -/

namespace SharpTorus
open MeasureTheory Filter OMA.S_arxiv_2307_10325
open scoped ENNReal Topology
noncomputable section

variable {d : ℕ} {p : ℝ} {M : CellModel d} {Ω : Type} [MeasurableSpace Ω]
  {P : Measure Ω} {W : Motion d Ω} {Y : ℕ → Ω → Vec d}

def gridTime (d n : ℕ) := (n : ℝ) ^ (d-2)

theorem gridTime_tendsto (hd : 3 ≤ d) : Tendsto (gridTime d) atTop atTop := by
  have hp : (0 : ℝ) < ((d-2 : ℕ) : ℝ) := by exact_mod_cast (show 0 < d-2 by omega)
  unfold gridTime
  simpa only [Function.comp_def, Real.rpow_natCast] using
    (tendsto_rpow_atTop hp).comp (tendsto_natCast_atTop_atTop (R := ℝ))

theorem lengthAt_gridTime (hd : 3 ≤ d) (n : ℕ) : lengthAt d (gridTime d n) = n := by
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hcast : ((d-2 : ℕ) : ℝ) = (d : ℝ) - 2 := Nat.cast_sub (by omega)
  unfold lengthAt gridTime
  rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _), hcast, one_div,
    mul_inv_cancel₀ (by linarith : (d : ℝ)-2 ≠ 0), Real.rpow_one]

theorem meshCount_gridTime (hd : 3 ≤ d) (n : ℕ) : meshCount d (gridTime d n) = n := by
  rw [meshCount, lengthAt_gridTime hd, Nat.floor_natCast]

def GridObservations (M : CellModel d) (P : Measure Ω) (W : Motion d Ω)
    (Y : ℕ → Ω → Vec d) : Prop :=
  ∃ (k : Vec d → M.K) (e : ℕ → Ω → M.E),
    Measurable k ∧ (∀ u ∈ fundamentalCube d, M.a (k u) = u) ∧
    (∀ᶠ n in atTop, Measurable (e n) ∧ CellPeriodic M n (e n)) ∧
    EndpointTests M atTop
      (fun n ↦ seenUniform P (torusOccupation W Y (gridTime d n)) (fundamentalCube d)
        (observe M k (e n) n) (gridTime d n))
      (fun n ↦ seenTarget P (torusOccupation W Y (gridTime d n)) (fundamentalCube d)
        (observe M k (e n) n) (gridTime d n))

def GridBoxes (M : CellModel d) (p : ℝ) (P : Measure Ω) (W : Motion d Ω)
    (Y : ℕ → Ω → Vec d) : Prop :=
  RationalBoxes P (fun (n : ℕ) ω ↦ blowUp n (torusOccupation W Y (gridTime d n) ω))
    (fun n ↦ box 0 n) p (fun n ↦ flatAt n)
    (fun r ↦ M.profile p r ^ max 1 p) atTop

theorem GridObservations.edges [IsProbabilityMeasure P] (hd : 3 ≤ d) (hp : 0 < p)
    (hs : BrownianSample P W Y (phase d)) (h : GridObservations M P W Y) :
    EdgeEstimates M p atTop (torusPerVolume p P W Y ∘ gridTime d) := by
  obtain ⟨k,e,hk,hk',he,h⟩ := h
  apply h.edges
  filter_upwards [(gridTime_tendsto hd).eventually (eventually_ge_atTop (1 : ℝ)), he]
    with n hn hen
  have hper : CellPeriodic M (meshCount d (gridTime d n)) (e n) := by
    rw [meshCount_gridTime hd]
    exact hen.2
  have hr := torus_recorded hd hp hs hn hen.1 hk hk' hper
  rw [meshCount_gridTime hd] at hr
  rw [Function.comp_apply, torus_volume_formula hd hs p (zero_lt_one.trans_le hn)]
  exact hr

theorem grid_model (hd : Allowed d p) (hp : 0 < p) (hg : p < ((d : ℝ)-2)/2)
    (hs : BrownianSample P W Y (phase d)) (ho : GridObservations M P W Y)
    (hi : GridBoxes M p P W Y) :
    FiniteModel M p atTop (torusSeq p P W Y ∘ gridTime d) := by
  have := brownianSample_isProbabilityMeasure hs
  have hq : TorusRational (gridTime d) M p P W Y := by
    unfold TorusRational
    simp only [lengthAt_gridTime hd.dim]
    exact hi
  have hw : WindowEstimates M p atTop (torusPerVolume p P W Y ∘ gridTime d) :=
    ⟨hq.levels (gridTime_tendsto hd.dim) hd hp hg hs, ho.edges hd.dim hp hs⟩
  have he : torusPerVolume p P W Y ∘ gridTime d =ᶠ[atTop] torusSeq p P W Y ∘ gridTime d := by
    filter_upwards [(gridTime_tendsto hd.dim).eventually (eventually_gt_atTop (0 : ℝ))]
      with n hn using torus_volume_formula hd.dim hs p hn
  apply (hw.congr he).finite_model
  exact .of_forall fun n ↦ torusSeq_nonneg _ _ _ _ _ (pow_nonneg (Nat.cast_nonneg n) _)

end
end SharpTorus
