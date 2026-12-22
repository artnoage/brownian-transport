module

public import Torus.Discrepancy
public import Torus.Intensity
public import Torus.Bisection
public import Torus.Compat

@[expose] public section

/-! All stochastic estimates used in the dyadic upper bound are on the
given finite samples. The sets need not be cubes. -/

namespace SharpTorus
open MeasureTheory Filter OMA.S_arxiv_2307_10325
open scoped ENNReal
noncomputable section

variable {d n : ℕ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  {W : Motion d Ω} {Y : ℕ → Ω → Vec d} {μ : Ω → Measure (Vec d)}
  {D S : Set (Vec d)} {v T : ℝ}

def discrepancy {ι : Type} [Fintype ι] (μ : Ω → Measure (Vec d))
    (S : Set (Vec d)) (A : ι → Set (Vec d)) (ω : Ω) :=
  ∑ i, |(μ ω (A i)).toReal - (μ ω S / volume S * volume (A i)).toReal|

structure PartitionLaw (P : Measure Ω) (μ : Ω → Measure (Vec d)) (D : Set (Vec d))
    (v : ℝ) : Prop where
  meas : AEMeasurable μ P
  mean : ∀ {S}, MeasurableSet S → S ⊆ D → (∫⁻ ω, μ ω S ∂P) = volume S
  split : ∀ {ι : Type} [Fintype ι] {S : Set (Vec d)} {A : ι → Set (Vec d)},
    (∀ i, MeasurableSet (A i)) → (Pairwise fun i j ↦ Disjoint (A i) (A j)) →
    S = ⋃ i, A i → S ⊆ D → ∀ {r : ℝ}, 0 < r →
    (∀ i, volume (A i) ≤ ENNReal.ofReal (r ^ d)) →
    Integrable (discrepancy μ S A) P ∧
    (∫ ω, discrepancy μ S A ω ∂P) ≤
      2 * Real.sqrt (v * (Fintype.card ι : ℝ) * volume.real S) * r

theorem measurable_blowUp (L : ℝ) : Measurable (blowUp (d := d) L) := by
  refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
  simp only [blowUp, Measure.smul_apply, smul_eq_mul, Measure.map_apply (measurable_const_smul L) hs]
  exact measurable_const.mul (Measure.measurable_coe (hs.preimage (measurable_const_smul L)))

theorem ball_partition_law (hd : 3 ≤ d) (hs : BrownianSample P W Y (ballInitial d))
    (hn : 0 < n) :
    let L := lengthAt d (n / ballCapacity d)
    PartitionLaw P (fun ω ↦ blowUp L (ballOccupation W Y n ω)) (openBallAt d L) (ballVarConst d 1) := by
  refine ⟨(measurable_blowUp _).comp_aemeasurable (brownianSample_aemeasurable_ballOccupation hs n),
    fun h h' ↦ ball_window_intensity hd hs hn h h', ?_⟩
  intro ι _ S A hm hp he hs' r hr hb
  exact ball_blowUp_discrepancy_le hd hs hn hm hp he hs' hr hb

theorem torus_partition_law (hd : 3 ≤ d) (hs : BrownianSample P W Y (phase d)) (ht : 0 < T) :
    let L := lengthAt d T
    PartitionLaw P (fun ω ↦ blowUp L (torusOccupation W Y T ω)) (box 0 L) (torusVarConst d 1) := by
  refine ⟨(measurable_blowUp _).comp_aemeasurable (brownianSample_aemeasurable_torusOccupation hs T),
    fun h h' ↦ torus_window_intensity hd hs ht h h', ?_⟩
  intro ι _ S A hm hp he hs' r hr hb
  exact torus_blowUp_discrepancy_le hd hs ht hm hp he hs' hr hb

theorem PartitionLaw.mass (h : PartitionLaw P μ D v) (hs : MeasurableSet S) (hu : S ⊆ D)
    (ht : volume S ≠ ∞) :
    (∀ᵐ ω ∂P, μ ω S ≠ ∞) ∧ Integrable (fun ω ↦ (μ ω S).toReal) P ∧
    (∫ ω, (μ ω S).toReal ∂P) = volume.real S := by
  have hm : AEMeasurable (fun ω ↦ μ ω S) P := (Measure.measurable_coe hs).comp_aemeasurable h.meas
  have hi : (∫⁻ ω, μ ω S ∂P) ≠ ∞ := by rw [h.mean hs hu]; exact ht
  have hf := ae_lt_top' hm hi
  refine ⟨hf.mono (fun _ hw ↦ hw.ne), integrable_toReal_of_lintegral_ne_top hm hi, ?_⟩
  rw [integral_toReal hm hf, h.mean hs hu]
  rfl

theorem PartitionLaw.cost (h : PartitionLaw P μ D v) (hs : MeasurableSet S) (hu : S ⊆ D)
    (hv : volume S ≠ 0) {x : Vec d} {R p : ℝ} (hb : S ⊆ box x R) (hp : 0 < p)
    {dist : Vec d → Vec d → ℝ} (hn : ∀ x y, 0 ≤ dist x y)
    (hc : Continuous (fun z : Vec d × Vec d ↦ dist z.1 z.2)) :
    Integrable (fun ω ↦ uniformCost p dist S (μ ω)) P := by
  obtain ⟨hf,hi,_⟩ := h.mass hs hu (measure_ne_top_of_subset hb (box_volume_finite x R))
  have hk : S ⊆ Set.univ.pi (fun i ↦ Set.Icc (x i) (x i + R)) :=
    fun _ ht i _ ↦ ⟨(mem_box.mp (hb ht) i).1, (mem_box.mp (hb ht) i).2.le⟩
  exact integrable_uniformCost_of_mass (isCompact_univ_pi fun _ ↦ isCompact_Icc) hs hk hv
    hp hc hn h.meas hf hi

end
end SharpTorus
