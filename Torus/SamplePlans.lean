module

public import Torus.Optimal
public import Torus.Application
public import Torus.Compat

@[expose] public section

/-! Measurable optimal couplings on the two original sample spaces. -/

namespace SharpTorus
open MeasureTheory OMA.S_arxiv_2307_10325
open scoped ENNReal

variable {d : ℕ} {p : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  {W : Motion d Ω} {Y : ℕ → Ω → Vec d}

def OptimalSample (p : ℝ) (dist : Vec d → Vec d → ℝ) (S : Set (Vec d))
    (μ : Ω → Measure (Vec d)) (P : Measure Ω) : Prop :=
  ∃ π : Ω → Measure (Vec d × Vec d), Measurable π ∧ ∀ᵐ ω ∂P,
    (π ω).fst = (μ ω).restrict S ∧ (π ω).snd = (μ ω S / volume S) • volume.restrict S ∧
    (∫ z, dist z.1 z.2 ^ p ∂π ω) = uniformCost p dist S (μ ω)

theorem sample_optimizer {μ : Ω → Measure (Vec d)} {S K : Set (Vec d)}
    {dist : Vec d → Vec d → ℝ} (hK : IsCompact K) (hs : MeasurableSet S) (hsub : S ⊆ K)
    (hpos : volume S ≠ 0) (hp : 0 < p)
    (hc : Continuous (fun z : Vec d × Vec d ↦ dist z.1 z.2)) (hn : ∀ x y, 0 ≤ dist x y)
    (hm : AEMeasurable μ P) (hfin : ∀ᵐ ω ∂P, μ ω S ≠ ∞) : OptimalSample p dist S μ P := by
  obtain ⟨π, hπ, he⟩ := measurable_uniform_plan hK hs hsub hpos hp hc hn
  refine ⟨π ∘ hm.mk μ, hπ.comp hm.measurable_mk, ?_⟩
  filter_upwards [hfin, hm.ae_eq_mk] with ω hω h
  simp only [Function.comp_apply, ← h]
  exact he _ hω

theorem ball_optimizer (hp : 0 < p) (hd : 3 ≤ d) (hs : BrownianSample P W Y (ballInitial d))
    (n : ℕ) : OptimalSample p euclid (unitBall d) (ballOccupation W Y n) P := by
  have hn : (unitBall d).Nonempty := ⟨0, by simp [unitBall, euclideanNorm]⟩
  exact sample_optimizer (isCompact_univ_pi fun _ ↦ isCompact_Icc) (measurableSet_unitBall d)
    (unitBall_subset_cube d) ((isOpen_unitBall d).measure_pos volume hn).ne' hp
    (continuous_euclideanNorm.comp (continuous_fst.sub continuous_snd))
    (fun x y ↦ euclideanNorm_nonneg (x-y)) (brownianSample_aemeasurable_ballOccupation hs n)
    (ae_ballOccupation_unitBall_ne_top hd hs n)

theorem torus_optimizer (hp : 0 < p) (hs : BrownianSample P W Y (phase d)) (T : ℝ) :
    OptimalSample p flatDistance (fundamentalCube d) (torusOccupation W Y T) P := by
  have hm : MeasurableSet (fundamentalCube d) := box_fundamental ▸ box_measurable (0 : Vec d) 1
  have hsub : fundamentalCube d ⊆ Set.univ.pi (fun _ : Fin d => Set.Icc (0 : ℝ) 1) :=
    fun _ h i _ ↦ ⟨(h i).1, (h i).2.le⟩
  exact sample_optimizer (isCompact_univ_pi fun _ ↦ isCompact_Icc) hm hsub
    (by simp [← box_fundamental, box_volume]) hp continuous_flatDistance flatDistance_nonneg
    (brownianSample_aemeasurable_torusOccupation hs T)
    (ae_torusOccupation_fundamentalCube_ne_top hs T)

end SharpTorus
