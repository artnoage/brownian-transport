module

public import Torus.RealObservations
public import Torus.FieldTransport
public import Torus.Compat

@[expose] public section

/-! Extract a stationary transport at the lower limit of an arbitrary
bounded sequence of costs, before invoking any boundary repair theorem. -/

namespace SharpTorus
open MeasureTheory ProbabilityTheory Filter OMA.S_arxiv_2307_10325
open scoped ENNReal Topology BoundedContinuousFunction
noncomputable section

variable {ι : Type*} [Preorder ι] [IsCountablyGenerated (atTop : Filter ι)]
  [NeBot (atTop : Filter ι)] {d : ℕ} {p : ℝ} {M : CellModel d}
  {f g : ι → ℝ} {R : ProbabilityMeasure (CellSpace d)}

theorem EdgeEstimates.transport_at_liminf (h : EdgeEstimates M p atTop f)
    (hp : 0 < p) (heq : f =ᶠ[atTop] g) (hf : ∀ᶠ i in atTop, 0 ≤ g i)
    (hu : IsCoboundedUnder (· ≥ ·) atTop g) : FieldTransport M p (liminf g atTop) := by
  obtain ⟨θ,σ,δ,α,ε,hσ,hδ,hs,hd,ha,he,hθ⟩ := h
  obtain ⟨x,hx,hx'⟩ := exists_seq_tendsto_liminf hu (isBoundedUnder_of_eventually_ge hf)
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hx'.eventually (heq.and hθ))
  let a := fun n : ℕ ↦ x (n+N)
  have ht : Tendsto a atTop atTop := hx'.comp (tendsto_add_atTop_nat N)
  have hb : 0 ≤ liminf g atTop := le_liminf_of_le hu hf
  let B := fun n : ℕ ↦ α (a n) * g (a n) + ε (a n)
  have hB : Tendsto B atTop (𝓝 (liminf g atTop)) := by
    have hg : Tendsto (g ∘ a) atTop (𝓝 (liminf g atTop)) :=
      hx.comp (tendsto_add_atTop_nat N)
    simpa only [one_mul,add_zero,Function.comp_def] using
      ((ha.comp ht).mul hg).add (he.comp ht)
  have hr : root p (liminf g atTop) ^ max 1 p = liminf g atTop :=
    Real.rpow_inv_rpow hb (lt_max_of_lt_left zero_lt_one : (0 : ℝ) < max 1 p).ne'
  have H : M.Approximants p (root p (liminf g atTop)) := by
    refine ⟨Real.rpow_nonneg hb _, θ ∘ a, σ, δ, B, hσ, hδ, hs.comp ht, hd.comp ht,
      hr.symm ▸ hB, ?_, ?_⟩
    · exact fun n ↦ (hN (n+N) (Nat.le_add_left _ _)).2.2.1
    · intro n
      obtain ⟨he',_,_,hl⟩ := hN (n+N) (Nat.le_add_left _ _)
      rw [he'] at hl
      exact hl
  rw [← hr]
  exact H.transport hp

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  {W : Motion d Ω} {Y : ℕ → Ω → Vec d}

theorem CommonField.torus_energy (u : CommonField R) (hd : 3 ≤ d) (hp : 0 < p)
    (h : BrownianSample P W Y (phase d))
    (hu : IsCoboundedUnder (· ≥ ·) atTop (torusSeq p P W Y)) :
    FieldTransport u.model p (liminf (torusSeq p P W Y) atTop) := by
  have := brownianSample_isProbabilityMeasure h
  have he : torusPerVolume p P W Y =ᶠ[atTop] torusSeq p P W Y :=
    (eventually_gt_atTop (0 : ℝ)).mono fun _ ht ↦ torus_volume_formula hd h p ht
  exact ((u.torus_observations hd h).edges hd hp h).transport_at_liminf hp he
    ((eventually_ge_atTop (0 : ℝ)).mono (torusSeq_nonneg p P W Y)) hu

theorem CommonField.torus_energy_of_gap (u : CommonField R) (hd : 3 ≤ d) (hp : 0 < p)
    (hg : p < ((d : ℝ) - 2) / 2) (h : BrownianSample P W Y (phase d)) :
    FieldTransport u.model p (liminf (torusSeq p P W Y) atTop) := by
  obtain ⟨_,_,_,_,_,hu⟩ := two_sided_bounds hd hp hg
  apply u.torus_energy hd hp h
  exact (isBoundedUnder_of_eventually_le
    ((eventually_ge_atTop (1 : ℝ)).mono fun _ hT ↦ (hu h hT).2)).isCoboundedUnder_ge

end
end SharpTorus
