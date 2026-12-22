module

public import Torus.TorusCode
public import Torus.Compat

@[expose] public section

/-! Every subsequential torus field limit gives the same answer to the
finite continuous observables. The law of the origin is shift invariant
before passing to a limit. -/

namespace SharpTorus
open MeasureTheory ProbabilityTheory Filter OMA.S_arxiv_2307_10325
open scoped ENNReal Topology BoundedContinuousFunction
noncomputable section

variable {d m n : ℕ} {a : Fin m → CellAddress d} {b : Grid d} {r : ℝ}
  {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {W : Motion d Ω} {Y : ℕ → Ω → Vec d}
  {H : CellSpace d →ᵇ ℝ} {G : (Fin m → ℝ) →ᵇ ℝ}
  {Q : ProbabilityMeasure (Fin m → ℝ)} {R : ProbabilityMeasure (CellSpace d)}

def torusRead (h : BrownianSample P W Y (phase d)) (b : Grid d) (H : CellSpace d →ᵇ ℝ)
    (n : ℕ) (w : Ω × Vec d) : ℝ :=
  H (cellShift b (atOrigin n (torusField h n) w))

theorem integrable_torusRead (h : BrownianSample P W Y (phase d))
    (b : Grid d) (H : CellSpace d →ᵇ ℝ) (n : ℕ) :
    Integrable (torusRead h b H n) (P.prod (phase d)) := by
  refine Integrable.of_bound ((H.continuous.measurable.comp
    (continuous_cellShift b).measurable).comp
      (measurable_atOrigin (measurable_torusField h n) n)).aestronglyMeasurable ‖H‖ ?_
  exact .of_forall fun _ ↦ H.norm_coe_le_norm _

theorem integral_torusRead (h : BrownianSample P W Y (phase d))
    (b : Grid d) (H : CellSpace d →ᵇ ℝ) (hn : 0 < n) :
    (∫ e, H e ∂(torusFieldLaw h n : Measure (CellSpace d))) =
      ∫ x, ∫ ω, torusRead h b H n (ω,x) ∂P ∂phase d := by
  have hm := torusFieldLaw_invariant h hn b
  rw [← hm.map_eq, integral_map hm.measurable.aemeasurable H.continuous.aestronglyMeasurable]
  change (∫ e, (H ∘ cellShift b) e ∂(P.prod (phase d)).map (atOrigin n (torusField h n))) = _
  rw [integral_map (measurable_atOrigin (measurable_torusField h n) n).aemeasurable
    (H.continuous.comp (continuous_cellShift b)).aestronglyMeasurable]
  exact integral_prod_symm _ (integrable_torusRead h b H n)

theorem finite_shift_entries {e : CellSpace d} (he : ∀ c, cellEntry c e ≠ ∞)
    (i : Grid d) (c : CellAddress d) : cellEntry c (cellShift i e) ≠ ∞ := by
  rcases c with ⟨j,s,k⟩
  exact he (j+i,s,k)

theorem finite_periodic_entries {e : CellSpace d} (he : ∀ c, cellEntry c e ≠ ∞)
    (n : ℕ) (c : CellAddress d) : cellEntry c (repeatField n e) ≠ ∞ := by
  rcases c with ⟨j,s,k⟩
  exact he (residue n j,s,k)

omit [IsProbabilityMeasure P] in
theorem torus_field_finite (h : BrownianSample P W Y (phase d)) (n : ℕ) (ω : Ω) :
    ∀ c, cellEntry c (torusField h n ω) ≠ ∞ :=
  codeEntry_finite (torusWindow h n ω)

omit [IsProbabilityMeasure P] in
theorem torusRead_eq (h : BrownianSample P W Y (phase d))
    (hg : ∀ e, (∀ c, cellEntry c e ≠ ∞) → H e = G (cellVector a e)) (n : ℕ)
    (x : Vec d) (ω : Ω) :
    torusRead h b H n (ω,x) = G (cellVector a (cellShift (b + label ((n : ℝ) • x))
      (repeatField n (torusField h n ω)))) := by
  rw [torusRead,atOrigin,cellShift_add]
  exact hg _ (finite_shift_entries (finite_periodic_entries (torus_field_finite h n ω) n) _)

omit [IsProbabilityMeasure P] in
theorem CodeFits.read_eq (hf : CodeFits a b r) (hd : 3 ≤ d)
    (h : BrownianSample P W Y (phase d))
    (hg : ∀ e, (∀ c, cellEntry c e ≠ ∞) → H e = G (cellVector a e))
    {x : Vec d} (hn : 0 < n)
    (hi : box (embedCell (label ((n : ℝ) • x))) r ⊆ box 0 (n : ℝ)) :
    (∫ ω, torusRead h b H n (ω,x) ∂P) =
      ∫ ω, G (torusVector W Y (codeTest b ∘ a) n (embedCell (label ((n : ℝ) • x))) ω) ∂P := by
  refine integral_congr_ae ?_
  filter_upwards [hf.torus hd h hn hi] with ω hω
  exact (torusRead_eq h hg n x ω).trans (congrArg G hω)

omit [IsProbabilityMeasure P] in
theorem CodeFits.read_limit (hf : CodeFits a b r) (hd : 3 ≤ d) (hr : 0 < r)
    (h : BrownianSample P W Y (phase d))
    (hg : ∀ e, (∀ c, cellEntry c e ≠ ∞) → H e = G (cellVector a e))
    (hQ : IsWindowLimit (codeTest b ∘ a) Q)
    {x : Vec d} (hx : x ∈ fundamentalCube d) :
    Tendsto (fun n ↦ ∫ ω, torusRead h b H n (ω,x) ∂P) atTop
      (𝓝 (∫ v, G v ∂(Q : Measure (Fin m → ℝ)))) := by
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  have hu := uniform_torus_window_cost hd h hr ENNReal.one_ne_top hf.tests.1 hf.bound
    hQ G.continuous (by positivity : 0 < ‖G‖ + 1) (bounded_window_growth G) hε
  filter_upwards [hu,phase_root_fits hx r,eventually_gt_atTop 0] with n hn hi hn'
  rw [Real.dist_eq,hf.read_eq hd h hg hn' hi]
  exact hn _ hi

theorem CodeFits.integral_limit (hf : CodeFits a b r) (hd : 3 ≤ d) (hr : 0 < r)
    (h : BrownianSample P W Y (phase d))
    (hg : ∀ e, (∀ c, cellEntry c e ≠ ∞) → H e = G (cellVector a e))
    (hQ : IsWindowLimit (codeTest b ∘ a) Q) :
    Tendsto (fun n ↦ ∫ e, H e ∂(torusFieldLaw h n : Measure (CellSpace d))) atTop
      (𝓝 (∫ v, G v ∂(Q : Measure (Fin m → ℝ)))) := by
  let L := ∫ v, G v ∂(Q : Measure (Fin m → ℝ))
  have hl : Tendsto (fun n ↦ ∫ x, ∫ ω, torusRead h b H n (ω,x) ∂P ∂phase d)
      atTop (𝓝 (∫ _ : Vec d, L ∂phase d)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ ‖H‖) ?_
      (integrable_const _) ?_ ?_
    · exact fun n ↦ (integrable_torusRead h b H n).integral_prod_right.aestronglyMeasurable
    · intro n
      refine .of_forall fun x ↦ ?_
      simpa using (norm_integral_le_of_norm_le_const (μ := P) (C := ‖H‖)
        (f := fun ω ↦ torusRead h b H n (ω,x)) (.of_forall fun _ ↦ H.norm_coe_le_norm _))
    · filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_fundamentalCube d)] with x hx
      exact hf.read_limit hd hr h hg hQ hx
  simp only [integral_const,probReal_univ,one_smul] at hl
  exact hl.congr' ((eventually_gt_atTop 0).mono fun n hn ↦ (integral_torusRead h b H hn).symm)

theorem CodeFits.expectation (hf : CodeFits a b r) (hd : 3 ≤ d) (hr : 0 < r)
    (h : BrownianSample P W Y (phase d))
    (hg : ∀ e, (∀ c, cellEntry c e ≠ ∞) → H e = G (cellVector a e))
    (hQ : IsWindowLimit (codeTest b ∘ a) Q)
    {N : ℕ → ℕ} (hN : Tendsto N atTop atTop)
    (ht : Tendsto (torusFieldLaw h ∘ N) atTop (𝓝 R)) :
    (∫ e, H e ∂(R : Measure (CellSpace d))) = ∫ v, G v ∂(Q : Measure (Fin m → ℝ)) :=
  tendsto_nhds_unique (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp ht H)
    ((hf.integral_limit hd hr h hg hQ).comp hN)

end
end SharpTorus
