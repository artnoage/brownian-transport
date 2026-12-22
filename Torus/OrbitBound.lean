module

public import Torus.OrbitLaw
public import Torus.Compat

@[expose] public section

/-! The second moment bound is uniform in the period and in the cell
observed from an independent uniform origin. -/

namespace SharpTorus
open MeasureTheory ProbabilityTheory Filter OMA.S_arxiv_2307_10325
open scoped ENNReal Topology
noncomputable section

variable {d n : ℕ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {W : Motion d Ω} {Y : ℕ → Ω → Vec d}

def fieldBound (d : ℕ) := ENNReal.ofReal (2 * torusVarConst d 1 + 2)

theorem torusWindow_second (hd : 3 ≤ d) (h : BrownianSample P W Y (phase d))
    (hn : 0 < n) (i : Grid d) :
    (∫⁻ ω, torusWindow h n ω (box (embedCell (residue n i)) 1) ^ 2 ∂P) ≤ fieldBound d := by
  let A := box (embedCell (residue n i)) 1
  let X (ω : Ω) := (blowUp n (torusOccupation W Y (gridTime d n) ω) A).toReal
  have ht : 0 < gridTime d n := by unfold gridTime; positivity
  have hs : A ⊆ box 0 (lengthAt d (gridTime d n)) := by
    rw [lengthAt_gridTime hd]
    exact residue_box hn i
  have hv := torus_blowUp_box_variance_le hd h ht zero_lt_one hs
  have H : Integrable (fun ω ↦ (X ω - 1)^2) P ∧
      (∫ ω, (X ω - 1)^2 ∂P) ≤ torusVarConst d 1 := by
    simpa only [X, A, lengthAt_gridTime hd, one_pow, mul_one] using hv
  have hi : Integrable (fun ω ↦ 2 * (X ω - 1)^2 + 2) P :=
    (H.1.const_mul 2).add (integrable_const 2)
  calc
    _ ≤ ∫⁻ ω, ENNReal.ofReal (2 * (X ω - 1)^2 + 2) ∂P := by
      apply lintegral_mono_ae
      filter_upwards [torusWindow_apply hd h hn (box_measurable _ _) (residue_box hn i)]
        with ω he
      have h' : (torusWindow h n ω A).toReal = X ω := congrArg ENNReal.toReal he
      have ht' := measure_ne_top (torusWindow h n ω) A
      calc
        _ = ENNReal.ofReal (X ω ^ 2) := by
          rw [← h', ENNReal.ofReal_pow ENNReal.toReal_nonneg, ENNReal.ofReal_toReal ht']
        _ ≤ _ := ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg (X ω - 2)])
    _ ≤ _ := by
      rw [← ofReal_integral_eq_lintegral_ofReal hi (.of_forall fun _ ↦ by positivity),
        integral_add (H.1.const_mul 2) (integrable_const 2), integral_const_mul,
        integral_const, probReal_univ, one_smul]
      exact ENNReal.ofReal_le_ofReal (by linarith [H.2] :
        2 * (∫ ω, (X ω - 1)^2 ∂P) + 2 ≤ 2 * torusVarConst d 1 + 2)

theorem torusFieldLaw_second (hd : 3 ≤ d) (h : BrownianSample P W Y (phase d))
    (hn : 0 < n) (j : Grid d) :
    (∫⁻ e, (decodeCell (e j) Set.univ)^2 ∂(torusFieldLaw h n : Measure (CellSpace d))) ≤
      fieldBound d := by
  rw [torusFieldLaw_integral h n j (f := fun x ↦ x^2) (measurable_id.pow_const _)]
  refine (lintegral_mono (g := fun _ ↦ fieldBound d)
    (fun x ↦ torusWindow_second hd h hn (j + label ((n : ℝ) • x)))).trans ?_
  simp

end
end SharpTorus
