module

public import Torus.RandomOrigin
public import Torus.Compat

@[expose] public section

/-! The exact law of the cell array seen from a uniform point of a torus
with integer length. Only the representative of an a.e. measurable function
is modified, and only on a null set. -/

namespace SharpTorus
open MeasureTheory ProbabilityTheory Filter OMA.S_arxiv_2307_10325
open scoped ENNReal Topology
noncomputable section

variable {d n : ℕ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  {W : Motion d Ω} {Y : ℕ → Ω → Vec d}

def torusWindow (h : BrownianSample P W Y (phase d)) (n : ℕ) (ω : Ω) : Measure (Vec d) :=
  finiteRestriction (box 0 n) (blowUp n
    ((brownianSample_aemeasurable_torusOccupation h (gridTime d n)).mk
      (torusOccupation W Y (gridTime d n)) ω))

theorem measurable_torusWindow (h : BrownianSample P W Y (phase d)) (n : ℕ) :
    Measurable (torusWindow h n) :=
  (finiteRestriction_measurable (box_measurable 0 n)).comp
    ((measurable_blowUp n).comp
      (brownianSample_aemeasurable_torusOccupation h (gridTime d n)).measurable_mk)

instance torusWindow_finite (h : BrownianSample P W Y (phase d)) (n : ℕ) (ω : Ω) :
    IsFiniteMeasure (torusWindow h n ω) := finiteRestriction_finite _ _

theorem torusWindow_apply (hd : 3 ≤ d) (h : BrownianSample P W Y (phase d)) (hn : 0 < n)
    {A : Set (Vec d)} (ha : MeasurableSet A) (hs : A ⊆ box 0 (n : ℝ)) :
    ∀ᵐ ω ∂P, torusWindow h n ω A =
      blowUp n (torusOccupation W Y (gridTime d n) ω) A := by
  have ht : 0 < gridTime d n := by unfold gridTime; positivity
  have hh := torus_partition_law hd h ht
  dsimp only at hh
  rw [lengthAt_gridTime hd] at hh
  have hf := (hh.mass (box_measurable _ _) le_rfl (box_volume_finite _ _)).1
  filter_upwards [hf, (brownianSample_aemeasurable_torusOccupation h
    (gridTime d n)).ae_eq_mk] with ω hw he
  rw [torusWindow, ← he, finiteRestriction, if_neg hw, Measure.restrict_apply ha,
    Set.inter_eq_self_of_subset_left hs]

def torusField (h : BrownianSample P W Y (phase d)) (n : ℕ) :=
  encodeField ∘ torusWindow h n

theorem measurable_torusField (h : BrownianSample P W Y (phase d)) (n : ℕ) :
    Measurable (torusField h n) := measurable_encodeField.comp (measurable_torusWindow h n)

variable [IsProbabilityMeasure P]

def torusFieldLaw (h : BrownianSample P W Y (phase d)) (n : ℕ) :=
  originLaw (P := P) (measurable_torusField h n) n

theorem torusFieldLaw_invariant (h : BrownianSample P W Y (phase d)) (hn : 0 < n) :
    ShiftInvariant (torusFieldLaw h n : Measure (CellSpace d)) :=
  originLaw_invariant _ hn

theorem torusFieldLaw_valid (h : BrownianSample P W Y (phase d)) (n : ℕ) :
    ∀ᵐ e ∂(torusFieldLaw h n : Measure (CellSpace d)),
      ∀ j : Grid d, e j ∈ Set.range (cellCode (X := UnitCell d)) := by
  have he : MeasurableSet {e : CellSpace d | ∀ j : Grid d,
      e j ∈ Set.range (cellCode (X := UnitCell d))} := by
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun j ↦
      (measurable_pi_apply j) code_range_measurable
  apply (ae_map_iff (measurable_atOrigin (measurable_torusField h n) n).aemeasurable he).mpr
  exact .of_forall fun w j ↦ encodeField_valid (torusWindow h n w.1)
    (residue n (j + label ((n : ℝ) • w.2)))

theorem torusFieldLaw_integral (h : BrownianSample P W Y (phase d)) (n : ℕ) (j : Grid d)
    {f : ℝ≥0∞ → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ e, f (decodeCell (e j) Set.univ) ∂(torusFieldLaw h n : Measure (CellSpace d))) =
      ∫⁻ x, ∫⁻ ω, f (torusWindow h n ω
        (box (embedCell (residue n (j + label ((n : ℝ) • x)))) 1)) ∂P ∂phase d := by
  have hm : Measurable (fun e : CellSpace d ↦ f (decodeCell (e j) Set.univ)) :=
    hf.comp ((Measure.measurable_coe MeasurableSet.univ).comp
      (measurable_decodeCell.comp (measurable_pi_apply j)))
  have ht := measurable_atOrigin (measurable_torusField h n) n
  change (∫⁻ e, f (decodeCell (e j) Set.univ) ∂(P.prod (phase d)).map
    (atOrigin n (torusField h n))) = _
  have hw : Measurable (fun a ↦ f (decodeCell (atOrigin n (torusField h n) a j) Set.univ)) :=
    hm.comp ht
  rw [lintegral_map hm ht, lintegral_prod_symm' _ hw]
  refine lintegral_congr fun x ↦ lintegral_congr fun ω ↦ congrArg f ?_
  exact decodeField_mass (torusWindow h n ω) (residue n (j + label ((n : ℝ) • x)))

theorem torusFieldLaw_mean (hd : 3 ≤ d) (h : BrownianSample P W Y (phase d))
    (hn : 0 < n) (j : Grid d) :
    (∫⁻ e, decodeCell (e j) Set.univ ∂(torusFieldLaw h n : Measure (CellSpace d))) = 1 := by
  have ht : 0 < gridTime d n := by unfold gridTime; positivity
  rw [torusFieldLaw_integral h n j (f := fun x ↦ x) measurable_id]
  have hi (i : Grid d) :
      (∫⁻ ω, torusWindow h n ω (box (embedCell (residue n i)) 1) ∂P) = 1 := by
    have H := torus_partition_law hd h ht
    dsimp only at H
    rw [lengthAt_gridTime hd] at H
    rw [lintegral_congr_ae (torusWindow_apply hd h hn (box_measurable _ _) (residue_box hn i)),
      H.mean (box_measurable _ _) (residue_box hn i), box_volume]
    simp
  simp_rw [hi]
  simp

end
end SharpTorus
