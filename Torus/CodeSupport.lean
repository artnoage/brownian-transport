module

public import Torus.CellSpace
public import Mathlib.Topology.Metrizable.Basic
public import Torus.Compat

@[expose] public section

namespace SharpTorus

open MeasureTheory ProbabilityTheory Filter TopologicalSpace OMA.S_arxiv_2307_10325
open scoped ENNReal NNReal Topology BoundedContinuousFunction

noncomputable section

/-! ### Section 1: Continuous mass coordinate on valid codes -/

lemma testFun_empty_eq_one {X : Type} [MetricSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] (n : ℕ) (x : X) :
    testFun (X := X) ∅ n x = 1 := by
  unfold testFun
  apply thickenedIndicator_one
  simp [closedTest]

theorem cellCode_empty_zero {X : Type} [MetricSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] (μ : FiniteMeasure X) :
    cellCode μ ∅ 0 = (μ : Measure X) Set.univ := by
  unfold cellCode testCode
  have h1 : ∀ x : X, (testFun (X := X) ∅ 0 x : ℝ≥0∞) = 1 := fun x ↦ by
    rw [testFun_empty_eq_one]
    simp
  simp_rw [h1]
  simp

theorem decodeCell_univ_eq_code_empty_zero {X : Type} [MetricSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    {z : CellCode X} (hz : z ∈ Set.range (cellCode (X := X))) :
    decodeCell z Set.univ = z ∅ 0 := by
  rcases hz with ⟨μ, rfl⟩
  rw [cellCode_empty_zero]
  change decodeCell (testCode (μ : Measure X)) Set.univ = (μ : Measure X) Set.univ
  rw [decodeCell_code]

/-- The continuous total-mass coordinate `e j ∅ 0` of cell `j` in `CellSpace d`. -/
def cellMassCoord {d : ℕ} (j : Grid d) (e : CellSpace d) : ℝ≥0∞ :=
  e j ∅ 0

lemma continuous_cellMassCoord {d : ℕ} (j : Grid d) : Continuous (cellMassCoord (d := d) j) := by
  unfold cellMassCoord
  exact (continuous_apply (0 : ℕ)).comp
    ((continuous_apply (∅ : Finset (countableBasis (UnitCell d)))).comp (continuous_apply j))

/-- Truncated cell-mass coordinate `min (e j ∅ 0) M` as a bounded continuous function to `ℝ`. -/
def truncMassBCF {d : ℕ} (j : Grid d) (M : ℕ) : CellSpace d →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun e ↦ (min (cellMassCoord j e) (M : ℝ≥0∞)).toReal, by
      have hmin : Continuous (fun e : CellSpace d ↦ min (cellMassCoord j e) (M : ℝ≥0∞)) :=
        (continuous_cellMassCoord j).min continuous_const
      refine ENNReal.continuousOn_toReal.comp_continuous hmin fun e ↦ ?_
      exact ne_of_lt (lt_of_le_of_lt (min_le_right _ _) (ENNReal.natCast_lt_top M))⟩
    (M : ℝ) (by
      intro e₁ e₂
      change dist (min (cellMassCoord j e₁) (M : ℝ≥0∞)).toReal
        (min (cellMassCoord j e₂) (M : ℝ≥0∞)).toReal ≤ (M : ℝ)
      rw [Real.dist_eq]
      have h1 : (min (cellMassCoord j e₁) (M : ℝ≥0∞)).toReal ≤ (M : ℝ) := by
        simpa using ENNReal.toReal_mono (ENNReal.natCast_ne_top M)
          (min_le_right (cellMassCoord j e₁) (M : ℝ≥0∞))
      have h2 : (min (cellMassCoord j e₂) (M : ℝ≥0∞)).toReal ≤ (M : ℝ) := by
        simpa using ENNReal.toReal_mono (ENNReal.natCast_ne_top M)
          (min_le_right (cellMassCoord j e₂) (M : ℝ≥0∞))
      exact abs_sub_le_iff.mpr ⟨by linarith [ENNReal.toReal_nonneg (a := min (cellMassCoord j e₂) M)],
        by linarith [ENNReal.toReal_nonneg (a := min (cellMassCoord j e₁) M)]⟩)

/-- Square of the truncated cell-mass coordinate `(min (e j ∅ 0) M) ^ 2` as a bounded
continuous function to `ℝ`. -/
def truncMassSqBCF {d : ℕ} (j : Grid d) (M : ℕ) : CellSpace d →ᵇ ℝ :=
  truncMassBCF j M * truncMassBCF j M

lemma lintegral_truncMass_eq_ofReal_integral {d : ℕ} (μ : ProbabilityMeasure (CellSpace d))
    (j : Grid d) (M : ℕ) :
    (∫⁻ e, min (cellMassCoord j e) (M : ℝ≥0∞) ∂(μ : Measure (CellSpace d))) =
      ENNReal.ofReal (∫ e, truncMassBCF j M e ∂(μ : Measure (CellSpace d))) := by
  have hfin : ∀ e : CellSpace d, min (cellMassCoord j e) (M : ℝ≥0∞) ≠ ∞ := fun e ↦
    ne_of_lt (lt_of_le_of_lt (min_le_right _ _) (ENNReal.natCast_lt_top M))
  rw [ofReal_integral_eq_lintegral_ofReal
    ((truncMassBCF j M).integrable (μ := (μ : Measure (CellSpace d))))
    (.of_forall fun _ ↦ ENNReal.toReal_nonneg)]
  refine lintegral_congr fun e ↦ ?_
  change min (cellMassCoord j e) (M : ℝ≥0∞) =
    ENNReal.ofReal (min (cellMassCoord j e) (M : ℝ≥0∞)).toReal
  exact (ENNReal.ofReal_toReal (hfin e)).symm

lemma lintegral_truncMassSq_eq_ofReal_integral {d : ℕ} (μ : ProbabilityMeasure (CellSpace d))
    (j : Grid d) (M : ℕ) :
    (∫⁻ e, min (cellMassCoord j e) (M : ℝ≥0∞) ^ 2 ∂(μ : Measure (CellSpace d))) =
      ENNReal.ofReal (∫ e, truncMassSqBCF j M e ∂(μ : Measure (CellSpace d))) := by
  have hfin : ∀ e : CellSpace d, min (cellMassCoord j e) (M : ℝ≥0∞) ≠ ∞ := fun e ↦
    ne_of_lt (lt_of_le_of_lt (min_le_right _ _) (ENNReal.natCast_lt_top M))
  rw [ofReal_integral_eq_lintegral_ofReal
    ((truncMassSqBCF j M).integrable (μ := (μ : Measure (CellSpace d))))
    (.of_forall fun e ↦ mul_self_nonneg (truncMassBCF j M e))]
  refine lintegral_congr fun e ↦ ?_
  change min (cellMassCoord j e) (M : ℝ≥0∞) ^ 2 =
    ENNReal.ofReal ((min (cellMassCoord j e) (M : ℝ≥0∞)).toReal *
      (min (cellMassCoord j e) (M : ℝ≥0∞)).toReal)
  rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (hfin e), sq]

lemma ennreal_eq_iSup_min_nat (x : ℝ≥0∞) : x = ⨆ M : ℕ, min x (M : ℝ≥0∞) := by
  apply le_antisymm
  · by_cases htop : x = ∞
    · rw [htop, top_le_iff, iSup_eq_top]
      intro b hb
      obtain ⟨M, hM⟩ := exists_nat_gt b.toReal
      refine ⟨M, ?_⟩
      rw [min_eq_right le_top, ← ENNReal.ofReal_toReal hb.ne, ← ENNReal.ofReal_natCast]
      exact (ENNReal.ofReal_lt_ofReal_iff (ENNReal.toReal_nonneg.trans_lt hM)).mpr hM
    · obtain ⟨M, hM⟩ := exists_nat_gt x.toReal
      refine le_iSup_of_le M ?_
      rw [min_eq_left]
      rw [← ENNReal.ofReal_toReal htop, ← ENNReal.ofReal_natCast]
      exact ENNReal.ofReal_le_ofReal hM.le
  · exact iSup_le fun M ↦ min_le_left _ _

lemma ennreal_sq_eq_iSup_min_sq_nat (x : ℝ≥0∞) :
    x ^ 2 = ⨆ M : ℕ, min x (M : ℝ≥0∞) ^ 2 := by
  apply le_antisymm
  · by_cases htop : x = ∞
    · rw [htop, ENNReal.top_pow (by decide : 2 ≠ 0), top_le_iff, iSup_eq_top]
      intro b hb
      obtain ⟨M, hM⟩ := exists_nat_gt (max b.toReal 1)
      refine ⟨M, ?_⟩
      rw [min_eq_right le_top]
      have h1 : (1 : ℝ) < (M : ℝ) := (le_max_right _ _).trans_lt hM
      have hb_lt : b.toReal < (M : ℝ) ^ 2 := by nlinarith [le_max_left b.toReal 1]
      rw [← ENNReal.ofReal_toReal hb.ne, ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_pow (by positivity)]
      exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr hb_lt
    · obtain ⟨M, hM⟩ := exists_nat_gt x.toReal
      refine le_iSup_of_le M ?_
      rw [min_eq_left]
      rw [← ENNReal.ofReal_toReal htop, ← ENNReal.ofReal_natCast]
      exact ENNReal.ofReal_le_ofReal hM.le
  · exact iSup_le fun M ↦ by gcongr; exact min_le_left _ _

/-! ### Section 2: Compact mass-capped cylinders and validity of limit codes -/

/-- Cylinder of field codes whose `j`-th cell is a valid code of mass at most `N`. -/
def validCellCap (d : ℕ) (j : Grid d) (N : ℝ≥0) : Set (CellSpace d) :=
  {e | e j ∈ cellCode '' {μ : FiniteMeasure (UnitCell d) | μ.mass ≤ N}}

theorem isClosed_validCellCap (d : ℕ) (j : Grid d) (N : ℝ≥0) :
    IsClosed (validCellCap d j N) :=
  (code_cap_compact (X := UnitCell d) N).isClosed.preimage (continuous_apply j)

theorem validCellCap_subset_valid (d : ℕ) (j : Grid d) (N : ℝ≥0) :
    validCellCap d j N ⊆ {e | e j ∈ Set.range (cellCode (X := UnitCell d))} := by
  rintro e ⟨μ, _, hμ⟩
  exact ⟨μ, hμ⟩

/-- Under weak convergence `Q n → R` on `CellSpace d`, if each `Q n` is a.s. supported on
valid codes at every cell `j : Grid d` and has uniformly bounded expected cell mass `≤ c < ∞`,
then `R` is a.s. supported on valid codes at every `j : Grid d`. -/
theorem valid_limit_codes_of_bound {d : ℕ}
    {Q : ℕ → ProbabilityMeasure (CellSpace d)} {R : ProbabilityMeasure (CellSpace d)}
    (hQ : Tendsto Q atTop (𝓝 R))
    (hvalid : ∀ n, ∀ᵐ e ∂(Q n : Measure (CellSpace d)),
      ∀ j : Grid d, e j ∈ Set.range (cellCode (X := UnitCell d)))
    {c : ℝ≥0∞} (hc : c ≠ ∞)
    (hmass : ∀ n (j : Grid d),
      (∫⁻ e, decodeCell (e j) Set.univ ∂(Q n : Measure (CellSpace d))) ≤ c) :
    ∀ᵐ e ∂(R : Measure (CellSpace d)),
      ∀ j : Grid d, e j ∈ Set.range (cellCode (X := UnitCell d)) := by
  rw [ae_all_iff]
  intro j
  let V : Set (CellSpace d) := {e | e j ∈ Set.range (cellCode (X := UnitCell d))}
  have hV_meas : MeasurableSet V :=
    (code_range_measurable (X := UnitCell d)).preimage (measurable_pi_apply j)
  have hbound : ∀ N : ℕ, 0 < N →
      (1 : ℝ≥0∞) - c / (N : ℝ≥0∞) ≤ (R : Measure (CellSpace d)) V := by
    intro N hN
    let K : Set (CellSpace d) := validCellCap d j (N : ℝ≥0)
    have hK_closed : IsClosed K := isClosed_validCellCap d j (N : ℝ≥0)
    have hK_meas : MeasurableSet K := hK_closed.measurableSet
    have hQn_lower : ∀ n : ℕ,
        (1 : ℝ≥0∞) - c / (N : ℝ≥0∞) ≤ (Q n : Measure (CellSpace d)) K := by
      intro n
      have hbad_le : (Q n : Measure (CellSpace d)) Kᶜ ≤
          (Q n : Measure (CellSpace d)) {e | (N : ℝ≥0∞) ≤ decodeCell (e j) Set.univ} := by
        refine measure_mono_ae ?_
        filter_upwards [hvalid n] with e he hnotK
        rcases he j with ⟨μ, hμ⟩
        change (N : ℝ≥0∞) ≤ decodeCell (e j) Set.univ
        rw [← hμ]
        change (N : ℝ≥0∞) ≤ decodeCell (testCode (μ : Measure (UnitCell d))) Set.univ
        rw [decodeCell_code]
        by_contra hlt
        apply hnotK
        refine ⟨μ, ?_, hμ⟩
        change μ.mass ≤ (N : ℝ≥0)
        have hlt' : (μ : Measure (UnitCell d)) Set.univ < (N : ℝ≥0∞) := lt_of_not_ge hlt
        have h1 := ENNReal.toNNReal_mono (ENNReal.natCast_ne_top N) hlt'.le
        rw [ENNReal.toNNReal_natCast] at h1
        exact h1
      have hmarkov : (N : ℝ≥0∞) * (Q n : Measure (CellSpace d)) Kᶜ ≤ c := by
        calc
          (N : ℝ≥0∞) * (Q n : Measure (CellSpace d)) Kᶜ
              ≤ (N : ℝ≥0∞) * (Q n : Measure (CellSpace d))
                  {e | (N : ℝ≥0∞) ≤ decodeCell (e j) Set.univ} := by gcongr
          _ ≤ ∫⁻ e, decodeCell (e j) Set.univ ∂(Q n : Measure (CellSpace d)) :=
                mul_meas_ge_le_lintegral₀
                  ((Measure.measurable_coe MeasurableSet.univ).comp
                    (measurable_decodeCell.comp (measurable_pi_apply j))).aemeasurable (N : ℝ≥0∞)
          _ ≤ c := hmass n j
      have hcompl : (Q n : Measure (CellSpace d)) Kᶜ ≤ c / (N : ℝ≥0∞) :=
        (ENNReal.le_div_iff_mul_le (Or.inl (Nat.cast_ne_zero.mpr hN.ne'))
          (Or.inl (ENNReal.natCast_ne_top N))).mpr (by rwa [mul_comm])
      have hsum : (Q n : Measure (CellSpace d)) K + (Q n : Measure (CellSpace d)) Kᶜ = 1 := by
        rw [measure_add_measure_compl hK_meas, measure_univ]
      exact tsub_le_iff_right.mpr (by calc
        (1 : ℝ≥0∞) = (Q n : Measure (CellSpace d)) K + (Q n : Measure (CellSpace d)) Kᶜ := hsum.symm
        _ ≤ (Q n : Measure (CellSpace d)) K + c / (N : ℝ≥0∞) := by gcongr)
    have hport := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hQ hK_closed
    have hconst : (1 : ℝ≥0∞) - c / (N : ℝ≥0∞) ≤
        limsup (fun n ↦ (Q n : Measure (CellSpace d)) K) atTop := by
      have h1 := limsup_le_limsup (f := (atTop : Filter ℕ))
        (u := fun _ : ℕ ↦ (1 : ℝ≥0∞) - c / (N : ℝ≥0∞))
        (v := fun n ↦ (Q n : Measure (CellSpace d)) K) (.of_forall hQn_lower)
      simpa only [limsup_const] using h1
    exact hconst.trans (hport.trans (measure_mono (validCellCap_subset_valid d j (N : ℝ≥0))))
  have hRV_one : (1 : ℝ≥0∞) ≤ (R : Measure (CellSpace d)) V := by
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    obtain ⟨N, hN⟩ := exists_nat_gt (c.toReal / (ε : ℝ))
    have hε_pos : (0 : ℝ) < (ε : ℝ) := NNReal.coe_pos.mpr hε
    have hNpos : 0 < N := by
      have hnn : 0 ≤ c.toReal / (ε : ℝ) := div_nonneg ENNReal.toReal_nonneg hε_pos.le
      exact_mod_cast hnn.trans_lt hN
    have hdiv : c / (N : ℝ≥0∞) ≤ (ε : ℝ≥0∞) := by
      rw [ENNReal.div_le_iff (Nat.cast_ne_zero.mpr hNpos.ne') (ENNReal.natCast_ne_top N)]
      rw [← ENNReal.ofReal_toReal hc, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul hε_pos.le]
      refine ENNReal.ofReal_le_ofReal ?_
      have := (div_lt_iff₀ hε_pos).mp hN
      linarith
    have h1 := tsub_le_iff_right.mp (hbound N hNpos)
    calc
      (1 : ℝ≥0∞) ≤ (R : Measure (CellSpace d)) V + c / (N : ℝ≥0∞) := h1
      _ ≤ (R : Measure (CellSpace d)) V + (ε : ℝ≥0∞) := by gcongr
  have hcompl0 : (R : Measure (CellSpace d)) Vᶜ = 0 := by
    have hsum : (R : Measure (CellSpace d)) V + (R : Measure (CellSpace d)) Vᶜ = 1 := by
      rw [measure_add_measure_compl hV_meas, measure_univ]
    have hRV_eq : (R : Measure (CellSpace d)) V = 1 := le_antisymm prob_le_one hRV_one
    rw [hRV_eq] at hsum
    exact (ENNReal.add_right_inj ENNReal.one_ne_top).mp (by rw [add_zero]; exact hsum)
  exact ae_iff.mpr hcompl0

/-- Specialization of `valid_limit_codes_of_bound` to uniform expected cell mass `≤ 1`. -/
theorem valid_limit_codes {d : ℕ}
    {Q : ℕ → ProbabilityMeasure (CellSpace d)} {R : ProbabilityMeasure (CellSpace d)}
    (hQ : Tendsto Q atTop (𝓝 R))
    (hvalid : ∀ n, ∀ᵐ e ∂(Q n : Measure (CellSpace d)),
      ∀ j : Grid d, e j ∈ Set.range (cellCode (X := UnitCell d)))
    (hmass : ∀ n (j : Grid d),
      (∫⁻ e, decodeCell (e j) Set.univ ∂(Q n : Measure (CellSpace d))) ≤ 1) :
    ∀ᵐ e ∂(R : Measure (CellSpace d)),
      ∀ j : Grid d, e j ∈ Set.range (cellCode (X := UnitCell d)) :=
  valid_limit_codes_of_bound hQ hvalid ENNReal.one_ne_top hmass

/-! ### Section 3: Limiting first- and second-moment bounds and equality -/

lemma lintegral_min_cellMassCoord_le_of_tendsto {d : ℕ}
    {Q : ℕ → ProbabilityMeasure (CellSpace d)} {R : ProbabilityMeasure (CellSpace d)}
    (hQ : Tendsto Q atTop (𝓝 R))
    (hvalid : ∀ n, ∀ᵐ e ∂(Q n : Measure (CellSpace d)),
      ∀ j : Grid d, e j ∈ Set.range (cellCode (X := UnitCell d)))
    {c : ℝ≥0∞} (j : Grid d)
    (hlim : ∀ᶠ n in atTop,
      (∫⁻ e, decodeCell (e j) Set.univ ∂(Q n : Measure (CellSpace d))) ≤ c)
    (M : ℕ) :
    (∫⁻ e, min (cellMassCoord j e) (M : ℝ≥0∞) ∂(R : Measure (CellSpace d))) ≤ c := by
  have htend_real :
      Tendsto (fun n ↦ ∫ e, truncMassBCF j M e ∂(Q n : Measure (CellSpace d)))
        atTop (𝓝 (∫ e, truncMassBCF j M e ∂(R : Measure (CellSpace d)))) :=
    ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hQ (truncMassBCF j M)
  have htend :
      Tendsto (fun n ↦ ∫⁻ e, min (cellMassCoord j e) (M : ℝ≥0∞) ∂(Q n : Measure (CellSpace d)))
        atTop (𝓝 (∫⁻ e, min (cellMassCoord j e) (M : ℝ≥0∞) ∂(R : Measure (CellSpace d)))) := by
    simp_rw [lintegral_truncMass_eq_ofReal_integral]
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp htend_real
  refine le_of_tendsto htend ?_
  filter_upwards [hlim] with n hn
  have hle : (∫⁻ e, min (cellMassCoord j e) (M : ℝ≥0∞) ∂(Q n : Measure (CellSpace d))) ≤
      ∫⁻ e, decodeCell (e j) Set.univ ∂(Q n : Measure (CellSpace d)) := by
    refine lintegral_mono_ae ?_
    filter_upwards [hvalid n] with e he
    rw [decodeCell_univ_eq_code_empty_zero (he j)]
    exact min_le_left _ _
  exact hle.trans hn

/-- Under the hypotheses of `valid_limit_codes_of_bound`, the limiting expected cell mass
at every `j : Grid d` is at most `c`. -/
theorem limit_mass_lintegral_le {d : ℕ}
    {Q : ℕ → ProbabilityMeasure (CellSpace d)} {R : ProbabilityMeasure (CellSpace d)}
    (hQ : Tendsto Q atTop (𝓝 R))
    (hvalid : ∀ n, ∀ᵐ e ∂(Q n : Measure (CellSpace d)),
      ∀ j : Grid d, e j ∈ Set.range (cellCode (X := UnitCell d)))
    {c : ℝ≥0∞} (hc : c ≠ ∞)
    (hmass : ∀ n (j : Grid d),
      (∫⁻ e, decodeCell (e j) Set.univ ∂(Q n : Measure (CellSpace d))) ≤ c)
    (j : Grid d) :
    (∫⁻ e, decodeCell (e j) Set.univ ∂(R : Measure (CellSpace d))) ≤ c := by
  have hR_valid := valid_limit_codes_of_bound hQ hvalid hc hmass
  have heq : (∫⁻ e, decodeCell (e j) Set.univ ∂(R : Measure (CellSpace d))) =
      ∫⁻ e, cellMassCoord j e ∂(R : Measure (CellSpace d)) := by
    refine lintegral_congr_ae ?_
    filter_upwards [hR_valid] with e he
    exact decodeCell_univ_eq_code_empty_zero (he j)
  rw [heq]
  have hsup : (fun e : CellSpace d ↦ cellMassCoord j e) =
      fun e ↦ ⨆ M : ℕ, min (cellMassCoord j e) (M : ℝ≥0∞) :=
    funext fun e ↦ ennreal_eq_iSup_min_nat (cellMassCoord j e)
  rw [hsup, lintegral_iSup]
  · exact iSup_le fun M ↦
      lintegral_min_cellMassCoord_le_of_tendsto hQ hvalid j (.of_forall fun n ↦ hmass n j) M
  · intro M
    exact ((continuous_cellMassCoord j).min continuous_const).measurable
  · intro M₁ M₂ hM e
    exact min_le_min_left _ (Nat.cast_le.mpr hM)

/-- Specialization of `limit_mass_lintegral_le` to uniform expected cell mass `≤ 1`. -/
theorem limit_mass_lintegral_le_one {d : ℕ}
    {Q : ℕ → ProbabilityMeasure (CellSpace d)} {R : ProbabilityMeasure (CellSpace d)}
    (hQ : Tendsto Q atTop (𝓝 R))
    (hvalid : ∀ n, ∀ᵐ e ∂(Q n : Measure (CellSpace d)),
      ∀ j : Grid d, e j ∈ Set.range (cellCode (X := UnitCell d)))
    (hmass : ∀ n (j : Grid d),
      (∫⁻ e, decodeCell (e j) Set.univ ∂(Q n : Measure (CellSpace d))) ≤ 1)
    (j : Grid d) :
    (∫⁻ e, decodeCell (e j) Set.univ ∂(R : Measure (CellSpace d))) ≤ 1 :=
  limit_mass_lintegral_le hQ hvalid ENNReal.one_ne_top hmass j

lemma first_moment_le_one_add_second_moment {d : ℕ} (μ : Measure (CellSpace d))
    [IsProbabilityMeasure μ] {C₂ : ℝ≥0∞} {i : Grid d}
    (hsq : (∫⁻ e, decodeCell (e i) Set.univ ^ 2 ∂μ) ≤ C₂) :
    (∫⁻ e, decodeCell (e i) Set.univ ∂μ) ≤ 1 + C₂ := by
  have hpt : ∀ e : CellSpace d,
      decodeCell (e i) Set.univ ≤ 1 + decodeCell (e i) Set.univ ^ 2 := by
    intro e
    rcases le_total (decodeCell (e i) Set.univ) 1 with h | h
    · exact h.trans (le_add_right le_rfl)
    · have hsq_ge : decodeCell (e i) Set.univ ≤ decodeCell (e i) Set.univ ^ 2 := by
        rw [sq]
        exact le_mul_of_one_le_left zero_le h
      exact hsq_ge.trans (le_add_left le_rfl)
  calc
    ∫⁻ e, decodeCell (e i) Set.univ ∂μ
        ≤ ∫⁻ e, (1 + decodeCell (e i) Set.univ ^ 2) ∂μ := lintegral_mono hpt
    _ = 1 + ∫⁻ e, decodeCell (e i) Set.univ ^ 2 ∂μ := by
          rw [lintegral_add_left measurable_const, lintegral_one, measure_univ]
    _ ≤ 1 + C₂ := by gcongr

/-- Uniform second-moment bounds on cell mass also pass to the weak limit `R`. -/
theorem limit_mass_sq_lintegral_le {d : ℕ}
    {Q : ℕ → ProbabilityMeasure (CellSpace d)} {R : ProbabilityMeasure (CellSpace d)}
    (hQ : Tendsto Q atTop (𝓝 R))
    (hvalid : ∀ n, ∀ᵐ e ∂(Q n : Measure (CellSpace d)),
      ∀ j : Grid d, e j ∈ Set.range (cellCode (X := UnitCell d)))
    {C₂ : ℝ≥0∞} (hC₂ : C₂ ≠ ∞)
    (hsq : ∀ n (j : Grid d),
      (∫⁻ e, decodeCell (e j) Set.univ ^ 2 ∂(Q n : Measure (CellSpace d))) ≤ C₂)
    (j : Grid d) :
    (∫⁻ e, decodeCell (e j) Set.univ ^ 2 ∂(R : Measure (CellSpace d))) ≤ C₂ := by
  have hfirst : ∀ n (i : Grid d),
      (∫⁻ e, decodeCell (e i) Set.univ ∂(Q n : Measure (CellSpace d))) ≤ 1 + C₂ :=
    fun n i ↦ first_moment_le_one_add_second_moment (Q n : Measure (CellSpace d)) (hsq n i)
  have hR_valid := valid_limit_codes_of_bound hQ hvalid
    (ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top, hC₂⟩) hfirst
  have heq : (∫⁻ e, decodeCell (e j) Set.univ ^ 2 ∂(R : Measure (CellSpace d))) =
      ∫⁻ e, cellMassCoord j e ^ 2 ∂(R : Measure (CellSpace d)) := by
    refine lintegral_congr_ae ?_
    filter_upwards [hR_valid] with e he
    change decodeCell (e j) Set.univ ^ 2 = e j ∅ 0 ^ 2
    rw [decodeCell_univ_eq_code_empty_zero (he j)]
  rw [heq]
  have hsup : (fun e : CellSpace d ↦ cellMassCoord j e ^ 2) =
      fun e ↦ ⨆ M : ℕ, min (cellMassCoord j e) (M : ℝ≥0∞) ^ 2 :=
    funext fun e ↦ ennreal_sq_eq_iSup_min_sq_nat (cellMassCoord j e)
  rw [hsup, lintegral_iSup]
  · refine iSup_le fun M ↦ ?_
    have htend_real :
        Tendsto (fun n ↦ ∫ e, truncMassSqBCF j M e ∂(Q n : Measure (CellSpace d)))
          atTop (𝓝 (∫ e, truncMassSqBCF j M e ∂(R : Measure (CellSpace d)))) :=
      ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hQ (truncMassSqBCF j M)
    have htend :
        Tendsto (fun n ↦ ∫⁻ e, min (cellMassCoord j e) (M : ℝ≥0∞) ^ 2 ∂(Q n : Measure (CellSpace d)))
          atTop (𝓝 (∫⁻ e, min (cellMassCoord j e) (M : ℝ≥0∞) ^ 2 ∂(R : Measure (CellSpace d)))) := by
      simp_rw [lintegral_truncMassSq_eq_ofReal_integral]
      exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp htend_real
    refine le_of_tendsto htend (.of_forall fun n ↦ ?_)
    have hle : (∫⁻ e, min (cellMassCoord j e) (M : ℝ≥0∞) ^ 2 ∂(Q n : Measure (CellSpace d))) ≤
        ∫⁻ e, decodeCell (e j) Set.univ ^ 2 ∂(Q n : Measure (CellSpace d)) := by
      refine lintegral_mono_ae ?_
      filter_upwards [hvalid n] with e he
      rw [decodeCell_univ_eq_code_empty_zero (he j)]
      gcongr
      exact min_le_left _ _
    exact hle.trans (hsq n j)
  · intro M
    exact (((continuous_cellMassCoord j).min continuous_const).measurable).pow_const 2
  · intro M₁ M₂ hM e
    have hle : min (cellMassCoord j e) (M₁ : ℝ≥0∞) ≤ min (cellMassCoord j e) (M₂ : ℝ≥0∞) :=
      min_le_min_left _ (Nat.cast_le.mpr hM)
    dsimp only
    rw [sq, sq]
    exact mul_le_mul hle hle zero_le zero_le

lemma ennreal_le_min_add_sq_div (x : ℝ≥0∞) {M : ℕ} (hM : 0 < M) :
    x ≤ min x (M : ℝ≥0∞) + x ^ 2 / (M : ℝ≥0∞) := by
  rcases le_total x (M : ℝ≥0∞) with h | h
  · rw [min_eq_left h]
    exact le_add_right le_rfl
  · refine le_trans ?_ (le_add_left le_rfl)
    rw [ENNReal.le_div_iff_mul_le (Or.inl (Nat.cast_ne_zero.mpr hM.ne'))
      (Or.inl (ENNReal.natCast_ne_top M)), sq]
    gcongr

/-- Under a uniform second-moment bound `≤ C₂ < ∞`, if the expected mass of cell `j` under
`Q n` converges to `m < ∞`, then the limiting expected cell mass under `R` equals `m`. -/
theorem limit_mass_lintegral_eq {d : ℕ}
    {Q : ℕ → ProbabilityMeasure (CellSpace d)} {R : ProbabilityMeasure (CellSpace d)}
    (hQ : Tendsto Q atTop (𝓝 R))
    (hvalid : ∀ n, ∀ᵐ e ∂(Q n : Measure (CellSpace d)),
      ∀ j : Grid d, e j ∈ Set.range (cellCode (X := UnitCell d)))
    {m C₂ : ℝ≥0∞} (hm : m ≠ ∞) (hC₂ : C₂ ≠ ∞)
    (hmean : ∀ j : Grid d,
      Tendsto (fun n ↦ ∫⁻ e, decodeCell (e j) Set.univ ∂(Q n : Measure (CellSpace d)))
        atTop (𝓝 m))
    (hsq : ∀ n (j : Grid d),
      (∫⁻ e, decodeCell (e j) Set.univ ^ 2 ∂(Q n : Measure (CellSpace d))) ≤ C₂)
    (j : Grid d) :
    (∫⁻ e, decodeCell (e j) Set.univ ∂(R : Measure (CellSpace d))) = m := by
  have hfirst : ∀ n (i : Grid d),
      (∫⁻ e, decodeCell (e i) Set.univ ∂(Q n : Measure (CellSpace d))) ≤ 1 + C₂ :=
    fun n i ↦ first_moment_le_one_add_second_moment (Q n : Measure (CellSpace d)) (hsq n i)
  have hR_valid := valid_limit_codes_of_bound hQ hvalid
    (ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top, hC₂⟩) hfirst
  have hR_eq : (∫⁻ e, decodeCell (e j) Set.univ ∂(R : Measure (CellSpace d))) =
      ∫⁻ e, cellMassCoord j e ∂(R : Measure (CellSpace d)) := by
    refine lintegral_congr_ae ?_
    filter_upwards [hR_valid] with e he
    exact decodeCell_univ_eq_code_empty_zero (he j)
  apply le_antisymm
  · refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    have hlt : m < m + (ε : ℝ≥0∞) :=
      ENNReal.lt_add_right hm (ENNReal.coe_ne_zero.mpr hε.ne')
    have hev : ∀ᶠ n in atTop,
        (∫⁻ e, decodeCell (e j) Set.univ ∂(Q n : Measure (CellSpace d))) ≤ m + (ε : ℝ≥0∞) :=
      ((hmean j).eventually (gt_mem_nhds hlt)).mono fun _ h ↦ h.le
    rw [hR_eq]
    have hsup : (fun e : CellSpace d ↦ cellMassCoord j e) =
        fun e ↦ ⨆ M : ℕ, min (cellMassCoord j e) (M : ℝ≥0∞) :=
      funext fun e ↦ ennreal_eq_iSup_min_nat (cellMassCoord j e)
    rw [hsup, lintegral_iSup]
    · exact iSup_le fun M ↦ lintegral_min_cellMassCoord_le_of_tendsto hQ hvalid j hev M
    · intro M
      exact ((continuous_cellMassCoord j).min continuous_const).measurable
    · intro M₁ M₂ hM e
      exact min_le_min_left _ (Nat.cast_le.mpr hM)
  · refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    obtain ⟨M, hM⟩ := exists_nat_gt (C₂.toReal / (ε : ℝ))
    have hε_pos : (0 : ℝ) < (ε : ℝ) := NNReal.coe_pos.mpr hε
    have hMpos : 0 < M := by
      have hnn : 0 ≤ C₂.toReal / (ε : ℝ) := div_nonneg ENNReal.toReal_nonneg hε_pos.le
      exact_mod_cast hnn.trans_lt hM
    have hdiv : C₂ / (M : ℝ≥0∞) ≤ (ε : ℝ≥0∞) := by
      rw [ENNReal.div_le_iff (Nat.cast_ne_zero.mpr hMpos.ne') (ENNReal.natCast_ne_top M)]
      rw [← ENNReal.ofReal_toReal hC₂, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul hε_pos.le]
      refine ENNReal.ofReal_le_ofReal ?_
      have := (div_lt_iff₀ hε_pos).mp hM
      linarith
    have hQn_le : ∀ n : ℕ,
        (∫⁻ e, decodeCell (e j) Set.univ ∂(Q n : Measure (CellSpace d))) ≤
          (∫⁻ e, min (cellMassCoord j e) (M : ℝ≥0∞) ∂(Q n : Measure (CellSpace d))) +
            C₂ / (M : ℝ≥0∞) := by
      intro n
      have hpt : ∀ᵐ e ∂(Q n : Measure (CellSpace d)),
          decodeCell (e j) Set.univ ≤
            min (cellMassCoord j e) (M : ℝ≥0∞) + decodeCell (e j) Set.univ ^ 2 / (M : ℝ≥0∞) := by
        filter_upwards [hvalid n] with e he
        have h1 := ennreal_le_min_add_sq_div (decodeCell (e j) Set.univ) hMpos
        rwa [decodeCell_univ_eq_code_empty_zero (he j)] at h1 ⊢
      have hdiv_meas : Measurable (fun e : CellSpace d ↦ decodeCell (e j) Set.univ ^ 2 / (M : ℝ≥0∞)) :=
        (((Measure.measurable_coe MeasurableSet.univ).comp
          (measurable_decodeCell.comp (measurable_pi_apply j))).pow_const 2).div_const (M : ℝ≥0∞)
      calc
        ∫⁻ e, decodeCell (e j) Set.univ ∂(Q n : Measure (CellSpace d))
            ≤ ∫⁻ e, (min (cellMassCoord j e) (M : ℝ≥0∞) +
                decodeCell (e j) Set.univ ^ 2 / (M : ℝ≥0∞)) ∂(Q n : Measure (CellSpace d)) :=
              lintegral_mono_ae hpt
        _ = (∫⁻ e, min (cellMassCoord j e) (M : ℝ≥0∞) ∂(Q n : Measure (CellSpace d))) +
              (∫⁻ e, decodeCell (e j) Set.univ ^ 2 ∂(Q n : Measure (CellSpace d))) / (M : ℝ≥0∞) := by
              rw [lintegral_add_right _ hdiv_meas]
              congr 1
              simp_rw [div_eq_mul_inv]
              exact lintegral_mul_const _ (((Measure.measurable_coe MeasurableSet.univ).comp
                (measurable_decodeCell.comp (measurable_pi_apply j))).pow_const 2)
        _ ≤ (∫⁻ e, min (cellMassCoord j e) (M : ℝ≥0∞) ∂(Q n : Measure (CellSpace d))) +
              C₂ / (M : ℝ≥0∞) := by
              have hq := hsq n j
              gcongr
    have htend_real :
        Tendsto (fun n ↦ ∫ e, truncMassBCF j M e ∂(Q n : Measure (CellSpace d)))
          atTop (𝓝 (∫ e, truncMassBCF j M e ∂(R : Measure (CellSpace d)))) :=
      ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hQ (truncMassBCF j M)
    have htend_trunc :
        Tendsto (fun n ↦ ∫⁻ e, min (cellMassCoord j e) (M : ℝ≥0∞) ∂(Q n : Measure (CellSpace d)))
          atTop (𝓝 (∫⁻ e, min (cellMassCoord j e) (M : ℝ≥0∞) ∂(R : Measure (CellSpace d)))) := by
      simp_rw [lintegral_truncMass_eq_ofReal_integral]
      exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp htend_real
    have htend_rhs :
        Tendsto (fun n ↦
          (∫⁻ e, min (cellMassCoord j e) (M : ℝ≥0∞) ∂(Q n : Measure (CellSpace d))) +
            C₂ / (M : ℝ≥0∞))
          atTop (𝓝 ((∫⁻ e, min (cellMassCoord j e) (M : ℝ≥0∞) ∂(R : Measure (CellSpace d))) +
            C₂ / (M : ℝ≥0∞))) :=
      htend_trunc.add tendsto_const_nhds
    have hm_le : m ≤
        (∫⁻ e, min (cellMassCoord j e) (M : ℝ≥0∞) ∂(R : Measure (CellSpace d))) +
          C₂ / (M : ℝ≥0∞) :=
      le_of_tendsto_of_tendsto (hmean j) htend_rhs (.of_forall hQn_le)
    calc
      m ≤ (∫⁻ e, min (cellMassCoord j e) (M : ℝ≥0∞) ∂(R : Measure (CellSpace d))) +
            C₂ / (M : ℝ≥0∞) := hm_le
      _ ≤ (∫⁻ e, cellMassCoord j e ∂(R : Measure (CellSpace d))) + (ε : ℝ≥0∞) :=
            add_le_add (lintegral_mono fun _ ↦ min_le_left _ _) hdiv
      _ = (∫⁻ e, decodeCell (e j) Set.univ ∂(R : Measure (CellSpace d))) + (ε : ℝ≥0∞) := by
            rw [hR_eq]

/-- If the expected cell masses converge to `1` under a uniform second-moment bound, then
`R ⊗ₘ cellKernel d` is a probability measure. -/
theorem limit_compProd_isProbabilityMeasure {d : ℕ}
    {Q : ℕ → ProbabilityMeasure (CellSpace d)} {R : ProbabilityMeasure (CellSpace d)}
    (hQ : Tendsto Q atTop (𝓝 R))
    (hvalid : ∀ n, ∀ᵐ e ∂(Q n : Measure (CellSpace d)),
      ∀ j : Grid d, e j ∈ Set.range (cellCode (X := UnitCell d)))
    {C₂ : ℝ≥0∞} (hC₂ : C₂ ≠ ∞)
    (hmean : ∀ j : Grid d,
      Tendsto (fun n ↦ ∫⁻ e, decodeCell (e j) Set.univ ∂(Q n : Measure (CellSpace d)))
        atTop (𝓝 1))
    (hsq : ∀ n (j : Grid d),
      (∫⁻ e, decodeCell (e j) Set.univ ^ 2 ∂(Q n : Measure (CellSpace d))) ≤ C₂) :
    IsProbabilityMeasure ((R : Measure (CellSpace d)) ⊗ₘ cellKernel d) := by
  refine ⟨?_⟩
  rw [Measure.compProd_apply MeasurableSet.univ]
  have hslice : ∀ e : CellSpace d,
      cellKernel d e (Prod.mk e ⁻¹' Set.univ) = decodeCell (e 0) Set.univ := fun _ ↦ rfl
  simp_rw [hslice]
  exact limit_mass_lintegral_eq hQ hvalid ENNReal.one_ne_top hC₂ hmean hsq 0

end

end SharpTorus
