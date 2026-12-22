module

public import Torus.Line
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Order.Compact
public import Torus.Compat

@[expose] public section

namespace SharpTorus

open OMA.S_arxiv_2307_10325
open MeasureTheory

open scoped Interval ENNReal NNReal

noncomputable section

/-- Density `g dx` restricted to the line segment `[0,r]`. -/
def lineSource (g : ℝ → ℝ) (r : ℝ) : Measure ℝ :=
  (volume.withDensity fun x => ENNReal.ofReal (g x)).restrict (Set.Icc 0 r)

/-- The uniform target density `(∫_0^r g)/r` on `[0,r]`. -/
def lineTarget (g : ℝ → ℝ) (r : ℝ) : Measure ℝ :=
  ENNReal.ofReal (lineCumulative g r / r) • volume.restrict (Set.Icc 0 r)

lemma lineSource_apply {g : ℝ → ℝ} (hg_nonneg : ∀ x, 0 ≤ g x)
    (hg : Integrable g volume) {r : ℝ} {s : Set ℝ} (hs : MeasurableSet s) :
    lineSource g r s = ENNReal.ofReal (∫ x in s ∩ Set.Icc 0 r, g x) := by
  unfold lineSource
  rw [Measure.restrict_apply hs]
  rw [withDensity_apply _ (hs.inter measurableSet_Icc)]
  exact (ofReal_integral_eq_lintegral_ofReal
    (hg.integrableOn) (ae_of_all _ hg_nonneg)).symm

lemma lineSource_isFiniteMeasure {g : ℝ → ℝ} (hg : Integrable g volume) (r : ℝ) :
    IsFiniteMeasure (lineSource g r) := by
  constructor
  have hfinite : ∫⁻ x, ENNReal.ofReal (g x) ∂volume < ∞ :=
    hg.lintegral_lt_top
  unfold lineSource
  rw [Measure.restrict_apply MeasurableSet.univ]
  rw [Set.univ_inter]
  rw [withDensity_apply _ measurableSet_Icc]
  exact lt_of_le_of_lt (setLIntegral_le_lintegral _ _) hfinite

lemma lineCumulative_eq_setIntegral {g : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t) :
    lineCumulative g t = ∫ x in Set.Icc 0 t, g x := by
  unfold lineCumulative
  rw [intervalIntegral.integral_of_le ht]
  exact (integral_Icc_eq_integral_Ioc).symm

lemma lineSource_univ {g : ℝ → ℝ} (hg_nonneg : ∀ x, 0 ≤ g x)
    (hg : Integrable g volume) {r : ℝ} (hr : 0 ≤ r) :
    lineSource g r Set.univ = ENNReal.ofReal (lineCumulative g r) := by
  rw [lineSource_apply hg_nonneg hg MeasurableSet.univ]
  have hset : Set.univ ∩ Set.Icc 0 r = Set.Icc 0 r := by simp
  rw [hset, ← lineCumulative_eq_setIntegral hr]

lemma lineSource_eq_zero_of_total_zero {g : ℝ → ℝ} (hg_nonneg : ∀ x, 0 ≤ g x)
    (hg : Integrable g volume) {r : ℝ} (hr : 0 ≤ r)
    (h0 : lineCumulative g r = 0) : lineSource g r = 0 := by
  have hsrc : lineSource g r Set.univ = 0 := by
    rw [lineSource_univ hg_nonneg hg hr, h0]
    simp
  exact Measure.measure_univ_eq_zero.mp hsrc

lemma lineMap_eq_on_Icc {g : ℝ → ℝ} (hg_nonneg : ∀ x, 0 ≤ g x)
    (hg : Integrable g volume) {r : ℝ} (hr : 0 < r)
    (hT : 0 < lineCumulative g r) {t : ℝ} (ht0 : 0 ≤ t) (htr : t ≤ r) :
    lineMap g r t = r * lineCumulative g t / lineCumulative g r := by
  have hF0 : 0 ≤ lineCumulative g t := lineCumulative_nonneg hg_nonneg ht0
  have hFt : lineCumulative g t ≤ lineCumulative g r :=
    lineCumulative_mono hg_nonneg hg ht0 htr
  have hnonneg : 0 ≤ r * lineCumulative g t / lineCumulative g r :=
    div_nonneg (mul_nonneg hr.le hF0) hT.le
  have hle : r * lineCumulative g t / lineCumulative g r ≤ r := by
    rw [div_le_iff₀ hT]
    exact mul_le_mul_of_nonneg_left hFt hr.le
  unfold lineMap
  rw [min_eq_right hle, max_eq_right hnonneg]

lemma lineSource_Icc {g : ℝ → ℝ} (hg_nonneg : ∀ x, 0 ≤ g x)
    (hg : Integrable g volume) {r a : ℝ} (ha0 : 0 ≤ a) (har : a ≤ r) :
    lineSource g r (Set.Icc 0 a) = ENNReal.ofReal (lineCumulative g a) := by
  rw [lineSource_apply hg_nonneg hg measurableSet_Icc]
  have hset : Set.Icc 0 a ∩ Set.Icc 0 r = Set.Icc 0 a := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_Icc]
    constructor
    · exact fun h => h.1
    · intro h
      exact ⟨h, ⟨h.1, h.2.trans har⟩⟩
  rw [hset, ← lineCumulative_eq_setIntegral ha0]

lemma lineTarget_Iic_of_nonpos {g : ℝ → ℝ} {r z : ℝ} (hz : z < 0) :
    lineTarget g r (Set.Iic z) = 0 := by
  unfold lineTarget
  rw [Measure.smul_apply, Measure.restrict_apply measurableSet_Iic, smul_eq_mul]
  have hempty : Set.Iic z ∩ Set.Icc 0 r = ∅ := by
    ext x
    constructor
    · rintro ⟨hxz, hx0, _hxr⟩
      simp only [Set.mem_Iic] at hxz
      linarith
    · intro hx
      simp at hx
  rw [hempty]
  simp

lemma lineTarget_Iic_of_mem {g : ℝ → ℝ} {r z : ℝ} (hz0 : 0 ≤ z) (hzr : z ≤ r) :
    lineTarget g r (Set.Iic z) =
      ENNReal.ofReal (z * lineCumulative g r / r) := by
  unfold lineTarget
  rw [Measure.smul_apply, Measure.restrict_apply measurableSet_Iic, smul_eq_mul]
  have hset : Set.Iic z ∩ Set.Icc 0 r = Set.Icc 0 z := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc]
    constructor
    · exact fun h => ⟨h.2.1, h.1⟩
    · intro h
      exact ⟨h.2, h.1, h.2.trans hzr⟩
  rw [hset, Real.volume_Icc]
  simp only [sub_zero]
  rw [← ENNReal.ofReal_mul' hz0]
  congr 1
  ring

lemma lineTarget_Iic_of_le_r {g : ℝ → ℝ} {r z : ℝ} (hr : 0 < r) (hzr : r ≤ z) :
    lineTarget g r (Set.Iic z) =
      ENNReal.ofReal (lineCumulative g r) := by
  unfold lineTarget
  rw [Measure.smul_apply, Measure.restrict_apply measurableSet_Iic, smul_eq_mul]
  have hset : Set.Iic z ∩ Set.Icc 0 r = Set.Icc 0 r := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc]
    constructor
    · exact fun h => h.2
    · intro h
      exact ⟨h.2.trans hzr, h⟩
  rw [hset, Real.volume_Icc]
  simp only [sub_zero]
  rw [← ENNReal.ofReal_mul' hr.le]
  congr 1
  field_simp [hr.ne']

lemma lineMap_preimage_Iic_eq_Icc {g : ℝ → ℝ} (hg_nonneg : ∀ x, 0 ≤ g x)
    (hg : Integrable g volume) {r z : ℝ} (hr : 0 < r)
    (hT : 0 < lineCumulative g r) (hz0 : 0 ≤ z) (hzr : z < r) :
    ∃ tstar ∈ Set.Icc (0 : ℝ) r,
      lineCumulative g tstar = z * lineCumulative g r / r ∧
      (lineMap g r ⁻¹' Set.Iic z) ∩ Set.Icc 0 r = Set.Icc 0 tstar := by
  let c : ℝ := z * lineCumulative g r / r
  have hTle : 0 ≤ lineCumulative g r := hT.le
  have hc0 : 0 ≤ c := by
    dsimp [c]
    positivity
  have hc_lt : c < lineCumulative g r := by
    have hzdiv : z / r < 1 := (div_lt_one hr).mpr hzr
    have hmul : (z / r) * lineCumulative g r <
        lineCumulative g r := by
      simpa using mul_lt_mul_of_pos_right hzdiv hT
    have hc_eq : c = (z / r) * lineCumulative g r := by
      dsimp [c]
      field_simp [hr.ne']
    rw [hc_eq]
    exact hmul
  let S : Set ℝ := {t | t ∈ Set.Icc (0 : ℝ) r ∧ lineCumulative g t ≤ c}
  have hS_closed : IsClosed S := by
    have hIcc : IsClosed (Set.Icc (0 : ℝ) r) := isClosed_Icc
    have hsub : IsClosed {t : ℝ | lineCumulative g t ≤ c} :=
      isClosed_le (lineCumulative_continuous hg) continuous_const
    have heq : S = Set.Icc (0 : ℝ) r ∩ {t : ℝ | lineCumulative g t ≤ c} := by
      ext t
      simp [S]
    rw [heq]
    exact hIcc.inter hsub
  have hS_nonempty : S.Nonempty := by
    refine ⟨0, ?_⟩
    constructor
    · exact Set.left_mem_Icc.mpr hr.le
    · rw [lineCumulative_zero]
      exact hc0
  have hS_compact : IsCompact S :=
    IsCompact.of_isClosed_subset isCompact_Icc hS_closed (fun t ht => ht.1)
  obtain ⟨tstar, htstar⟩ := hS_compact.exists_isGreatest hS_nonempty
  have htstar_Icc : tstar ∈ Set.Icc (0 : ℝ) r := htstar.1.1
  have htstar_le_c : lineCumulative g tstar ≤ c := htstar.1.2
  have htstar_ge : ∀ t ∈ S, t ≤ tstar := htstar.2
  have hF_tstar : lineCumulative g tstar = c := by
    refine le_antisymm htstar_le_c ?_
    by_contra hnot
    have hlt : lineCumulative g tstar < c := lt_of_not_ge hnot
    have htstar_lt_r : tstar < r := by
      rcases lt_or_eq_of_le htstar_Icc.2 with hlt_r | heq
      · exact hlt_r
      · exfalso
        have hle : lineCumulative g r ≤ c := by
          simpa [heq] using htstar_le_c
        linarith
    have hcontOn : ContinuousOn (lineCumulative g)
        (Set.Icc tstar r) := (lineCumulative_continuous hg).continuousOn
    have hmem : c ∈ Set.Ioo (lineCumulative g tstar)
        (lineCumulative g r) := ⟨hlt, hc_lt⟩
    obtain ⟨t, htIoo, hFt⟩ :=
      intermediate_value_Ioo (le_of_lt htstar_lt_r) hcontOn hmem
    have ht0 : 0 ≤ t := le_trans htstar_Icc.1 (le_of_lt htIoo.1)
    have htr : t ≤ r := le_of_lt htIoo.2
    have htS : t ∈ S := ⟨⟨ht0, htr⟩, le_of_eq hFt⟩
    exact (not_lt_of_ge (htstar_ge t htS)) htIoo.1
  refine ⟨tstar, htstar_Icc, hF_tstar, ?_⟩
  ext s
  constructor
  · rintro ⟨hsMap, hsIcc⟩
    have hs0 : 0 ≤ s := hsIcc.1
    have hsr : s ≤ r := hsIcc.2
    refine ⟨hs0, ?_⟩
    have hmap_eq := lineMap_eq_on_Icc hg_nonneg hg hr hT hs0 hsr
    have h1 : r * lineCumulative g s / lineCumulative g r ≤ z := by
      simpa [hmap_eq] using hsMap
    have h2 : r * lineCumulative g s ≤ z * lineCumulative g r :=
      (div_le_iff₀ hT).mp h1
    have h3 : lineCumulative g s ≤ c := by
      dsimp [c]
      rw [le_div_iff₀ hr]
      nlinarith [h2]
    exact htstar_ge s ⟨hsIcc, h3⟩
  · intro hs
    have hs0 : 0 ≤ s := hs.1
    have hstr : s ≤ tstar := hs.2
    have hsIcc : s ∈ Set.Icc (0 : ℝ) r :=
      ⟨hs0, hstr.trans htstar_Icc.2⟩
    have hFs : lineCumulative g s ≤ lineCumulative g tstar :=
      lineCumulative_mono hg_nonneg hg hs0 hstr
    have hFsc : lineCumulative g s ≤ c := by
      simpa [hF_tstar] using hFs
    refine ⟨?_, hsIcc⟩
    rw [Set.mem_preimage, Set.mem_Iic]
    rw [lineMap_eq_on_Icc hg_nonneg hg hr hT hs0 hsIcc.2]
    rw [div_le_iff₀ hT]
    have hle : lineCumulative g s ≤ c := hFsc
    have : lineCumulative g s * r ≤ z * lineCumulative g r := by
      dsimp [c] at hle
      exact (le_div_iff₀ hr).mp hle
    nlinarith [this]

/-- The clamped cumulative line map pushes the density `g` on `[0,r]` to
the uniform density with the same total mass. -/
lemma lineMap_pushforward_uniform {g : ℝ → ℝ} (hg_nonneg : ∀ x, 0 ≤ g x)
    (hg : Integrable g volume) {r : ℝ} (hr : 0 < r) :
    Measure.map (lineMap g r) (lineSource g r) = lineTarget g r := by
  by_cases hT0 : lineCumulative g r = 0
  · have hsrc : lineSource g r = 0 :=
      lineSource_eq_zero_of_total_zero hg_nonneg hg hr.le hT0
    have htar : lineTarget g r = 0 := by
      unfold lineTarget
      rw [hT0]
      simp
    rw [hsrc, htar]
    simp
  · have hTle : 0 ≤ lineCumulative g r :=
      lineCumulative_total_nonneg hg_nonneg hr.le
    have hT : 0 < lineCumulative g r :=
      lt_of_le_of_ne hTle (Ne.symm hT0)
    have : IsFiniteMeasure (lineSource g r) := lineSource_isFiniteMeasure hg r
    apply map_eq_of_forall_preimage_Iic (lineMap_measurable hg r)
    intro z
    by_cases hz_neg : z < 0
    · have hempty : lineMap g r ⁻¹' Set.Iic z = ∅ := by
        ext t
        constructor
        · intro ht
          have hle : lineMap g r t ≤ z := ht
          have h0 : 0 ≤ lineMap g r t := (lineMap_mem_Icc g r t hr.le).1
          linarith
        · intro ht
          simp at ht
      rw [hempty, measure_empty, lineTarget_Iic_of_nonpos hz_neg]
    · have hz0 : 0 ≤ z := le_of_not_gt hz_neg
      by_cases hzr : z < r
      · obtain ⟨tstar, htstar_Icc, hFstar, hpre⟩ :=
          lineMap_preimage_Iic_eq_Icc hg_nonneg hg hr hT hz0 hzr
        calc
          lineSource g r (lineMap g r ⁻¹' Set.Iic z)
              = ENNReal.ofReal
                  (∫ x in (lineMap g r ⁻¹' Set.Iic z) ∩ Set.Icc 0 r, g x) :=
                lineSource_apply hg_nonneg hg
                  ((lineMap_measurable hg r) measurableSet_Iic)
          _ = ENNReal.ofReal (∫ x in Set.Icc 0 tstar, g x) := by rw [hpre]
          _ = ENNReal.ofReal (lineCumulative g tstar) := by
                rw [← lineCumulative_eq_setIntegral htstar_Icc.1]
          _ = ENNReal.ofReal (z * lineCumulative g r / r) := by rw [hFstar]
          _ = lineTarget g r (Set.Iic z) :=
                (lineTarget_Iic_of_mem hz0 (le_of_lt hzr)).symm
      · have hzr' : r ≤ z := le_of_not_gt hzr
        have hfull : (lineMap g r ⁻¹' Set.Iic z) ∩ Set.Icc 0 r =
            Set.Icc (0 : ℝ) r := by
          ext t
          constructor
          · exact fun ht => ht.2
          · intro ht
            refine ⟨?_, ht⟩
            rw [Set.mem_preimage, Set.mem_Iic]
            exact (lineMap_mem_Icc g r t hr.le).2.trans hzr'
        calc
          lineSource g r (lineMap g r ⁻¹' Set.Iic z)
              = ENNReal.ofReal
                  (∫ x in (lineMap g r ⁻¹' Set.Iic z) ∩ Set.Icc 0 r, g x) :=
                lineSource_apply hg_nonneg hg
                  ((lineMap_measurable hg r) measurableSet_Iic)
          _ = ENNReal.ofReal (∫ x in Set.Icc 0 r, g x) := by rw [hfull]
          _ = ENNReal.ofReal (lineCumulative g r) := by
                rw [lineCumulative_eq_setIntegral hr.le]
          _ = lineTarget g r (Set.Iic z) :=
                (lineTarget_Iic_of_le_r hr hzr').symm

end

end SharpTorus
