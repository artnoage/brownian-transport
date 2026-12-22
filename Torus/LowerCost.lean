module

public import Torus.Minimum
public import Torus.Residual
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Torus.Compat

@[expose] public section

/-! Deterministic compact-support lower bound for the uniform transport cost.

Routes ranked:
1. **Optimal coupling + lintegral coupling mass inequality (used).**  Use
   `minimum_transportCost` on the compact parent support `K` to obtain an
   optimal coupling `π` between `μ.restrict S` and its uniform reference.
   On the bad product set `A × Bᶜ`, the hypothesis forces `dist ≥ r` almost
   everywhere under `π`; hence `r^p * π(A × Bᶜ) ≤ uniformCost`.  Splitting
   the source mass of `A` between target `B` and target `Bᶜ`, and using the
   volume bound on `B`, gives the desired inequality.
2. **Direct coupling lower bound without compactness.**  For every coupling
   one can argue `r^p * (α(A) - ν(B)) ≤ ∫ dist^p` and then take the infimum.
   This avoids `minimum_transportCost` but requires `csInf` lower-bound
   bookkeeping and does not use the optimizer requested in this round.
3. **Dual/Kantorovich certificate.**  Not available in pinned Mathlib and
   would need an optimal-transport duality API.

All estimates are finite-measure statements; no probability normalisation is
used. -/

namespace SharpTorus
open MeasureTheory OMA.S_arxiv_2307_10325
open scoped ENNReal NNReal

noncomputable section

variable {d : ℕ} {S K A B : Set (Vec d)} {μ : Measure (Vec d)}
  {dist : Vec d → Vec d → ℝ} {p r : ℝ}

/-- Deterministic compact-support lower bound: if all points of `A` in `S`
are within distance `< r` of points of `S` only inside `B`, then a small
`B`-volume forces either mass in `A` to be small or the uniform transport
cost to be large. -/
theorem lower_cost
    (hK : IsCompact K) (hs : MeasurableSet S) (hsub : S ⊆ K)
    (hv : volume S ≠ 0) (hf : μ S ≠ ∞)
    (hp : 0 < p) (hr : 0 < r)
    (hc : Continuous (fun z : Vec d × Vec d ↦ dist z.1 z.2))
    (hn : ∀ x y, 0 ≤ dist x y)
    (ha : MeasurableSet A) (hb : MeasurableSet B)
    (hvol : volume.restrict S B ≤
      ENNReal.ofReal ((volume S).toReal / 8))
    (h : ∀ x y, x ∈ S → y ∈ S → x ∈ A → dist x y < r → y ∈ B) :
    ENNReal.ofReal (r ^ p) * (μ.restrict S) A ≤
      ENNReal.ofReal (uniformCost p dist S μ) +
        ENNReal.ofReal (r ^ p) * (μ S / 8) := by
  have hvolTop : volume S ≠ ∞ :=
    measure_ne_top_of_subset hsub hK.measure_lt_top.ne
  let α : Measure (Vec d) := μ.restrict S
  let ν : Measure (Vec d) := (μ S / volume S) • volume.restrict S
  let : IsFiniteMeasure α :=
    ⟨by dsimp [α]; rw [Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.mpr hf⟩
  let : IsFiniteMeasure ν := by
    have hrest : IsFiniteMeasure (volume.restrict S) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.mpr hvolTop⟩
    have hlam : μ S / volume S ≠ ∞ := ENNReal.div_ne_top hf hv
    exact Measure.smul_finite (volume.restrict S) hlam
  have hαS : ∀ᵐ x ∂α, x ∈ S := by
    dsimp [α]
    exact ae_restrict_mem hs
  have hνS : ∀ᵐ y ∂ν, y ∈ S := by
    dsimp [ν]
    exact Measure.ae_smul_measure (ae_restrict_mem hs) _
  have hmass : α Set.univ = ν Set.univ := by
    rw [show α Set.univ = μ S by simp [α]]
    rw [show ν Set.univ = (μ S / volume S) * volume S by
      simp [ν, Measure.smul_apply]]
    exact (ENNReal.div_mul_cancel hv hvolTop).symm
  let N : ℝ≥0 := ⟨(μ S).toReal, ENNReal.toReal_nonneg⟩
  have hN : α.real Set.univ ≤ N := by
    have hαu : α.real Set.univ = (μ S).toReal := by
      simp [α, Measure.real]
    rw [hαu]
    change (μ S).toReal ≤ ((⟨(μ S).toReal, ENNReal.toReal_nonneg⟩ : ℝ≥0) : ℝ)
    exact le_rfl
  obtain ⟨π, hπcap, hπfst, hπsnd, hπobj⟩ :=
    minimum_transportCost (K := K) (p := p) (dist := dist)
      (μ := α) (ν := ν) (N := N) hK hp hc hn
      (hαS.mono fun x hx => hsub hx)
      (hνS.mono fun y hy => hsub hy) hmass hN
  have hπsupp : (π : Measure (Vec d × Vec d)) (K ×ˢ K)ᶜ = 0 :=
    (π.null_iff_toMeasure_null (K ×ˢ K)ᶜ).mp hπcap.2
  have hcont : Continuous (fun z : Vec d × Vec d ↦ dist z.1 z.2 ^ p) :=
    hc.rpow_const (fun _ => Or.inr hp.le)
  have hcost_meas : Measurable (fun z : Vec d × Vec d ↦ dist z.1 z.2 ^ p) :=
    hcont.measurable
  have hint_cost : Integrable (fun z : Vec d × Vec d ↦ dist z.1 z.2 ^ p)
      (π : Measure (Vec d × Vec d)) := by
    obtain ⟨Bnd, hBnd⟩ := (hK.prod hK).bddAbove_image hc.continuousOn
    have hbound : ∀ᵐ z ∂(π : Measure (Vec d × Vec d)),
        dist z.1 z.2 ≤ max Bnd 0 := by
      have hae : ∀ᵐ z ∂(π : Measure (Vec d × Vec d)), z ∈ K ×ˢ K :=
        ae_iff.mpr hπsupp
      filter_upwards [hae] with z hz
      exact (hBnd (Set.mem_image_of_mem
        (fun w : Vec d × Vec d => dist w.1 w.2) hz)).trans (le_max_left Bnd 0)
    exact subplan_cost_integrable hn hp.le hcost_meas hbound
  have hobj_int : ∫ z, dist z.1 z.2 ^ p ∂(π : Measure (Vec d × Vec d)) =
      uniformCost p dist S μ := by
    change ∫ z, dist z.1 z.2 ^ p ∂(π : Measure (Vec d × Vec d)) =
      transportCost p dist α ν
    rw [← hπobj]
    rfl
  have hofReal_int : ENNReal.ofReal (uniformCost p dist S μ) =
      ∫⁻ z : Vec d × Vec d,
        ENNReal.ofReal (dist z.1 z.2 ^ p) ∂(π : Measure (Vec d × Vec d)) := by
    rw [← hobj_int]
    exact ofReal_integral_eq_lintegral_ofReal hint_cost
      (Filter.Eventually.of_forall fun z => Real.rpow_nonneg (hn z.1 z.2) p)
  let E : Set (Vec d × Vec d) := A ×ˢ Bᶜ
  have hEmeas : MeasurableSet E := ha.prod hb.compl
  have hmapfst : Measure.map Prod.fst (π : Measure (Vec d × Vec d)) = α := by
    simpa [Measure.fst] using hπfst
  have hmapsnd : Measure.map Prod.snd (π : Measure (Vec d × Vec d)) = ν := by
    simpa [Measure.snd] using hπsnd
  have hsrcS : ∀ᵐ z ∂(π : Measure (Vec d × Vec d)), z.1 ∈ S :=
    (ae_map_iff measurable_fst.aemeasurable hs).mp (by rw [hmapfst]; exact hαS)
  have htgtS : ∀ᵐ z ∂(π : Measure (Vec d × Vec d)), z.2 ∈ S :=
    (ae_map_iff measurable_snd.aemeasurable hs).mp (by rw [hmapsnd]; exact hνS)
  have hE_ae : ∀ᵐ z ∂(π : Measure (Vec d × Vec d)),
      z ∈ E → ENNReal.ofReal (r ^ p) ≤
        ENNReal.ofReal (dist z.1 z.2 ^ p) := by
    filter_upwards [hsrcS, htgtS] with z hz1 hz2 hzE
    have hge : r ≤ dist z.1 z.2 := by
      by_contra hlt
      rw [not_le] at hlt
      exact hzE.2 (h z.1 z.2 hz1 hz2 hzE.1 hlt)
    exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow hr.le hge hp.le)
  have hRE : ENNReal.ofReal (r ^ p) * (π : Measure (Vec d × Vec d)) E ≤
      ENNReal.ofReal (uniformCost p dist S μ) := by
    have hg : AEMeasurable (fun z : Vec d × Vec d =>
        ENNReal.ofReal (dist z.1 z.2 ^ p))
        ((π : Measure (Vec d × Vec d)).restrict E) :=
      (ENNReal.measurable_ofReal.comp hcost_meas).aemeasurable
    calc
      ENNReal.ofReal (r ^ p) * (π : Measure (Vec d × Vec d)) E
        = ∫⁻ z in E, ENNReal.ofReal (r ^ p)
            ∂(π : Measure (Vec d × Vec d)) := by
          rw [setLIntegral_const]
      _ ≤ ∫⁻ z in E, ENNReal.ofReal (dist z.1 z.2 ^ p)
            ∂(π : Measure (Vec d × Vec d)) :=
          setLIntegral_mono_ae hg hE_ae
      _ ≤ ∫⁻ z : Vec d × Vec d, ENNReal.ofReal (dist z.1 z.2 ^ p)
            ∂(π : Measure (Vec d × Vec d)) :=
          setLIntegral_le_lintegral E _
      _ = ENNReal.ofReal (uniformCost p dist S μ) := hofReal_int.symm
  have hαA_le : α A ≤ ν B + (π : Measure (Vec d × Vec d)) E := by
    have hpre : Prod.fst ⁻¹' A = A ×ˢ (Set.univ : Set (Vec d)) := by
      ext z
      simp
    have h1 : α A = (π : Measure (Vec d × Vec d))
        (A ×ˢ (Set.univ : Set (Vec d))) := by
      rw [← hπfst, Measure.fst_apply ha, hpre]
    have hunion : A ×ˢ (Set.univ : Set (Vec d)) =
        (A ×ˢ B) ∪ (A ×ˢ Bᶜ) := by
      ext z
      simp only [Set.mem_prod, Set.mem_univ, and_true, Set.mem_union,
        Set.mem_compl_iff]
      tauto
    have hdisj : Disjoint (A ×ˢ B) (A ×ˢ Bᶜ) := by
      refine Set.disjoint_left.mpr ?_
      rintro z ⟨_, hzB⟩ ⟨_, hzBc⟩
      exact hzBc hzB
    have hmeas1 : MeasurableSet (A ×ˢ B) := ha.prod hb
    have hmeas2 : MeasurableSet (A ×ˢ Bᶜ) := ha.prod hb.compl
    have hsplit : α A ≤ (π : Measure (Vec d × Vec d)) (A ×ˢ B) +
        (π : Measure (Vec d × Vec d)) E := by
      rw [h1, hunion, measure_union hdisj hmeas2]
    have hAB_le : (π : Measure (Vec d × Vec d)) (A ×ˢ B) ≤ ν B := by
      have hsubAB : A ×ˢ B ⊆ Prod.snd ⁻¹' B := by
        intro z hz
        exact hz.2
      have hle := measure_mono hsubAB (μ := (π : Measure (Vec d × Vec d)))
      have hval : (π : Measure (Vec d × Vec d)) (Prod.snd ⁻¹' B) = ν B := by
        rw [← Measure.snd_apply hb, hπsnd]
      rw [hval] at hle
      exact hle
    calc α A ≤ (π : Measure (Vec d × Vec d)) (A ×ˢ B) +
          (π : Measure (Vec d × Vec d)) E := hsplit
      _ ≤ ν B + (π : Measure (Vec d × Vec d)) E :=
          add_le_add hAB_le le_rfl
  have hvol_div8 : ENNReal.ofReal ((volume S).toReal / 8) = volume S / 8 := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 8),
      ENNReal.ofReal_toReal hvolTop]
    norm_num
  have hcoef : (μ S / volume S) * (volume S / 8) = μ S / 8 := by
    rw [ENNReal.div_eq_inv_mul (a := volume S) (b := (8 : ℝ≥0∞))]
    rw [mul_comm ((8 : ℝ≥0∞)⁻¹) (volume S), ← mul_assoc]
    rw [ENNReal.div_mul_cancel hv hvolTop]
    rw [mul_comm (μ S), ← ENNReal.div_eq_inv_mul]
  have hνB_le : ν B ≤ μ S / 8 := by
    have hνB_eq : ν B = (μ S / volume S) * (volume.restrict S B) := by
      simp [ν]
    rw [hνB_eq]
    calc (μ S / volume S) * (volume.restrict S B)
        ≤ (μ S / volume S) * ENNReal.ofReal ((volume S).toReal / 8) := by
          gcongr
      _ = (μ S / volume S) * (volume S / 8) := by rw [hvol_div8]
      _ = μ S / 8 := hcoef
  calc
    ENNReal.ofReal (r ^ p) * (μ.restrict S) A
      = ENNReal.ofReal (r ^ p) * α A := rfl
    _ ≤ ENNReal.ofReal (r ^ p) * (ν B + (π : Measure (Vec d × Vec d)) E) :=
        by gcongr
    _ = ENNReal.ofReal (r ^ p) * ν B +
        ENNReal.ofReal (r ^ p) * (π : Measure (Vec d × Vec d)) E :=
        mul_add _ _ _
    _ = ENNReal.ofReal (r ^ p) * (π : Measure (Vec d × Vec d)) E +
        ENNReal.ofReal (r ^ p) * ν B := add_comm _ _
    _ ≤ ENNReal.ofReal (uniformCost p dist S μ) +
        ENNReal.ofReal (r ^ p) * (μ S / 8) :=
        add_le_add hRE (by gcongr)

end
end SharpTorus
