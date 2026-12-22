module

public import Torus.Glue
public import Torus.Minimum
public import Torus.Assembly
public import Mathlib.Analysis.MeanInequalitiesPow
public import Torus.Compat

@[expose] public section

/-! Rooted triangle inequality for `transportCost` from gluing and
`minimum_transportCost`.

Routes ranked:
1. Obtain attained optimal plans for `(μ,η)` and `(η,ν)`, glue by
   disintegration, use the `lintegral` subadditivity inequality for `p ≤ 1`
   and Mathlib's `ENNReal.lintegral_Lp_add_le` (Minkowski) for `1 ≤ p`.
2. Derive the same from a real-valued Minkowski inequality on `L^p`;
   equivalent but requires separate integrability bookkeeping.
3. Deduce triangle inequality abstractly from an assumed metric structure on
   plans; unavailable here without first proving the gluing inequality.

The concave and convex ranges are proved separately because `root p` is the
identity for `p ≤ 1` and the `1/p` power for `1 ≤ p`. -/

namespace SharpTorus
open MeasureTheory OMA.S_arxiv_2307_10325
open scoped ENNReal NNReal Topology

noncomputable section

variable {d : ℕ} {K : Set (Vec d)} {p : ℝ} {dist : Vec d → Vec d → ℝ}
  {μ η ν : Measure (Vec d)} [IsFiniteMeasure μ] [IsFiniteMeasure η]
  [IsFiniteMeasure ν] {N : ℝ≥0}

lemma continuous_cost_rpow
    (hc : Continuous (fun z : Vec d × Vec d => dist z.1 z.2)) (hp : 0 < p) :
    Continuous (fun z : Vec d × Vec d => dist z.1 z.2 ^ p) :=
  hc.rpow_const (fun _ => Or.inr hp.le)

lemma integral_cost_eq_lintegral
    (hc : Continuous (fun z : Vec d × Vec d => dist z.1 z.2))
    (hn : ∀ x y, 0 ≤ dist x y) (hp : 0 < p)
    (ρ : Measure (Vec d × Vec d)) :
    ∫ z, dist z.1 z.2 ^ p ∂ρ =
      (∫⁻ z : Vec d × Vec d,
        ENNReal.ofReal (dist z.1 z.2 ^ p) ∂ρ).toReal := by
  have hcont := continuous_cost_rpow (p := p) hc hp
  have hnonneg : 0 ≤ᵐ[ρ] fun z : Vec d × Vec d => dist z.1 z.2 ^ p :=
    Filter.Eventually.of_forall fun z => Real.rpow_nonneg (hn z.1 z.2) p
  exact integral_eq_lintegral_of_nonneg_ae hnonneg hcont.aestronglyMeasurable

lemma lintegral_cost_lt_top_of_support
    (hK : IsCompact K)
    (hc : Continuous (fun z : Vec d × Vec d => dist z.1 z.2))
    (hn : ∀ x y, 0 ≤ dist x y) (hp : 0 < p)
    {ρ : Measure (Vec d × Vec d)} [IsFiniteMeasure ρ]
    (hsupp : ρ (K ×ˢ K)ᶜ = 0) :
    ∫⁻ z : Vec d × Vec d, ENNReal.ofReal (dist z.1 z.2 ^ p) ∂ρ < ∞ := by
  obtain ⟨B, hB⟩ := (hK.prod hK).bddAbove_image hc.continuousOn
  let C : ℝ := max B 0
  have hC0 : 0 ≤ C := le_max_right B 0
  have hbound : ∀ z ∈ K ×ˢ K, dist z.1 z.2 ≤ C := by
    intro z hz
    exact (hB (Set.mem_image_of_mem (fun w : Vec d × Vec d => dist w.1 w.2) hz)).trans
      (le_max_left B 0)
  have hae : ∀ᵐ z ∂ρ, z ∈ K ×ˢ K := ae_iff.mpr hsupp
  have hle_ae : (fun z : Vec d × Vec d => ENNReal.ofReal (dist z.1 z.2 ^ p)) ≤ᵐ[ρ]
      fun _ => ENNReal.ofReal (C ^ p) := by
    filter_upwards [hae] with z hz
    exact ENNReal.ofReal_le_ofReal
      (Real.rpow_le_rpow (hn z.1 z.2) (hbound z hz) hp.le)
  refine lt_of_le_of_lt (lintegral_mono_ae hle_ae) ?_
  rw [lintegral_const]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top ρ Set.univ)

lemma lintegral_ofReal_rpow_eq_rpow
    (hn : ∀ x y, 0 ≤ dist x y) (hp : 0 ≤ p)
    (ρ : Measure (Vec d × Vec d)) :
    ∫⁻ z : Vec d × Vec d,
        (ENNReal.ofReal (dist z.1 z.2)) ^ p ∂ρ =
      ∫⁻ z : Vec d × Vec d, ENNReal.ofReal (dist z.1 z.2 ^ p) ∂ρ := by
  apply lintegral_congr
  intro z
  rw [← ENNReal.ofReal_rpow_of_nonneg (hn z.1 z.2) hp]

/-- Rooted triangle inequality for `transportCost` under a pointwise triangle
inequality for `dist`, for finite measures supported on a common compact set
with equal total masses. -/
theorem root_transportCost_triangle
    (hK : IsCompact K) (hp : 0 < p)
    (hc : Continuous (fun z : Vec d × Vec d => dist z.1 z.2))
    (hn : ∀ x y, 0 ≤ dist x y)
    (htri : ∀ x y z, dist x z ≤ dist x y + dist y z)
    (hμ : ∀ᵐ x ∂μ, x ∈ K) (hη : ∀ᵐ x ∂η, x ∈ K)
    (hν : ∀ᵐ x ∂ν, x ∈ K)
    (hμη : μ Set.univ = η Set.univ) (hην : η Set.univ = ν Set.univ)
    (hN : μ.real Set.univ ≤ N) :
    root p (transportCost p dist μ ν) ≤
      root p (transportCost p dist μ η) + root p (transportCost p dist η ν) := by
  obtain ⟨π₁, hπ₁cap, hπ₁fst, hπ₁snd, hπ₁obj⟩ :=
    minimum_transportCost (K := K) (p := p) (dist := dist)
      (μ := μ) (ν := η) (N := N) hK hp hc hn hμ hη hμη hN
  have hNη : η.real Set.univ ≤ N := by
    simpa [Measure.real, hμη] using hN
  have hNν : ν.real Set.univ ≤ N := by
    have hreal : η.real Set.univ = ν.real Set.univ := by
      simp [Measure.real, hην]
    simpa [hreal] using hNη
  obtain ⟨π₂, hπ₂cap, hπ₂fst, hπ₂snd, hπ₂obj⟩ :=
    minimum_transportCost (K := K) (p := p) (dist := dist)
      (μ := η) (ν := ν) (N := N) hK hp hc hn hη hν hην hNη
  let P₁ : Measure (Vec d × Vec d) := π₁
  let P₂ : Measure (Vec d × Vec d) := π₂
  have hP₁fst : P₁.fst = μ := hπ₁fst
  have hP₁snd : P₁.snd = η := hπ₁snd
  have hP₂fst : P₂.fst = η := hπ₂fst
  have hP₂snd : P₂.snd = ν := hπ₂snd
  let π : Measure (Vec d × Vec d) := gluePlan η P₁ P₂
  have hπfst : π.fst = μ :=
    (gluePlan_fst (η := η) (π₁ := P₁) (π₂ := P₂) hP₁snd).trans hP₁fst
  have hπsnd : π.snd = ν :=
    (gluePlan_snd (η := η) (π₁ := P₁) (π₂ := P₂) hP₂fst).trans hP₂snd
  have hcouple : transportCost p dist μ ν ≤
      ∫ z, dist z.1 z.2 ^ p ∂π :=
    transportCost_le_of_coupling p hn hπfst hπsnd
  let Lc : Measure (Vec d × Vec d) → ℝ≥0∞ :=
    fun ρ => ∫⁻ z : Vec d × Vec d,
      ENNReal.ofReal (dist z.1 z.2 ^ p) ∂ρ
  have hsupp₁ : P₁ (K ×ˢ K)ᶜ = 0 := by
    simpa [P₁] using (π₁.null_iff_toMeasure_null (K ×ˢ K)ᶜ).mp hπ₁cap.2
  have hsupp₂ : P₂ (K ×ˢ K)ᶜ = 0 := by
    simpa [P₂] using (π₂.null_iff_toMeasure_null (K ×ˢ K)ᶜ).mp hπ₂cap.2
  have hfin₁ : Lc P₁ < ∞ := by
    simpa [Lc] using lintegral_cost_lt_top_of_support
      (K := K) (p := p) (dist := dist) hK hc hn hp
      (ρ := P₁) hsupp₁
  have hfin₂ : Lc P₂ < ∞ := by
    simpa [Lc] using lintegral_cost_lt_top_of_support
      (K := K) (p := p) (dist := dist) hK hc hn hp
      (ρ := P₂) hsupp₂
  have hcost₁ : transportCost p dist μ η = (Lc P₁).toReal := by
    have hreal : ∫ z, dist z.1 z.2 ^ p ∂P₁ = (Lc P₁).toReal := by
      simpa [Lc] using integral_cost_eq_lintegral hc hn hp P₁
    have hob : ∫ z, dist z.1 z.2 ^ p ∂P₁ = transportCost p dist μ η := by
      simpa [objective, P₁] using hπ₁obj
    exact hob.symm.trans hreal
  have hcost₂ : transportCost p dist η ν = (Lc P₂).toReal := by
    have hreal : ∫ z, dist z.1 z.2 ^ p ∂P₂ = (Lc P₂).toReal := by
      simpa [Lc] using integral_cost_eq_lintegral hc hn hp P₂
    have hob : ∫ z, dist z.1 z.2 ^ p ∂P₂ = transportCost p dist η ν := by
      simpa [objective, P₂] using hπ₂obj
    exact hob.symm.trans hreal
  rcases le_total p 1 with hp1 | hp1
  · -- concave range: root is the identity and `(a+b)^p ≤ a^p + b^p`
    have hroot_eq : root p (transportCost p dist μ ν) = transportCost p dist μ ν := by
      simp [root, max_eq_left hp1]
    have hroot_eq₁ : root p (transportCost p dist μ η) = transportCost p dist μ η := by
      simp [root, max_eq_left hp1]
    have hroot_eq₂ : root p (transportCost p dist η ν) = transportCost p dist η ν := by
      simp [root, max_eq_left hp1]
    have hctri : ∀ x y z : Vec d,
        ENNReal.ofReal (dist x z ^ p) ≤
          ENNReal.ofReal (dist x y ^ p) + ENNReal.ofReal (dist y z ^ p) := by
      intro x y z
      have hle : dist x z ^ p ≤ dist x y ^ p + dist y z ^ p := by
        have h1 : dist x z ^ p ≤ (dist x y + dist y z) ^ p :=
          Real.rpow_le_rpow (hn x z) (htri x y z) hp.le
        have h2 : (dist x y + dist y z) ^ p ≤ dist x y ^ p + dist y z ^ p :=
          Real.rpow_add_le_add_rpow (hn x y) (hn y z) hp.le hp1
        exact h1.trans h2
      calc
        ENNReal.ofReal (dist x z ^ p)
          ≤ ENNReal.ofReal (dist x y ^ p + dist y z ^ p) :=
            ENNReal.ofReal_le_ofReal hle
        _ = ENNReal.ofReal (dist x y ^ p) + ENNReal.ofReal (dist y z ^ p) := by
            rw [ENNReal.ofReal_add (Real.rpow_nonneg (hn x y) p)
              (Real.rpow_nonneg (hn y z) p)]
    have hcmeas : Measurable (fun z : Vec d × Vec d =>
        ENNReal.ofReal (dist z.1 z.2 ^ p)) :=
      ENNReal.measurable_ofReal.comp (continuous_cost_rpow hc hp).measurable
    have hglue := gluePlan_lintegral_le_of_triangle
      (η := η) (π₁ := P₁) (π₂ := P₂) (c := fun x y =>
        ENNReal.ofReal (dist x y ^ p)) hP₁snd hP₂fst hcmeas hctri
    have hrealπ : ∫ z, dist z.1 z.2 ^ p ∂π = (Lc π).toReal := by
      simpa [Lc] using integral_cost_eq_lintegral hc hn hp π
    have hcost_le : transportCost p dist μ ν ≤
        transportCost p dist μ η + transportCost p dist η ν := by
      calc
        transportCost p dist μ ν
          ≤ (Lc π).toReal := hcouple.trans_eq hrealπ
        _ ≤ (Lc P₁ + Lc P₂).toReal := by
            exact ENNReal.toReal_mono
              (ENNReal.add_lt_top.mpr ⟨hfin₁, hfin₂⟩).ne hglue
        _ ≤ (Lc P₁).toReal + (Lc P₂).toReal := ENNReal.toReal_add_le
        _ = transportCost p dist μ η + transportCost p dist η ν := by
            rw [← hcost₁, ← hcost₂]
    rw [hroot_eq, hroot_eq₁, hroot_eq₂]
    exact hcost_le
  · -- convex range: Minkowski for `p ≥ 1`
    let f : Vec d → Vec d → ℝ≥0∞ := fun x y => ENNReal.ofReal (dist x y)
    have hfmeas : Measurable (fun z : Vec d × Vec d => f z.1 z.2) :=
      ENNReal.measurable_ofReal.comp hc.measurable
    have hftri : ∀ x y z : Vec d, f x z ≤ f x y + f y z := by
      intro x y z
      calc
        f x z = ENNReal.ofReal (dist x z) := rfl
        _ ≤ ENNReal.ofReal (dist x y + dist y z) :=
            ENNReal.ofReal_le_ofReal (htri x y z)
        _ = ENNReal.ofReal (dist x y) + ENNReal.ofReal (dist y z) := by
            rw [ENNReal.ofReal_add (hn x y) (hn y z)]
    have hglueL := gluePlan_lintegral_Lp_le
      (η := η) (π₁ := P₁) (π₂ := P₂) (f := f) hP₁snd hP₂fst hfmeas hp1 hftri
    have hglueL' : (Lc π) ^ (1 / p) ≤
        (Lc P₁) ^ (1 / p) + (Lc P₂) ^ (1 / p) := by
      simpa [Lc, f, lintegral_ofReal_rpow_eq_rpow (p := p) hn hp.le]
        using hglueL
    have hpn_pos : 0 < 1 / p := one_div_pos.mpr hp
    have hpn_nonneg : 0 ≤ 1 / p := hpn_pos.le
    have hpow₁ : (Lc P₁) ^ (1 / p) < ∞ :=
      ENNReal.rpow_lt_top_of_nonneg hpn_nonneg hfin₁.ne
    have hpow₂ : (Lc P₂) ^ (1 / p) < ∞ :=
      ENNReal.rpow_lt_top_of_nonneg hpn_nonneg hfin₂.ne
    have hsum_lt : (Lc P₁) ^ (1 / p) + (Lc P₂) ^ (1 / p) < ∞ :=
      ENNReal.add_lt_top.mpr ⟨hpow₁, hpow₂⟩
    have hfinπ : Lc π < ∞ :=
      (ENNReal.rpow_lt_top_iff_of_pos hpn_pos).mp (lt_of_le_of_lt hglueL' hsum_lt)
    have hroot_glue : (Lc π).toReal ^ (1 / p) ≤
        (Lc P₁).toReal ^ (1 / p) + (Lc P₂).toReal ^ (1 / p) := by
      have hmono : ((Lc π) ^ (1 / p)).toReal ≤
          ((Lc P₁) ^ (1 / p) + (Lc P₂) ^ (1 / p)).toReal :=
        ENNReal.toReal_mono hsum_lt.ne hglueL'
      rw [ENNReal.toReal_add hpow₁.ne hpow₂.ne] at hmono
      rw [← ENNReal.toReal_rpow (Lc π) (1 / p)] at hmono
      rw [← ENNReal.toReal_rpow (Lc P₁) (1 / p),
        ← ENNReal.toReal_rpow (Lc P₂) (1 / p)] at hmono
      exact hmono
    have hrealπ : ∫ z, dist z.1 z.2 ^ p ∂π = (Lc π).toReal := by
      simpa [Lc] using integral_cost_eq_lintegral hc hn hp π
    have hcost_le_glue : transportCost p dist μ ν ≤ (Lc π).toReal :=
      hcouple.trans_eq hrealπ
    have hroot_cost : (transportCost p dist μ ν) ^ (1 / p) ≤
        (Lc P₁).toReal ^ (1 / p) + (Lc P₂).toReal ^ (1 / p) := by
      exact (Real.rpow_le_rpow (transportCost_nonneg p hn μ ν)
        hcost_le_glue hpn_nonneg).trans hroot_glue
    rw [← hcost₁, ← hcost₂] at hroot_cost
    simpa [root, max_eq_right hp1, one_div] using hroot_cost

end
end SharpTorus
