module

public import Torus.GridPlans
public import Torus.DiscreteComparison
public import Torus.Positive
public import Torus.Compat

@[expose] public section

/-!
# Lower limits for all real times

Routes ranked before the formal proof:

1. **Cap and scalar interpolation (adopted).**  Fix `0 < c < liminf gridCost`.
   Cap `torusMean` from above by `cap T = c * (max 1 T)^(exponent d p)`.
   The cap and hence the minimum satisfy the one-sided increment bound needed
   by `interpolate_power`; on integer sides the minimum equals the cap, so the
   interpolated limit is `c`.  This proves `c <= liminf torusSeq`, and letting
   `c` approach `liminf gridCost` gives the lower inequality.  The opposite
   inequality follows by composition with `gridTime`.
2. **Extract the adjacent-horizon inequality from `Interpolate.lean`.**
   This gives the same lower bound directly but repeats the floor and
   geometric-ratio estimates.
3. **Select a grid subsequence approaching the grid liminf and interpolate
   along that subsequence.**  This needs a filtered version of
   `interpolate_power`, so it is not shorter than Route 1.
-/

namespace SharpTorus
open Filter MeasureTheory Topology OMA.S_arxiv_2307_10325
open scoped ENNReal
noncomputable section

variable {d : ℕ} {p : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  {W : Motion d Ω} {Y : ℕ → Ω → Vec d}

theorem torus_liminf_grid (hd : Allowed d p) (hp : 0 < p) (hp1 : p < 1)
    (h : BrownianSample P W Y (phase d)) :
    liminf (torusSeq p P W Y) atTop = liminf (gridCost p P W Y) atTop := by
  let α : ℝ := exponent d p
  have hα_pos : 0 < α := by
    dsimp [α, exponent]
    have hd2 : 0 < (d : ℝ) - 2 := by
      have : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd.dim
      linarith
    have hden1 : (1 : ℝ) ≤ (d : ℝ) - 2 := by
      have : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd.dim
      linarith
    have hp_le : p / ((d : ℝ) - 2) ≤ p := by
      rw [div_le_iff₀ hd2]
      nlinarith [hp.le, hden1]
    linarith
  have hα_le : α ≤ 1 := by
    dsimp [α, exponent]
    have hd2 : 0 ≤ (d : ℝ) - 2 := by
      have : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd.dim
      linarith
    have hnonneg : 0 ≤ p / ((d : ℝ) - 2) := div_nonneg hp.le hd2
    linarith

  let f : ℝ → ℝ := torusMean p P W Y
  let cap : ℝ → ℝ → ℝ := fun c T => c * (max 1 T) ^ α
  let G : ℝ → ℝ → ℝ := fun c T => min (f T) (cap c T)

  have hgrid_below : atTop.IsBoundedUnder (· ≥ ·) (gridCost p P W Y) := by
    exact isBoundedUnder_of_eventually_ge (.of_forall (gridCost_nonneg p P W Y))
  have hgrid_above : atTop.IsBoundedUnder (· ≤ ·) (gridCost p P W Y) := by
    obtain ⟨K, _, hK⟩ := torus_uniform_upper hd.dim hp (sublinear_gap hp hp1 hd)
    apply isBoundedUnder_of_eventually_le (a := K)
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    exact hK h (gridTime_one hn)
  have hseq_below : atTop.IsBoundedUnder (· ≥ ·) (torusSeq p P W Y) := by
    apply isBoundedUnder_of_eventually_ge
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
    exact torusSeq_nonneg p P W Y T hT

  have hgrid_liminf_pos : 0 < liminf (gridCost p P W Y) atTop := by
    obtain ⟨c, hc, hl⟩ := torus_positive hd.dim
    refine lt_of_lt_of_le (by positivity : 0 < c ^ p / 8)
      (le_liminf_of_le hgrid_above.isCoboundedUnder_ge ?_)
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    exact hl h hp (gridTime_one hn)

  have h_le : liminf (torusSeq p P W Y) atTop ≤ liminf (gridCost p P W Y) atTop := by
    have hv : Tendsto (gridTime d) atTop atTop := gridTime_tendsto hd.dim
    have hcomp_eq : (fun n : ℕ => torusSeq p P W Y (gridTime d n)) =
        gridCost p P W Y := rfl
    have hc' : atTop.IsCoboundedUnder (· ≥ ·)
        (fun n : ℕ => torusSeq p P W Y (gridTime d n)) := by
      have hc0 := hgrid_above.isCoboundedUnder_ge
      change atTop.IsCoboundedUnder (· ≥ ·)
        (fun n : ℕ => torusSeq p P W Y (gridTime d n)) at hc0
      exact hc0
    have hvf : (map (gridTime d) atTop).IsCoboundedUnder (· ≥ ·)
        (torusSeq p P W Y) := by
      simpa [Filter.IsCoboundedUnder, Filter.map_map, Function.comp_def] using hc'
    have := hv.liminf_le_liminf_comp (f := atTop) (g := atTop)
      (u := torusSeq p P W Y) hvf hseq_below
    change liminf (torusSeq p P W Y) atTop ≤ liminf (gridCost p P W Y) atTop at this
    exact this

  have cap_step : ∀ {c S T : ℝ}, 0 < c → 0 ≤ S → S ≤ T →
      cap c T ≤ cap c S + c * (T - S) := by
    intro c S T hc hS hST
    have hΔ : 0 ≤ T - S := sub_nonneg.mpr hST
    have hmaxdiff : max 1 T - max 1 S ≤ T - S := by
      have h1 : (1 : ℝ) ≤ max 1 S + (T - S) := by
        have := le_max_left (1 : ℝ) S
        linarith
      have h2 : T ≤ max 1 S + (T - S) := by
        have := le_max_right (1 : ℝ) S
        linarith
      have h3 := max_le h1 h2
      linarith
    have hu_ge1 : 1 ≤ max 1 S := le_max_left 1 S
    have hu_pos : 0 < max 1 S := lt_of_lt_of_le zero_lt_one hu_ge1
    have hw_ge_u : max 1 S ≤ max 1 T := max_le_max le_rfl hST
    have hv_nonneg : 0 ≤ max 1 T - max 1 S := sub_nonneg.mpr hw_ge_u
    have hpow_le : (max 1 T) ^ α ≤ (max 1 S) ^ α + (max 1 T - max 1 S) := by
      let u : ℝ := max 1 S
      let w : ℝ := max 1 T
      let v : ℝ := w - u
      have hupos : 0 < u := hu_pos
      have hv0 : 0 ≤ v := by simpa [v, w, u] using hv_nonneg
      have hratio0 : 0 ≤ v / u := div_nonneg hv0 hupos.le
      have hone : 0 ≤ 1 + v / u := by linarith
      have hw : w = u * (1 + v / u) := by
        dsimp [v]
        field_simp [hupos.ne']
        ring
      have hber := rpow_one_add_le_one_add_mul_self (s := v / u)
        (show -1 ≤ v / u by linarith) hα_pos.le hα_le
      calc
        w ^ α = (u * (1 + v / u)) ^ α := by rw [hw]
        _ = u ^ α * (1 + v / u) ^ α := by
              rw [Real.mul_rpow hupos.le hone]
        _ ≤ u ^ α * (1 + α * (v / u)) := by
              exact mul_le_mul_of_nonneg_left hber (Real.rpow_nonneg hupos.le α)
        _ = u ^ α + α * (u ^ α * (v / u)) := by ring
        _ = u ^ α + α * (u ^ (α - 1) * v) := by
              have hquot : u ^ α * (v / u) = u ^ (α - 1) * v := by
                rw [Real.rpow_sub_one hupos.ne' α]
                field_simp [hupos.ne']
              rw [hquot]
        _ ≤ u ^ α + v := by
              have hpowle : u ^ (α - 1) ≤ 1 :=
                Real.rpow_le_one_of_one_le_of_nonpos hu_ge1
                  (by linarith)
              have hcoef : α * u ^ (α - 1) ≤ 1 := by
                nlinarith [hpowle, hα_pos, hα_le]
              have hmul : α * u ^ (α - 1) * v ≤ 1 * v :=
                mul_le_mul_of_nonneg_right hcoef hv0
              linarith
    have hpow_diff : (max 1 T) ^ α - (max 1 S) ^ α ≤ T - S := by
      linarith [hpow_le, hmaxdiff]
    have hcap := mul_le_mul_of_nonneg_left hpow_diff hc.le
    calc
      cap c T = c * (max 1 T) ^ α := rfl
      _ ≤ c * ((max 1 S) ^ α + (T - S)) := by
            have : (max 1 T) ^ α ≤ (max 1 S) ^ α + (T - S) := by linarith
            exact mul_le_mul_of_nonneg_left this hc.le
      _ = c * (max 1 S) ^ α + c * (T - S) := by ring

  have G_step : ∀ {c S T : ℝ}, 0 < c → 0 ≤ S → S ≤ T →
      G c T ≤ G c S + max ((Real.sqrt d) ^ p) c * (T - S) := by
    intro c S T hc hS hST
    have hΔ : 0 ≤ T - S := sub_nonneg.mpr hST
    have hK1_nonneg : 0 ≤ (Real.sqrt d) ^ p :=
      Real.rpow_nonneg (Real.sqrt_nonneg d) p
    let K : ℝ := max ((Real.sqrt d) ^ p) c
    have hfstep : f T ≤ f S + (Real.sqrt d) ^ p * (T - S) := by
      dsimp [f]
      exact torusMean_step h hp hS hST
    have hcapstep : cap c T ≤ cap c S + c * (T - S) := cap_step hc hS hST
    have hmono :
        min (f T) (cap c T) ≤
          min (f S + (Real.sqrt d) ^ p * (T - S)) (cap c S + c * (T - S)) :=
      min_le_min hfstep hcapstep
    have hK1_le : (Real.sqrt d) ^ p ≤ K := le_max_left _ _
    have hc_le_K : c ≤ K := le_max_right _ _
    have ha : f S + (Real.sqrt d) ^ p * (T - S) ≤ f S + K * (T - S) := by
      have := mul_le_mul_of_nonneg_right hK1_le hΔ
      linarith
    have hb : cap c S + c * (T - S) ≤ cap c S + K * (T - S) := by
      have := mul_le_mul_of_nonneg_right hc_le_K hΔ
      linarith
    have hmono2 :
        min (f S + (Real.sqrt d) ^ p * (T - S)) (cap c S + c * (T - S)) ≤
          min (f S + K * (T - S)) (cap c S + K * (T - S)) :=
      min_le_min ha hb
    have hminadd :
        min (f S + K * (T - S)) (cap c S + K * (T - S)) =
          min (f S) (cap c S) + K * (T - S) := by
      rw [min_add_add_right]
    exact hmono.trans (hmono2.trans_eq hminadd)

  have hc_le_liminf : ∀ {c : ℝ}, 0 < c → c < liminf (gridCost p P W Y) atTop →
      c ≤ liminf (torusSeq p P W Y) atTop := by
    intro c hc hcL
    have hc_event : ∀ᶠ n : ℕ in atTop, c < gridCost p P W Y n :=
      eventually_lt_of_lt_liminf hcL hgrid_below
    have heq : (fun _ : ℕ => c) =ᶠ[atTop]
        (fun n : ℕ => G c (gridTime d n) / (gridTime d n) ^ α) := by
      filter_upwards [hc_event, eventually_gt_atTop (0 : ℕ)] with n hcn hnpos
      have hg1 : 1 ≤ gridTime d n := gridTime_one hnpos
      have hgpos : 0 < gridTime d n := lt_of_lt_of_le zero_lt_one hg1
      have hmax : max 1 (gridTime d n) = gridTime d n := max_eq_right hg1
      have hpowpos : 0 < (gridTime d n) ^ α := Real.rpow_pos_of_pos hgpos α
      have hgc : gridCost p P W Y n = f (gridTime d n) / (gridTime d n) ^ α := rfl
      have hltf : c * (gridTime d n) ^ α < f (gridTime d n) := by
        have := hcn
        rw [hgc] at this
        exact (lt_div_iff₀ hpowpos).mp this
      have hcap_eq : cap c (gridTime d n) = c * (gridTime d n) ^ α := by
        dsimp [cap]
        rw [hmax]
      have hcap_le : cap c (gridTime d n) ≤ f (gridTime d n) := by
        rw [hcap_eq]
        exact hltf.le
      have hG_eq : G c (gridTime d n) = cap c (gridTime d n) := by
        dsimp [G]
        exact min_eq_right hcap_le
      rw [hG_eq, hcap_eq]
      field_simp [hpowpos.ne']
    have hlimG : Tendsto (fun n : ℕ =>
        G c (gridTime d n) / (gridTime d n) ^ α) atTop (𝓝 c) :=
      Tendsto.congr' heq tendsto_const_nhds
    have hK_nonneg : 0 ≤ max ((Real.sqrt d) ^ p) c :=
      le_trans (Real.rpow_nonneg (Real.sqrt_nonneg d) p) (le_max_left _ _)
    have hGlim : Tendsto (fun T : ℝ => G c T / T ^ α) atTop (𝓝 c) :=
      interpolate_power (f := fun T : ℝ => G c T) (c := c)
        (K := max ((Real.sqrt d) ^ p) c) hd.dim hp hp1 hK_nonneg
        (fun hS hST => G_step hc hS hST) hlimG
    by_contra hnot
    have hlt : liminf (torusSeq p P W Y) atTop < c := lt_of_not_ge hnot
    obtain ⟨a, ha_lim, hac⟩ := exists_between hlt
    have hev_gt : ∀ᶠ T : ℝ in atTop, a < G c T / T ^ α :=
      hGlim.eventually (lt_mem_nhds hac)
    have hev_seq : ∀ᶠ T : ℝ in atTop, a ≤ torusSeq p P W Y T := by
      filter_upwards [hev_gt, eventually_gt_atTop (0 : ℝ)] with T hGT hTpos
      have hG_le : G c T / T ^ α ≤ torusSeq p P W Y T := by
        have hden : 0 < T ^ α := Real.rpow_pos_of_pos hTpos α
        have hmin : G c T ≤ f T := min_le_left _ _
        have hαeq : α = exponent d p := rfl
        rw [hαeq]
        dsimp [G, f, torusSeq, torusMean]
        exact div_le_div_of_nonneg_right hmin hden.le
      exact le_of_lt (lt_of_lt_of_le hGT hG_le)
    have hseq_above : atTop.IsBoundedUnder (· ≤ ·) (torusSeq p P W Y) := by
      obtain ⟨K, _, hK⟩ := torus_uniform_upper hd.dim hp (sublinear_gap hp hp1 hd)
      apply isBoundedUnder_of_eventually_le (a := K)
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT
      exact hK h hT
    have ha_le : a ≤ liminf (torusSeq p P W Y) atTop :=
      le_liminf_of_le hseq_above.isCoboundedUnder_ge hev_seq
    exact not_lt_of_ge ha_le ha_lim

  refine le_antisymm h_le ?_
  by_contra hnot
  have hlt : liminf (torusSeq p P W Y) atTop < liminf (gridCost p P W Y) atTop :=
    lt_of_not_ge hnot
  have hmaxlt : max 0 (liminf (torusSeq p P W Y) atTop) <
      liminf (gridCost p P W Y) atTop := max_lt hgrid_liminf_pos hlt
  obtain ⟨c, hc_gt, hcL⟩ := exists_between hmaxlt
  have hc0 : 0 < c := lt_of_le_of_lt (le_max_left _ _) hc_gt
  have hc_le := hc_le_liminf hc0 hcL
  have hc_gt_lim : liminf (torusSeq p P W Y) atTop < c :=
    lt_of_le_of_lt (le_max_right _ _) hc_gt
  exact not_lt_of_ge hc_le hc_gt_lim

end
end SharpTorus
