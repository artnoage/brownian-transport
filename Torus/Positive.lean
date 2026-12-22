module

public import Torus.Forcing
public import Torus.Compat

@[expose] public section

/-! A positive lower bound independent of any asymptotic or mixing hypothesis.
For each dimension the two distance constants work for every power p > 0. -/

namespace SharpTorus
open MeasureTheory Filter OMA.S_arxiv_2307_10325
open scoped ENNReal Topology

variable {d n : ℕ} {p T : ℝ}

theorem torus_positive (hd : 3 ≤ d) :
    ∃ c : ℝ, 0 < c ∧ ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
      {W : Motion d Ω} {Y : ℕ → Ω → Vec d}, BrownianSample P W Y (phase d) →
      ∀ {p T : ℝ}, 0 < p → 1 ≤ T → c ^ p / 8 ≤ torusSeq p P W Y T := by
  have hd' : 0 < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  let α : ℝ := 1 / (4*d)
  have ha : 0 < α := by unfold α; positivity
  have hl : (d : ℝ) * α ≤ 1 / 4 := by unfold α; apply le_of_eq; field_simp
  obtain ⟨c,hc,hgrid⟩ := torus_grid_size hd ha
  refine ⟨c,hc,?_⟩
  intro Ω _ P W Y hs p T hp ht
  have ht' := zero_lt_one.trans_le ht
  have hL : 0 < lengthAt d T := Real.rpow_pos_of_pos ht' _
  have h := finite_torus_lower hp hs ht' (div_pos hc hL) ha hl (hgrid ht)
  have he := normalized_lower hc hL ht' h
  rw [length_cost hd ht'] at he
  exact he

theorem ball_positive (hd : 3 ≤ d) :
    ∃ c : ℝ, 0 < c ∧ ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
      {W : Motion d Ω} {Y : ℕ → Ω → Vec d}, BrownianSample P W Y (ballInitial d) →
      ∀ {p : ℝ} {n : ℕ}, 0 < p → ballCapacity d ≤ (n : ℝ) →
        c ^ p / 8 ≤ ballSeq p P W Y n := by
  obtain ⟨H,hH,hh⟩ := ball_horizon hd
  have hv := meanBall_pos hd
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : 0 < (d : ℝ) := by linarith
  have hh0 : 0 < H := by linarith
  let α : ℝ := meanBall d / (4*d*H)
  have ha : 0 < α := by unfold α; positivity
  have hl : (d : ℝ) * α * H ≤ meanBall d / 4 := by
    unfold α
    apply le_of_eq
    field_simp
  obtain ⟨c,hc,hgrid⟩ := ball_grid_size hd ha hH
  refine ⟨c,hc,?_⟩
  intro Ω _ P W Y hs p n hp hn
  have hn' : 0 < (n : ℝ) := (capacity_pos hd).trans_le hn
  have hx : 0 < (n : ℝ) / ballCapacity d := div_pos hn' (capacity_pos hd)
  have hl' : 1 ≤ lengthAt d (n / ballCapacity d) :=
    Real.one_le_rpow ((one_le_div (capacity_pos hd)).mpr hn) (one_div_nonneg.mpr (by linarith))
  have hL := zero_lt_one.trans_le hl'
  have hm : 0 < ballMass d n := mul_pos hx
    (ENNReal.toReal_pos (volume_unitBall_pos d).ne' (volume_unitBall_ne_top d))
  have h := finite_ball_lower hd hp hs (by exact_mod_cast hn') (div_pos hc hL)
    ha (hh hs) hl (hgrid hl')
  have he := normalized_lower hc hL hm h
  unfold ballMass at he
  rw [← div_div, length_cost hd hx, div_div] at he
  exact he

/-- Uniform in the sample spaces. In particular any common limit, if it exists,
is strictly positive. This covers the full parameter range in the problem. -/
theorem uniform_positive (hd : 3 ≤ d) (hp : 0 < p) :
    ∃ b : ℝ, 0 < b ∧
      (∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {W : Motion d Ω} {Y : ℕ → Ω → Vec d},
        BrownianSample P W Y (ballInitial d) → ∀ᶠ n in atTop, b ≤ ballSeq p P W Y n) ∧
      (∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {W : Motion d Ω} {Y : ℕ → Ω → Vec d},
        BrownianSample P W Y (phase d) → ∀ᶠ T in atTop, b ≤ torusSeq p P W Y T) := by
  obtain ⟨c,hc,hb⟩ := ball_positive hd
  obtain ⟨a,ha,ht⟩ := torus_positive hd
  refine ⟨min (c ^ p / 8) (a ^ p / 8), by positivity, ?_, ?_⟩
  · intro Ω _ P W Y hs
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (ballCapacity d))]
      with n hn using (min_le_left _ _).trans (hb hs hp hn)
  · intro Ω _ P W Y hs
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT using
      (min_le_right _ _).trans (ht hs hp hT)

end SharpTorus
