module

public import Torus.UniformUpper
public import Torus.Compat

@[expose] public section

/-! Two-sided bounds for the exact expected costs in the statement, with
constants and thresholds independent of all choices of Brownian samples. -/

namespace SharpTorus
open MeasureTheory Filter OMA.S_arxiv_2307_10325
open scoped Topology

variable {d : ℕ} {p : ℝ}

theorem two_sided_bounds (hd : 3 ≤ d) (hp : 0 < p) (hg : p < ((d : ℝ) - 2) / 2) :
    ∃ b B : ℝ, 0 < b ∧ b ≤ B ∧
      (∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {W : Motion d Ω} {Y : ℕ → Ω → Vec d},
        BrownianSample P W Y (ballInitial d) → ∀ {n : ℕ}, ballCapacity d ≤ (n : ℝ) →
          ballSeq p P W Y n ∈ Set.Icc b B) ∧
      (∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {W : Motion d Ω} {Y : ℕ → Ω → Vec d},
        BrownianSample P W Y (phase d) → ∀ {T : ℝ}, 1 ≤ T →
          torusSeq p P W Y T ∈ Set.Icc b B) := by
  obtain ⟨a,ha,hl⟩ := ball_positive hd
  obtain ⟨c,hc,hl'⟩ := torus_positive hd
  obtain ⟨A,_,hu⟩ := ball_uniform_upper hd hp hg
  obtain ⟨C,_,hu'⟩ := torus_uniform_upper hd hp hg
  let b := min (a ^ p / 8) (c ^ p / 8)
  refine ⟨b, max b (max A C), by unfold b; positivity, le_max_left _ _, ?_, ?_⟩
  · intro Ω _ P W Y hs n hn
    exact ⟨(min_le_left _ _).trans (hl hs hp hn),
      (hu hs hn).trans ((le_max_left _ _).trans (le_max_right _ _))⟩
  · intro Ω _ P W Y hs T ht
    exact ⟨(min_le_right _ _).trans (hl' hs hp ht),
      (hu' hs ht).trans ((le_max_right _ _).trans (le_max_right _ _))⟩

theorem sublinear_gap (hp : 0 < p) (hp' : p < 1) (hd : Allowed d p) :
    p < ((d : ℝ) - 2) / 2 := by
  simpa only [min_eq_left hp'.le] using (allowed_iff_gap hp).mp hd

theorem sublinear_bounds (hd : Allowed d p) (hp : 0 < p) (hp' : p < 1) :
    ∃ b B : ℝ, 0 < b ∧ b ≤ B ∧
      (∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {W : Motion d Ω} {Y : ℕ → Ω → Vec d},
        BrownianSample P W Y (ballInitial d) → ∀ᶠ n in atTop, ballSeq p P W Y n ∈ Set.Icc b B) ∧
      (∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {W : Motion d Ω} {Y : ℕ → Ω → Vec d},
        BrownianSample P W Y (phase d) → ∀ᶠ T in atTop, torusSeq p P W Y T ∈ Set.Icc b B) := by
  obtain ⟨b,B,hb,hB,hl,hr⟩ := two_sided_bounds hd.dim hp (sublinear_gap hp hp' hd)
  refine ⟨b,B,hb,hB,?_,?_⟩
  · intro Ω _ P W Y hs
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (ballCapacity d))]
      with n hn using hl hs hn
  · intro Ω _ P W Y hs
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with T ht using hr hs ht

end SharpTorus
