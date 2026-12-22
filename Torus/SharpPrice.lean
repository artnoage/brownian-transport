module

public import Torus.ProfileLimit
public import Torus.Compat

@[expose] public section

/-! A formula for the limiting constant in terms of actual expected
fixed-window costs. The formula specifies a number without choosing
a subsequence or transport. -/

namespace SharpTorus
open MeasureTheory ProbabilityTheory Filter OMA.S_arxiv_2307_10325
open scoped ENNReal Topology
noncomputable section

variable {d : ℕ} {p : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  {W : Motion d Ω} {Y : ℕ → Ω → Vec d} {R : ProbabilityMeasure (CellSpace d)}

def sharpPrice (d : ℕ) (p : ℝ) :=
  limUnder atTop (fun r : ℝ ↦ ballBoxValue d p r / r^d)

structure SharpLimit (d : ℕ) (p : ℝ) : Prop where
  positive : 0 < sharpPrice d p
  boxes : Tendsto (fun r ↦ ballBoxValue d p r / r^d) atTop (𝓝 (sharpPrice d p))
  field : ∀ {R : ProbabilityMeasure (CellSpace d)}, CommonField R →
    Tendsto (fieldCost R p) atTop (𝓝 (sharpPrice d p))
  ball : ∀ {A : Type} [MeasurableSpace A] {L : Measure A} {B : Motion d A} {Z : ℕ → A → Vec d},
    BrownianSample L B Z (ballInitial d) → Tendsto (ballSeq p L B Z) atTop (𝓝 (sharpPrice d p))
  torus : ∀ {A : Type} [MeasurableSpace A] {L : Measure A} {B : Motion d A} {Z : ℕ → A → Vec d},
    BrownianSample L B Z (phase d) → Tendsto (torusSeq p L B Z) atTop (𝓝 (sharpPrice d p))

theorem SharpLimit.common (h : SharpLimit d p) : CommonLimitAt d p :=
  ⟨_,h.positive,h.ball,h.torus⟩

theorem CommonField.sharp_of_gap (u : CommonField R) (hd : Allowed d p) (hp : 0 < p)
    (hg : p < ((d : ℝ)-2)/2) (hs : BrownianSample P W Y (ballInitial d))
    (hb : BallObservations u.model P W Y) (hc : u.model.Correction p) : SharpLimit d p := by
  obtain ⟨c,hc',hbl,hql⟩ := u.gap_limit hd hp hg hs hb hc
  have B := finite_ball_of_windows hd hs (M := u.model)
    ⟨u.ball_levels hd hp hg hs,hb.edges hd.dim hp hs⟩
  have he := tendsto_nhds_unique (hbl hs)
    (B.converges hp hd hc (.of_forall (ballSeq_nonneg hd P W Y)))
  have ht := u.box_value_limit hd hp hg hs hb hc
  have hf := u.field_limit hd hp hg hs hb hc
  rw [← he] at ht hf
  have hh : sharpPrice d p = c := ht.limUnder_eq
  rw [← hh] at hc' ht hf hbl hql
  refine ⟨hc',ht,?_,hbl,hql⟩
  intro S s
  have he' : S = R := (unique_common_field hd.dim).unique s u
  rwa [he']

end
end SharpTorus
