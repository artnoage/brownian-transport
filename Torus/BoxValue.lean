module

public import Torus.BoxMesh
public import Torus.Compat

@[expose] public section

/-! A scalar limit obtained from arbitrarily accurate uniform approximations.
The reference input is the canonical sample in the box at the origin. -/

namespace SharpTorus
open MeasureTheory ProbabilityTheory Filter OMA.S_arxiv_2307_10325
open scoped ENNReal Topology
noncomputable section

variable {d : ℕ} {r p : ℝ} {Ω : Type} [MeasurableSpace Ω]

def ballLocalCost (P : Measure Ω) (W : Motion d Ω) (Y : ℕ → Ω → Vec d)
    (p r : ℝ) (n : ℕ) (a : Vec d) :=
  expectedCost P (fun ω ↦ blowUp (ballLength d n) (ballOccupation W Y n ω))
    p euclid (box a r)

def referenceBoxCost (d : ℕ) (p r : ℝ) (n : ℕ) :=
  ballLocalCost (canonicalSampleMeasure d (ballInitial d)) (canonicalMotion d)
    (canonicalInitial d) p r n 0

def ballBoxValue (d : ℕ) (p r : ℝ) := limUnder atTop (referenceBoxCost d p r)

def BallBoxApprox (d : ℕ) (p r b ε : ℝ) : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {W : Motion d Ω} {Y : ℕ → Ω → Vec d},
    BrownianSample P W Y (ballInitial d) → ∀ᶠ n in atTop,
      ∀ a, box a r ⊆ openBallAt d (ballLength d n) →
        |ballLocalCost P W Y p r n a - b| < ε

theorem origin_box_inside (hd : 3 ≤ d) (hr : 0 < r) :
    ∀ᶠ n in atTop, box (0 : Vec d) r ⊆ openBallAt d (ballLength d n) := by
  filter_upwards [(ballLength_tendsto hd).eventually
    (eventually_gt_atTop (Real.sqrt d * r))] with n hn
  intro x hx
  have hz : (0 : Vec d) ∈ box 0 r := mem_box.mpr fun _ ↦ by simp [hr]
  have hb := box_diameter _ hr.le x hx _ hz
  rw [sub_zero] at hb
  exact lt_of_le_of_lt hb hn

theorem BallBoxApprox.reference {b ε : ℝ} (h : BallBoxApprox d p r b ε)
    (hd : 3 ≤ d) (hr : 0 < r) :
    ∀ᶠ n in atTop, |referenceBoxCost d p r n - b| < ε := by
  filter_upwards [h (canonical_brownianSample d (ballInitial d)), origin_box_inside hd hr]
    with n hn hn' using hn 0 hn'

theorem ball_box_value_of_approx (hd : 3 ≤ d) (hr : 0 < r)
    (h : ∀ ε : ℝ, 0 < ε → ∃ b, BallBoxApprox d p r b ε) :
    Tendsto (referenceBoxCost d p r) atTop (𝓝 (ballBoxValue d p r)) ∧
    ∀ ε : ℝ, 0 < ε → BallBoxApprox d p r (ballBoxValue d p r) ε := by
  let f := referenceBoxCost d p r
  have hc : CauchySeq f := by
    refine Metric.cauchySeq_iff.mpr fun ε hε ↦ ?_
    obtain ⟨b,hb⟩ := h (ε/2) (by positivity)
    obtain ⟨N,hN⟩ := eventually_atTop.mp (hb.reference hd hr)
    refine ⟨N,fun m hm n hn ↦ ?_⟩
    rw [Real.dist_eq]
    exact (abs_sub_le (f m) b (f n)).trans_lt (by
      rw [abs_sub_comm b (f n)]
      exact (add_lt_add (hN m hm) (hN n hn)).trans_eq (add_halves ε))
  obtain ⟨L,hL⟩ := cauchySeq_tendsto_of_complete hc
  have he : ballBoxValue d p r = L := hL.limUnder_eq
  rw [he]
  refine ⟨hL,?_⟩
  intro ε hε
  obtain ⟨b,hb⟩ := h (ε/3) (by positivity)
  have he' : |b-L| < ε/3 + ε/3 := by
    obtain ⟨n,hn,hn'⟩ := ((hb.reference hd hr).and
      (Metric.tendsto_nhds.mp hL (ε/3) (by positivity))).exists
    rw [Real.dist_eq] at hn'
    rw [abs_sub_comm] at hn
    exact (abs_sub_le b (f n) L).trans_lt (add_lt_add hn hn')
  intro Ω _ P W Y hS
  filter_upwards [hb hS] with n hn
  intro a ha
  exact (abs_sub_le _ b _).trans_lt ((add_lt_add (hn a ha) he').trans_eq (by ring))

end
end SharpTorus
