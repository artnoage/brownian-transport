module

public import Mathlib.Probability.BrownianMotion.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Algebra.Order.Floor.Ring

@[expose] public section

/-!
# Brownian transport on the ball and the flat torus

Mariani and Trevisan (*Stochastic Process. Appl.* 183 (2025), 104595, arXiv:2307.10325v2) proved the ball limit and showed
that the torus cost is asymptotically at most `c T^(1 - p/(d-2))` with the same constant `c`. Section 1.3, question 1, asks
whether this upper bound is the limit. The theorem below says that it is, in the full range of `d` and `p` of their theorem.

The statement is about expected costs. It gives no value for `c` and no almost sure statement.
The formal statement was written by @OriRune for Left to Solve.
-/

namespace OMA.S_arxiv_2307_10325

open Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal BigOperators Topology

noncomputable section

/-- Points of `ℝ^d`, written in coordinates. -/
abbrev Vec (d : ℕ) := Fin d → ℝ

/-- The Euclidean norm. (The default norm on `Fin d → ℝ` in Mathlib is the maximum norm.) -/
def euclideanNorm {d : ℕ} (x : Vec d) : ℝ :=
  Real.sqrt (∑ j : Fin d, (x j) ^ 2)

/-- The distance on the flat torus `ℝ^d / ℤ^d`, for points represented in `[0,1)^d`: in each coordinate the shorter way around. -/
def flatDistance {d : ℕ} (x y : Vec d) : ℝ :=
  euclideanNorm fun j => min |x j - y j| (1 - |x j - y j|)

/-- The half-open unit cube `[0,1)^d`, which represents the flat torus. -/
def fundamentalCube (d : ℕ) : Set (Vec d) :=
  {x | ∀ j, 0 ≤ x j ∧ x j < 1}

/-- The open Euclidean unit ball. -/
def unitBall (d : ℕ) : Set (Vec d) :=
  {x | euclideanNorm x < 1}

/-- The uniform probability measure on the unit sphere, written as the law of a normalized standard Gaussian vector. -/
def ballInitial (d : ℕ) : Measure (Vec d) :=
  Measure.map (fun x : Vec d => fun j => x j / euclideanNorm x)
    (Measure.pi fun _ : Fin d => gaussianReal 0 1)

/-- The capacity of the unit ball for standard Brownian motion, `2 π^(d/2) / Γ(d/2 - 1)`. -/
def ballCapacity (d : ℕ) : ℝ :=
  2 * Real.pi ^ ((d : ℝ) / 2) / Real.Gamma ((d : ℝ) / 2 - 1)

/-- The Monge–Kantorovich cost: the infimum of `∫ dist(x,y)^p dπ` over all couplings `π` of `μ` and `ν`. No root is taken. -/
def transportCost {d : ℕ} (p : ℝ) (dist : Vec d → Vec d → ℝ)
    (μ ν : Measure (Vec d)) : ℝ :=
  sInf {r | ∃ π : Measure (Vec d × Vec d),
    Measure.map Prod.fst π = μ ∧ Measure.map Prod.snd π = ν ∧
      r = ∫ z, dist z.1 z.2 ^ p ∂π}

/-- The cost of transporting the mass of `μ` in `S` to the uniform measure on `S` of the same mass. -/
def uniformCost {d : ℕ} (p : ℝ) (dist : Vec d → Vec d → ℝ)
    (S : Set (Vec d)) (μ : Measure (Vec d)) : ℝ :=
  transportCost p dist (μ.restrict S) ((μ S / volume S) • volume.restrict S)

variable {Ω : Type} [MeasurableSpace Ω]

/-- A family of real processes, indexed by the number of the path and by the coordinate. -/
abbrev Motion (d : ℕ) (Ω : Type) := ℕ → Fin d → ℝ≥0 → Ω → ℝ

/-- Independent standard Brownian motions in `ℝ^d` with continuous paths. The starting points `Y i` are independent with law `μ`, and independent of the motions. -/
def BrownianSample {d : ℕ} (P : Measure Ω) (W : Motion d Ω)
    (Y : ℕ → Ω → Vec d) (μ : Measure (Vec d)) : Prop :=
  (∀ i j, IsBrownianReal (W i j) P) ∧
  (∀ i j, ∀ᵐ ω ∂P, Continuous (fun t => W i j t ω)) ∧
  (iIndepFun (fun ij : ℕ × Fin d => fun ω t => W ij.1 ij.2 t ω) P) ∧
  (∀ i, AEMeasurable (Y i) P ∧ Measure.map (Y i) P = μ) ∧
  iIndepFun Y P ∧
  IndepFun (fun ω i => Y i ω) (fun ω i j t => W i j t ω) P

/-- The `i`-th Brownian path, started at `Y i`. -/
def path {d : ℕ} (W : Motion d Ω) (Y : ℕ → Ω → Vec d)
    (i : ℕ) (ω : Ω) (t : ℝ) : Vec d :=
  fun j => Y i ω j + W i j t.toNNReal ω

/-- The total occupation measure of the first `n` paths, each run for all times `t ≥ 0`. -/
def ballOccupation {d : ℕ} (W : Motion d Ω) (Y : ℕ → Ω → Vec d)
    (n : ℕ) (ω : Ω) : Measure (Vec d) :=
  ∑ i ∈ Finset.range n, Measure.map (path W Y i ω) (volume.restrict (Set.Ici (0 : ℝ)))

/-- The occupation measure up to time `T` of one Brownian path on the flat torus. -/
def torusOccupation {d : ℕ} (W : Motion d Ω) (Y : ℕ → Ω → Vec d)
    (T : ℝ) (ω : Ω) : Measure (Vec d) :=
  Measure.map (fun (t : ℝ) j => Int.fract (path W Y 0 ω t j))
    (volume.restrict (Set.Icc (0 : ℝ) T))

/-- The exponent `1 - p/(d-2)` of the normalization. -/
def exponent (d : ℕ) (p : ℝ) : ℝ := 1 - p / ((d : ℝ) - 2)

end

end OMA.S_arxiv_2307_10325

open Filter MeasureTheory ProbabilityTheory OMA.S_arxiv_2307_10325
open scoped NNReal ENNReal BigOperators Topology

/-- **Brownian transport on the ball and the flat torus.** Let `d = 3` and `0 < p < 1/2`, or `d = 4` and `0 < p < 1`,
or `d ≥ 5` and `p > 0`. There is one constant `c > 0`, depending only on `d` and `p`, such that
* for `n` independent Brownian motions started uniformly on the unit sphere, the expected cost of transporting their
  occupation of the unit ball to the uniform measure, divided by `(n / capacity)^(1 - p/(d-2))` times the volume of the ball,
  tends to `c` as `n → ∞`;
* for one Brownian motion on the flat torus started uniformly, the expected cost of transporting its occupation measure up
  to time `T` to the uniform measure, divided by `T^(1 - p/(d-2))`, tends to `c` as `T → ∞` along the real numbers. -/
theorem BrownianTransport.common_limit :
    ∀ (d : ℕ) (p : ℝ), 0 < p →
      (((d = 3 ∨ d = 4) ∧ p < ((d : ℝ) - 2) / 2) ∨ 5 ≤ d) →
      ∃ c : ℝ, 0 < c ∧
        ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
          (W₁ W₂ : Motion d Ω) (Y₁ Y₂ : ℕ → Ω → Vec d),
          BrownianSample P W₁ Y₁ (ballInitial d) →
          BrownianSample P W₂ Y₂ (volume.restrict (fundamentalCube d)) →
          Tendsto (fun n : ℕ =>
            (∫ ω, uniformCost p (fun x y => euclideanNorm (x - y)) (unitBall d)
              (ballOccupation W₁ Y₁ n ω) ∂P) /
                (((n : ℝ) / ballCapacity d) ^ exponent d p * (volume (unitBall d)).toReal))
            atTop (𝓝 c) ∧
          Tendsto (fun T : ℝ =>
            (∫ ω, uniformCost p flatDistance (fundamentalCube d)
              (torusOccupation W₂ Y₂ T ω) ∂P) / (T ^ exponent d p))
            atTop (𝓝 c) := by
  sorry
