module

public import Torus.GreenScale
public import Torus.SampleEdges
public import Torus.Compat

@[expose] public section

/-! Every nonempty free chain started in the equilibrium distribution
acquires exactly the factor 1/n after the ball rescaling. -/

namespace SharpTorus
open MeasureTheory ProbabilityTheory Filter OMA.S_arxiv_2307_10325
open scoped ENNReal NNReal Topology
noncomputable section

variable {d n : ℕ} {V : Vec d → ℝ≥0∞} {L : ℝ}

theorem chainTail_scale (hd : 3 ≤ d) (hl : 0 < L) (hv : Measurable V) (k : ℕ) (x : Vec d) :
    chainTail (scaleTest L V) k x = chainTail V k (L • x) := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [chainTail,chainTail]
    simp_rw [ih]
    have he : (fun y ↦ scaleTest L V y * chainTail V k (L • y)) =
        scaleTest L (fun z ↦ V z * chainTail V k z) := by
      funext y
      simp only [scaleTest, mul_assoc]
    rw [he]
    exact greenOp_scale hd hl (hv.mul (measurable_chainTail hv k)) x

theorem chainTail_entrance (hd : 3 ≤ d) (hv : Measurable V)
    (hs : ∀ x ∉ unitBall d, V x = 0) (k : ℕ) :
    (∫⁻ x, chainTail V (k+1) x ∂ballInitial d) =
      ENNReal.ofReal ((ballCapacity d)⁻¹) * freeChain V k := by
  rw [chainTail]
  exact greenOp_entrance hd (hv.mul (measurable_chainTail hv k))
    (fun y hy ↦ by simp [hs y hy])

theorem freeChain_scale (hd : 3 ≤ d) (hl : 0 < L) (hv : Measurable V) (k : ℕ) :
    freeChain (scaleTest L V) k = ENNReal.ofReal (L^2 * (L^d)⁻¹) * freeChain V k := by
  let G := fun x ↦ V x * chainTail V k x
  have he (y : Vec d) : scaleTest L V y * chainTail (scaleTest L V) k y =
      ENNReal.ofReal (L^2) * G (L • y) := by
    rw [chainTail_scale hd hl hv]
    simp only [G,scaleTest,mul_assoc]
  unfold freeChain
  simp_rw [he]
  have hg : Measurable G := hv.mul (measurable_chainTail hv k)
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_scale_space hg hl,
    ← mul_assoc, ← ENNReal.ofReal_mul (sq_nonneg _)]

theorem scaled_chain_entrance (hd : 3 ≤ d) (hn : 0 < n) (hv : Measurable V)
    (hs : ∀ x ∉ openBallAt d (ballLength d n), V x = 0) (k : ℕ) :
    (∫⁻ x, chainTail (scaleTest (ballLength d n) V) (k+1) x ∂ballInitial d) =
      (n : ℝ≥0∞)⁻¹ * freeChain V k := by
  let L := ballLength d n
  have hc := capacity_pos hd
  have hx : 0 < (n : ℝ) / ballCapacity d := div_pos (by positivity) hc
  have hl : 0 < L := Real.rpow_pos_of_pos hx _
  have hsup : ∀ x ∉ unitBall d, scaleTest L V x = 0 := by
    intro x h
    have hh : L • x ∉ openBallAt d L := by
      intro hx'
      apply h
      change euclideanNorm (L • x) < L at hx'
      rwa [euclideanNorm_smul_pos hl, mul_lt_iff_lt_one_right hl] at hx'
    rw [scaleTest, hs _ hh, mul_zero]
  have hpow : L^2 * ((n : ℝ)/ballCapacity d) = L^d := time_eq_volume hd hx
  have he : (ballCapacity d)⁻¹ * (L^2 * (L^d)⁻¹) = (n : ℝ)⁻¹ := by
    rw [← hpow]
    field_simp
  rw [chainTail_entrance hd (measurable_scaleTest hv _) hsup, freeChain_scale hd hl hv,
    ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), he,
    ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_natCast]

end
end SharpTorus
