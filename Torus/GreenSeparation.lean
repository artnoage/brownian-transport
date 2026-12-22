module

public import Torus.GreenScale
public import Torus.ChainBound
public import Torus.RootFits
public import Torus.WindowTests
public import Torus.Compat

@[expose] public section

/-! Mixing of Green chain coefficients.  We prove that for two nonnegative
bounded tests supported in `box 0 r`, the chain coefficients of their sum
separate additively as the relative translation tends to infinity.

Three routes were considered:
1. Expand the Green chain over all binary labelings of its visits and bound
   each mixed word by one separated Green factor (direct but combinatorial).
2. Keep the recursion `chainTail` and prove an upper majorant for the mixed
   tail, using the explicit Newtonian decay of `greenDensity` (adopted).
3. Use compactness of localized Green operators (not available in this
   Mathlib pin and not quantitative).
-/

namespace SharpTorus
open MeasureTheory Filter OMA.S_arxiv_2307_10325
open scoped ENNReal NNReal Topology
noncomputable section

variable {d : ℕ}

/-- Uniform separated Green density bound used for well-separated boxes. -/
def greenSep (d : ℕ) (z : Vec d) : ℝ≥0∞ :=
  ENNReal.ofReal ((ballCapacity d)⁻¹ * (euclideanNorm z / 2) ^ (2 - (d : ℝ)))

lemma measurable_uncurry_shift_test {W : Vec d → ℝ≥0∞} (hW : Measurable W) (z : Vec d) :
    Measurable (fun x : Vec d => W (-z + x)) :=
  hW.comp (measurable_const.add measurable_id)

lemma greenDensity_eq_newtonian (hd : 3 ≤ d) {z : Vec d} (hz : z ≠ 0) :
    greenDensity z =
      ENNReal.ofReal ((ballCapacity d)⁻¹ * (euclideanNorm z) ^ (2 - (d : ℝ))) := by
  unfold greenDensity
  exact lintegral_Ici_heatKernelENNReal (by omega) hz

lemma greenDensity_nonneg (z : Vec d) : 0 ≤ greenDensity z := zero_le

lemma box_support_of_le_indicator {V : Vec d → ℝ≥0∞} {b : ℝ≥0∞} {r : ℝ}
    (hV : ∀ x, V x ≤ b * (box (0 : Vec d) r).indicator 1 x) {x : Vec d}
    (hx : x ∉ box (0 : Vec d) r) : V x = 0 := by
  have h := hV x
  rw [Set.indicator_of_notMem hx, mul_zero] at h
  exact le_antisymm h zero_le

lemma shifted_support_of_le_indicator {W : Vec d → ℝ≥0∞} {b : ℝ≥0∞} {r : ℝ}
    (hW : ∀ x, W x ≤ b * (box (0 : Vec d) r).indicator 1 x) (z x : Vec d)
    (hx : -z + x ∉ box (0 : Vec d) r) : W (-z + x) = 0 :=
  box_support_of_le_indicator hW hx

/-- A separated pair of points in the two boxes has Green density at most
`greenSep d z`, once `‖z‖ ≥ 2 √d r`. -/
lemma greenDensity_le_greenSep (hd : 3 ≤ d) {r : ℝ} (hr : 0 < r) {z : Vec d}
    (hz : 2 * Real.sqrt d * r ≤ euclideanNorm z) {x y : Vec d}
    (hx : x ∈ box (0 : Vec d) r) (hy : -z + y ∈ box (0 : Vec d) r) :
    greenDensity (y - x) ≤ greenSep d z := by
  have hdx := box_diameter (0 : Vec d) hr.le x hx (-z + y) hy
  have hnormu : euclideanNorm ((-z + y) - x) ≤ Real.sqrt d * r := by
    simpa [euclideanNorm_sub_comm] using hdx
  have htri0 : euclideanNorm z ≤
      euclideanNorm (y - x) + euclideanNorm ((-z + y) - x) := by
    have h1 := norm_from_corner z (x - (-z + y))
    have h2 : z - (x - (-z + y)) = y - x := by abel
    have h3 : euclideanNorm ((-z + y) - x) = euclideanNorm (x - (-z + y)) := by
      simpa using euclideanNorm_sub_comm (-z + y) x
    rw [h2] at h1
    rw [h3]
    exact h1
  have hnorm_ge : euclideanNorm z - Real.sqrt d * r ≤ euclideanNorm (y - x) := by
    linarith
  have hhalf : euclideanNorm z / 2 ≤ euclideanNorm (y - x) := by
    linarith [hz, hnorm_ge]
  have hdpos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hs : 0 < Real.sqrt d * r := mul_pos (Real.sqrt_pos.mpr hdpos) hr
  have hzpos : 0 < euclideanNorm z := by linarith [hz]
  have hpos : 0 < euclideanNorm z / 2 := by positivity
  have hnorm_pos : 0 < euclideanNorm (y - x) := hpos.trans_le hhalf
  have hyxne : y - x ≠ 0 := by
    intro h0
    have hzero : euclideanNorm (y - x) = 0 := by
      rw [h0]
      unfold euclideanNorm
      simp
    linarith
  rw [greenDensity_eq_newtonian hd hyxne, greenSep, ENNReal.ofReal_le_ofReal_iff]
  · have hcap := ballCapacity_pos (by omega : 2 < d)
    have hexp : (2 : ℝ) - (d : ℝ) ≤ 0 := by
      have : (2 : ℕ) ≤ d := by omega
      exact sub_nonpos.mpr (by exact_mod_cast this)
    have hpow := Real.rpow_le_rpow_of_nonpos hpos hhalf hexp
    exact mul_le_mul_of_nonneg_left hpow (inv_nonneg.mpr hcap.le)
  · exact mul_nonneg (inv_nonneg.mpr (ballCapacity_pos (by omega : 2 < d)).le)
      (Real.rpow_nonneg (by positivity) _)

/-- The uniform Green-potential bound attached to a cube of side `r`. -/
def boxGreenConst (d : ℕ) (r : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal
    ((1 + 2 * (((volume (box (0 : Vec d) r)).toReal) *
      (2 * Real.pi) ^ (-(d : ℝ) / 2)) / ((d : ℝ) - 2)) * (1 : ℝ) ^ 2)

lemma boxGreenConst_ne_top (d : ℕ) (r : ℝ) : boxGreenConst d r ≠ ∞ :=
  ENNReal.ofReal_ne_top

lemma greenOp_le_boxGreenConst (hd : 3 ≤ d) {r : ℝ}
    {V : Vec d → ℝ≥0∞} {b : ℝ≥0∞}
    (hV : ∀ x, V x ≤ b * (box (0 : Vec d) r).indicator 1 x) (x : Vec d) :
    greenOp V x ≤ b * boxGreenConst d r := by
  have ha := box_volume_finite (0 : Vec d) r
  have hA := box_measurable (0 : Vec d) r
  have hh := lintegral_heatOp_indicator_le (d := d) hd hA
    (C := (volume (box (0 : Vec d) r)).toReal)
    ENNReal.toReal_nonneg (r := 1) zero_lt_one
    (by simp [ENNReal.ofReal_toReal ha]) x
  exact (greenOp_mono hV x).trans
    ((greenOp_mul (measurable_const.indicator hA) b x).le.trans
      (mul_le_mul_right hh b))

lemma greenOp_add {F G : Vec d → ℝ≥0∞} (hF : Measurable F) (hG : Measurable G)
    (x : Vec d) :
    greenOp (fun y => F y + G y) x = greenOp F x + greenOp G x := by
  change greenOp (F + G) x = greenOp F x + greenOp G x
  rw [greenOp_density hF, greenOp_density hG, greenOp_density (hF.add hG)]
  have hD : Measurable (fun y : Vec d => greenDensity (y - x)) :=
    greenDensity_measurable.comp (measurable_id.sub measurable_const)
  have he : (fun y => (F + G) y * greenDensity (y - x)) =
      fun y => F y * greenDensity (y - x) + G y * greenDensity (y - x) := by
    funext y
    rw [Pi.add_apply, add_mul]
  rw [he]
  simpa only [Pi.mul_apply, Pi.add_apply] using
    (lintegral_add_left (hF.mul hD) (fun y : Vec d => G y * greenDensity (y - x)))

lemma greenOp_add_three {F G H : Vec d → ℝ≥0∞} (hF : Measurable F)
    (hG : Measurable G) (hH : Measurable H) (x : Vec d) :
    greenOp (fun y => F y + G y + H y) x =
      greenOp F x + greenOp G x + greenOp H x := by
  have hFG : Measurable (fun y => F y + G y) := hF.add hG
  calc
    greenOp (fun y => F y + G y + H y) x =
        greenOp (fun y => (F y + G y) + H y) x := rfl
    _ = greenOp (fun y => F y + G y) x + greenOp H x :=
        greenOp_add hFG hH x
    _ = _ := by rw [greenOp_add hF hG x]

lemma integral_shift_test {W : Vec d → ℝ≥0∞} (z : Vec d) :
    (∫⁻ x : Vec d, W (-z + x)) = ∫⁻ x : Vec d, W x := by
  have h := lintegral_add_left_eq_self (μ := (volume : Measure (Vec d)))
    (fun x : Vec d => W x) (-z)
  simpa [add_comm] using h

/-- Uniform Green potential bound from a pointwise bound on the density. -/
lemma greenOp_le_of_density_le {F : Vec d → ℝ≥0∞} (hF : Measurable F)
    {sep : ℝ≥0∞} {x : Vec d}
    (hsep : ∀ y, F y ≠ 0 → greenDensity (y - x) ≤ sep) :
    greenOp F x ≤ sep * (∫⁻ y, F y) := by
  rw [greenOp_density hF]
  calc
    (∫⁻ y, F y * greenDensity (y - x)) ≤ ∫⁻ y, F y * sep := by
      exact lintegral_mono fun y => by
        by_cases h : F y = 0
        · simp [h]
        · exact mul_le_mul_right (hsep y h) (F y)
    _ = (∫⁻ y, F y) * sep := lintegral_mul_const _ hF
    _ = sep * (∫⁻ y, F y) := mul_comm _ _

lemma chainTail_mono {V W : Vec d → ℝ≥0∞} (h : ∀ x, V x ≤ W x) (k : ℕ)
    (x : Vec d) : chainTail V k x ≤ chainTail W k x := by
  induction k generalizing x with
  | zero => exact le_rfl
  | succ k ih =>
    rw [chainTail, chainTail]
    apply greenOp_mono
    intro y
    exact mul_le_mul' (h y) (ih y)

/-- A shifted test has the same uniform Green potential bound as the original. -/
lemma greenOp_shift_le_boxGreenConst (hd : 3 ≤ d) {r : ℝ} {W : Vec d → ℝ≥0∞}
    {b : ℝ≥0∞} (hW : ∀ x, W x ≤ b * (box (0 : Vec d) r).indicator 1 x)
    (z x : Vec d) :
    greenOp (fun y => W (-z + y)) x ≤ b * boxGreenConst d r := by
  rw [greenOp_translate W (-z) x]
  exact greenOp_le_boxGreenConst hd hW (-z + x)

/-- Tail of a shifted test, evaluated in the other box, decays like
`greenSep d z` times the total mass. -/
lemma chainTail_shift_cross_le (hd : 3 ≤ d) {r : ℝ} (hr : 0 < r)
    {W : Vec d → ℝ≥0∞} {b : ℝ≥0∞} (hWmeas : Measurable W)
    (hW : ∀ x, W x ≤ b * (box (0 : Vec d) r).indicator 1 x)
    {z : Vec d} (hz : 2 * Real.sqrt d * r ≤ euclideanNorm z)
    {x : Vec d} (hx : x ∈ box (0 : Vec d) r) (k : ℕ) :
    chainTail (fun y => W (-z + y)) (k + 1) x ≤
      greenSep d z * (∫⁻ y, W y) * (b * boxGreenConst d r) ^ k := by
  let K := b * boxGreenConst d r
  have hWzmeas : Measurable (fun y : Vec d => W (-z + y)) :=
    measurable_uncurry_shift_test hWmeas z
  have hKWz : ∀ q, greenOp (fun y => W (-z + y)) q ≤ K := by
    intro q
    exact greenOp_shift_le_boxGreenConst hd hW z q
  have htail := chainTail_bound hWzmeas hKWz k
  have hsepOp : greenOp (fun y => W (-z + y)) x ≤
      greenSep d z * (∫⁻ y, W (-z + y)) := by
    apply greenOp_le_of_density_le hWzmeas
    intro y hy
    have hmem : -z + y ∈ box (0 : Vec d) r := by
      by_contra hnot
      exact hy (shifted_support_of_le_indicator hW z y hnot)
    exact greenDensity_le_greenSep hd hr hz hx hmem
  have hint : (∫⁻ y, W (-z + y)) = ∫⁻ y, W y := integral_shift_test z
  calc
    chainTail (fun y => W (-z + y)) (k + 1) x =
        greenOp (fun y => (fun q => W (-z + q)) y *
          chainTail (fun q => W (-z + q)) k y) x := rfl
    _ ≤ greenOp (fun y => (fun q => W (-z + q)) y * K ^ k) x := by
      apply greenOp_mono
      intro y
      exact mul_le_mul' le_rfl (htail y)
    _ = K ^ k * greenOp (fun y => W (-z + y)) x := by
      have hcomm : (fun y : Vec d => W (-z + y) * K ^ k) =
          fun y => K ^ k * W (-z + y) := by
        funext y; rw [mul_comm]
      rw [hcomm, greenOp_mul hWzmeas (K ^ k) x]
    _ ≤ K ^ k * (greenSep d z * (∫⁻ y, W (-z + y))) :=
      mul_le_mul_right hsepOp (K ^ k)
    _ = greenSep d z * (∫⁻ y, W y) * K ^ k := by
      rw [hint]
      ac_rfl

lemma greenDensity_sub_comm (hd : 3 ≤ d) (x y : Vec d) :
    greenDensity (x - y) = greenDensity (y - x) := by
  by_cases h : x = y
  · subst h; rfl
  · have hne : x - y ≠ 0 := sub_ne_zero.mpr h
    have hne' : y - x ≠ 0 := sub_ne_zero.mpr (fun hyx => h hyx.symm)
    rw [greenDensity_eq_newtonian hd hne, greenDensity_eq_newtonian hd hne',
      euclideanNorm_sub_comm x y]

/-- Tail of the unshifted test, evaluated in the shifted box, decays similarly. -/
lemma chainTail_left_cross_le (hd : 3 ≤ d) {r : ℝ} (hr : 0 < r)
    {V : Vec d → ℝ≥0∞} {b : ℝ≥0∞} (hVmeas : Measurable V)
    (hV : ∀ x, V x ≤ b * (box (0 : Vec d) r).indicator 1 x)
    {z : Vec d} (hz : 2 * Real.sqrt d * r ≤ euclideanNorm z)
    {x : Vec d} (hx : -z + x ∈ box (0 : Vec d) r) (k : ℕ) :
    chainTail V (k + 1) x ≤
      greenSep d z * (∫⁻ y, V y) * (b * boxGreenConst d r) ^ k := by
  let K := b * boxGreenConst d r
  have hKV : ∀ q, greenOp V q ≤ K := fun q => greenOp_le_boxGreenConst hd hV q
  have htail := chainTail_bound hVmeas hKV k
  have hsepOp : greenOp V x ≤ greenSep d z * (∫⁻ y, V y) := by
    apply greenOp_le_of_density_le hVmeas
    intro y hy
    have hmem : y ∈ box (0 : Vec d) r := by
      by_contra hnot
      exact hy (box_support_of_le_indicator hV hnot)
    have hcd := greenDensity_le_greenSep hd hr hz hmem hx
    rw [greenDensity_sub_comm hd y x]
    exact hcd
  calc
    chainTail V (k + 1) x = greenOp (fun y => V y * chainTail V k y) x := rfl
    _ ≤ greenOp (fun y => V y * K ^ k) x := by
      apply greenOp_mono
      intro y
      simpa [mul_comm] using mul_le_mul_left (htail y) (V y)
    _ = K ^ k * greenOp V x := by
      have hcomm : (fun y : Vec d => V y * K ^ k) =
          fun y => K ^ k * V y := by
        funext y; rw [mul_comm]
      rw [hcomm, greenOp_mul hVmeas (K ^ k) x]
    _ ≤ K ^ k * (greenSep d z * (∫⁻ y, V y)) :=
      mul_le_mul_right hsepOp (K ^ k)
    _ = greenSep d z * (∫⁻ y, V y) * K ^ k := by ac_rfl

/-- Coefficients for the mixed-tail majorant. -/
def mixCoeff (K M : ℝ≥0∞) : ℕ → ℝ≥0∞
  | 0 => 0
  | k + 1 => 2 * K * mixCoeff K M k + M * K ^ k

/-- Cross composition: `V` followed by the shifted tail. -/
lemma greenOp_mul_shiftTail_le (hd : 3 ≤ d) {r : ℝ} (hr : 0 < r)
    {V W : Vec d → ℝ≥0∞} {b : ℝ≥0∞} (hVmeas : Measurable V)
    (hV : ∀ x, V x ≤ b * (box (0 : Vec d) r).indicator 1 x)
    (hWmeas : Measurable W)
    (hW : ∀ x, W x ≤ b * (box (0 : Vec d) r).indicator 1 x)
    {z : Vec d} (hz : 2 * Real.sqrt d * r ≤ euclideanNorm z)
    {k : ℕ} (hk : 1 ≤ k) (x : Vec d) :
    greenOp (fun y => V y * chainTail (fun q => W (-z + q)) k y) x ≤
      greenSep d z * (∫⁻ y, W y) * (b * boxGreenConst d r) ^ k := by
  let K := b * boxGreenConst d r
  let sep := greenSep d z
  have hWzmeas : Measurable (fun y : Vec d => W (-z + y)) :=
    measurable_uncurry_shift_test hWmeas z
  have hQmeas : Measurable (chainTail (fun q => W (-z + q)) k) :=
    measurable_chainTail hWzmeas k
  let C := sep * (∫⁻ y, W y) * K ^ (k - 1)
  have hQbound : ∀ y, V y * chainTail (fun q => W (-z + q)) k y ≤ V y * C := by
    intro y
    by_cases hV0 : V y = 0
    · simp [hV0]
    · have hybox : y ∈ box (0 : Vec d) r := by
        by_contra hnot
        exact hV0 (box_support_of_le_indicator hV hnot)
      have hkeq : k = (k - 1) + 1 := by omega
      have hcross := chainTail_shift_cross_le hd hr hWmeas hW hz hybox (k - 1)
      rw [← hkeq] at hcross
      exact mul_le_mul' le_rfl hcross
  have hKV : ∀ q, greenOp V q ≤ K := fun q => greenOp_le_boxGreenConst hd hV q
  calc
    greenOp (fun y => V y * chainTail (fun q => W (-z + q)) k y) x
        ≤ greenOp (fun y => V y * C) x := greenOp_mono hQbound x
    _ = C * greenOp V x := by
      have hcomm : (fun y : Vec d => V y * C) = fun y => C * V y := by
        funext y; rw [mul_comm]
      rw [hcomm, greenOp_mul hVmeas C x]
    _ ≤ C * K := mul_le_mul_right (hKV x) C
    _ = greenSep d z * (∫⁻ y, W y) * K ^ k := by
      have hpow : K ^ (k - 1) * K = K ^ k := by
        rw [← pow_succ, Nat.sub_add_cancel hk]
      dsimp [C]
      rw [mul_assoc, hpow]

/-- Cross composition: the shifted test followed by the unshifted tail. -/
lemma greenOp_mul_leftTail_le (hd : 3 ≤ d) {r : ℝ} (hr : 0 < r)
    {V W : Vec d → ℝ≥0∞} {b : ℝ≥0∞} (hVmeas : Measurable V)
    (hV : ∀ x, V x ≤ b * (box (0 : Vec d) r).indicator 1 x)
    (hWmeas : Measurable W)
    (hW : ∀ x, W x ≤ b * (box (0 : Vec d) r).indicator 1 x)
    {z : Vec d} (hz : 2 * Real.sqrt d * r ≤ euclideanNorm z)
    {k : ℕ} (hk : 1 ≤ k) (x : Vec d) :
    greenOp (fun y => W (-z + y) * chainTail V k y) x ≤
      greenSep d z * (∫⁻ y, V y) * (b * boxGreenConst d r) ^ k := by
  let K := b * boxGreenConst d r
  let sep := greenSep d z
  have hWzmeas : Measurable (fun y : Vec d => W (-z + y)) :=
    measurable_uncurry_shift_test hWmeas z
  have hPmeas : Measurable (chainTail V k) := measurable_chainTail hVmeas k
  let C := sep * (∫⁻ y, V y) * K ^ (k - 1)
  have hPbound : ∀ y, W (-z + y) * chainTail V k y ≤ W (-z + y) * C := by
    intro y
    by_cases hW0 : W (-z + y) = 0
    · simp [hW0]
    · have hybox : -z + y ∈ box (0 : Vec d) r := by
        by_contra hnot
        exact hW0 (shifted_support_of_le_indicator hW z y hnot)
      have hkeq : k = (k - 1) + 1 := by omega
      have hcross := chainTail_left_cross_le hd hr hVmeas hV hz hybox (k - 1)
      rw [← hkeq] at hcross
      exact mul_le_mul' le_rfl hcross
  have hKWz : ∀ q, greenOp (fun y => W (-z + y)) q ≤ K :=
    fun q => greenOp_shift_le_boxGreenConst hd hW z q
  calc
    greenOp (fun y => W (-z + y) * chainTail V k y) x
        ≤ greenOp (fun y => W (-z + y) * C) x := greenOp_mono hPbound x
    _ = C * greenOp (fun y => W (-z + y)) x := by
      have hcomm : (fun y : Vec d => W (-z + y) * C) =
          fun y => C * W (-z + y) := by
        funext y; rw [mul_comm]
      rw [hcomm, greenOp_mul hWzmeas C x]
    _ ≤ C * K := mul_le_mul_right (hKWz x) C
    _ = greenSep d z * (∫⁻ y, V y) * K ^ k := by
      have hpow : K ^ (k - 1) * K = K ^ k := by
        rw [← pow_succ, Nat.sub_add_cancel hk]
      dsimp [C]
      rw [mul_assoc, hpow]

lemma greenOp_mul_sum3 {X P Q C : Vec d → ℝ≥0∞} (hX : Measurable X)
    (hP : Measurable P) (hQ : Measurable Q) (hC : Measurable C) (x : Vec d) :
    greenOp (fun y => X y * (P y + Q y + C y)) x =
      greenOp (fun y => X y * P y) x + greenOp (fun y => X y * Q y) x +
        greenOp (fun y => X y * C y) x := by
  have he : (fun y => X y * (P y + Q y + C y)) =
      fun y => X y * P y + X y * Q y + X y * C y := by
    funext y; rw [mul_add, mul_add]
  rw [he]
  exact greenOp_add_three (F := fun y => X y * P y) (G := fun y => X y * Q y)
    (H := fun y => X y * C y) (hX.mul hP) (hX.mul hQ) (hX.mul hC) x

/-- Pointwise majorant for the mixed chain tail. -/
lemma chainTail_sum_le_majorant (hd : 3 ≤ d) {r : ℝ} (hr : 0 < r)
    {b : ℝ≥0∞} {V W : Vec d → ℝ≥0∞} (hVmeas : Measurable V)
    (hWmeas : Measurable W)
    (hV : ∀ x, V x ≤ b * (box (0 : Vec d) r).indicator 1 x)
    (hW : ∀ x, W x ≤ b * (box (0 : Vec d) r).indicator 1 x)
    {z : Vec d} (hz : 2 * Real.sqrt d * r ≤ euclideanNorm z) :
    ∀ k : ℕ, 1 ≤ k → ∀ x : Vec d,
      chainTail (fun y => V y + W (-z + y)) k x ≤
        chainTail V k x + chainTail (fun y => W (-z + y)) k x +
          greenSep d z * mixCoeff (b * boxGreenConst d r)
            ((∫⁻ y, V y) + (∫⁻ y, W y)) k := by
  let S : Vec d → ℝ≥0∞ := fun y => V y + W (-z + y)
  let Wz : Vec d → ℝ≥0∞ := fun y => W (-z + y)
  let K : ℝ≥0∞ := b * boxGreenConst d r
  let sep : ℝ≥0∞ := greenSep d z
  let M : ℝ≥0∞ := (∫⁻ y, V y) + (∫⁻ y, W y)
  have hWzmeas : Measurable Wz := measurable_uncurry_shift_test hWmeas z
  have hSmeas : Measurable S := hVmeas.add hWzmeas
  have hbase : ∀ x : Vec d, chainTail S 1 x = chainTail V 1 x + chainTail Wz 1 x := by
    intro x
    simp only [chainTail, mul_one]
    exact greenOp_add hVmeas hWzmeas x
  intro k hk
  induction k, hk using Nat.le_induction with
  | base =>
    intro x
    rw [hbase x]
    exact le_self_add
  | succ k hk ih =>
    intro x
    let Pk := chainTail V k
    let Qk := chainTail Wz k
    let Dk := mixCoeff K M k
    let B : Vec d → ℝ≥0∞ := fun y => Pk y + Qk y + sep * Dk
    have hPmeas : Measurable Pk := measurable_chainTail hVmeas k
    have hQmeas : Measurable Qk := measurable_chainTail hWzmeas k
    have hBmeas : Measurable B := (hPmeas.add hQmeas).add measurable_const
    have hstep1 : chainTail S (k + 1) x ≤ greenOp (fun y => S y * B y) x := by
      rw [chainTail]
      apply greenOp_mono
      intro y
      exact mul_le_mul' le_rfl (ih y)
    have hsplitS : (fun y : Vec d => S y * B y) =
        fun y => V y * B y + Wz y * B y := by
      funext y; dsimp [S]; rw [add_mul]
    have hgreenS : greenOp (fun y => S y * B y) x =
        greenOp (fun y => V y * B y) x + greenOp (fun y => Wz y * B y) x := by
      rw [hsplitS]
      exact greenOp_add (F := fun y => V y * B y) (G := fun y => Wz y * B y)
        (hVmeas.mul hBmeas) (hWzmeas.mul hBmeas) x
    have hVexp : greenOp (fun y => V y * B y) x =
        greenOp (fun y => V y * Pk y) x +
          greenOp (fun y => V y * Qk y) x +
          greenOp (fun y => V y * (sep * Dk)) x := by
      dsimp [B]
      rw [greenOp_mul_sum3 hVmeas hPmeas hQmeas measurable_const x]
    have hWexp : greenOp (fun y => Wz y * B y) x =
        greenOp (fun y => Wz y * Pk y) x +
          greenOp (fun y => Wz y * Qk y) x +
          greenOp (fun y => Wz y * (sep * Dk)) x := by
      dsimp [B]
      rw [greenOp_mul_sum3 hWzmeas hPmeas hQmeas measurable_const x]
    have hVP : greenOp (fun y => V y * Pk y) x = chainTail V (k + 1) x := rfl
    have hWQ : greenOp (fun y => Wz y * Qk y) x = chainTail Wz (k + 1) x := rfl
    have hVQ : greenOp (fun y => V y * Qk y) x ≤
        sep * (∫⁻ y, W y) * K ^ k := by
      exact greenOp_mul_shiftTail_le hd hr hVmeas hV hWmeas hW hz hk x
    have hWP : greenOp (fun y => Wz y * Pk y) x ≤
        sep * (∫⁻ y, V y) * K ^ k := by
      exact greenOp_mul_leftTail_le hd hr hVmeas hV hWmeas hW hz hk x
    have hVC : greenOp (fun y => V y * (sep * Dk)) x ≤ sep * Dk * K := by
      have hcomm : (fun y : Vec d => V y * (sep * Dk)) =
          fun y => (sep * Dk) * V y := by funext y; rw [mul_comm]
      rw [hcomm, greenOp_mul hVmeas (sep * Dk) x]
      exact mul_le_mul_right (greenOp_le_boxGreenConst hd hV x) (sep * Dk)
    have hWC : greenOp (fun y => Wz y * (sep * Dk)) x ≤ sep * Dk * K := by
      have hcomm : (fun y : Vec d => Wz y * (sep * Dk)) =
          fun y => (sep * Dk) * Wz y := by funext y; rw [mul_comm]
      rw [hcomm, greenOp_mul hWzmeas (sep * Dk) x]
      exact mul_le_mul_right (greenOp_shift_le_boxGreenConst hd hW z x) (sep * Dk)
    have hDsucc : mixCoeff K M (k + 1) = 2 * K * Dk + M * K ^ k := by
      dsimp [Dk]; rw [mixCoeff]
    have hVbound : greenOp (fun y => V y * B y) x ≤
        chainTail V (k + 1) x + sep * (∫⁻ y, W y) * K ^ k + sep * Dk * K := by
      rw [hVexp, hVP]
      exact add_le_add (add_le_add le_rfl hVQ) hVC
    have hWbound : greenOp (fun y => Wz y * B y) x ≤
        chainTail Wz (k + 1) x + sep * (∫⁻ y, V y) * K ^ k + sep * Dk * K := by
      rw [hWexp, hWQ]
      calc
        greenOp (fun y => Wz y * Pk y) x + chainTail Wz (k + 1) x +
            greenOp (fun y => Wz y * (sep * Dk)) x
            ≤ sep * (∫⁻ y, V y) * K ^ k + chainTail Wz (k + 1) x +
                sep * Dk * K :=
          add_le_add (add_le_add hWP le_rfl) hWC
        _ = _ := by ac_rfl
    calc
      chainTail S (k + 1) x
          ≤ greenOp (fun y => S y * B y) x := hstep1
      _ = greenOp (fun y => V y * B y) x + greenOp (fun y => Wz y * B y) x := hgreenS
      _ ≤ (chainTail V (k + 1) x + sep * (∫⁻ y, W y) * K ^ k + sep * Dk * K) +
            (chainTail Wz (k + 1) x + sep * (∫⁻ y, V y) * K ^ k + sep * Dk * K) :=
        add_le_add hVbound hWbound
      _ = chainTail V (k + 1) x + chainTail Wz (k + 1) x +
            (sep * (∫⁻ y, W y) * K ^ k + sep * (∫⁻ y, V y) * K ^ k +
              sep * Dk * K + sep * Dk * K) := by ac_rfl
      _ = chainTail V (k + 1) x + chainTail Wz (k + 1) x +
            sep * mixCoeff K M (k + 1) := by
        rw [hDsucc]
        dsimp [M]
        ring_nf

lemma lintegral_mul_sum3 {X P Q C : Vec d → ℝ≥0∞} (hX : Measurable X)
    (hP : Measurable P) (hQ : Measurable Q) (_hC : Measurable C) :
    (∫⁻ y, X y * (P y + Q y + C y)) =
      (∫⁻ y, X y * P y) + (∫⁻ y, X y * Q y) + (∫⁻ y, X y * C y) := by
  have he : (fun y => X y * (P y + Q y + C y)) =
      fun y => X y * P y + (X y * Q y + X y * C y) := by
    funext y; rw [mul_add, mul_add, add_assoc]
  rw [he]
  have hfP : Measurable (fun y => X y * P y) := hX.mul hP
  have hfQ : Measurable (fun y => X y * Q y) := hX.mul hQ
  rw [lintegral_add_left (f := fun y => X y * P y) hfP]
  rw [lintegral_add_left (f := fun y => X y * Q y) hfQ]
  ac_rfl

lemma integral_mul_shiftTail_le (hd : 3 ≤ d) {r : ℝ} (hr : 0 < r)
    {V W : Vec d → ℝ≥0∞} {b : ℝ≥0∞} (hVmeas : Measurable V)
    (hV : ∀ x, V x ≤ b * (box (0 : Vec d) r).indicator 1 x)
    (hWmeas : Measurable W)
    (hW : ∀ x, W x ≤ b * (box (0 : Vec d) r).indicator 1 x)
    {z : Vec d} (hz : 2 * Real.sqrt d * r ≤ euclideanNorm z)
    {k : ℕ} (hk : 1 ≤ k) :
    (∫⁻ y, V y * chainTail (fun q => W (-z + q)) k y) ≤
      greenSep d z * (∫⁻ y, W y) * (∫⁻ y, V y) *
        (b * boxGreenConst d r) ^ (k - 1) := by
  let K := b * boxGreenConst d r
  let C := greenSep d z * (∫⁻ y, W y) * K ^ (k - 1)
  have hWzmeas : Measurable (fun y : Vec d => W (-z + y)) :=
    measurable_uncurry_shift_test hWmeas z
  have hQmeas : Measurable (chainTail (fun q => W (-z + q)) k) :=
    measurable_chainTail hWzmeas k
  have hpt : ∀ y, V y * chainTail (fun q => W (-z + q)) k y ≤ V y * C := by
    intro y
    by_cases hV0 : V y = 0
    · simp [hV0]
    · have hybox : y ∈ box (0 : Vec d) r := by
        by_contra hnot
        exact hV0 (box_support_of_le_indicator hV hnot)
      have hcross := chainTail_shift_cross_le hd hr hWmeas hW hz hybox (k - 1)
      have hkeq : k = (k - 1) + 1 := by omega
      rw [← hkeq] at hcross
      exact mul_le_mul' le_rfl hcross
  calc
    (∫⁻ y, V y * chainTail (fun q => W (-z + q)) k y)
        ≤ ∫⁻ y, V y * C := lintegral_mono hpt
    _ = (∫⁻ y, V y) * C := lintegral_mul_const C hVmeas
    _ = greenSep d z * (∫⁻ y, W y) * (∫⁻ y, V y) * K ^ (k - 1) := by
      dsimp [C]; ac_rfl

lemma integral_mul_leftTail_le (hd : 3 ≤ d) {r : ℝ} (hr : 0 < r)
    {V W : Vec d → ℝ≥0∞} {b : ℝ≥0∞} (hVmeas : Measurable V)
    (hV : ∀ x, V x ≤ b * (box (0 : Vec d) r).indicator 1 x)
    (hWmeas : Measurable W)
    (hW : ∀ x, W x ≤ b * (box (0 : Vec d) r).indicator 1 x)
    {z : Vec d} (hz : 2 * Real.sqrt d * r ≤ euclideanNorm z)
    {k : ℕ} (hk : 1 ≤ k) :
    (∫⁻ y, W (-z + y) * chainTail V k y) ≤
      greenSep d z * (∫⁻ y, V y) * (∫⁻ y, W y) *
        (b * boxGreenConst d r) ^ (k - 1) := by
  let K := b * boxGreenConst d r
  let C := greenSep d z * (∫⁻ y, V y) * K ^ (k - 1)
  have hWzmeas : Measurable (fun y : Vec d => W (-z + y)) :=
    measurable_uncurry_shift_test hWmeas z
  have hPmeas : Measurable (chainTail V k) := measurable_chainTail hVmeas k
  have hpt : ∀ y, W (-z + y) * chainTail V k y ≤ W (-z + y) * C := by
    intro y
    by_cases hW0 : W (-z + y) = 0
    · simp [hW0]
    · have hybox : -z + y ∈ box (0 : Vec d) r := by
        by_contra hnot
        exact hW0 (shifted_support_of_le_indicator hW z y hnot)
      have hcross := chainTail_left_cross_le hd hr hVmeas hV hz hybox (k - 1)
      have hkeq : k = (k - 1) + 1 := by omega
      rw [← hkeq] at hcross
      exact mul_le_mul' le_rfl hcross
  calc
    (∫⁻ y, W (-z + y) * chainTail V k y)
        ≤ ∫⁻ y, W (-z + y) * C := lintegral_mono hpt
    _ = (∫⁻ y, W (-z + y)) * C := lintegral_mul_const C hWzmeas
    _ = (∫⁻ y, W y) * C := by rw [integral_shift_test]
    _ = greenSep d z * (∫⁻ y, V y) * (∫⁻ y, W y) * K ^ (k - 1) := by
      dsimp [C]; ac_rfl

/-- Upper bound for the free chain of a sum of two separated tests. -/
lemma freeChain_sum_le_upper (hd : 3 ≤ d) {r : ℝ} (hr : 0 < r)
    {b : ℝ≥0∞} {V W : Vec d → ℝ≥0∞} (hVmeas : Measurable V)
    (hWmeas : Measurable W)
    (hV : ∀ x, V x ≤ b * (box (0 : Vec d) r).indicator 1 x)
    (hW : ∀ x, W x ≤ b * (box (0 : Vec d) r).indicator 1 x)
    {z : Vec d} (hz : 2 * Real.sqrt d * r ≤ euclideanNorm z)
    {k : ℕ} (hk : 1 ≤ k) :
    freeChain (fun y => V y + W (-z + y)) k ≤
      freeChain V k + freeChain (fun y => W (-z + y)) k +
        (2 * (greenSep d z * (∫⁻ y, W y) * (∫⁻ y, V y) *
          (b * boxGreenConst d r) ^ (k - 1)) +
        (greenSep d z * mixCoeff (b * boxGreenConst d r)
          ((∫⁻ y, V y) + (∫⁻ y, W y)) k) *
          ((∫⁻ y, V y) + (∫⁻ y, W y))) := by
  let S : Vec d → ℝ≥0∞ := fun y => V y + W (-z + y)
  let Wz : Vec d → ℝ≥0∞ := fun y => W (-z + y)
  let K : ℝ≥0∞ := b * boxGreenConst d r
  let sep : ℝ≥0∞ := greenSep d z
  let MV : ℝ≥0∞ := ∫⁻ y, V y
  let MW : ℝ≥0∞ := ∫⁻ y, W y
  let M : ℝ≥0∞ := MV + MW
  let Dk : ℝ≥0∞ := mixCoeff K M k
  let C : ℝ≥0∞ := sep * Dk
  let Pk := chainTail V k
  let Qk := chainTail Wz k
  have hWzmeas : Measurable Wz := measurable_uncurry_shift_test hWmeas z
  have hPmeas : Measurable Pk := measurable_chainTail hVmeas k
  have hQmeas : Measurable Qk := measurable_chainTail hWzmeas k
  have hBmeas : Measurable (fun y => Pk y + Qk y + C) :=
    (hPmeas.add hQmeas).add measurable_const
  have hmajor := chainTail_sum_le_majorant hd hr hVmeas hWmeas hV hW hz k hk
  have hmono : freeChain S k ≤
      ∫⁻ y, S y * (Pk y + Qk y + C) := by
    unfold freeChain
    apply lintegral_mono
    intro x
    exact mul_le_mul' le_rfl (hmajor x)
  have hsplit : (∫⁻ y, S y * (Pk y + Qk y + C)) =
      (∫⁻ y, V y * Pk y) + (∫⁻ y, V y * Qk y) + (∫⁻ y, V y * C) +
        (∫⁻ y, Wz y * Pk y) + (∫⁻ y, Wz y * Qk y) + (∫⁻ y, Wz y * C) := by
    have he : (fun y => S y * (Pk y + Qk y + C)) =
        fun y => V y * (Pk y + Qk y + C) + Wz y * (Pk y + Qk y + C) := by
      funext y; dsimp [S, Wz]; rw [add_mul]
    rw [he]
    have hfV : Measurable (fun y => V y * (Pk y + Qk y + C)) :=
      hVmeas.mul hBmeas
    rw [lintegral_add_left (f := fun y => V y * (Pk y + Qk y + C)) hfV]
    rw [lintegral_mul_sum3 hVmeas hPmeas hQmeas measurable_const]
    rw [lintegral_mul_sum3 hWzmeas hPmeas hQmeas measurable_const]
    ac_rfl
  have hVP : (∫⁻ y, V y * Pk y) = freeChain V k := rfl
  have hWQ : (∫⁻ y, Wz y * Qk y) = freeChain Wz k := rfl
  have hVQ : (∫⁻ y, V y * Qk y) ≤ sep * MW * MV * K ^ (k - 1) := by
    simpa [sep, MW, MV, K, Wz] using
      integral_mul_shiftTail_le hd hr hVmeas hV hWmeas hW hz hk
  have hWP : (∫⁻ y, Wz y * Pk y) ≤ sep * MV * MW * K ^ (k - 1) := by
    simpa [sep, MW, MV, K, Wz, Pk] using
      integral_mul_leftTail_le hd hr hVmeas hV hWmeas hW hz hk
  have hVC : (∫⁻ y, V y * C) = MV * C := by
    dsimp [MV]; exact lintegral_mul_const C hVmeas
  have hWC : (∫⁻ y, Wz y * C) = MW * C := by
    dsimp [MW, C]
    rw [lintegral_mul_const (sep * Dk) hWzmeas, integral_shift_test]
  calc
    freeChain S k
        ≤ ∫⁻ y, S y * (Pk y + Qk y + C) := hmono
    _ = (∫⁻ y, V y * Pk y) + (∫⁻ y, V y * Qk y) + (∫⁻ y, V y * C) +
          (∫⁻ y, Wz y * Pk y) + (∫⁻ y, Wz y * Qk y) + (∫⁻ y, Wz y * C) := hsplit
    _ ≤ freeChain V k + sep * MW * MV * K ^ (k - 1) + MV * C +
          sep * MV * MW * K ^ (k - 1) + freeChain Wz k + MW * C := by
      rw [hVP, hWQ, hVC, hWC]
      exact add_le_add (add_le_add (add_le_add (add_le_add (add_le_add le_rfl hVQ) le_rfl) hWP) le_rfl) le_rfl
    _ = freeChain V k + freeChain Wz k +
          (2 * (sep * MW * MV * K ^ (k - 1)) + C * M) := by
      dsimp [M]
      ring_nf
    _ = freeChain V k + freeChain (fun y => W (-z + y)) k +
          (2 * (greenSep d z * (∫⁻ y, W y) * (∫⁻ y, V y) *
            (b * boxGreenConst d r) ^ (k - 1)) +
          (greenSep d z * mixCoeff (b * boxGreenConst d r)
            ((∫⁻ y, V y) + (∫⁻ y, W y)) k) *
            ((∫⁻ y, V y) + (∫⁻ y, W y))) := by
      dsimp [Wz, sep, MV, MW, K, C, Dk]

/-- The sum of the two pure chain coefficients is at most the chain
coefficient of the summed test. -/
lemma freeChain_add_lower {V W : Vec d → ℝ≥0∞} (hVmeas : Measurable V)
    (hWmeas : Measurable W) (z : Vec d) (k : ℕ) :
    freeChain V k + freeChain (fun y => W (-z + y)) k ≤
      freeChain (fun y => V y + W (-z + y)) k := by
  let S : Vec d → ℝ≥0∞ := fun y => V y + W (-z + y)
  let Wz : Vec d → ℝ≥0∞ := fun y => W (-z + y)
  have hWzmeas : Measurable Wz := measurable_uncurry_shift_test hWmeas z
  have hSmeas : Measurable S := hVmeas.add hWzmeas
  induction k with
  | zero =>
    unfold freeChain
    simp only [chainTail, mul_one]
    change (∫⁻ y, V y) + (∫⁻ y, Wz y) ≤ ∫⁻ y, S y
    have hS : S = V + Wz := rfl
    rw [hS]
    exact (lintegral_add_left (f := V) hVmeas Wz).ge
  | succ k ih =>
    let A := chainTail S k
    let P := chainTail V k
    let Q := chainTail Wz k
    have hPmeas : Measurable P := measurable_chainTail hVmeas k
    have hQmeas : Measurable Q := measurable_chainTail hWzmeas k
    have hAmeas : Measurable A := measurable_chainTail hSmeas k
    have hPle : ∀ x, P x ≤ A x := fun x =>
      chainTail_mono (fun y => by dsimp [S, Wz]; exact le_self_add) k x
    have hQle : ∀ x, Q x ≤ A x := fun x =>
      chainTail_mono (fun y => by dsimp [S, Wz]; exact le_add_left le_rfl) k x
    let TV := greenOp (fun y => V y * A y)
    let TW := greenOp (fun y => Wz y * A y)
    have hTVmeas : Measurable TV := measurable_greenOp (hVmeas.mul hAmeas)
    have hTWmeas : Measurable TW := measurable_greenOp (hWzmeas.mul hAmeas)
    have hSstep : chainTail S (k + 1) = fun x => TV x + TW x := by
      funext x
      show greenOp (fun y => S y * A y) x = TV x + TW x
      have hsplit : (fun y => S y * A y) =
          fun y => V y * A y + Wz y * A y := by
        funext y; dsimp [S, Wz]; rw [add_mul]
      rw [hsplit]
      exact greenOp_add (F := fun y => V y * A y) (G := fun y => Wz y * A y)
        (hVmeas.mul hAmeas) (hWzmeas.mul hAmeas) x
    have hVPle : ∀ x, greenOp (fun y => V y * P y) x ≤ TV x := by
      intro x; apply greenOp_mono; intro y
      exact mul_le_mul' le_rfl (hPle y)
    have hWQle : ∀ x, greenOp (fun y => Wz y * Q y) x ≤ TW x := by
      intro x; apply greenOp_mono; intro y
      exact mul_le_mul' le_rfl (hQle y)
    have hVint : (∫⁻ y, V y * greenOp (fun q => V q * P q) y) ≤
        ∫⁻ y, V y * TV y := by
      apply lintegral_mono; intro y
      exact mul_le_mul' le_rfl (hVPle y)
    have hWint : (∫⁻ y, Wz y * greenOp (fun q => Wz q * Q q) y) ≤
        ∫⁻ y, Wz y * TW y := by
      apply lintegral_mono; intro y
      exact mul_le_mul' le_rfl (hWQle y)
    have hTVprod_meas : Measurable (fun y => V y * TV y) := hVmeas.mul hTVmeas
    have hTWprod_meas : Measurable (fun y => Wz y * TW y) := hWzmeas.mul hTWmeas
    calc
      freeChain V (k + 1) + freeChain Wz (k + 1)
          = (∫⁻ y, V y * greenOp (fun q => V q * P q) y) +
              (∫⁻ y, Wz y * greenOp (fun q => Wz q * Q q) y) := rfl
      _ ≤ (∫⁻ y, V y * TV y) + (∫⁻ y, Wz y * TW y) := add_le_add hVint hWint
      _ = ∫⁻ y, (V y * TV y + Wz y * TW y) := by
        rw [lintegral_add_left (f := fun y => V y * TV y) hTVprod_meas
          (fun y => Wz y * TW y)]
      _ ≤ ∫⁻ y, S y * (TV y + TW y) := by
        apply lintegral_mono; intro y
        have htot : (V y + Wz y) * (TV y + TW y) =
            (V y * TV y + Wz y * TW y) + (V y * TW y + Wz y * TV y) := by
          ring_nf
        dsimp [S, Wz]
        rw [htot]
        exact le_self_add
      _ = freeChain S (k + 1) := by
        unfold freeChain
        rw [hSstep]

lemma norm_le_euclideanNorm (z : Vec d) : ‖z‖ ≤ euclideanNorm z := by
  rw [pi_norm_le_iff_of_nonneg (euclideanNorm_nonneg z)]
  intro i
  simpa [Real.norm_eq_abs] using coordinate_bound z i

lemma tendsto_euclideanNorm_cocompact_atTop :
    Tendsto (fun z : Vec d => euclideanNorm z) (cocompact (Vec d)) atTop := by
  have hnorm : Tendsto (fun z : Vec d => ‖z‖) (cocompact (Vec d)) atTop :=
    tendsto_norm_cocompact_atTop
  exact tendsto_atTop_mono (fun z => norm_le_euclideanNorm z) hnorm

lemma greenSep_toReal_eq (hd : 3 ≤ d) (z : Vec d) :
    (greenSep d z).toReal =
      (ballCapacity d)⁻¹ * (euclideanNorm z / 2) ^ (2 - (d : ℝ)) := by
  rw [greenSep, ENNReal.toReal_ofReal]
  have hpow : 0 ≤ (euclideanNorm z / 2) ^ (2 - (d : ℝ)) :=
    Real.rpow_nonneg (div_nonneg (euclideanNorm_nonneg z) (by norm_num)) _
  have hcap : 0 ≤ (ballCapacity d)⁻¹ := by
    exact inv_nonneg.mpr (le_of_lt (ballCapacity_pos (by omega : 2 < d)))
  exact mul_nonneg hcap hpow

lemma tendsto_greenSep_toReal_zero (hd : 3 ≤ d) :
    Tendsto (fun z : Vec d => (greenSep d z).toReal) (cocompact (Vec d)) (𝓝 0) := by
  have hnorm := tendsto_euclideanNorm_cocompact_atTop (d := d)
  have hbase : Tendsto (fun z : Vec d => euclideanNorm z / 2)
      (cocompact (Vec d)) atTop :=
    Tendsto.atTop_div_const (by norm_num : (0 : ℝ) < 2) hnorm
  have hpow_atTop : Tendsto (fun x : ℝ => x ^ (2 - (d : ℝ))) atTop (𝓝 0) := by
    have hy : 0 < (d : ℝ) - 2 := by
      have : (3 : ℝ) ≤ d := by exact_mod_cast hd
      linarith
    have h := tendsto_rpow_neg_atTop hy
    have he : (fun x : ℝ => x ^ (2 - (d : ℝ))) =
        fun x : ℝ => x ^ (-((d : ℝ) - 2)) := by
      funext x; congr 1; ring
    rw [he]
    exact h
  have hcomp : Tendsto (fun z : Vec d => (euclideanNorm z / 2) ^ (2 - (d : ℝ)))
      (cocompact (Vec d)) (𝓝 0) := hpow_atTop.comp hbase
  have hmul : Tendsto (fun z : Vec d =>
      (ballCapacity d)⁻¹ * (euclideanNorm z / 2) ^ (2 - (d : ℝ)))
      (cocompact (Vec d)) (𝓝 ((ballCapacity d)⁻¹ * 0)) :=
    hcomp.const_mul _
  simpa [greenSep_toReal_eq hd, mul_zero] using hmul


lemma integral_le_box_mass {r : ℝ} {V : Vec d → ℝ≥0∞} {b : ℝ≥0∞} (hb : b ≠ ∞)
    (hV : ∀ x, V x ≤ b * (box (0 : Vec d) r).indicator 1 x) :
    (∫⁻ x, V x) ≤ b * volume (box (0 : Vec d) r) := by
  refine (lintegral_mono hV).trans_eq ?_
  rw [lintegral_const_mul' _ _ hb, lintegral_indicator_one (box_measurable 0 r)]

lemma box_mass_ne_top {b : ℝ≥0∞} (hb : b ≠ ∞) (r : ℝ) :
    b * volume (box (0 : Vec d) r) ≠ ∞ :=
  ENNReal.mul_ne_top hb (box_volume_finite (0 : Vec d) r)

lemma freeChain_le_box_mass (hd : 3 ≤ d) {r : ℝ}
    {V : Vec d → ℝ≥0∞} {b : ℝ≥0∞} (hVmeas : Measurable V)
    (hb : b ≠ ∞)
    (hV : ∀ x, V x ≤ b * (box (0 : Vec d) r).indicator 1 x) (k : ℕ) :
    freeChain V k ≤
      (b * volume (box (0 : Vec d) r)) * (b * boxGreenConst d r) ^ k := by
  have hK : ∀ x, greenOp V x ≤ b * boxGreenConst d r :=
    fun x => greenOp_le_boxGreenConst hd hV x
  refine (freeChain_bound hVmeas hK k).trans ?_
  have hint : (∫⁻ x, V x) ≤ b * volume (box (0 : Vec d) r) :=
    integral_le_box_mass hb hV
  gcongr

lemma mixCoeff_ne_top {K M : ℝ≥0∞} (hK : K ≠ ∞) (hM : M ≠ ∞) :
    ∀ k, mixCoeff K M k ≠ ∞ := by
  intro k
  induction k with
  | zero => simp [mixCoeff]
  | succ k ih =>
    rw [mixCoeff]
    exact ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top (ENNReal.mul_ne_top (by norm_num) hK) ih,
      ENNReal.mul_ne_top hM (ENNReal.pow_ne_top hK)⟩

/-- Additivity of the Green chain coefficients for a common box bound. -/
theorem greenSplit_tendsto_common (hd : 3 ≤ d) {r : ℝ} (hr : 0 < r)
    {V W : Vec d → ℝ≥0∞} {b : ℝ≥0∞}
    (hVmeas : Measurable V) (hWmeas : Measurable W) (hb : b ≠ ∞)
    (hV : ∀ x, V x ≤ b * (box (0 : Vec d) r).indicator 1 x)
    (hW : ∀ x, W x ≤ b * (box (0 : Vec d) r).indicator 1 x) (k : ℕ) :
    Tendsto (fun z : Vec d => realChain (fun x => V x + W (-z + x)) k)
      (cocompact (Vec d)) (𝓝 (realChain V k + realChain W k)) := by
  let S : Vec d → Vec d → ℝ≥0∞ := fun z x => V x + W (-z + x)
  let Wz : Vec d → Vec d → ℝ≥0∞ := fun z x => W (-z + x)
  let K : ℝ≥0∞ := b * boxGreenConst d r
  let MV : ℝ≥0∞ := ∫⁻ y, V y
  let MW : ℝ≥0∞ := ∫⁻ y, W y
  let M : ℝ≥0∞ := MV + MW
  have hK_ne : K ≠ ∞ := ENNReal.mul_ne_top hb (boxGreenConst_ne_top d r)
  have hMV_le : MV ≤ b * volume (box (0 : Vec d) r) := integral_le_box_mass hb hV
  have hMW_le : MW ≤ b * volume (box (0 : Vec d) r) := integral_le_box_mass hb hW
  have hbox_ne : b * volume (box (0 : Vec d) r) ≠ ∞ := box_mass_ne_top hb r
  have hMV_ne : MV ≠ ∞ := ne_top_of_le_ne_top hbox_ne hMV_le
  have hMW_ne : MW ≠ ∞ := ne_top_of_le_ne_top hbox_ne hMW_le
  have hM_ne : M ≠ ∞ := ENNReal.add_ne_top.mpr ⟨hMV_ne, hMW_ne⟩
  have hWzmeas : ∀ z : Vec d, Measurable (Wz z) :=
    fun z => measurable_uncurry_shift_test hWmeas z
  have hfreeV_ne : freeChain V k ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ (freeChain_le_box_mass hd hVmeas hb hV k)
    exact ENNReal.mul_ne_top hbox_ne (ENNReal.pow_ne_top hK_ne)
  have hfreeW_ne : freeChain W k ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ (freeChain_le_box_mass hd hWmeas hb hW k)
    exact ENNReal.mul_ne_top hbox_ne (ENNReal.pow_ne_top hK_ne)
  have hfreeWz_ne : ∀ z : Vec d, freeChain (Wz z) k ≠ ∞ := by
    intro z
    dsimp [Wz]
    rw [freeChain_translate W (-z) k]
    exact hfreeW_ne
  rcases Nat.eq_zero_or_pos k with hk0 | hkpos
  · -- k = 0: the chain coefficient is the mass integral.
    subst hk0
    have hconst : ∀ z : Vec d,
        realChain (fun x => V x + W (-z + x)) 0 =
          realChain V 0 + realChain W 0 := by
      intro z
      unfold realChain freeChain
      simp only [chainTail, mul_one]
      have hsum : (∫⁻ x : Vec d, V x + W (-z + x)) =
          (∫⁻ x : Vec d, V x) + (∫⁻ x : Vec d, W (-z + x)) := by
        exact lintegral_add_left (f := V) hVmeas (fun x => W (-z + x))
      rw [hsum, integral_shift_test z, ENNReal.toReal_add hMV_ne hMW_ne]
    have hfun : (fun z : Vec d => realChain (fun x => V x + W (-z + x)) 0) =
        fun _ => realChain V 0 + realChain W 0 := by
      funext z; exact hconst z
    rw [hfun]
    exact tendsto_const_nhds
  · -- k ≥ 1
    let Dk : ℝ≥0∞ := mixCoeff K M k
    have hDk_ne : Dk ≠ ∞ := mixCoeff_ne_top hK_ne hM_ne k
    let Err : Vec d → ℝ≥0∞ := fun z =>
      2 * (greenSep d z * MW * MV * K ^ (k - 1)) +
        (greenSep d z * Dk) * M
    have hsep_ne : ∀ z : Vec d, greenSep d z ≠ ∞ := fun z => ENNReal.ofReal_ne_top
    have hErr_ne : ∀ z : Vec d, Err z ≠ ∞ := by
      intro z
      dsimp [Err]
      have hpow_ne : K ^ (k - 1) ≠ ∞ := ENNReal.pow_ne_top hK_ne
      have h1 : greenSep d z * MW * MV * K ^ (k - 1) ≠ ∞ :=
        ENNReal.mul_ne_top (ENNReal.mul_ne_top
          (ENNReal.mul_ne_top (hsep_ne z) hMW_ne) hMV_ne) hpow_ne
      have h2 : greenSep d z * Dk ≠ ∞ := ENNReal.mul_ne_top (hsep_ne z) hDk_ne
      exact ENNReal.add_ne_top.mpr
        ⟨ENNReal.mul_ne_top (by norm_num) h1, ENNReal.mul_ne_top h2 hM_ne⟩
    have hErr_tendsto : Tendsto (fun z : Vec d => (Err z).toReal)
        (cocompact (Vec d)) (𝓝 0) := by
      let Cerr : ℝ≥0∞ := 2 * MW * MV * K ^ (k - 1) + Dk * M
      have hCerr_ne : Cerr ≠ ∞ := by
        dsimp [Cerr]
        have hpow_ne : K ^ (k - 1) ≠ ∞ := ENNReal.pow_ne_top hK_ne
        have h1 : 2 * MW * MV * K ^ (k - 1) ≠ ∞ :=
          ENNReal.mul_ne_top (ENNReal.mul_ne_top
            (ENNReal.mul_ne_top (by norm_num) hMW_ne) hMV_ne) hpow_ne
        exact ENNReal.add_ne_top.mpr
          ⟨h1, ENNReal.mul_ne_top hDk_ne hM_ne⟩
      have hErr_le : ∀ z : Vec d, Err z ≤ greenSep d z * Cerr := by
        intro z
        dsimp [Err, Cerr, M]
        rw [mul_add]
        exact le_of_eq (by ring_nf)
      have hupper : Tendsto (fun z : Vec d => (greenSep d z).toReal * Cerr.toReal)
          (cocompact (Vec d)) (𝓝 0) := by
        have h := (tendsto_greenSep_toReal_zero hd).mul_const Cerr.toReal
        simpa using h
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
        (g := fun _ : Vec d => (0 : ℝ)) (h := fun z : Vec d =>
          (greenSep d z).toReal * Cerr.toReal)
        tendsto_const_nhds hupper ?_ ?_
      · filter_upwards with z; positivity
      · filter_upwards with z
        have hsepC_ne : greenSep d z * Cerr ≠ ∞ :=
          ENNReal.mul_ne_top (hsep_ne z) hCerr_ne
        have hle := ENNReal.toReal_mono hsepC_ne (hErr_le z)
        simpa [ENNReal.toReal_mul] using hle
    let F : Vec d → ℝ := fun z => realChain (fun x => V x + W (-z + x)) k
    let pureRe : Vec d → ℝ := fun z => realChain V k + realChain (Wz z) k
    have hpure : ∀ z : Vec d, pureRe z = realChain V k + realChain W k := by
      intro z
      dsimp [pureRe, Wz, realChain]
      rw [freeChain_translate W (-z) k]
    have hpure_tendsto : Tendsto pureRe (cocompact (Vec d))
        (𝓝 (realChain V k + realChain W k)) := by
      have hfun : pureRe = fun _ : Vec d => realChain V k + realChain W k := by
        funext z; exact hpure z
      rw [hfun]
      exact tendsto_const_nhds
    have hupper_tendsto : Tendsto (fun z : Vec d => pureRe z + (Err z).toReal)
        (cocompact (Vec d)) (𝓝 (realChain V k + realChain W k)) := by
      simpa using hpure_tendsto.add hErr_tendsto
    have hlarge : ∀ᶠ z : Vec d in cocompact (Vec d),
        2 * Real.sqrt d * r ≤ euclideanNorm z :=
      tendsto_euclideanNorm_cocompact_atTop.eventually_ge_atTop _
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (g := pureRe) (h := fun z => pureRe z + (Err z).toReal)
      hpure_tendsto hupper_tendsto ?_ ?_
    · filter_upwards [hlarge] with z hz
      have hlow := freeChain_add_lower hVmeas hWmeas z k
      have hSz_ne : freeChain (S z) k ≠ ∞ := by
        have hup := freeChain_sum_le_upper hd hr hVmeas hWmeas hV hW hz hkpos
        have hEq : freeChain (S z) k = freeChain (fun y => V y + W (-z + y)) k := rfl
        rw [hEq]
        refine ne_top_of_le_ne_top ?_ hup
        exact ENNReal.add_ne_top.mpr
          ⟨ENNReal.add_ne_top.mpr ⟨hfreeV_ne, hfreeWz_ne z⟩, hErr_ne z⟩
      have hle : (freeChain V k + freeChain (Wz z) k).toReal ≤
          (freeChain (S z) k).toReal := ENNReal.toReal_mono hSz_ne hlow
      dsimp [pureRe, Wz, realChain] at hle ⊢
      rwa [ENNReal.toReal_add hfreeV_ne (hfreeWz_ne z)] at hle
    · filter_upwards [hlarge] with z hz
      have hup := freeChain_sum_le_upper hd hr hVmeas hWmeas hV hW hz hkpos
      have hpurefree_ne : freeChain V k + freeChain (Wz z) k ≠ ∞ :=
        ENNReal.add_ne_top.mpr ⟨hfreeV_ne, hfreeWz_ne z⟩
      have hRHS_ne : freeChain V k + freeChain (Wz z) k + Err z ≠ ∞ :=
        ENNReal.add_ne_top.mpr ⟨hpurefree_ne, hErr_ne z⟩
      have hle := ENNReal.toReal_mono hRHS_ne hup
      dsimp [F, pureRe, Wz, realChain, Err]
      rw [ENNReal.toReal_add hpurefree_ne (hErr_ne z),
        ENNReal.toReal_add hfreeV_ne (hfreeWz_ne z)] at hle
      exact hle

/-- Additivity of the Green chain coefficients for two tests with separate
box bounds. -/
theorem greenSplit_tendsto (hd : 3 ≤ d) {r : ℝ} (hr : 0 < r)
    {V W : Vec d → ℝ≥0∞} {b b' : ℝ≥0∞}
    (hVmeas : Measurable V) (hWmeas : Measurable W)
    (hb : b ≠ ∞) (hb' : b' ≠ ∞)
    (hV : ∀ x, V x ≤ b * (box (0 : Vec d) r).indicator 1 x)
    (hW : ∀ x, W x ≤ b' * (box (0 : Vec d) r).indicator 1 x) (k : ℕ) :
    Tendsto (fun z : Vec d => realChain (fun x => V x + W (-z + x)) k)
      (cocompact (Vec d)) (𝓝 (realChain V k + realChain W k)) := by
  let B : ℝ≥0∞ := b + b'
  have hB : B ≠ ∞ := ENNReal.add_ne_top.mpr ⟨hb, hb'⟩
  have hVB : ∀ x : Vec d, V x ≤ B * (box (0 : Vec d) r).indicator 1 x := by
    intro x
    refine (hV x).trans ?_
    gcongr
    exact le_self_add
  have hWB : ∀ x : Vec d, W x ≤ B * (box (0 : Vec d) r).indicator 1 x := by
    intro x
    refine (hW x).trans ?_
    gcongr
    exact le_add_left le_rfl
  exact greenSplit_tendsto_common hd hr hVmeas hWmeas hB hVB hWB k

end
end SharpTorus
