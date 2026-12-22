module

public import Torus.PieceCost
public import Torus.Compat

@[expose] public section

/-!
# One-sided shell estimate for `PartitionLaw`

Routes ranked before choosing the formal proof:

1. **Two-child merge + diameter bound (adopted).**  Write
   `box y s = box y r ∪ (box y s \ box y r)`, apply
   `uniformCost_merge_local` to the two measurable children, bound the
   shell cost by `uniformCost_local_diameter`, and use `PartitionLaw.mass`
   (unit intensity) to estimate the two absolute mass deviations.  The
   elementary algebra gives `5 * (sqrt d * s)^p * (s^d - r^d)`.
2. **Restrict an optimal coupling / subplan.**  Starting from an optimal
   coupling on `box y s`, trim the outside-shell part; this gives a
   lower-bound-in-the-other-direction comparison (the two-sided modulus of
   the probability audit) and is less direct for the one-sided upper bound.
3. **Use `PartitionLaw.merge` with its variance term.**  Valid, but its
   error term is stated through `v` and `sqrt (card ι * volume.real S)`,
   requiring additional bounds to recover the sharp shell constant.
-/

namespace SharpTorus
open MeasureTheory Filter OMA.S_arxiv_2307_10325
open scoped ENNReal
noncomputable section

variable {d : ℕ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  {μ : Ω → Measure (Vec d)} {D S : Set (Vec d)} {v p r s : ℝ} {y : Vec d}
  {dist : Vec d → Vec d → ℝ}

/-- Upward one-sided shell bound for a `PartitionLaw` on a contained box. -/
theorem PartitionLaw.shell (h : PartitionLaw P μ D v)
    (hd : 3 ≤ d) (hp : 0 < p)
    (hn : ∀ a b, 0 ≤ dist a b)
    (he : ∀ a b, dist a b ≤ euclideanNorm (a - b))
    (hc : Continuous (fun z : Vec d × Vec d ↦ dist z.1 z.2))
    (hr : 0 < r) (hrs : r ≤ s) (hsub : box y s ⊆ D) :
    expectedCost P μ p dist (box y s) ≤
      expectedCost P μ p dist (box y r) +
        5 * (Real.sqrt d * s) ^ p * (s ^ d - r ^ d) := by
  by_cases hsr : s = r
  · subst s
    simp
  have hlt : r < s := lt_of_le_of_ne hrs (Ne.symm hsr)
  have hs : 0 < s := hr.trans hlt
  have hd_ne : d ≠ 0 := by omega
  have hr_nonneg : 0 ≤ r := hr.le
  have hs_nonneg : 0 ≤ s := hs.le

  let S : Set (Vec d) := box y s
  let A : Set (Vec d) := box y r
  let B : Set (Vec d) := S \ A
  let Dbox : ℝ := Real.sqrt d * s
  change expectedCost P μ p dist S ≤ expectedCost P μ p dist A +
    5 * Dbox ^ p * (s ^ d - r ^ d)

  have hS_meas : MeasurableSet S := by simpa [S] using box_measurable y s
  have hA_meas : MeasurableSet A := by simpa [A] using box_measurable y r
  have hB_meas : MeasurableSet B := hS_meas.diff hA_meas

  have hA_sub_S : A ⊆ S := by
    intro x hx
    rw [mem_box] at hx ⊢
    intro i
    exact ⟨(hx i).1, by linarith [(hx i).2]⟩

  have hB_sub_S : B ⊆ S := by
    intro x hx
    have hx' : x ∈ S ∧ x ∉ A := by simpa [B] using hx
    exact hx'.1

  have hSAB : S = A ∪ B := by
    ext x
    constructor
    · intro hx
      by_cases hxA : x ∈ A
      · exact Or.inl hxA
      · exact Or.inr (by simpa [B] using And.intro hx hxA)
    · rintro (hxA | hxB)
      · exact hA_sub_S hxA
      · exact hB_sub_S hxB

  have hdisjAB : Disjoint A B := by
    rw [Set.disjoint_left]
    intro x hxA hxB
    have hxB' : x ∈ S ∧ x ∉ A := by simpa [B] using hxB
    exact hxB'.2 hxA

  have hSsubD : S ⊆ D := by simpa [S] using hsub
  have hAsubD : A ⊆ D := hA_sub_S.trans hSsubD
  have hBsubD : B ⊆ D := hB_sub_S.trans hSsubD

  have hS_real : volume.real S = s ^ d := by
    simpa [S] using box_real_volume y hs_nonneg
  have hA_real : volume.real A = r ^ d := by
    simpa [A] using box_real_volume y hr_nonneg
  have hS_toReal : (volume S).toReal = s ^ d := by
    simpa [measureReal_def] using hS_real
  have hA_toReal : (volume A).toReal = r ^ d := by
    simpa [measureReal_def] using hA_real

  have hSvol : volume S = ENNReal.ofReal (s ^ d) := by
    calc
      volume S = (ENNReal.ofReal s) ^ d := by simpa [S] using box_volume y s
      _ = ENNReal.ofReal (s ^ d) := (ENNReal.ofReal_pow hs_nonneg d).symm
  have hAvol : volume A = ENNReal.ofReal (r ^ d) := by
    calc
      volume A = (ENNReal.ofReal r) ^ d := by simpa [A] using box_volume y r
      _ = ENNReal.ofReal (r ^ d) := (ENNReal.ofReal_pow hr_nonneg d).symm

  have hvolS0 : volume S ≠ 0 := by
    rw [hSvol]
    exact (ENNReal.ofReal_pos.mpr (pow_pos hs d)).ne'
  have hvolStop : volume S ≠ ∞ := by
    rw [hSvol]
    exact ENNReal.ofReal_ne_top
  have hvolA0 : volume A ≠ 0 := by
    rw [hAvol]
    exact (ENNReal.ofReal_pos.mpr (pow_pos hr d)).ne'
  have hvolAtop : volume A ≠ ∞ := by
    rw [hAvol]
    exact ENNReal.ofReal_ne_top

  have hpow_lt : r ^ d < s ^ d :=
    pow_lt_pow_left₀ hlt hr_nonneg hd_ne
  have hvolB_real : volume.real B = s ^ d - r ^ d := by
    have hdiff := measureReal_sdiff hA_sub_S hA_meas
      (by rw [hSvol]; exact ENNReal.ofReal_ne_top)
    have hdiff' : volume.real B = volume.real S - volume.real A := by
      simpa [B] using hdiff
    rw [hdiff', hS_real, hA_real]
  have hvolB_real_pos : 0 < volume.real B := by
    rw [hvolB_real]
    linarith [hpow_lt]
  have hvolB0 : volume B ≠ 0 := by
    intro hz
    have hpos := hvolB_real_pos
    rw [measureReal_def, hz, ENNReal.toReal_zero] at hpos
    exact lt_irrefl 0 hpos
  have hvolBtop : volume B ≠ ∞ :=
    measure_ne_top_of_subset hB_sub_S hvolStop
  have hB_toReal : (volume B).toReal = s ^ d - r ^ d := by
    simpa [measureReal_def] using hvolB_real

  let A2 : Fin 2 → Set (Vec d) := fun i => if i = 0 then A else B
  have hA2_0 : A2 0 = A := by simp [A2]
  have hA2_1 : A2 1 = B := by
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    simp [A2, h10]
  have hA2_meas : ∀ i : Fin 2, MeasurableSet (A2 i) := by
    intro i
    fin_cases i
    · simpa [hA2_0] using hA_meas
    · simpa [hA2_1] using hB_meas
  have hA2_disj : Pairwise fun i j : Fin 2 => Disjoint (A2 i) (A2 j) := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · simpa [hA2_0, hA2_1] using hdisjAB
    · simpa [hA2_0, hA2_1] using hdisjAB.symm
    · exact (hij rfl).elim
  have hcover : S = ⋃ i : Fin 2, A2 i := by
    ext x
    constructor
    · intro hx
      have hx' : x ∈ A ∪ B := by simpa [hSAB] using hx
      rcases hx' with hxA | hxB
      · exact Set.mem_iUnion.mpr ⟨0, by simpa [hA2_0] using hxA⟩
      · exact Set.mem_iUnion.mpr ⟨1, by simpa [hA2_1] using hxB⟩
    · intro hx
      rcases Set.mem_iUnion.mp hx with ⟨i, hi⟩
      fin_cases i
      · exact hA_sub_S (by simpa [hA2_0] using hi)
      · have hxB : x ∈ B := by simpa [hA2_1] using hi
        exact hB_sub_S hxB

  have hvolA2_0 : ∀ i : Fin 2, volume (A2 i) ≠ 0 := by
    intro i
    fin_cases i
    · simpa [hA2_0] using hvolA0
    · simpa [hA2_1] using hvolB0
  have hvolA2_top : ∀ i : Fin 2, volume (A2 i) ≠ ∞ := by
    intro i
    fin_cases i
    · simpa [hA2_0] using hvolAtop
    · simpa [hA2_1] using hvolBtop

  have hDbox : 0 ≤ Dbox := by
    dsimp [Dbox]
    exact mul_nonneg (Real.sqrt_nonneg d) hs_nonneg

  have hbS : ∀ a ∈ S, ∀ b ∈ S, dist a b ≤ Dbox := by
    intro a ha b hb'
    exact (he a b).trans
      (box_diameter y hs_nonneg a (by simpa [S] using ha) b (by simpa [S] using hb'))

  obtain ⟨hfS, hiS, hmS⟩ := h.mass hS_meas hSsubD hvolStop
  obtain ⟨hfB, hiB, hmB⟩ := h.mass hB_meas hBsubD hvolBtop

  have hcostS : Integrable (fun ω => uniformCost p dist S (μ ω)) P :=
    h.cost hS_meas hSsubD hvolS0 (x := y) (R := s)
      (by intro x hx; exact hx) hp hn hc
  have hcostA : Integrable (fun ω => uniformCost p dist A (μ ω)) P :=
    h.cost hA_meas hAsubD hvolA0 (x := y) (R := s) hA_sub_S hp hn hc

  let ratio : ℝ := (s ^ d - r ^ d) / s ^ d
  have hratio_nonneg : 0 ≤ ratio := by
    dsimp [ratio]
    exact div_nonneg (le_of_lt (sub_pos.mpr hpow_lt)) (le_of_lt (pow_pos hs d))

  have hae : ∀ᵐ ω ∂P,
      uniformCost p dist S (μ ω) ≤
        uniformCost p dist A (μ ω) +
          Dbox ^ p * (3 * ((μ ω) B).toReal +
            2 * ratio * ((μ ω) S).toReal) := by
    filter_upwards [hfS] with ω hfSω
    let mS := ((μ ω) S).toReal
    let mA := ((μ ω) A).toReal
    let mB := ((μ ω) B).toReal
    change uniformCost p dist S (μ ω) ≤
      uniformCost p dist A (μ ω) +
        Dbox ^ p * (3 * mB + 2 * ratio * mS)

    have hμA_ne : (μ ω) A ≠ ∞ := measure_ne_top_of_subset hA_sub_S hfSω
    have hμB_ne : (μ ω) B ≠ ∞ := measure_ne_top_of_subset hB_sub_S hfSω
    have hμS_union : (μ ω) S = (μ ω) A + (μ ω) B := by
      rw [hSAB]
      exact measure_union hdisjAB hB_meas
    have hrealS : mS = mA + mB := by
      change ((μ ω) S).toReal = ((μ ω) A).toReal + ((μ ω) B).toReal
      rw [← ENNReal.toReal_add hμA_ne hμB_ne, ← hμS_union]

    have hscaledA : ((μ ω) S / volume S * volume A).toReal =
        mS * (r ^ d / s ^ d) := by
      rw [ENNReal.toReal_mul, ENNReal.toReal_div, hS_toReal, hA_toReal]
      change mS / s ^ d * r ^ d = mS * (r ^ d / s ^ d)
      ring
    have hscaledB : ((μ ω) S / volume S * volume B).toReal =
        mS * ((s ^ d - r ^ d) / s ^ d) := by
      rw [ENNReal.toReal_mul, ENNReal.toReal_div, hS_toReal, hB_toReal]
      change mS / s ^ d * (s ^ d - r ^ d) = mS * ((s ^ d - r ^ d) / s ^ d)
      ring

    have hdevA :
        |((μ ω) A).toReal - ((μ ω) S / volume S * volume A).toReal| ≤
          mB + ratio * mS := by
      rw [hscaledA]
      change |mA - mS * (r ^ d / s ^ d)| ≤ mB + ratio * mS
      have hEq : mA - mS * (r ^ d / s ^ d) = ratio * mS - mB := by
        dsimp [ratio]
        rw [hrealS]
        field_simp [pow_ne_zero d hs.ne']
        ring
      rw [hEq]
      calc
        |ratio * mS - mB| ≤ |ratio * mS| + |mB| := abs_sub _ _
        _ = mB + ratio * mS := by
          rw [abs_of_nonneg (mul_nonneg hratio_nonneg ENNReal.toReal_nonneg),
            abs_of_nonneg ENNReal.toReal_nonneg]
          ring

    have hdevB :
        |((μ ω) B).toReal - ((μ ω) S / volume S * volume B).toReal| ≤
          mB + ratio * mS := by
      rw [hscaledB]
      change |mB - mS * ((s ^ d - r ^ d) / s ^ d)| ≤ mB + ratio * mS
      have hms : mS * ((s ^ d - r ^ d) / s ^ d) = ratio * mS := by
        dsimp [ratio]
        ring
      rw [hms]
      calc
        |mB - ratio * mS| ≤ |mB| + |ratio * mS| := abs_sub _ _
        _ = mB + ratio * mS := by
          rw [abs_of_nonneg ENNReal.toReal_nonneg,
            abs_of_nonneg (mul_nonneg hratio_nonneg ENNReal.toReal_nonneg)]

    have hdevsum :
        |((μ ω) A).toReal - ((μ ω) S / volume S * volume A).toReal| +
        |((μ ω) B).toReal - ((μ ω) S / volume S * volume B).toReal| ≤
          2 * mB + 2 * ratio * mS := by
      linarith [hdevA, hdevB]

    have hmerge := uniformCost_merge_local (μ := μ ω) (p := p) (dist := dist)
      (S := S) (A := A2) hfSω hS_meas hA2_meas hA2_disj hcover
      hvolS0 hvolStop hvolA2_0 hvolA2_top hn hp
      (hc.measurable.pow_const p) hDbox hbS
    have hmerge' : uniformCost p dist S (μ ω) ≤
        uniformCost p dist A (μ ω) + uniformCost p dist B (μ ω) +
          Dbox ^ p * (
            |((μ ω) A).toReal - ((μ ω) S / volume S * volume A).toReal| +
            |((μ ω) B).toReal - ((μ ω) S / volume S * volume B).toReal|) := by
      simpa only [Fin.sum_univ_two, hA2_0, hA2_1] using hmerge

    have hBdiam : uniformCost p dist B (μ ω) ≤ Dbox ^ p * mB := by
      have hBfin : (μ ω) B ≠ ∞ := hμB_ne
      exact uniformCost_local_diameter hBfin hB_meas hvolB0 hvolBtop hn hp
        (hc.measurable.pow_const p) hDbox
        (fun a ha b hb' => by
          have ha' : a ∈ S ∧ a ∉ A := by simpa [B] using ha
          have hb'' : b ∈ S ∧ b ∉ A := by simpa [B] using hb'
          exact (he a b).trans
            (box_diameter y hs_nonneg a (by simpa [S] using ha'.1)
              b (by simpa [S] using hb''.1)))

    have hDp : 0 ≤ Dbox ^ p := Real.rpow_nonneg hDbox p
    have hstep1 : uniformCost p dist S (μ ω) ≤
        uniformCost p dist A (μ ω) +
          Dbox ^ p * (mB +
            (|((μ ω) A).toReal - ((μ ω) S / volume S * volume A).toReal| +
             |((μ ω) B).toReal - ((μ ω) S / volume S * volume B).toReal|)) := by
      calc
        uniformCost p dist S (μ ω)
            ≤ uniformCost p dist A (μ ω) + uniformCost p dist B (μ ω) +
                Dbox ^ p * (
                  |((μ ω) A).toReal - ((μ ω) S / volume S * volume A).toReal| +
                  |((μ ω) B).toReal - ((μ ω) S / volume S * volume B).toReal|) := hmerge'
        _ = uniformCost p dist A (μ ω) +
              (uniformCost p dist B (μ ω) +
                Dbox ^ p * (
                  |((μ ω) A).toReal - ((μ ω) S / volume S * volume A).toReal| +
                  |((μ ω) B).toReal - ((μ ω) S / volume S * volume B).toReal|)) := by ring
        _ ≤ uniformCost p dist A (μ ω) +
              (Dbox ^ p * mB +
                Dbox ^ p * (
                  |((μ ω) A).toReal - ((μ ω) S / volume S * volume A).toReal| +
                  |((μ ω) B).toReal - ((μ ω) S / volume S * volume B).toReal|)) := by
            exact add_le_add le_rfl (add_le_add hBdiam le_rfl)
        _ = uniformCost p dist A (μ ω) +
              Dbox ^ p * (mB +
                (|((μ ω) A).toReal - ((μ ω) S / volume S * volume A).toReal| +
                 |((μ ω) B).toReal - ((μ ω) S / volume S * volume B).toReal|)) := by ring

    have hsum_le : mB +
        (|((μ ω) A).toReal - ((μ ω) S / volume S * volume A).toReal| +
         |((μ ω) B).toReal - ((μ ω) S / volume S * volume B).toReal|) ≤
        3 * mB + 2 * ratio * mS := by
      linarith [hdevsum]
    calc
      uniformCost p dist S (μ ω)
          ≤ uniformCost p dist A (μ ω) +
              Dbox ^ p * (mB +
                (|((μ ω) A).toReal - ((μ ω) S / volume S * volume A).toReal| +
                 |((μ ω) B).toReal - ((μ ω) S / volume S * volume B).toReal|)) := hstep1
      _ ≤ uniformCost p dist A (μ ω) +
              Dbox ^ p * (3 * mB + 2 * ratio * mS) := by
            exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hsum_le hDp)

  have htermB : Integrable (fun ω => 3 * ((μ ω) B).toReal) P :=
    hiB.const_mul 3
  have htermS : Integrable (fun ω => 2 * ratio * ((μ ω) S).toReal) P := by
    have h := hiS.const_mul (2 * ratio)
    simpa [mul_assoc] using h
  have hsumI : Integrable (fun ω =>
      3 * ((μ ω) B).toReal + 2 * ratio * ((μ ω) S).toReal) P :=
    htermB.add htermS
  have hRHSI : Integrable (fun ω =>
      uniformCost p dist A (μ ω) +
        Dbox ^ p * (3 * ((μ ω) B).toReal +
          2 * ratio * ((μ ω) S).toReal)) P :=
    hcostA.add (hsumI.const_mul (Dbox ^ p))

  have hle := integral_mono_ae hcostS hRHSI hae
  have hright_int :
      ∫ ω, (uniformCost p dist A (μ ω) +
          Dbox ^ p * (3 * ((μ ω) B).toReal +
            2 * ratio * ((μ ω) S).toReal)) ∂P
        = (∫ ω, uniformCost p dist A (μ ω) ∂P) +
          Dbox ^ p * (3 * ∫ ω, ((μ ω) B).toReal ∂P +
            2 * ratio * ∫ ω, ((μ ω) S).toReal ∂P) := by
    rw [integral_add hcostA (hsumI.const_mul (Dbox ^ p))]
    rw [integral_const_mul]
    rw [integral_add htermB htermS]
    rw [integral_const_mul, integral_const_mul]

  have hratio_mul : ratio * volume.real S = volume.real B := by
    dsimp [ratio]
    rw [hS_real, hvolB_real]
    field_simp [pow_ne_zero d hs.ne']

  rw [hright_int, hmB, hmS] at hle
  have hfinal : ∫ ω, uniformCost p dist S (μ ω) ∂P ≤
      (∫ ω, uniformCost p dist A (μ ω) ∂P) +
        5 * Dbox ^ p * (s ^ d - r ^ d) := by
    calc
      ∫ ω, uniformCost p dist S (μ ω) ∂P
          ≤ (∫ ω, uniformCost p dist A (μ ω) ∂P) +
              Dbox ^ p * (3 * volume.real B +
                2 * ratio * volume.real S) := hle
      _ = (∫ ω, uniformCost p dist A (μ ω) ∂P) +
              Dbox ^ p * (3 * volume.real B + 2 * volume.real B) := by
            rw [show 2 * ratio * volume.real S = 2 * volume.real B by
              rw [mul_assoc, hratio_mul]]
      _ = (∫ ω, uniformCost p dist A (μ ω) ∂P) +
              5 * Dbox ^ p * (s ^ d - r ^ d) := by
            rw [hvolB_real]
            ring

  simpa [expectedCost, Dbox, S, A] using hfinal

end
end SharpTorus
