module

public import Torus.FreeChain
public import Torus.Intensity
public import Torus.Compat

@[expose] public section

/-! Exact Green potential and scaling, including the equilibrium entrance law. -/

namespace SharpTorus
open MeasureTheory ProbabilityTheory Filter OMA.S_arxiv_2307_10325
open scoped ENNReal NNReal Topology
noncomputable section

variable {d n : ℕ} {V : Vec d → ℝ≥0∞} {L : ℝ}

def greenDensity (z : Vec d) :=
  ∫⁻ t : ℝ in Set.Ici 0, heatKernelENNReal d t.toNNReal z

theorem heatDensity_measurable :
    Measurable (fun u : ℝ × Vec d ↦ heatKernelENNReal d u.1.toNNReal u.2) := by
  unfold heatKernelENNReal
  refine Finset.measurable_prod Finset.univ fun j _ ↦ ?_
  have h : Measurable (fun u : ℝ × Vec d ↦ ((0 : ℝ), u.1.toNNReal, u.2 j)) :=
    measurable_const.prodMk ((continuous_real_toNNReal.measurable.comp measurable_fst).prodMk
      ((measurable_pi_apply j).comp measurable_snd))
  exact measurable_uncurry_gaussianPDF.comp h

theorem greenDensity_measurable : Measurable (greenDensity (d := d)) :=
  heatDensity_measurable.lintegral_prod_left'

theorem greenOp_time_first (hv : Measurable V) (x : Vec d) :
    greenOp V x = ∫⁻ t : ℝ in Set.Ici 0, ∫⁻ y, V y * heatKernelENNReal d t.toNNReal (y-x) := by
  unfold greenOp
  rw [← Measure.restrict_congr_set Ioi_ae_eq_Ici]
  refine setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
  have hpos : 0 < t := ht
  have ht' : t.toNNReal ≠ 0 := (Real.toNNReal_pos.mpr hpos).ne'
  exact heatOp_eq_lintegral_kernel ht' hv x

theorem lintegral_gap_swap {K : ℝ × Vec d → ℝ≥0∞}
    (hk : Measurable K) (hv : Measurable V) (x : Vec d) :
    (∫⁻ t : ℝ in Set.Ici 0, ∫⁻ y, V y * K (t,y-x)) =
      ∫⁻ y, V y * ∫⁻ t : ℝ in Set.Ici 0, K (t,y-x) := by
  have hm : Measurable (fun u : ℝ × Vec d ↦ V u.2 * K (u.1,u.2-x)) :=
    (hv.comp measurable_snd).mul (hk.comp
      (measurable_fst.prodMk (measurable_snd.sub measurable_const)))
  rw [lintegral_lintegral_swap hm.aemeasurable]
  refine lintegral_congr fun y ↦ ?_
  have hh : Measurable (fun t : ℝ ↦ K (t,y-x)) :=
    hk.comp (measurable_id.prodMk (measurable_const (a := y-x)))
  exact lintegral_const_mul (V y) hh

theorem greenOp_density (hv : Measurable V) (x : Vec d) :
    greenOp V x = ∫⁻ y, V y * greenDensity (y-x) :=
  (greenOp_time_first hv x).trans (lintegral_gap_swap heatDensity_measurable hv x)

theorem greenOp_entrance (hd : 3 ≤ d) (hv : Measurable V)
    (hs : ∀ x ∉ unitBall d, V x = 0) :
    (∫⁻ x, greenOp V x ∂ballInitial d) =
      ENNReal.ofReal ((ballCapacity d)⁻¹) * ∫⁻ x, V x := by
  have hm : Measurable (fun u : Vec d × Vec d ↦ V u.2 * greenDensity (u.2-u.1)) :=
    (hv.comp measurable_snd).mul (greenDensity_measurable.comp (measurable_snd.sub measurable_fst))
  simp_rw [greenOp_density hv]
  rw [lintegral_lintegral_swap hm.aemeasurable, ← lintegral_const_mul _ hv]
  refine lintegral_congr fun y ↦ ?_
  have hh : Measurable (fun z : Vec d ↦ greenDensity (y-z)) :=
    greenDensity_measurable.comp (measurable_const.sub measurable_id)
  rw [lintegral_const_mul _ hh]
  by_cases hy : y ∈ unitBall d
  · rw [mul_comm]
    exact congrArg (· * V y) (sphere_equilibrium_potential hd hy)
  · rw [hs y hy, zero_mul, mul_zero]

def scaleTest (L : ℝ) (V : Vec d → ℝ≥0∞) (x : Vec d) :=
  ENNReal.ofReal (L^2) * V (L • x)

theorem measurable_scaleTest (hv : Measurable V) (L : ℝ) : Measurable (scaleTest L V) :=
  measurable_const.mul (hv.comp (measurable_const_smul L))

theorem lintegral_scale_space (hv : Measurable V) (hl : 0 < L) :
    (∫⁻ x, V (L • x)) = ENNReal.ofReal ((L^d)⁻¹) * ∫⁻ x, V x := by
  have he : (volume : Measure (Vec d)).map (L • ·) =
      ENNReal.ofReal ((L^d)⁻¹) • (volume : Measure (Vec d)) := by
    ext B hB
    rw [Measure.map_apply (measurable_const_smul L) hB,
      Measure.addHaar_preimage_smul volume hl.ne', Measure.smul_apply, smul_eq_mul]
    simp [Vec,abs_of_pos (pow_pos hl d)]
  rw [← lintegral_map hv (measurable_const_smul L), he, lintegral_smul_measure, smul_eq_mul]

theorem greenDensity_scale (hd : 3 ≤ d) (hl : 0 < L) {z : Vec d} (hz : z ≠ 0) :
    greenDensity (L • z) = ENNReal.ofReal (L^2 * (L^d)⁻¹) * greenDensity z := by
  have hL : L ^ (2 - (d : ℝ)) = L^2 * (L^d)⁻¹ := by
    rw [Real.rpow_sub hl, Real.rpow_two, Real.rpow_natCast, div_eq_mul_inv]
  unfold greenDensity
  rw [lintegral_Ici_heatKernelENNReal hd (smul_ne_zero hl.ne' hz),
    lintegral_Ici_heatKernelENNReal hd hz, euclideanNorm_smul_pos hl,
    Real.mul_rpow hl.le (euclideanNorm_nonneg z), hL, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

theorem greenOp_scale (hd : 3 ≤ d) (hl : 0 < L) (hv : Measurable V) (x : Vec d) :
    greenOp (scaleTest L V) x = greenOp V (L • x) := by
  let G := fun y : Vec d ↦ V y * greenDensity (y - L • x)
  have hg : Measurable G := hv.mul (greenDensity_measurable.comp (measurable_id.sub measurable_const))
  have hs := lintegral_scale_space hg hl
  have h' : (∫⁻ y, G (L • y)) = ENNReal.ofReal ((L^d)⁻¹) *
      ∫⁻ y, scaleTest L V y * greenDensity (y-x) := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr_ae ?_
    let : Nonempty (Fin d) := ⟨⟨0,by omega⟩⟩
    have hne : ∀ᵐ y ∂(volume : Measure (Vec d)), y ≠ x :=
      compl_mem_ae_iff.mpr (measure_singleton x)
    filter_upwards [hne] with y hy
    dsimp only [G,scaleTest]
    rw [← smul_sub, greenDensity_scale hd hl (sub_ne_zero.mpr hy),
      ENNReal.ofReal_mul (sq_nonneg L)]
    ac_rfl
  rw [greenOp_density (measurable_scaleTest hv _), greenOp_density hv]
  exact (ENNReal.mul_right_inj (ENNReal.ofReal_pos.mpr (by positivity : 0 < (L^d)⁻¹)).ne'
    ENNReal.ofReal_ne_top).mp (h'.symm.trans hs)

end
end SharpTorus
