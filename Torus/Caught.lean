module

public import Torus.Ticks
public import Torus.Compat

@[expose] public section

/-! Occupation within r of the preceding time-grid point. The loss of mean
occupation over a horizon H is at most d α H on a grid of spacing α r². -/

namespace SharpTorus
open MeasureTheory ProbabilityTheory Filter OMA.S_arxiv_2307_10325
open scoped ENNReal
noncomputable section

variable {d : ℕ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  {W : Motion d Ω} {Y : ℕ → Ω → Vec d} {μ : Measure (Vec d)}
  {A : Set (Vec d)} {r α H : ℝ}

def inRange (A : Set (Vec d)) (r : ℝ) :=
  {z : Vec d × Vec d | z.1 ∈ A ∧ euclideanNorm (z.1-z.2) < r}

def caught (A : Set (Vec d)) (r α H : ℝ) (X : ℝ → Vec d) :=
  ∫⁻ t in Set.Icc (0 : ℝ) H, (inRange A r).indicator (1 : Vec d × Vec d → ℝ≥0∞)
    (X t, X (tick (α * r ^ 2) t))

theorem measurableSet_inRange (hA : MeasurableSet A) (r : ℝ) :
    MeasurableSet (inRange A r) :=
  (measurable_fst hA).inter (measurableSet_lt
    (continuous_euclideanNorm.comp (continuous_fst.sub continuous_snd)).measurable measurable_const)

theorem caught_at_time (hS : BrownianSample P W Y μ) (i : ℕ)
    (hr : 0 < r) (ha : 0 < α) (A : Set (Vec d)) {t : ℝ} (ht : 0 ≤ t) :
    (∫⁻ ω, A.indicator (1 : Vec d → ℝ≥0∞) (path W Y i ω t) ∂P) ≤
    (∫⁻ ω, (inRange A r).indicator (1 : Vec d × Vec d → ℝ≥0∞)
      (path W Y i ω t, path W Y i ω (tick (α*r^2) t)) ∂P) + ENNReal.ofReal (d * α) := by
  let s := tick (α*r^2) t
  obtain ⟨hs,hst,hδ⟩ := tick_properties (show 0 < α*r^2 by positivity) ht
  let Z (ω) := euclideanNorm (path W Y i ω t - path W Y i ω s)
  have hm (u : ℝ) : AEMeasurable (fun ω ↦ path W Y i ω u) P :=
    AEMeasurable.of_eval fun j ↦ (((measurable_pi_apply j).comp_aemeasurable
      (hS.2.2.2.1 i).1).add (brownianSample_aemeasurable_W_eval hS i j _))
  have hz : AEMeasurable Z P := continuous_euclideanNorm.measurable.comp_aemeasurable
    ((hm t).sub (hm s))
  let C := ENNReal.ofReal ((r ^ 2)⁻¹)
  have hC : (∫⁻ ω, C * ENNReal.ofReal (Z ω ^ 2) ∂P) ≤ ENNReal.ofReal (d * α) := by
    unfold C Z s
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, increment_square hS i hs hst,
      ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by
      rw [inv_mul_le_iff₀ (by positivity : 0 < r^2)]
      nlinarith [mul_le_mul_of_nonneg_left hδ (Nat.cast_nonneg (α := ℝ) d)])
  refine le_trans ?_ (add_le_add le_rfl hC)
  have hzg : AEMeasurable (fun ω ↦ C * ENNReal.ofReal (Z ω ^ 2)) P :=
    aemeasurable_const.mul (hz.pow_const 2).ennreal_ofReal
  rw [← lintegral_add_right' _ hzg]
  apply lintegral_mono
  intro ω
  dsimp only
  by_cases hx : path W Y i ω t ∈ A
  · rw [Set.indicator_of_mem hx]
    by_cases hw : Z ω < r
    · rw [Set.indicator_of_mem (show (path W Y i ω t, path W Y i ω s) ∈ inRange A r from ⟨hx,hw⟩)]
      exact le_self_add
    · apply le_add_left
      change 1 ≤ C * _
      unfold C
      rw [← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.one_le_ofReal.mpr (by
        rw [one_le_inv_mul₀ (by positivity : 0 < r^2)]
        exact pow_le_pow_left₀ hr.le (le_of_not_gt hw) _)
  · rw [Set.indicator_of_notMem hx]
    exact bot_le

theorem path_version_eq (hS : BrownianSample P W Y μ) (i : ℕ) :
    ∀ᵐ ω ∂P, path (dyadicMotionVersion hS) (dyadicInitialVersion hS) i ω = path W Y i ω := by
  filter_upwards [ae_dyadicVersion_eq hS] with ω hw
  funext t j
  simp only [path, hw.1, hw.2]

theorem caught_expectation (hS : BrownianSample P W Y μ) (i : ℕ) (hA : MeasurableSet A)
    (r α H : ℝ) :
    AEMeasurable (fun ω ↦ caught A r α H (path W Y i ω)) P ∧
    (∫⁻ ω, caught A r α H (path W Y i ω) ∂P) =
      ∫⁻ t in Set.Icc (0 : ℝ) H, ∫⁻ ω, (inRange A r).indicator (1 : Vec d × Vec d → ℝ≥0∞)
        (path W Y i ω t, path W Y i ω (tick (α*r^2) t)) ∂P := by
  have := brownianSample_isProbabilityMeasure hS
  let X := path (dyadicMotionVersion hS) (dyadicInitialVersion hS) i
  let F (z : ℝ × Ω) := (inRange A r).indicator (1 : Vec d × Vec d → ℝ≥0∞)
    (X z.2 z.1, X z.2 (tick (α*r^2) z.1))
  have hm : Measurable F := (measurable_const.indicator (measurableSet_inRange hA r)).comp
    ((measurable_path_dyadicVersion hS i).prodMk ((measurable_path_dyadicVersion hS i).comp
      (((tick_measurable _).comp measurable_fst).prodMk measurable_snd)))
  have he : (fun ω ↦ ∫⁻ t in Set.Icc (0 : ℝ) H, F (t,ω)) =ᵐ[P]
      fun ω ↦ caught A r α H (path W Y i ω) := by
    filter_upwards [path_version_eq hS i] with ω hw
    simp only [caught,F,X,hw]
  refine ⟨hm.lintegral_prod_left'.aemeasurable.congr he, ?_⟩
  rw [← lintegral_congr_ae he, ← lintegral_prod_symm' F hm, lintegral_prod F hm.aemeasurable]
  refine lintegral_congr fun t ↦ lintegral_congr_ae ?_
  filter_upwards [path_version_eq hS i] with ω hw
  simp only [F,X,hw]

theorem caught_loss (hS : BrownianSample P W Y μ) (i : ℕ)
    (hr : 0 < r) (ha : 0 < α) (hA : MeasurableSet A) (H : ℝ) :
    (∫⁻ t in Set.Icc (0 : ℝ) H, ∫⁻ ω, A.indicator (1 : Vec d → ℝ≥0∞) (path W Y i ω t) ∂P) ≤
    (∫⁻ ω, caught A r α H (path W Y i ω) ∂P) + ENNReal.ofReal (d * α * H) := by
  rw [(caught_expectation hS i hA r α H).2, ENNReal.ofReal_mul (by positivity)]
  have he : (∫⁻ _ : ℝ in Set.Icc (0 : ℝ) H, ENNReal.ofReal (d * α)) =
      ENNReal.ofReal (d * α) * ENNReal.ofReal H := by simp [Real.volume_Icc]
  rw [← he, ← lintegral_add_right _ measurable_const]
  refine lintegral_mono_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht using
    caught_at_time hS i hr ha A ht.1

end
end SharpTorus
