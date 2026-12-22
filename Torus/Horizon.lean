module

public import Torus.BallFirstMoment
public import Torus.Compat

@[expose] public section

namespace SharpTorus

open Filter MeasureTheory ProbabilityTheory OMA.S_arxiv_2307_10325
open scoped NNReal ENNReal BigOperators Topology

noncomputable section

/-- Deterministic probability that a Brownian motion started from `ballInitial d` lies in
`unitBall d` at time `t.toNNReal`. -/
def ballHitProb (d : ℕ) (t : ℝ) : ℝ≥0∞ :=
  ∫⁻ x : Vec d, heatOp t.toNNReal ((unitBall d).indicator (1 : Vec d → ℝ≥0∞)) x ∂ballInitial d

lemma measurable_ballHitProb (d : ℕ) : Measurable (ballHitProb d) := by
  unfold ballHitProb
  have hind : Measurable ((unitBall d).indicator (1 : Vec d → ℝ≥0∞)) :=
    measurable_const.indicator (measurableSet_unitBall d)
  exact (measurable_heatOp_uncurry hind).lintegral_prod_right'

lemma volume_unitBall_pos (d : ℕ) : 0 < (volume : Measure (Vec d)) (unitBall d) := by
  have hne : (unitBall d).Nonempty := ⟨0, by simp [unitBall, euclideanNorm]⟩
  exact (isOpen_unitBall d).measure_pos volume hne

/-- Exact deterministic total integral of `ballHitProb d` on `[0, ∞)` for `d ≥ 3`. -/
lemma ballHitProb_lintegral_Ici {d : ℕ} (hd : 3 ≤ d) :
    ∫⁻ t : ℝ in Set.Ici (0 : ℝ), ballHitProb d t =
      ENNReal.ofReal ((volume (unitBall d)).toReal / ballCapacity d) := by
  have hd2 : 2 < d := by omega
  have hcap_pos : 0 < ballCapacity d := ballCapacity_pos hd2
  let G : Vec d → ℝ≥0∞ := (unitBall d).indicator (1 : Vec d → ℝ≥0∞)
  have hG_meas : Measurable G := measurable_const.indicator (measurableSet_unitBall d)
  unfold ballHitProb
  rw [← Measure.restrict_congr_set Ioi_ae_eq_Ici]
  have hkern_eq : ∀ t : ℝ, t ∈ Set.Ioi (0 : ℝ) →
      (∫⁻ x : Vec d, heatOp t.toNNReal G x ∂ballInitial d) =
        ∫⁻ x : Vec d,
          (∫⁻ y : Vec d, G y * heatKernelENNReal d t.toNNReal (y - x) ∂(volume : Measure (Vec d)))
          ∂ballInitial d := by
    intro t ht
    have ht_ne : t.toNNReal ≠ 0 := by
      intro h0
      have : t ≤ 0 := Real.toNNReal_eq_zero.mp h0
      linarith [Set.mem_Ioi.mp ht]
    refine lintegral_congr fun x => heatOp_eq_lintegral_kernel ht_ne hG_meas x
  rw [setLIntegral_congr_fun measurableSet_Ioi hkern_eq]
  have hjoint_meas : Measurable (fun p : (ℝ × Vec d) × Vec d =>
      G p.2 * heatKernelENNReal d p.1.1.toNNReal (p.2 - p.1.2)) := by
    refine (hG_meas.comp measurable_snd).mul ?_
    unfold heatKernelENNReal
    refine Finset.measurable_prod Finset.univ fun j _ => ?_
    have harg : Measurable (fun p : (ℝ × Vec d) × Vec d =>
        ((0 : ℝ), p.1.1.toNNReal, (p.2 - p.1.2) j)) :=
      measurable_const.prodMk
        ((continuous_real_toNNReal.measurable.comp (measurable_fst.comp measurable_fst)).prodMk
          ((measurable_pi_apply j).comp (measurable_snd.sub (measurable_snd.comp measurable_fst))))
    exact measurable_uncurry_gaussianPDF.comp harg
  have hmeas_tx : Measurable (fun q : ℝ × Vec d =>
      ∫⁻ y : Vec d, G y * heatKernelENNReal d q.1.toNNReal (y - q.2)
        ∂(volume : Measure (Vec d))) :=
    hjoint_meas.lintegral_prod_right'
  rw [← lintegral_prod (μ := volume.restrict (Set.Ioi (0 : ℝ))) (ν := ballInitial d) _
    hmeas_tx.aemeasurable]
  rw [← lintegral_prod (μ := (volume.restrict (Set.Ioi (0 : ℝ))).prod (ballInitial d))
    (ν := (volume : Measure (Vec d))) _ hjoint_meas.aemeasurable]
  rw [lintegral_prod_symm _ hjoint_meas.aemeasurable]
  have hy_eval : ∀ y : Vec d,
      (∫⁻ q : ℝ × Vec d, G y * heatKernelENNReal d q.1.toNNReal (y - q.2)
          ∂((volume.restrict (Set.Ioi (0 : ℝ))).prod (ballInitial d))) =
        ENNReal.ofReal ((ballCapacity d)⁻¹) * G y := by
    intro y
    have hmeas_q : Measurable (fun q : ℝ × Vec d =>
        heatKernelENNReal d q.1.toNNReal (y - q.2)) := by
      unfold heatKernelENNReal
      refine Finset.measurable_prod Finset.univ fun j _ => ?_
      have harg : Measurable (fun q : ℝ × Vec d => ((0 : ℝ), q.1.toNNReal, (y - q.2) j)) :=
        measurable_const.prodMk
          ((continuous_real_toNNReal.measurable.comp measurable_fst).prodMk
            ((measurable_pi_apply j).comp (measurable_const.sub measurable_snd)))
      exact measurable_uncurry_gaussianPDF.comp harg
    rw [lintegral_const_mul _ hmeas_q]
    by_cases hy : y ∈ unitBall d
    · rw [lintegral_prod_symm _ hmeas_q.aemeasurable]
      have hIoi : ∀ x : Vec d,
          (∫⁻ t : ℝ in Set.Ioi (0 : ℝ), heatKernelENNReal d t.toNNReal (y - x)) =
            ∫⁻ t : ℝ in Set.Ici (0 : ℝ), heatKernelENNReal d t.toNNReal (y - x) := fun x => by
        rw [Measure.restrict_congr_set Ioi_ae_eq_Ici]
      simp_rw [hIoi]
      rw [sphere_equilibrium_potential hd hy, mul_comm]
    · have hG0 : G y = 0 := Set.indicator_of_notMem hy (1 : Vec d → ℝ≥0∞)
      rw [hG0, zero_mul, mul_zero]
  simp_rw [hy_eval]
  rw [lintegral_const_mul _ hG_meas, lintegral_indicator_one (measurableSet_unitBall d)]
  conv_lhs =>
    rw [← ENNReal.ofReal_toReal (volume_unitBall_ne_top d),
      ← ENNReal.ofReal_mul (inv_nonneg.mpr hcap_pos.le)]
  congr 1
  rw [div_eq_inv_mul]

/-- Monotone exhaustion of `[0, ∞)` by `[0, n + 1]` for the deterministic integral `ballHitProb d`. -/
lemma iSup_lintegral_Icc_ballHitProb (d : ℕ) :
    (⨆ n : ℕ, ∫⁻ t : ℝ in Set.Icc (0 : ℝ) ((n + 1 : ℕ) : ℝ), ballHitProb d t) =
      ∫⁻ t : ℝ in Set.Ici (0 : ℝ), ballHitProb d t := by
  let f : ℕ → ℝ → ℝ≥0∞ := fun n =>
    (Set.Icc (0 : ℝ) ((n + 1 : ℕ) : ℝ)).indicator (ballHitProb d)
  have hf_meas : ∀ n : ℕ, Measurable (f n) := fun n =>
    (measurable_ballHitProb d).indicator measurableSet_Icc
  have hf_mono : Monotone f := by
    intro m n hmn t
    dsimp only [f]
    by_cases hm : t ∈ Set.Icc (0 : ℝ) ((m + 1 : ℕ) : ℝ)
    · have hmn_real : ((m + 1 : ℕ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by
        exact_mod_cast Nat.add_le_add_right hmn 1
      have hn : t ∈ Set.Icc (0 : ℝ) ((n + 1 : ℕ) : ℝ) := ⟨hm.1, hm.2.trans hmn_real⟩
      rw [Set.indicator_of_mem hm, Set.indicator_of_mem hn]
    · rw [Set.indicator_of_notMem hm]
      exact zero_le
  have hsup_eq : (fun t : ℝ => ⨆ n : ℕ, f n t) = (Set.Ici (0 : ℝ)).indicator (ballHitProb d) := by
    funext t
    by_cases ht : 0 ≤ t
    · rw [Set.indicator_of_mem (Set.mem_Ici.mpr ht)]
      refine le_antisymm ?_ ?_
      · refine iSup_le fun n => ?_
        dsimp only [f]
        by_cases hmem : t ∈ Set.Icc (0 : ℝ) ((n + 1 : ℕ) : ℝ)
        · rw [Set.indicator_of_mem hmem]
        · rw [Set.indicator_of_notMem hmem]; exact zero_le
      · obtain ⟨n, hn⟩ := exists_nat_ge t
        have hmem : t ∈ Set.Icc (0 : ℝ) ((n + 1 : ℕ) : ℝ) :=
          ⟨ht, hn.trans (by push_cast; linarith)⟩
        calc
          ballHitProb d t = f n t := by simp only [f, Set.indicator_of_mem hmem]
          _ ≤ ⨆ k : ℕ, f k t := le_iSup (fun k => f k t) n
    · rw [Set.indicator_of_notMem (show t ∉ Set.Ici (0 : ℝ) from ht)]
      refine le_antisymm ?_ zero_le
      refine iSup_le fun n => ?_
      have hnot : t ∉ Set.Icc (0 : ℝ) ((n + 1 : ℕ) : ℝ) := fun h => ht h.1
      simp only [f, Set.indicator_of_notMem hnot, le_rfl]
  have hrew : ∀ n : ℕ,
      (∫⁻ t : ℝ in Set.Icc (0 : ℝ) ((n + 1 : ℕ) : ℝ), ballHitProb d t) = ∫⁻ t : ℝ, f n t :=
    fun n => (lintegral_indicator measurableSet_Icc (ballHitProb d)).symm
  simp_rw [hrew]
  rw [← lintegral_iSup hf_meas hf_mono, hsup_eq, lintegral_indicator measurableSet_Ici]

/-- General fraction version of the finite-horizon ball lower bound: for any `θ < 1`, there
exists `H ≥ 1` capturing at least fraction `θ` of the equilibrium single-path ball occupation. -/
theorem ball_horizon_fraction {d : ℕ} (hd : 3 ≤ d) {θ : ℝ} (hθ : θ < 1) :
    ∃ H : ℝ, 1 ≤ H ∧
      ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
        {W : Motion d Ω} {Y : ℕ → Ω → Vec d},
        BrownianSample P W Y (ballInitial d) →
        ∀ i : ℕ,
          ENNReal.ofReal (θ * ((volume (unitBall d)).toReal / ballCapacity d)) ≤
            ∫⁻ t in Set.Icc (0 : ℝ) H,
              ∫⁻ ω, (unitBall d).indicator (1 : Vec d → ℝ≥0∞) (path W Y i ω t) ∂P := by
  have hd2 : 2 < d := by omega
  have hcap_pos : 0 < ballCapacity d := ballCapacity_pos hd2
  have hvol_pos : 0 < (volume (unitBall d)).toReal :=
    ENNReal.toReal_pos (volume_unitBall_pos d).ne' (volume_unitBall_ne_top d)
  let M : ℝ := (volume (unitBall d)).toReal / ballCapacity d
  have hM_pos : 0 < M := div_pos hvol_pos hcap_pos
  have hlt : ENNReal.ofReal (θ * M) < ENNReal.ofReal M :=
    ENNReal.ofReal_lt_ofReal_iff hM_pos |>.mpr (by nlinarith)
  rw [← ballHitProb_lintegral_Ici hd, ← iSup_lintegral_Icc_ballHitProb d, lt_iSup_iff] at hlt
  rcases hlt with ⟨n, hn⟩
  refine ⟨((n + 1 : ℕ) : ℝ), by exact_mod_cast Nat.succ_pos n, ?_⟩
  intro Ω _ P W Y hS i
  have hind : Measurable ((unitBall d).indicator (1 : Vec d → ℝ≥0∞)) :=
    measurable_const.indicator (measurableSet_unitBall d)
  have heq : ∀ t : ℝ,
      (∫⁻ ω, (unitBall d).indicator (1 : Vec d → ℝ≥0∞) (path W Y i ω t) ∂P) =
        ballHitProb d t := fun t => lintegral_path_eval hS i t hind
  simp_rw [heq]
  exact hn.le

/-- Finite time-horizon lower bound for the ball occupation mean: for every `d ≥ 3`, there
exists `H ≥ 1` such that every `BrownianSample` on `ballInitial d` accumulates at least half
the equilibrium single-path occupation mass in `unitBall d` by time `H`. -/
theorem ball_horizon {d : ℕ} (hd : 3 ≤ d) :
    ∃ H : ℝ, 1 ≤ H ∧
      ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
        {W : Motion d Ω} {Y : ℕ → Ω → Vec d},
        BrownianSample P W Y (ballInitial d) →
        ∀ i : ℕ,
          ENNReal.ofReal ((volume (unitBall d)).toReal / ballCapacity d / 2) ≤
            ∫⁻ t in Set.Icc (0 : ℝ) H,
              ∫⁻ ω, (unitBall d).indicator (1 : Vec d → ℝ≥0∞) (path W Y i ω t) ∂P := by
  rcases ball_horizon_fraction hd (θ := (1 : ℝ) / 2) (by norm_num) with ⟨H, hH1, hH⟩
  refine ⟨H, hH1, fun hS i => ?_⟩
  have h := hH hS i
  rwa [show ((1 : ℝ) / 2) * ((volume (unitBall d)).toReal / ballCapacity d) =
    (volume (unitBall d)).toReal / ballCapacity d / 2 by ring] at h

end

end SharpTorus
