module

public import Torus.UniformWindows
public import Torus.BallMeshLaw
public import Torus.Compat

@[expose] public section

/-! Fix a mesh on a reference box. One law controls the expected
mesh cost for every sample and every translate contained in the ball. -/

namespace SharpTorus
open MeasureTheory ProbabilityTheory Filter OMA.S_arxiv_2307_10325
open scoped ENNReal NNReal Topology
noncomputable section

variable {d m : ℕ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  {W : Motion d Ω} {Y : ℕ → Ω → Vec d}
  {A : Fin m → Set (Vec d)} {r : ℝ} {Q : ProbabilityMeasure (Fin m → ℝ)}

theorem exists_unique_mass_law (hd : 3 ≤ d) (hr : 0 < r)
    (hm : ∀ i, MeasurableSet (A i)) (hs : ∀ i, A i ⊆ box 0 r) :
    ∃! Q : ProbabilityMeasure (Fin m → ℝ), IsWindowLimit (massTests A) Q := by
  have hf (i : Fin m) : volume (A i) ≠ ∞ :=
    measure_ne_top_of_subset (hs i) (box_volume_finite _ _)
  have hz : (0 : Vec d) ∈ box 0 r := mem_box.mpr fun _ ↦ by simp [hr]
  refine exists_unique_window_law hd (windowTests_mass hm hf) (R := Real.sqrt d * r) ?_
  intro i x hx
  have he : x ∉ A i := by
    intro hi
    have := box_diameter 0 hr.le x (hs i hi) 0 hz
    rw [sub_zero] at this
    exact hx.not_ge this
  exact Set.indicator_of_notMem he (1 : Vec d → ℝ≥0∞)

theorem shift_box_preimage (a : Vec d) (r : ℝ) :
    (fun x ↦ -a + x) ⁻¹' box (0 : Vec d) r = box a r := by
  ext x
  simp only [Set.mem_preimage,mem_box,Pi.add_apply,Pi.neg_apply,Pi.zero_apply,zero_add]
  exact forall_congr' fun i ↦ by constructor <;> rintro ⟨hl,hu⟩ <;> constructor <;> linarith

theorem meshCost_translate (a : Vec d) (v : Fin m → Vec d) (p : ℝ) (q x : Fin m → ℝ) :
    meshCost p (fun i ↦ a + v i) q x = meshCost p v q x := by
  have he : meshKernel (fun i ↦ a + v i) p = meshKernel v p := by
    funext i j
    simp [meshKernel]
  rw [meshCost, meshCost, he]

theorem uniform_ball_mesh_cost (hd : 3 ≤ d) (hS : BrownianSample P W Y (ballInitial d))
    (hm : ∀ i, MeasurableSet (A i)) (hs : ∀ i, A i ⊆ box 0 r) (hQ : IsWindowLimit (massTests A) Q)
    (p : ℝ) (v : Fin m → Vec d) {q : Fin m → ℝ} (hq : ∀ i, 0 ≤ q i) (hsum : ∑ i, q i = 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ a : Vec d, box a r ⊆ openBallAt d (ballLength d n) →
      |(∫ ω, meshCost p (fun i ↦ a + v i) q (ballMassVector W Y A n (-a) ω) ∂P) -
        ∫ x, meshCost p v q x ∂(Q : Measure (Fin m → ℝ))| < ε := by
  have h := windowTests_mass hm (fun i ↦ measure_ne_top_of_subset (hs i) (box_volume_finite _ _))
  have hb (x : Fin m → ℝ) : |meshCost p v q x| ≤ meshBound v p * (1 + absMass x) := by
    rw [abs_of_nonneg (meshCost_nonneg p v q x)]
    exact meshCost_linear_le p v hq hsum x
  filter_upwards [uniform_ball_window_cost hd hS h hQ (continuous_meshCost p v hq hsum)
    (meshBound_pos v p) hb hε] with n hn
  intro a ha
  have hi (i : Fin m) : (fun x ↦ -a + x) ⁻¹' A i ⊆ openBallAt d (ballLength d n) := by
    rw [← shift_box_preimage] at ha
    exact (Set.preimage_mono (hs i)).trans ha
  simp_rw [meshCost_translate, ballMassVector_eq W Y hm]
  exact hn (-a) (massTests_inside hi)

end
end SharpTorus
