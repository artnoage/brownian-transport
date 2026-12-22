module

public import Torus.TorusCode
public import Torus.Compat

@[expose] public section

/-! Any fixed collection of cells around an interior point eventually
lies inside the ball. We allow arbitrary lattice offsets of the root. -/

namespace SharpTorus
open MeasureTheory Filter OMA.S_arxiv_2307_10325
open scoped ENNReal Topology
noncomputable section

variable {d : ℕ}

theorem norm_from_corner (x y : Vec d) :
    euclideanNorm x ≤ euclideanNorm (x-y) + euclideanNorm y := by
  rw [norm_identification,norm_identification,norm_identification]
  have hadd : WithLp.toLp 2 x = WithLp.toLp 2 (x-y) + WithLp.toLp 2 y := by
    ext j
    simp
  rw [hadd]
  exact norm_add_le _ _

theorem norm_root_offset (x : Vec d) (b : Grid d) :
    euclideanNorm (embedCell (label x - b)) ≤
      euclideanNorm (embedCell (-b)) + Real.sqrt d * 1 + euclideanNorm x := by
  have hh : x ∈ box (embedCell (label x)) 1 := (grid_partition x _).mpr rfl
  have hk : embedCell (label x) ∈ box (embedCell (label x)) 1 :=
    mem_box.mpr fun _ ↦ ⟨le_rfl,by linarith⟩
  have hb := box_diameter _ zero_le_one _ hk _ hh
  have he := norm_from_corner (embedCell (label x - b)) (embedCell (label x))
  rw [sub_eq_add_neg,embedCell_add,add_sub_cancel_left] at he
  rw [sub_eq_add_neg,embedCell_add]
  linarith [norm_from_corner (embedCell (label x)) x]

theorem ball_root_fits (hd : 3 ≤ d) {x : Vec d} (hx : x ∈ unitBall d)
    (b : Grid d) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ n : ℕ in atTop, box (embedCell (label (ballLength d n • x) - b)) r ⊆
      openBallAt d (ballLength d n) := by
  let C := Real.sqrt d * r + euclideanNorm (embedCell (-b)) + Real.sqrt d * 1
  have hp : 0 < 1 - euclideanNorm x := sub_pos.mpr hx
  filter_upwards [(ballLength_tendsto hd).eventually
    (eventually_gt_atTop (C / (1 - euclideanNorm x))),
    (ballLength_tendsto hd).eventually (eventually_gt_atTop 0)] with n hn hl
  intro y hy
  let z := embedCell (label (ballLength d n • x) - b)
  have hz : z ∈ box z r := mem_box.mpr fun _ ↦ ⟨le_rfl,by linarith⟩
  have hh : euclideanNorm z ≤ euclideanNorm (embedCell (-b)) + Real.sqrt d * 1 +
      euclideanNorm (ballLength d n • x) := norm_root_offset _ _
  rw [euclideanNorm_smul_pos hl] at hh
  have hb := (div_lt_iff₀ hp).mp hn
  dsimp only [C] at hb
  change euclideanNorm y < ballLength d n
  linarith [norm_from_corner y z,box_diameter z hr.le y hy z hz]

theorem ball_root_cell (hd : 3 ≤ d) {x : Vec d} (hx : x ∈ unitBall d) :
    ∀ᶠ n : ℕ in atTop, box (embedCell (label (ballLength d n • x))) 1 ⊆
      openBallAt d (ballLength d n) := by
  simpa only [sub_zero] using ball_root_fits hd hx 0 zero_lt_one

end
end SharpTorus
