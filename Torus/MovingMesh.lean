module

public import Torus.BoxValue
public import Torus.MeshApprox
public import Torus.Compat

@[expose] public section

/-! Translate a fixed partition without changing its reference
weights or any entry of its cost matrix. -/

namespace SharpTorus
open MeasureTheory ProbabilityTheory Filter OMA.S_arxiv_2307_10325
open scoped ENNReal Topology
noncomputable section

variable {d : ℕ} {r δ : ℝ} (M : BoxMesh d r δ)

def BoxMesh.atCorner (a : Vec d) (i : Fin M.size) := (fun x ↦ -a + x) ⁻¹' M.cell i

def BoxMesh.weights := cellVolumes M.cell (box 0 r)

theorem BoxMesh.weights_nonneg (i : Fin M.size) : 0 ≤ M.weights i :=
  cellVolumes_nonneg _ measureReal_nonneg i

theorem BoxMesh.weights_sum (hr : 0 < r) : ∑ i, M.weights i = 1 :=
  cellVolumes_sum M.meas M.disj M.cover
    (by rw [box_real_volume _ hr.le]; positivity) (box_volume_finite _ _)

theorem BoxMesh.atCorner_meas (a : Vec d) (i : Fin M.size) :
    MeasurableSet (M.atCorner a i) :=
  (M.meas i).preimage (measurable_const.add measurable_id)

theorem BoxMesh.atCorner_disj (a : Vec d) :
    Pairwise fun i j ↦ Disjoint (M.atCorner a i) (M.atCorner a j) := by
  intro i j hij
  exact Disjoint.preimage _ (M.disj hij)

theorem BoxMesh.atCorner_cover (a : Vec d) : box a r = ⋃ i, M.atCorner a i := by
  rw [← shift_box_preimage, M.cover, Set.preimage_iUnion]
  rfl

theorem BoxMesh.atCorner_inj (a : Vec d) : Function.Injective (fun i ↦ a + M.point i) :=
  fun _ _ h ↦ M.inj (add_left_cancel h)

theorem BoxMesh.atCorner_point (a : Vec d) (i : Fin M.size) :
    a + M.point i ∈ closedBox a r := by
  apply box_subset_closedBox
  rw [← shift_box_preimage, Set.mem_preimage, neg_add_cancel_left]
  exact M.subset i (M.center i)

theorem BoxMesh.atCorner_near (a : Vec d) (i : Fin M.size)
    (x : Vec d) (hx : x ∈ M.atCorner a i) : euclid x (a + M.point i) ≤ δ := by
  have he : x - (a + M.point i) = (-a + x) - M.point i := by abel
  rw [euclid, he]
  exact M.near i (-a+x) hx

theorem BoxMesh.atCorner_weights (a : Vec d) :
    cellVolumes (M.atCorner a) (box a r) = M.weights := by
  funext i
  simp only [BoxMesh.weights,cellVolumes,atCorner,Measure.real,measure_preimage_add,box_volume]

def BoxMesh.mean {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (μ : Ω → Measure (Vec d))
    (p : ℝ) (a : Vec d) :=
  ∫ ω, meshCost p (fun i ↦ a + M.point i) M.weights (cellMass (μ ω) (M.atCorner a)) ∂P

def BoxMesh.limitCost (p : ℝ) (Q : ProbabilityMeasure (Fin M.size → ℝ)) :=
  ∫ x, meshCost p M.point M.weights x ∂(Q : Measure (Fin M.size → ℝ))

theorem BoxMesh.uniform {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {W : Motion d Ω} {Y : ℕ → Ω → Vec d}
    (hd : 3 ≤ d) (hr : 0 < r) (hS : BrownianSample P W Y (ballInitial d))
    {Q : ProbabilityMeasure (Fin M.size → ℝ)} (hQ : IsWindowLimit (massTests M.cell) Q)
    (p : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ a : Vec d, box a r ⊆ openBallAt d (ballLength d n) →
      |M.mean P (fun ω ↦ blowUp (ballLength d n) (ballOccupation W Y n ω)) p a -
        M.limitCost p Q| < ε :=
  uniform_ball_mesh_cost hd hS M.meas M.subset hQ p M.point M.weights_nonneg (M.weights_sum hr) hε

end
end SharpTorus
