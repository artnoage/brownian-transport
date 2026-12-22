module

public import Torus.Marking
public import Torus.Compat

@[expose] public section

/-! Seen from a point, the mark is a translated environment and an offset
in one cell. Torus period m is in cells, while the domain has side one. -/

namespace SharpTorus
open MeasureTheory OMA.S_arxiv_2307_10325
noncomputable section

variable {d : ℕ} {M : CellModel d} {Ω : Type}
  {e : Ω → M.E} {k : Vec d → M.K} {r : ℝ} {m : ℕ}

def observe (M : CellModel d) (k : Vec d → M.K) (e : Ω → M.E) (r : ℝ)
    (w : Ω × Vec d) : M.E × M.K :=
  (M.τ (label (r • w.2)) (e w.1), k (frac (r • w.2)))

def labEdge (M : CellModel d) (k : Vec d → M.K) (e : Ω → M.E) (r : ℝ)
    (lift : Vec d × Vec d → Vec d) (w : Ω × Vec d × Vec d) :=
  recordEdge k (M.τ (label (r • w.2.2)) (e w.1)) (r • lift w.2) (r • w.2.2)

theorem measurable_observe [MeasurableSpace Ω] (he : Measurable e) (hk : Measurable k) (r : ℝ) :
    Measurable (observe M k e r) := by
  have ht : Continuous (Function.uncurry M.τ) := continuous_prod_of_discrete_left.mpr M.cont
  have hs : Measurable (fun w : Ω × Vec d ↦ r • w.2) := measurable_snd.const_smul r
  exact (ht.measurable.comp ((measurable_label.comp hs).prodMk (he.comp measurable_fst))).prodMk
    (hk.comp (measurable_frac.comp hs))

theorem measurable_labEdge [MeasurableSpace Ω] (he : Measurable e) (hk : Measurable k) (r : ℝ)
    {lift : Vec d × Vec d → Vec d} (hl : Measurable lift) :
    Measurable (labEdge M k e r lift) := by
  have ho : Measurable (fun w : Ω × Vec d × Vec d ↦ observe M k e r (w.1,w.2.2)) :=
    (measurable_observe he hk r).comp (measurable_fst.prodMk measurable_snd.snd)
  have hx : Measurable (fun w : Ω × Vec d × Vec d ↦ r • lift w.2) :=
    (hl.comp measurable_snd).const_smul r
  have hy : Measurable (fun w : Ω × Vec d × Vec d ↦ r • w.2.2) :=
    measurable_snd.snd.const_smul r
  exact ho.fst.prodMk (ho.snd.prodMk (((measurable_label.comp hx).sub
    (measurable_label.comp hy)).prodMk (hk.comp (measurable_frac.comp hx))))

theorem arrival_labEdge (lift : Vec d × Vec d → Vec d) (ω : Ω) (x y : Vec d) :
    arrival M.τ (labEdge M k e r lift (ω,x,y)) = observe M k e r (ω,lift (x,y)) := by
  simp only [labEdge, arrival, recordEdge, observe, M.action, sub_add_cancel]

def CellPeriodic (M : CellModel d) (m : ℕ) (e : Ω → M.E) :=
  ∀ ω z, M.τ (m • z) (e ω) = e ω

theorem observe_periodic (hper : CellPeriodic M m e) (ω : Ω) (x : Vec d) (z : Grid d) :
    observe M k e m (ω,x + embedCell z) = observe M k e m (ω,x) := by
  have heq : (m : ℝ) • (x + embedCell z) = (m : ℝ) • x + embedCell (m • z) := by
    ext j
    simp [embedCell, mul_add]
  have hl (a : Vec d) (i : Grid d) : label (a + embedCell i) = label a + i := by
    ext j
    exact Int.floor_add_intCast (a j) (i j)
  have hf (a : Vec d) (i : Grid d) : frac (a + embedCell i) = frac a := by
    ext j
    exact Int.fract_add_intCast (a j) (i j)
  simp only [observe, heq, hl, hf, ← M.action, hper ω z]

theorem ball_labEdge (hk : ∀ u ∈ fundamentalCube d, M.a (k u) = u)
    (hr : 0 < r) (p : ℝ) (ω : Ω) (x y : Vec d) :
    origin (labEdge M k e r Prod.fst (ω,x,y)) = observe M k e r (ω,y) ∧
    arrival M.τ (labEdge M k e r Prod.fst (ω,x,y)) = observe M k e r (ω,x) ∧
    edgeCost M.a p (labEdge M k e r Prod.fst (ω,x,y)) = r ^ p * euclid x y ^ p := by
  refine ⟨rfl, arrival_labEdge _ _ _ _, ?_⟩
  have hn : euclideanNorm (y-x) = euclid x y := by
    rw [← neg_sub x y, euclideanNorm_neg]
    rfl
  unfold labEdge
  rw [recordEdge_cost hk _ _ _ hr, hn]

theorem torus_labEdge (hk : ∀ u ∈ fundamentalCube d, M.a (k u) = u)
    (hm : 0 < (m : ℝ)) (hper : CellPeriodic M m e) (p : ℝ)
    (ω : Ω) (x : Vec d) (hx : x ∈ fundamentalCube d) (y : Vec d) (hy : y ∈ fundamentalCube d) :
    origin (labEdge M k e m shortestLift (ω,x,y)) = observe M k e m (ω,y) ∧
    arrival M.τ (labEdge M k e m shortestLift (ω,x,y)) = observe M k e m (ω,x) ∧
    edgeCost M.a p (labEdge M k e m shortestLift (ω,x,y)) = (m : ℝ) ^ p * flatDistance x y ^ p := by
  refine ⟨rfl, (arrival_labEdge _ _ _ _).trans (observe_periodic hper ω x _), ?_⟩
  unfold labEdge
  rw [recordEdge_cost hk _ _ _ hm, shortestLift_distance x y hx hy]

end
end SharpTorus
