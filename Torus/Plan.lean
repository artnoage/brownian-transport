module

public import Torus.Tiling
public import Torus.Extract
public import Torus.Compat

@[expose] public section

/-! A realized coupling assembled from translated conditional rows. -/

namespace SharpTorus
open MeasureTheory ProbabilityTheory OMA.S_arxiv_2307_10325
open scoped ENNReal
noncomputable section

variable {E K : Type*} [MeasurableSpace E] [MeasurableSpace K] {d : ℕ}
  {a : K → Vec d} {P : Measure E} {u : Measure K} {τ : Grid d → E → E}
  {ν : Kernel E K} {κ : Kernel E (K × Grid d × K)}

def pairAt (a : K → Vec d) (t : Vec d) (i : Grid d) (m : K × Grid d × K) :
    Vec d × Vec d := (site a t (i + m.2.1) m.2.2, site a t i m.1)

def glued (a : K → Vec d) (τ : Grid d → E → E) (κ : Kernel E (K × Grid d × K))
    (w : E × Vec d) : Measure (Vec d × Vec d) :=
  Measure.sum fun i : Grid d ↦ (κ (τ i w.1)).map (pairAt a w.2 i)

def assembled (a : K → Vec d) (τ : Grid d → E → E) (ν : Kernel E K)
    (w : E × Vec d) : Measure (Vec d) :=
  Measure.sum fun i : Grid d ↦ (ν (τ i w.1)).map (site a w.2 i)

theorem measurable_pairAt (ha : Measurable a) (t : Vec d) (i : Grid d) :
    Measurable (pairAt a t i) := by
  have he : Measurable (embedCell (d := d)) := measurable_of_countable _
  unfold pairAt site
  fun_prop

theorem glued_snd (ha : Measurable a) (hu : u.map a = phase d)
    {e : E} (hr : ∀ i, (κ (τ i e)).fst = u) (t : Vec d) :
    (glued a τ κ (e,t)).snd = volume := by
  unfold glued
  rw [Measure.snd_sum, ← tile_uniform ha hu t]
  congr 1
  funext i
  rw [← hr i, Measure.fst, Measure.map_map (measurable_site ha t i) measurable_fst,
    Measure.snd, Measure.map_map measurable_snd (measurable_pairAt ha t i)]
  rfl

theorem send_to_sites (ha : Measurable a) (t : Vec d) (i : Grid d) (e : E) :
    ((κ e).map (pairAt a t i)).fst =
      Measure.sum (fun z ↦ (edgeSlice κ.snd z e).map (site a t (i + z))) := by
  let f (y : Grid d × K) := site a t (i + y.1) y.2
  have hf : Measurable f := by
    have he : Measurable (embedCell (d := d)) := measurable_of_countable _
    unfold f site
    fun_prop
  have hh : ((κ e).map (pairAt a t i)).fst = (κ.snd e).map f := by
    rw [Measure.fst, Measure.map_map measurable_fst (measurable_pairAt ha t i),
      Kernel.snd_apply, Measure.map_map hf measurable_snd]
    rfl
  let C (z : Grid d) := {z} ×ˢ (Set.univ : Set K)
  have hc (z) : MeasurableSet (C z) := (measurableSet_singleton _).prod .univ
  have hdis : Pairwise fun i j ↦ Disjoint (C i) (C j) := by
    intro i j h
    exact Set.disjoint_left.mpr fun x hx hy ↦ h (hx.1.symm.trans hy.1)
  have hall : (⋃ z, C z) = Set.univ :=
    Set.eq_univ_of_forall fun x ↦ Set.mem_iUnion.mpr ⟨x.1, rfl, Set.mem_univ _⟩
  have hs := Measure.restrict_iUnion (μ := κ.snd e) hdis hc
  rw [hall, Measure.restrict_univ] at hs
  rw [hh, hs, Measure.map_sum hf.aemeasurable]
  congr 1
  funext z
  rw [edgeSlice, Measure.snd, Measure.map_map (measurable_site ha t _) measurable_snd]
  apply Measure.map_congr
  filter_upwards [ae_restrict_mem (μ := κ.snd e) (hc z)] with y hy
  have he : y.1 = z := hy.1
  simp [f, he]

theorem glued_fst (ha : Measurable a)
    (hact : ∀ i j e, τ i (τ j e) = τ (i + j) e) {e : E}
    (hr : ∀ j, Measure.sum (fun z ↦ edgeSlice κ.snd z (τ (-z) (τ j e))) = ν (τ j e))
    (t : Vec d) : (glued a τ κ (e,t)).fst = assembled a τ ν (e,t) := by
  unfold glued assembled
  rw [Measure.fst_sum]
  simp_rw [send_to_sites ha, ← hr, Measure.map_sum (measurable_site ha t _).aemeasurable]
  rw [Measure.sum_comm, Measure.sum_comm (fun j z ↦
    (edgeSlice κ.snd z (τ (-z) (τ j e))).map (site a t j))]
  congr 1
  funext z
  let F (j : Grid d) := (edgeSlice κ.snd z (τ (-z) (τ j e))).map (site a t j)
  refine Eq.trans ?_ (Measure.sum_comp_equiv (Equiv.addRight z) F)
  congr 1
  funext i
  change _ = (edgeSlice κ.snd z (τ (-z) (τ (i + z) e))).map (site a t (i + z))
  rw [hact, show -z + (i + z) = i by abel]

end
end SharpTorus
