module

public import Torus.UniformMesh
public import Torus.Compat

@[expose] public section

/-! Regular meshes of a half-open box. The finite index is converted
to an ordinal so that the mass vector fits the window law directly. -/

namespace SharpTorus
open MeasureTheory Filter OMA.S_arxiv_2307_10325
open scoped ENNReal Topology
noncomputable section

variable {d m : ℕ} {r δ : ℝ}

structure BoxMesh (d : ℕ) (r δ : ℝ) where
  size : ℕ
  cell : Fin size → Set (Vec d)
  point : Fin size → Vec d
  meas : ∀ i, MeasurableSet (cell i)
  disj : Pairwise fun i j ↦ Disjoint (cell i) (cell j)
  cover : box (0 : Vec d) r = ⋃ i, cell i
  center : ∀ i, point i ∈ cell i
  near : ∀ i, ∀ x ∈ cell i, euclid x (point i) ≤ δ

theorem BoxMesh.subset (M : BoxMesh d r δ) (i : Fin M.size) : M.cell i ⊆ box 0 r := by
  rw [M.cover]
  exact Set.subset_iUnion _ i

theorem BoxMesh.inj (M : BoxMesh d r δ) : Function.Injective M.point := by
  intro i j h
  by_contra hn
  exact Set.disjoint_left.mp (M.disj hn) (M.center i) (h.symm ▸ M.center j)

theorem exists_box_mesh (d : ℕ) (hr : 0 < r) (hδ : 0 < δ) : Nonempty (BoxMesh d r δ) := by
  have ht : Tendsto (fun n : ℕ ↦ Real.sqrt d * (r/(n : ℝ))) atTop (𝓝 0) := by
    have H : Tendsto (fun n : ℕ ↦ r/(n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    simpa only [mul_zero] using H.const_mul (Real.sqrt d)
  obtain ⟨n,hs,hn⟩ := ((ht.eventually (gt_mem_nhds hδ)).and (eventually_gt_atTop 0)).exists
  let s := r / (n : ℝ)
  have h : 0 < s := div_pos hr (by positivity)
  have he : (n : ℝ) * s = r := mul_div_cancel₀ _ (by positivity)
  let I := Fin d → Fin n
  let v (i : I) (j : Fin d) : ℝ := ((i j).val : ℝ) * s
  have hc (i : I) : v i ∈ box (v i) s :=
    mem_box.mpr fun _ ↦ ⟨le_rfl,lt_add_of_pos_right _ h⟩
  have sub (i : I) : box (v i) s ⊆ box 0 r := by
    intro x hx
    refine mem_box.mpr fun j ↦ ?_
    obtain ⟨ha,hb⟩ := mem_box.mp hx j
    have hi : ((i j).val : ℝ) + 1 ≤ n := by exact_mod_cast (i j).isLt
    simp only [Pi.zero_apply,zero_add]
    refine ⟨le_trans (show 0 ≤ v i j from mul_nonneg (by positivity) h.le) ha, hb.trans_le ?_⟩
    simpa only [v,add_mul,one_mul,he] using mul_le_mul_of_nonneg_right hi h.le
  have index (x : Vec d) (i : I) (hx : x ∈ box (v i) s) (j : Fin d) :
      ⌊x j / s⌋₊ = (i j).val := by
    obtain ⟨ha,hb⟩ := mem_box.mp hx j
    have hx' : 0 ≤ x j := (show 0 ≤ v i j from mul_nonneg (by positivity) h.le).trans ha
    rw [Nat.floor_eq_iff (div_nonneg hx' h.le), le_div_iff₀ h, div_lt_iff₀ h, add_mul,one_mul]
    exact ⟨ha,hb⟩
  let e : Fin (Fintype.card I) ≃ I := (Fintype.equivFin I).symm
  refine ⟨⟨Fintype.card I, fun i ↦ box (v (e i)) s, fun i ↦ v (e i),
    fun _ ↦ box_measurable _ _, ?_, ?_, fun _ ↦ hc _, ?_⟩⟩
  · intro i j hij
    apply Set.disjoint_left.mpr
    intro x hi hj
    apply hij
    apply e.injective
    funext l
    exact Fin.ext ((index x _ hi l).symm.trans (index x _ hj l))
  · apply Set.Subset.antisymm _ (Set.iUnion_subset fun _ ↦ sub _)
    intro x hx
    have hx' (j : Fin d) : 0 ≤ x j ∧ x j < r := by simpa using mem_box.mp hx j
    have hn' (j : Fin d) : ⌊x j / s⌋₊ < n := by
      have hh : x j / s < n := (div_lt_iff₀ h).mpr (by rw [he]; exact (hx' j).2)
      exact_mod_cast (Nat.floor_le (div_nonneg (hx' j).1 h.le)).trans_lt hh
    let i : I := fun j ↦ ⟨⌊x j / s⌋₊,hn' j⟩
    refine Set.mem_iUnion.mpr ⟨e.symm i,?_⟩
    rw [e.apply_symm_apply]
    refine mem_box.mpr fun j ↦ ?_
    have hl := (le_div_iff₀ h).mp (Nat.floor_le (div_nonneg (hx' j).1 h.le))
    have hu := (div_lt_iff₀ h).mp (Nat.lt_floor_add_one (x j / s))
    rw [add_mul,one_mul] at hu
    exact ⟨hl,hu⟩
  · intro i x hx
    exact (box_diameter _ h.le x hx _ (hc _)).trans (le_of_lt hs)

end
end SharpTorus
