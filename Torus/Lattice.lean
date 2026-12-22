module

public import Torus.Offsets
public import Torus.Escape
public import Torus.Cube
public import Torus.Compat

@[expose] public section

/-! The integer mark and the two bounded offsets determine the true displacement.
The sign is chosen so that the plan runs from occupation to Lebesgue measure. -/

namespace SharpTorus
open MeasureTheory Filter OMA.S_arxiv_2307_10325
open scoped ENNReal Topology

abbrev Grid (d : ℕ) := Fin d → ℤ

variable {E K : Type*} {d : ℕ}

def embedCell (i : Grid d) : Vec d := fun j ↦ i j

theorem embedCell_add (i j : Grid d) : embedCell (i + j) = embedCell i + embedCell j := by
  ext k
  simp [embedCell]

def jump (a : K → Vec d) (m : K × Grid d × K) : Vec d :=
  a m.1 - (embedCell m.2.1 + a m.2.2)

noncomputable def edgeCost (a : K → Vec d) (p : ℝ) (x : E × K × Grid d × K) : ℝ :=
  euclideanNorm (jump a x.2) ^ p

theorem edgeCost_nonneg (a : K → Vec d) (p : ℝ) (x : E × K × Grid d × K) :
    0 ≤ edgeCost a p x := Real.rpow_nonneg (euclideanNorm_nonneg _) _

section
variable [TopologicalSpace E] [TopologicalSpace K] {a : K → Vec d} {p : ℝ}

theorem continuous_embedCell : Continuous (embedCell (d := d)) :=
  continuous_of_discreteTopology

theorem continuous_jump (ha : Continuous a) : Continuous (jump a) := by
  unfold jump
  exact (ha.comp continuous_fst).sub
    ((continuous_embedCell.comp continuous_snd.fst).add (ha.comp continuous_snd.snd))

theorem continuous_edgeCost (ha : Continuous a) (hp : 0 < p) :
    Continuous (edgeCost (E := E) a p) :=
  (continuous_euclideanNorm.comp ((continuous_jump ha).comp continuous_snd)).rpow_const
    (fun _ ↦ Or.inr hp.le)

theorem continuous_arrival {τ : Grid d → E → E} (hτ : ∀ i, Continuous (τ i)) :
    Continuous (arrival (K := K) τ) := by
  have hm : Continuous (fun x : Grid d × E ↦ τ x.1 x.2) :=
    continuous_prod_of_discrete_left.mpr hτ
  exact (hm.comp (continuous_snd.snd.fst.prodMk continuous_fst)).prodMk continuous_snd.snd.snd
end

section
variable [MetricSpace E] [MetricSpace K] [CompactSpace K] {a : K → Vec d} {p : ℝ}

/-- The destination index belongs to a finite integer box if both offsets are in
the closed cell and displacement cost is bounded. -/
theorem confined_edgeCost (ha : ∀ k j, a k j ∈ Set.Icc (0 : ℝ) 1) (hp : 0 < p) :
    Confined origin (edgeCost (E := E) a p) := by
  intro S hS r hr
  obtain ⟨N, hN⟩ := exists_int_gt (r ^ p⁻¹ + 1)
  let A : Set (Grid d) := Set.pi Set.univ (fun _ ↦ Set.Icc (-N) N)
  have hA : A.Finite := Set.Finite.pi fun _ ↦ Set.finite_Icc _ _
  refine ⟨(Prod.fst '' S) ×ˢ Set.univ ×ˢ A ×ˢ Set.univ,
    (hS.image continuous_fst).prod
      (isCompact_univ.prod (hA.isCompact.prod isCompact_univ)), ?_⟩
  rintro ⟨e, u, i, v⟩ hx hc
  refine ⟨⟨(e, u), hx, rfl⟩, Set.mem_univ _, ?_, Set.mem_univ _⟩
  intro j _
  have hle : euclideanNorm (jump a (u, i, v)) ≤ r ^ p⁻¹ :=
    (Real.le_rpow_inv_iff_of_pos (euclideanNorm_nonneg _) hr hp).mpr hc
  have hcoord : |a u j - ((i j : ℝ) + a v j)| ≤ r ^ p⁻¹ :=
    (coordinate_bound _ j).trans hle
  obtain ⟨h₁, h₂⟩ := abs_le.mp hcoord
  have hu := ha u j
  have hv := ha v j
  have hh : -(N : ℝ) ≤ i j ∧ (i j : ℝ) ≤ N := by
    constructor <;> linarith [hu.1, hu.2, hv.1, hv.2]
  exact_mod_cast hh

end
end SharpTorus
