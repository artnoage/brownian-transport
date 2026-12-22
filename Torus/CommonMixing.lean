module

public import Torus.CellMixing
public import Torus.GreenSeparation
public import Torus.Compat

@[expose] public section

/-! Mixing for the unique common local law of the two domains. -/

namespace SharpTorus
open MeasureTheory ProbabilityTheory Filter OMA.S_arxiv_2307_10325
open scoped ENNReal Topology

theorem greenSplit_of_dimension {d : ℕ} (hd : 3 ≤ d) : GreenSplit d :=
  fun _ hr _ _ _ _ hv hw hb hb' hV hW k ↦ greenSplit_tendsto hd hr hv hw hb hb' hV hW k

theorem CommonField.mixing {d : ℕ} {R : ProbabilityMeasure (CellSpace d)} (u : CommonField R)
    (hd : 3 ≤ d) : CellMixing R := u.cell_mixing_of_split hd (greenSplit_of_dimension hd)

theorem unique_mixing_field {d : ℕ} (hd : 3 ≤ d) :
    ∃! R : ProbabilityMeasure (CellSpace d), CommonField R ∧ CellMixing R := by
  obtain ⟨R,u,hu⟩ := unique_common_field hd
  exact ⟨R,⟨u,u.mixing hd⟩,fun S h ↦ hu S h.1⟩

end SharpTorus
