module

public import Torus.FieldEnergy
public import Torus.FieldIdentities
public import Torus.Compat

@[expose] public section

/-! Identification of the common field does not require the existence of
a stationary transport at the exponent being tested. -/

namespace SharpTorus
open MeasureTheory ProbabilityTheory Filter OMA.S_arxiv_2307_10325
open scoped ENNReal Topology BoundedContinuousFunction
noncomputable section

variable {d : ℕ} {R : ProbabilityMeasure (CellSpace d)}

theorem CommonField.intensity (u : CommonField R) (hd : 3 ≤ d) : UnitCellIntensity R := by
  let h := canonical_brownianSample d (phase d)
  have ht := (u.torus h).comp (tendsto_add_atTop_nat 1)
  exact fun j _ hB ↦ torusField_limit_cell_mean_apply hd h (a := fun n ↦ n+1)
    (fun n ↦ Nat.succ_pos n) ht j hB

theorem CommonField.mesh_moments (u : CommonField R) (hd : 3 ≤ d) {r δ : ℝ}
    (hr : 0 < r) (hδ : 0 < δ) :
    ∃ D : BoxMesh d r δ, MassMoments (u.model.P.prod (phase d))
      (assembled u.model.a u.model.τ u.model.ν) D.cell := by
  let h := canonical_brownianSample d (phase d)
  obtain ⟨D,hD⟩ := exists_box_mesh_boxes d hr hδ
  have ht := (u.torus h).comp (tendsto_add_atTop_nat 1)
  exact ⟨D, field_massMoments_of_boxes hd hr h (a := fun n ↦ n+1) (fun n ↦ Nat.succ_pos n)
    (tendsto_add_atTop_nat 1) ht u.properties.valid (u.intensity hd) D hD⟩

theorem CommonField.fine (u : CommonField R) (hd : 3 ≤ d) : u.model.FineMassIdentities :=
  fun _ hq _ hδ ↦ u.mesh_moments hd hq hδ

theorem CommonField.quarter_transport (u : CommonField R) (hd : 3 ≤ d) :
    ∃ b : ℝ, FieldTransport u.model (1/4) b := by
  have hd' : 3 ≤ (d : ℝ) := by exact_mod_cast hd
  exact ⟨_,u.torus_energy_of_gap hd (by norm_num : (0 : ℝ) < 1/4)
    (by linarith) (canonical_brownianSample d (phase d))⟩

theorem CommonField.assembled_intensity (u : CommonField R) (hd : 3 ≤ d) :
    AEMeasurable (assembled u.model.a u.model.τ u.model.ν) (u.model.P.prod (phase d)) ∧
      ∀ S : Set (Vec d), MeasurableSet S →
        (∫⁻ w, assembled u.model.a u.model.τ u.model.ν w S ∂u.model.P.prod (phase d)) = volume S := by
  obtain ⟨_,h⟩ := u.quarter_transport hd
  exact h.intensity

end
end SharpTorus
