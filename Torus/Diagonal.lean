module

public import Torus.CompactModel
public import Torus.Compat

@[expose] public section

/-!
# Zero cost for volume on a box with the diagonal coupling

Routes ranked before the formal proof:

1. **Explicit diagonal coupling (adopted).**  Since the target measure of
   `uniformCost` on `S = box 0 r` for `μ = volume` is the same measure as the
   source, use the pushforward of `volume.restrict S` under
   `x ↦ (x, x)`.  Its marginals are both `volume.restrict S`, and its cost
   integral is zero because `euclid x x = 0`; nonnegativity of
   `transportCost` closes the equality.
2. **Abstract zero-cost lemma.**  Prove once that
   `transportCost p dist μ μ = 0` whenever `dist x x = 0`, then instantiate;
   equivalent to Route 1 with more generality than needed here.
3. **Show the target is dominated by a scaled copy of the source and squeeze
   with the zero plan.**  Works, but requires handling `volume S / volume S`
   and an extra subplan estimate.  The diagonal coupling is shorter and
   covers all `d`, including `d = 0`.
-/

namespace SharpTorus
open MeasureTheory Filter OMA.S_arxiv_2307_10325
open scoped ENNReal

noncomputable section

theorem volume_box_cost_zero {d : ℕ} {p r : ℝ} (hp : 0 < p) (hr : 0 < r) :
    uniformCost p euclid (box (0 : Vec d) r) volume = 0 := by
  let S : Set (Vec d) := box (0 : Vec d) r
  change uniformCost p euclid S volume = 0

  have hSvol_finite : volume S ≠ ∞ := by
    dsimp [S]
    exact box_volume_finite 0 r
  have hS_real_pos : 0 < volume.real S := by
    dsimp [S]
    rw [box_real_volume 0 hr.le]
    exact pow_pos hr d
  have hSvol_zero : volume S ≠ 0 := by
    intro hz
    have hpos := hS_real_pos
    rw [measureReal_def, hz, ENNReal.toReal_zero] at hpos
    exact lt_irrefl 0 hpos
  have hratio : volume S / volume S = 1 :=
    ENNReal.div_self hSvol_zero hSvol_finite

  let diag : Vec d → Vec d × Vec d := fun x ↦ (x, x)
  have hdiag_meas : Measurable diag := measurable_id.prodMk measurable_id
  let π : Measure (Vec d × Vec d) := (volume.restrict S).map diag

  have hfst : Measure.map Prod.fst π = volume.restrict S := by
    dsimp [π]
    rw [Measure.map_map measurable_fst hdiag_meas]
    have hcomp : (Prod.fst ∘ diag) = id := by
      funext x
      rfl
    rw [hcomp, Measure.map_id]
  have hsnd : Measure.map Prod.snd π = volume.restrict S := by
    dsimp [π]
    rw [Measure.map_map measurable_snd hdiag_meas]
    have hcomp : (Prod.snd ∘ diag) = id := by
      funext x
      rfl
    rw [hcomp, Measure.map_id]

  have hdiag_cost : ∀ x : Vec d, euclid x x = 0 := by
    intro x
    dsimp [euclid]
    rw [sub_self]
    unfold euclideanNorm
    simp

  have hfmeas : AEStronglyMeasurable
      (fun z : Vec d × Vec d ↦ euclid z.1 z.2 ^ p) π := by
    have hcont : Continuous (fun z : Vec d × Vec d =>
        euclid z.1 z.2 ^ p) :=
      ((continuous_euclideanNorm.comp (continuous_fst.sub continuous_snd)).rpow_const
        (fun _ ↦ Or.inr hp.le))
    exact hcont.aestronglyMeasurable

  have hcost0 : (∫ z : Vec d × Vec d, euclid z.1 z.2 ^ p ∂π) = 0 := by
    dsimp [π]
    rw [integral_map hdiag_meas.aemeasurable hfmeas]
    have hzero : ∀ x : Vec d, euclid x x ^ p = 0 := by
      intro x
      rw [hdiag_cost x, Real.zero_rpow hp.ne']
    have hfun : (fun x : Vec d ↦ euclid x x ^ p) = fun _ ↦ (0 : ℝ) := by
      funext x
      exact hzero x
    rw [hfun]
    simp

  have hle : transportCost p euclid (volume.restrict S) (volume.restrict S) ≤ 0 := by
    have h := transportCost_le_of_coupling (p := p) (dist := euclid)
      (μ := volume.restrict S) (ν := volume.restrict S) (π := π)
      (fun x y ↦ euclideanNorm_nonneg (x - y)) hfst hsnd
    simpa [hcost0] using h

  have hnonneg : 0 ≤ transportCost p euclid (volume.restrict S) (volume.restrict S) :=
    transportCost_nonneg p (fun x y ↦ euclideanNorm_nonneg (x - y)) _ _

  have htc : transportCost p euclid (volume.restrict S) (volume.restrict S) = 0 :=
    le_antisymm hle hnonneg

  unfold uniformCost
  rw [hratio, one_smul]
  exact htc

end
end SharpTorus
