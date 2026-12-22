module

public import Torus.CellSpace
public import Torus.Compat

@[expose] public section

/-! Approximate a continuous observable of a countable array by an observable
of a finite real vector. The intervening truncation extends to the entire
compactification, including coordinates of infinite mass. -/

namespace SharpTorus
open MeasureTheory Filter TopologicalSpace OMA.S_arxiv_2307_10325
open scoped ENNReal Topology BoundedContinuousFunction
noncomputable section

abbrev CellAddress (d : ℕ) := Grid d × Finset (countableBasis (UnitCell d)) × ℕ

variable {d : ℕ}

def cellEntry (a : CellAddress d) (e : CellSpace d) : ℝ≥0∞ := e a.1 a.2.1 a.2.2

theorem continuous_cellEntry (a : CellAddress d) : Continuous (cellEntry a) :=
  (continuous_apply a.2.2).comp ((continuous_apply a.2.1).comp (continuous_apply a.1))

def codeCut (b : CellAddress d → ℕ) (n : ℕ) (e : CellSpace d) : CellSpace d :=
  fun i s k ↦ if b (i,s,k) < n then e i s k else 0

theorem continuous_codeCut (b : CellAddress d → ℕ) (n : ℕ) : Continuous (codeCut b n) := by
  refine continuous_pi fun i ↦ continuous_pi fun s ↦ continuous_pi fun k ↦ ?_
  by_cases h : b (i,s,k) < n
  · simp only [codeCut, if_pos h]
    exact continuous_cellEntry (i,s,k)
  · simpa only [codeCut, if_neg h] using
      (continuous_const : Continuous (fun _ : CellSpace d ↦ (0 : ℝ≥0∞)))

theorem exists_codeCut (F : CellSpace d →ᵇ ℝ) (b : CellAddress d → ℕ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ n : ℕ, ∀ e : CellSpace d, |F (codeCut b n e) - F e| < ε := by
  by_contra! h
  choose e he using h
  obtain ⟨x, _, ψ, hψ, hlim⟩ :=
    isCompact_univ.tendsto_subseq (x := e) (fun _ ↦ Set.mem_univ _)
  have hc : Tendsto (fun n ↦ codeCut b (ψ n) (e (ψ n))) atTop (𝓝 x) := by
    refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun s ↦
      tendsto_pi_nhds.mpr fun k ↦ ?_
    apply ((continuous_cellEntry (i,s,k)).continuousAt.tendsto.comp hlim).congr'
    filter_upwards [hψ.tendsto_atTop.eventually (eventually_gt_atTop (b (i,s,k)))] with n hn
    simp [codeCut, hn, cellEntry]
  have hl := ((F.continuous.continuousAt.tendsto.comp hc).sub
    (F.continuous.continuousAt.tendsto.comp hlim)).abs
  have hh : ε ≤ |F x - F x| := ge_of_tendsto hl (Eventually.of_forall fun n ↦ he (ψ n))
  simp [hε.not_ge] at hh

def codeBuild (b : CellAddress d → ℕ) {n : ℕ} (v : Fin n → ℝ) : CellSpace d :=
  fun i s k ↦ if h : b (i,s,k) < n then ENNReal.ofReal (v ⟨_,h⟩) else 0

theorem continuous_codeBuild (b : CellAddress d → ℕ) (n : ℕ) :
    Continuous (codeBuild b (n := n)) := by
  refine continuous_pi fun i ↦ continuous_pi fun s ↦ continuous_pi fun k ↦ ?_
  by_cases h : b (i,s,k) < n
  · simpa only [codeBuild, dif_pos h, Function.comp_def] using
      (ENNReal.continuous_ofReal.comp (continuous_apply (A := fun _ : Fin n ↦ ℝ) (⟨_,h⟩ : Fin n)))
  · simpa only [codeBuild, dif_neg h] using
      (continuous_const : Continuous (fun _ : Fin n → ℝ ↦ (0 : ℝ≥0∞)))

def cellVector {n : ℕ} (a : Fin n → CellAddress d) (e : CellSpace d) : Fin n → ℝ :=
  fun i ↦ (cellEntry (a i) e).toReal

theorem finite_cell_approx (F : CellSpace d →ᵇ ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (n : ℕ) (a : Fin n → CellAddress d) (G : (Fin n → ℝ) →ᵇ ℝ)
      (H : CellSpace d →ᵇ ℝ), (∀ e, |H e - F e| < ε) ∧
        ∀ e, (∀ c, cellEntry c e ≠ ∞) → H e = G (cellVector a e) := by
  obtain ⟨a, ha⟩ := exists_surjective_nat (CellAddress d)
  let b := Function.surjInv ha
  obtain ⟨n, hn⟩ := exists_codeCut F b hε
  refine ⟨n, fun i ↦ a i, F.compContinuous ⟨_, continuous_codeBuild b n⟩,
    F.compContinuous ⟨_, continuous_codeCut b n⟩, hn, fun e he ↦ ?_⟩
  change F (codeCut b n e) = F (codeBuild b (cellVector (fun i : Fin n ↦ a i) e))
  congr 1
  funext i s k
  by_cases h : b (i,s,k) < n
  · have hi : a (b (i,s,k)) = (i,s,k) := Function.rightInverse_surjInv ha _
    simp only [codeCut, h, ↓reduceIte, codeBuild, cellVector, hi, ENNReal.ofReal_toReal (he _)]
    rfl
  · simp [codeCut, codeBuild, h]

end
end SharpTorus
