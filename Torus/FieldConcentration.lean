module

public import Torus.CenteredBound
public import Torus.CommonIntensity
public import Torus.Compat

@[expose] public section

/-! The limiting random field has the correct concentration scale for
the mass of a cube, at every even order. -/

namespace SharpTorus
open Finset MeasureTheory ProbabilityTheory Filter OMA.S_arxiv_2307_10325
open scoped ENNReal Topology
noncomputable section

variable {d m : ℕ} {R : ProbabilityMeasure (CellSpace d)} {r δ : ℝ}
  {X : Type} [MeasurableSpace X] {P : Measure X}
  {μ : X → Measure (Vec d)} {A : Fin m → Set (Vec d)}

theorem MassMoments.element (h : MassMoments P μ A) (i : Fin m) (k : ℕ) :
    Integrable (fun x ↦ (μ x).real (A i) ^ k) P ∧
      (∫ x, (μ x).real (A i) ^ k ∂P) = chainMoment (realChain (massTests A i)) k := by
  let c : Fin m → ℕ := fun j ↦ if j = i then 1 else 0
  have he (x : X) : natLinComb c (cellMass (μ x) A) = (μ x).real (A i) := by
    simp [natLinComb,c,cellMass,Measure.real]
  have ht : testSum (massTests A) c = massTests A i := by
    funext y
    simp [testSum,c]
  simpa only [he,windowMoment,ht] using h c k

theorem MassMoments.even_box (hd : 3 ≤ d) (h : MassMoments P μ A)
    (i : Fin m) {v : Vec d} (he : A i = box v r) (hr : 1 ≤ r) (k : ℕ) :
    Integrable (fun x ↦ ((μ x).real (A i) - r^d)^(2*k)) P ∧
      (∫ x, ((μ x).real (A i) - r^d)^(2*k) ∂P) ≤
        ((2*k).factorial : ℝ) * (4 * fieldGreenConst d)^(2*k) * r^((d+2)*k) := by
  have hr' := zero_le_one.trans hr
  have hm : MeasurableSet (A i) := he ▸ box_measurable _ _
  have hv : volume (A i) ≤ ENNReal.ofReal (r ^ d) := by
    rw [he,box_volume,ENNReal.ofReal_pow hr']
  have hz : realChain (massTests A i) 0 = r^d := by
    simp only [realChain,freeChain,chainTail,mul_one,massTests,lintegral_indicator_one hm]
    rw [← Measure.real,he,box_real_volume _ hr']
  have hb := field_centered_even_moments (V := massTests A i) hd hr hm hv
    (measurable_const.indicator hm : Measurable (massTests A i)) (fun _ ↦ le_rfl) (h.element i) k
  rwa [hz] at hb

theorem CommonField.box_mesh (u : CommonField R) (hd : 3 ≤ d) (hr : 0 < r)
    (D : BoxMesh d r δ) (hD : ∀ i, ∃ v s, D.cell i = box v s) :
    MassMoments (u.model.P.prod (phase d)) (assembled u.model.a u.model.τ u.model.ν) D.cell := by
  let h := canonical_brownianSample d (phase d)
  have ht := (u.torus h).comp (tendsto_add_atTop_nat 1)
  exact field_massMoments_of_boxes hd hr h (a := fun n ↦ n+1) (fun n ↦ Nat.succ_pos n)
    (tendsto_add_atTop_nat 1) ht u.properties.valid (u.intensity hd) D hD

def wholeBoxMesh (d : ℕ) (hr : 0 < r) : BoxMesh d r (Real.sqrt d * r) where
  size := 1
  cell _ := box 0 r
  point _ := 0
  meas _ := box_measurable _ _
  disj := fun i j h ↦ False.elim (h (Subsingleton.elim i j))
  cover := by
    ext x
    simp only [Set.mem_iUnion, exists_const]
  center _ := mem_box.mpr fun _ ↦ by simp [hr]
  near _ x hx := box_diameter _ hr.le x hx 0 (mem_box.mpr fun _ ↦ by simp [hr])

def CellModel.massAt (M : CellModel d) (r : ℝ) (w : M.E × Vec d) :=
  (assembled M.a M.τ M.ν w).real (box 0 r)

theorem CommonField.mass_even (u : CommonField R) (hd : 3 ≤ d) (hr : 1 ≤ r) (k : ℕ) :
    Integrable (fun w ↦ (u.model.massAt r w - r^d)^(2*k)) (u.model.P.prod (phase d)) ∧
      (∫ w, (u.model.massAt r w - r^d)^(2*k) ∂u.model.P.prod (phase d)) ≤
        ((2*k).factorial : ℝ) * (4 * fieldGreenConst d)^(2*k) * r^((d+2)*k) := by
  have h := zero_lt_one.trans_le hr
  have hm := u.box_mesh hd h (wholeBoxMesh d h) (fun _ ↦ ⟨0,r,rfl⟩)
  exact hm.even_box hd (0 : Fin 1) (v := 0) rfl hr k

end
end SharpTorus
