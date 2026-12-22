module

public import Torus.SeparatedLaw
public import Torus.CodeLimit
public import Torus.Compat

@[expose] public section

/-! A pair of finite cell observations, with the second one translated.
The Green coefficients are independent of the common choice of origin. -/

namespace SharpTorus
open MeasureTheory Filter OMA.S_arxiv_2307_10325
open scoped ENNReal Topology
noncomputable section

variable {d m n : ℕ}

def joinCells (a : Fin m → CellAddress d) (a' : Fin n → CellAddress d) (j : Grid d) :
    Fin (m+n) → CellAddress d :=
  Fin.append a (fun i ↦ ((a' i).1+j,(a' i).2))

theorem joinCells_fits (a : Fin m → CellAddress d) (a' : Fin n → CellAddress d) :
    ∃ (b : Grid d) (r : ℝ), 0 < r ∧ CodeFits a b r ∧ CodeFits a' b r := by
  obtain ⟨b,r,hr,h⟩ := exists_codeFits (Fin.append a a')
  refine ⟨b,r,hr,fun i ↦ ?_,fun i ↦ ?_⟩
  · simpa only [Fin.append_left] using h (Fin.castAdd n i)
  · simpa only [Fin.append_right] using h (Fin.natAdd m i)

theorem cellVector_joinCells (a : Fin m → CellAddress d) (a' : Fin n → CellAddress d)
    (j : Grid d) (e : CellSpace d) :
    cellVector (joinCells a a' j) e = appendVectors (cellVector a e,cellVector a' (cellShift j e)) := by
  funext i
  induction i using Fin.addCases with
  | left i => simp only [cellVector,joinCells,appendVectors,Fin.append_left]
  | right i =>
    simp only [cellVector,joinCells,appendVectors,Fin.append_right]
    rfl

theorem codeTest_at (b l : Grid d) (c : CellAddress d) (x : Vec d) :
    codeTest l c x = codeTest b c (-embedCell (l-b)+x) := by
  rw [codeTest_shift,add_sub_cancel]
  rfl

theorem codeTest_at_shift (b l j : Grid d) (c : CellAddress d) (x : Vec d) :
    codeTest l (c.1+j,c.2) x = codeTest b c (-embedCell j+(-embedCell (l-b)+x)) := by
  rw [← add_assoc,← neg_add,← embedCell_add,codeTest_shift]
  have he : c.1+(b+(j+(l-b))) = c.1+j+l := by abel
  rw [he]
  rfl

theorem realChain_joinCells (a : Fin m → CellAddress d) (a' : Fin n → CellAddress d)
    (b l j : Grid d) (c : Fin (m+n) → ℕ) (k : ℕ) :
    realChain (testSum (codeTest l ∘ joinCells a a' j) c) k =
      realChain (fun x ↦ testSum (codeTest b ∘ a) (c ∘ Fin.castAdd n) x +
        testSum (codeTest b ∘ a') (c ∘ Fin.natAdd m) (-embedCell j+x)) k := by
  let V := testSum (codeTest b ∘ a) (c ∘ Fin.castAdd n)
  let W := testSum (codeTest b ∘ a') (c ∘ Fin.natAdd m)
  have he : testSum (codeTest l ∘ joinCells a a' j) c =
      fun x ↦ V (-embedCell (l-b)+x) + W (-embedCell j+(-embedCell (l-b)+x)) := by
    funext x
    unfold V W testSum
    rw [Fin.sum_univ_add]
    simp only [Function.comp_apply,joinCells,Fin.append_left,Fin.append_right]
    congr 1
    · exact Finset.sum_congr rfl fun i _ ↦ congrArg _ (codeTest_at b l (a i) x)
    · exact Finset.sum_congr rfl fun i _ ↦ congrArg _ (codeTest_at_shift b l j (a' i) x)
  rw [he]
  exact congrArg ENNReal.toReal
    (freeChain_translate (fun x ↦ V x + W (-embedCell j+x)) (-embedCell (l-b)) k)

end
end SharpTorus
