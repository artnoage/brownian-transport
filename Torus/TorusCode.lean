module

public import Torus.CodeTests
public import Torus.CellAverage
public import Torus.TorusWindowLaw
public import Torus.Compat

@[expose] public section

/-! On windows above the root that lie in the fundamental domain, the
periodic coordinate vector is the actual Brownian integral vector. -/

namespace SharpTorus
open MeasureTheory ProbabilityTheory Filter OMA.S_arxiv_2307_10325
open scoped ENNReal Topology BoundedContinuousFunction
noncomputable section

variable {d m n : ℕ} {a : Fin m → CellAddress d} {b i : Grid d} {r : ℝ}
  {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  {W : Motion d Ω} {Y : ℕ → Ω → Vec d}

theorem CodeFits.contains (h : CodeFits a b r) (i : Grid d) (k : Fin m) :
    box (embedCell ((a k).1 + (b+i))) 1 ⊆ box (embedCell i) r := by
  intro x hx
  rw [← shift_box_preimage]
  apply h k
  rw [code_translate_mem,add_assoc]
  exact hx

theorem CodeFits.vanish (h : CodeFits a b r) {S : Set (Vec d)}
    (hi : box (embedCell i) r ⊆ S) (k : Fin m) (x : Vec d) (hx : x ∉ S) :
    codeTest b (a k) (-embedCell i + x) = 0 := by
  rw [codeTest_shift]
  exact Set.indicator_of_notMem (mt (fun h' ↦ hi (h.contains i k h')) hx) _

theorem CodeFits.vector (h : CodeFits a b r) {S : Set (Vec d)}
    (hs : MeasurableSet S) (hi : box (embedCell i) r ⊆ S) (μ : Measure (Vec d)) :
    cellVector a (cellShift (b+i) (encodeField (μ.restrict S))) =
      fun k ↦ (∫⁻ x, codeTest b (a k) (-embedCell i + x) ∂μ).toReal := by
  funext k
  have he : S.indicator (fun x ↦ codeTest b (a k) (-embedCell i + x)) =
      (fun x ↦ codeTest b (a k) (-embedCell i + x)) := by
    funext x
    by_cases hx : x ∈ S
    · exact Set.indicator_of_mem hx _
    · rw [Set.indicator_of_notMem hx, h.vanish hi k x hx]
  rw [cellVector,← codeTest_integral,← lintegral_indicator hs,he]

theorem CodeFits.periodic (h : CodeFits a b r)
    (hi : box (embedCell i) r ⊆ box 0 (n : ℝ)) (e : CellSpace d) :
    cellVector a (cellShift (b+i) (repeatField n e)) = cellVector a (cellShift (b+i) e) := by
  funext k
  let j := (a k).1 + (b+i)
  have hj : embedCell j ∈ box (embedCell j) 1 :=
    mem_box.mpr fun _ ↦ ⟨le_rfl,by linarith⟩
  have he : residue n j = j := by
    have hh := residue_label (n := n) (hi (h.contains i k hj))
    rwa [show label (embedCell j) = j from (grid_partition _ j).mp hj] at hh
  simp only [cellVector,cellEntry,cellShift,repeatField,show residue n ((a k).1 + (b+i)) =
    (a k).1 + (b+i) from he]

theorem torusWindow_eq_restrict (hd : 3 ≤ d) (h : BrownianSample P W Y (phase d))
    (hn : 0 < n) :
    ∀ᵐ ω ∂P, torusWindow h n ω =
      (blowUp n (torusOccupation W Y (gridTime d n) ω)).restrict (box 0 n) := by
  have ht : 0 < gridTime d n := by unfold gridTime; positivity
  have hh := torus_partition_law hd h ht
  dsimp only at hh
  rw [lengthAt_gridTime hd] at hh
  have hf := (hh.mass (box_measurable _ _) le_rfl (box_volume_finite _ _)).1
  filter_upwards [hf, (brownianSample_aemeasurable_torusOccupation h
    (gridTime d n)).ae_eq_mk] with ω hw he
  rw [torusWindow,← he,finiteRestriction,if_neg hw]

theorem CodeFits.torus (hf : CodeFits a b r) (hd : 3 ≤ d)
    (h : BrownianSample P W Y (phase d)) (hn : 0 < n)
    (hi : box (embedCell i) r ⊆ box 0 (n : ℝ)) :
    ∀ᵐ ω ∂P, cellVector a (cellShift (b+i) (repeatField n (torusField h n ω))) =
      torusVector W Y (codeTest b ∘ a) n (embedCell i) ω := by
  filter_upwards [torusWindow_eq_restrict hd h hn] with ω hω
  rw [hf.periodic hi,torusField,Function.comp_apply,hω,hf.vector (box_measurable _ _) hi]
  rfl

theorem phase_root_fits {x : Vec d} (hx : x ∈ fundamentalCube d) (r : ℝ) :
    ∀ᶠ n : ℕ in atTop, box (embedCell (label ((n : ℝ) • x))) r ⊆ box 0 (n : ℝ) := by
  have h : ∀ᶠ n : ℕ in atTop, ∀ j ∈ (Finset.univ : Finset (Fin d)),
      r ≤ (n : ℝ) * (1 - x j) := by
    refine (eventually_all_finset _).mpr fun j _ ↦ ?_
    have hp := sub_pos.mpr (hx j).2
    exact (tendsto_natCast_atTop_atTop.eventually
      (eventually_ge_atTop (r / (1 - x j)))).mono fun _ hn ↦ (div_le_iff₀ hp).mp hn
  filter_upwards [h] with n hn
  intro y hy
  refine mem_box.mpr fun j ↦ ?_
  have hi := mem_box.mp hy j
  simp only [embedCell,label,Pi.smul_apply,smul_eq_mul,Pi.zero_apply,zero_add] at hi ⊢
  have h0 : (0 : ℝ) ≤ ⌊(n : ℝ) * x j⌋ :=
    by exact_mod_cast Int.floor_nonneg.mpr (mul_nonneg (by positivity : 0 ≤ (n : ℝ)) (hx j).1)
  exact ⟨h0.trans hi.1,by linarith [hn j (Finset.mem_univ _),Int.floor_le ((n : ℝ)*x j)]⟩

theorem bounded_window_growth (G : (Fin m → ℝ) →ᵇ ℝ) (x : Fin m → ℝ) :
    |G x| ≤ (‖G‖ + 1) * (1 + absMass x) := by
  have hb : |G x| ≤ ‖G‖ := G.norm_coe_le_norm _
  exact hb.trans ((le_add_of_nonneg_right zero_le_one).trans
    (le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (absMass_nonneg _))))

end
end SharpTorus
