module

public import Torus.ReflectSample
public import Torus.FieldIdentities
public import Torus.Compat

@[expose] public section

/-! Reflection across the center of the unit cell. Integer faces are
excluded using exactly the first moment of a finite ball window. -/

namespace SharpTorus
open MeasureTheory ProbabilityTheory Filter OMA.S_arxiv_2307_10325
open scoped ENNReal NNReal Topology
noncomputable section

variable {d n : ℕ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  {W : Motion d Ω} {Y : ℕ → Ω → Vec d}

def mirrorOffset (x : UnitCell d) : UnitCell d :=
  ⟨1 - x.val,fun i _ ↦ by
    have h := x.property i (Set.mem_univ _)
    change 0 ≤ 1 - x.val i ∧ 1 - x.val i ≤ 1
    exact ⟨sub_nonneg.mpr h.2,sub_le_self _ h.1⟩⟩

theorem mirrorOffset_twice (x : UnitCell d) : mirrorOffset (mirrorOffset x) = x := by
  ext i
  change (1 : ℝ) - (1 - x.val i) = x.val i
  ring

theorem continuous_mirrorOffset : Continuous (mirrorOffset (d := d)) :=
  (continuous_const.sub continuous_subtypeVal).subtype_mk _

def interiorSites (d : ℕ) := frac ⁻¹' openUnitCube d

theorem measurableSet_interiorSites (d : ℕ) : MeasurableSet (interiorSites d) :=
  measurable_frac (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo)

theorem volume_interiorSites (d : ℕ) : ∀ᵐ x ∂volume, x ∈ interiorSites d := by
  rw [← grid_tiling,Measure.ae_sum_iff]
  intro i
  apply (ae_map_iff (measurable_const.add measurable_id).aemeasurable
    (measurableSet_interiorSites d)).mpr
  filter_upwards [ae_mem_openUnitCube d] with x hx
  have he : frac (embedCell i + x) = x := by
    ext j
    simp only [frac, embedCell, Pi.add_apply, Int.fract_intCast_add]
    exact Int.fract_eq_self.mpr ⟨(hx j trivial).1.le,(hx j trivial).2⟩
  exact show frac (embedCell i + x) ∈ openUnitCube d by rwa [he]

theorem ballWindow_interiorSites (hd : 3 ≤ d) (h : BrownianSample P W Y (ballInitial d))
    (hn : 0 < n) : ∀ᵐ ω ∂P, ∀ᵐ x ∂ballWindow h n ω, x ∈ interiorSites d := by
  let A := (interiorSites d)ᶜ
  let D := openBallAt d (ballLength d n)
  have ha : MeasurableSet A := (measurableSet_interiorSites d).compl
  have hs : MeasurableSet (A ∩ D) := ha.inter (measurableSet_openBallAt _ _)
  have hz : volume A = 0 := ae_iff.mp (volume_interiorSites d)
  have he : (∫⁻ ω, ballWindow h n ω A ∂P) = 0 := by
    have ht : (fun ω ↦ ballWindow h n ω A) =ᵐ[P]
        fun ω ↦ blowUp (ballLength d n) (ballOccupation W Y n ω) (A ∩ D) := by
      filter_upwards [ballWindow_ae_eq_restrict_on_ball hd h hn] with ω hw
      rw [hw,Measure.restrict_apply ha]
    rw [lintegral_congr_ae ht]
    exact (ball_window_intensity hd h hn hs Set.inter_subset_right).trans
      (measure_mono_null Set.inter_subset_left hz)
  have hm := (Measure.measurable_coe ha).comp (measurable_ballWindow h n)
  filter_upwards [(lintegral_eq_zero_iff hm).mp he] with ω hw
  exact ae_iff.mpr hw

theorem mirror_site {x : Vec d} (hx : x ∈ interiorSites d) :
    label (-x) = -label x - 1 ∧ place (frac (-x)) = mirrorOffset (place (frac x)) := by
  have hl : label (-x) = -label x - 1 := by
    ext i
    have hh := (show frac x ∈ openUnitCube d from hx) i trivial
    change ⌊-x i⌋ = -⌊x i⌋ - 1
    rw [Int.floor_eq_iff]
    simp only [frac,Int.fract,Set.mem_Ioo,Int.cast_sub,Int.cast_neg,Int.cast_one] at hh ⊢
    constructor <;> linarith
  refine ⟨hl,Subtype.ext ?_⟩
  change (place (frac (-x))).val = 1 - (place (frac x)).val
  rw [place_val (frac_mem _),place_val (frac_mem _)]
  ext i
  have ht := congrFun hl i
  change ⌊-x i⌋ = -⌊x i⌋ - 1 at ht
  simp only [frac,Int.fract,Pi.neg_apply,Pi.sub_apply,Pi.one_apply,ht,
    Int.cast_sub,Int.cast_neg,Int.cast_one]
  ring

end
end SharpTorus
