module

public import Torus.FieldComparison
public import Torus.Compat

@[expose] public section

/-! No curvature or wrapping error on sufficiently small boxes. The
identity uses only support of the two marginals of each candidate plan. -/

namespace SharpTorus
open MeasureTheory ProbabilityTheory Filter OMA.S_arxiv_2307_10325
open scoped ENNReal Topology
noncomputable section

variable {d n : ℕ} {a x y : Vec d} {L r : ℝ}

theorem flatAt_in_box (hl : 2*r ≤ L) (hx : x ∈ box a r) (hy : y ∈ box a r) :
    flatAt L x y = euclid x y := by
  have he (j : Fin d) : min |x j - y j| (L - |x j-y j|) = |x j-y j| := by
    obtain ⟨h₁,h₂⟩ := mem_box.mp hx j
    obtain ⟨h₃,h₄⟩ := mem_box.mp hy j
    have h : |x j-y j| ≤ r := abs_le.mpr ⟨by linarith, by linarith⟩
    exact min_eq_left (by linarith)
  simp only [flatAt,euclid,euclideanNorm,he,sq_abs,Pi.sub_apply]

theorem uniformCost_on_box (μ : Measure (Vec d)) (p : ℝ) (a : Vec d) (hl : 2*r ≤ L) :
    uniformCost p (flatAt L) (box a r) μ = uniformCost p euclid (box a r) μ := by
  have hs := box_measurable a r
  have he (π : Measure (Vec d × Vec d))
      (h₁ : π.map Prod.fst = μ.restrict (box a r))
      (h₂ : π.map Prod.snd = uniformTarget μ (box a r)) :
      (∫ z, flatAt L z.1 z.2 ^ p ∂π) = ∫ z, euclid z.1 z.2 ^ p ∂π := by
    have hx : ∀ᵐ z ∂π, z.1 ∈ box a r :=
      (ae_map_iff measurable_fst.aemeasurable hs).mp (by rw [h₁]; exact ae_restrict_mem hs)
    have hy : ∀ᵐ z ∂π, z.2 ∈ box a r :=
      (ae_map_iff measurable_snd.aemeasurable hs).mp (by rw [h₂]; exact uniformTarget_ae_support hs)
    refine integral_congr_ae ?_
    filter_upwards [hx,hy] with z hx' hy'
    rw [flatAt_in_box hl hx' hy']
  unfold uniformCost transportCost
  congr 1
  ext c
  constructor
  · rintro ⟨π,h₁,h₂,hc⟩
    exact ⟨π,h₁,h₂,hc.trans (he π h₁ h₂)⟩
  · rintro ⟨π,h₁,h₂,hc⟩
    exact ⟨π,h₁,h₂,hc.trans (he π h₁ h₂).symm⟩

end
end SharpTorus
