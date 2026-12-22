module

public import Torus.Transport
public import Mathlib.Probability.Kernel.Disintegration.StandardBorel
public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import Mathlib.Probability.Kernel.Composition.Lemmas
public import Torus.Compat

@[expose] public section

/-! Gluing two plans by disintegration over their common marginal.

Routes ranked:
1. Reverse the first plan, disintegrate it over its first marginal (the
   common middle marginal), disintegrate the second plan over its first
   marginal, take the product of the two Markov kernels, and compose with
   the common marginal (`glueTriple`/`gluePlan`, used here).
2. Build the same triple measure as a product over a conditional kernel
   obtained from `condDistrib`; equivalent but requires probability
   normalisation and extra total-mass bookkeeping.
3. Use an abstract gluing axiom; unavailable in pinned Mathlib.

The triple measure is on `X × (X × X)` (with coordinates `(y, (x,z))`);
its projections `(x,y)` and `(y,z)` recover the swapped first plan and the
second plan, while the pair `(x,z)` gives the glued coupling. -/

namespace SharpTorus
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

noncomputable section

variable {X : Type*} [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]

/-- The conditional kernel on `(x,z)` glued over the middle variable `y`. -/
def glueKernel (π₁ π₂ : Measure (X × X))
    [IsFiniteMeasure π₁] [IsFiniteMeasure π₂] : Kernel X (X × X) :=
  (Measure.map Prod.swap π₁).condKernel ×ₖ π₂.condKernel

/-- The triple measure on `X × (X × X)`, coordinates `(y, (x,z))`. -/
def glueTriple (η : Measure X) (π₁ π₂ : Measure (X × X))
    [IsFiniteMeasure π₁] [IsFiniteMeasure π₂] : Measure (X × (X × X)) :=
  η ⊗ₘ glueKernel π₁ π₂

/-- The glued coupling on `X × X`, projecting `glueTriple` to `(x,z)`. -/
def gluePlan (η : Measure X) (π₁ π₂ : Measure (X × X))
    [IsFiniteMeasure π₁] [IsFiniteMeasure π₂] : Measure (X × X) :=
  Measure.map (fun q : X × (X × X) => (q.2.1, q.2.2)) (glueTriple η π₁ π₂)

variable {μ η ν : Measure X}
  [IsFiniteMeasure μ] [IsFiniteMeasure η] [IsFiniteMeasure ν]
  {π₁ π₂ : Measure (X × X)} [IsFiniteMeasure π₁] [IsFiniteMeasure π₂]

omit [StandardBorelSpace X] [Nonempty X] in
lemma fst_map_swap (π : Measure (X × X)) :
    (Measure.map Prod.swap π).fst = π.snd := by
  rw [Measure.fst, Measure.snd, Measure.map_map measurable_fst measurable_swap]
  congr 1

omit [StandardBorelSpace X] [Nonempty X] in
lemma snd_map_swap (π : Measure (X × X)) :
    (Measure.map Prod.swap π).snd = π.fst := by
  rw [Measure.snd, Measure.fst, Measure.map_map measurable_snd measurable_swap]
  congr 1

omit [IsFiniteMeasure η] in
lemma compProd_fst_swap (hπ₁s : π₁.snd = η) :
    η ⊗ₘ (Measure.map Prod.swap π₁).condKernel = Measure.map Prod.swap π₁ := by
  conv_rhs => rw [← (Measure.map Prod.swap π₁).disintegrate
    (Measure.map Prod.swap π₁).condKernel]
  congr 1
  rw [fst_map_swap]
  exact hπ₁s.symm

omit [IsFiniteMeasure η] in
lemma compProd_fst_second (hπ₂f : π₂.fst = η) :
    η ⊗ₘ π₂.condKernel = π₂ := by
  conv_rhs => rw [← π₂.disintegrate π₂.condKernel]
  congr 1
  exact hπ₂f.symm

lemma glueTriple_fst :
    (glueTriple η π₁ π₂).fst = η := by
  have hM : IsMarkovKernel (glueKernel π₁ π₂) := by
    rw [glueKernel]
    infer_instance
  rw [glueTriple]
  exact Measure.fst_compProd η (glueKernel π₁ π₂)

lemma glueKernel_map_fst :
    (glueKernel π₁ π₂).map Prod.fst =
      (Measure.map Prod.swap π₁).condKernel := by
  rw [glueKernel, ← Kernel.fst_eq, Kernel.fst_prod]

lemma glueTriple_map_xy (hπ₁s : π₁.snd = η) :
    Measure.map (fun q : X × (X × X) => (q.1, q.2.1)) (glueTriple η π₁ π₂) =
      Measure.map Prod.swap π₁ := by
  have hS : IsSFiniteKernel (glueKernel π₁ π₂) := by
    rw [glueKernel]
    infer_instance
  have hmap := Measure.compProd_map (μ := η) (κ := glueKernel π₁ π₂)
    (f := Prod.fst) measurable_fst
  have hmap' : Measure.map (fun q : X × (X × X) => (q.1, q.2.1))
      (glueTriple η π₁ π₂) =
      η ⊗ₘ ((glueKernel π₁ π₂).map Prod.fst) := by
    rw [glueTriple]
    exact hmap.symm
  rw [hmap', glueKernel_map_fst, compProd_fst_swap hπ₁s]

lemma glueTriple_map_yz (hπ₂f : π₂.fst = η) :
    Measure.map (fun q : X × (X × X) => (q.1, q.2.2)) (glueTriple η π₁ π₂) =
      π₂ := by
  have hS : IsSFiniteKernel (glueKernel π₁ π₂) := by
    rw [glueKernel]
    infer_instance
  have hmap := Measure.compProd_map (μ := η) (κ := glueKernel π₁ π₂)
    (f := Prod.snd) measurable_snd
  have hmap' : Measure.map (fun q : X × (X × X) => (q.1, q.2.2))
      (glueTriple η π₁ π₂) =
      η ⊗ₘ ((glueKernel π₁ π₂).map Prod.snd) := by
    rw [glueTriple]
    exact hmap.symm
  have hsnd : (glueKernel π₁ π₂).map Prod.snd = π₂.condKernel := by
    rw [glueKernel, ← Kernel.snd_eq, Kernel.snd_prod]
  rw [hmap', hsnd, compProd_fst_second hπ₂f]

lemma gluePlan_fst (hπ₁s : π₁.snd = η) :
    (gluePlan η π₁ π₂).fst = π₁.fst := by
  have hmeas : Measurable (fun q : X × (X × X) => (q.2.1, q.2.2)) :=
    (measurable_fst.comp measurable_snd).prodMk (measurable_snd.comp measurable_snd)
  rw [gluePlan, Measure.fst, Measure.map_map measurable_fst hmeas]
  have hf : (Prod.fst ∘ fun q : X × (X × X) => (q.2.1, q.2.2)) =
      (fun q : X × (X × X) => q.2.1) := by
    funext q
    rfl
  rw [hf]
  -- use projection xy and swap
  have hxy := glueTriple_map_xy (η := η) (π₁ := π₁) (π₂ := π₂) hπ₁s
  have hpair : Measurable (fun q : X × (X × X) => (q.1, q.2.1)) :=
    measurable_fst.prodMk (measurable_fst.comp measurable_snd)
  have hproj : Measure.map (fun q : X × (X × X) => q.2.1) (glueTriple η π₁ π₂)
      = (Measure.map (fun q : X × (X × X) => (q.1, q.2.1))
          (glueTriple η π₁ π₂)).snd := by
    rw [Measure.snd, Measure.map_map measurable_snd hpair]
    congr 1
  rw [hproj, hxy, snd_map_swap]

lemma gluePlan_snd (hπ₂f : π₂.fst = η) :
    (gluePlan η π₁ π₂).snd = π₂.snd := by
  have hmeas : Measurable (fun q : X × (X × X) => (q.2.1, q.2.2)) :=
    (measurable_fst.comp measurable_snd).prodMk (measurable_snd.comp measurable_snd)
  rw [gluePlan, Measure.snd, Measure.map_map measurable_snd hmeas]
  have hf : (Prod.snd ∘ fun q : X × (X × X) => (q.2.1, q.2.2)) =
      (fun q : X × (X × X) => q.2.2) := by
    funext q
    rfl
  rw [hf]
  have hyz := glueTriple_map_yz (η := η) (π₁ := π₁) (π₂ := π₂) hπ₂f
  have hpair : Measurable (fun q : X × (X × X) => (q.1, q.2.2)) :=
    measurable_fst.prodMk (measurable_snd.comp measurable_snd)
  have hproj : Measure.map (fun q : X × (X × X) => q.2.2) (glueTriple η π₁ π₂)
      = (Measure.map (fun q : X × (X × X) => (q.1, q.2.2))
          (glueTriple η π₁ π₂)).snd := by
    rw [Measure.snd, Measure.map_map measurable_snd hpair]
    congr 1
  rw [hproj, hyz]

/-! ### Projection identities for `lintegral` -/

lemma lintegral_glueTriple_xy (hπ₁s : π₁.snd = η)
    {c : X → X → ℝ≥0∞} (hc : Measurable (fun z : X × X => c z.1 z.2)) :
    ∫⁻ q : X × (X × X), c q.2.1 q.1 ∂glueTriple η π₁ π₂ =
      ∫⁻ z : X × X, c z.1 z.2 ∂π₁ := by
  have hxy := glueTriple_map_xy (η := η) (π₁ := π₁) (π₂ := π₂) hπ₁s
  have hg : Measurable (fun q : X × (X × X) => (q.1, q.2.1)) :=
    measurable_fst.prodMk (measurable_fst.comp measurable_snd)
  have hswap : Measurable (fun z : X × X => c z.2 z.1) := hc.comp measurable_swap
  calc
    ∫⁻ q : X × (X × X), c q.2.1 q.1 ∂glueTriple η π₁ π₂
      = ∫⁻ p : X × X, c p.2 p.1
          ∂Measure.map (fun q : X × (X × X) => (q.1, q.2.1))
            (glueTriple η π₁ π₂) := by
          exact (lintegral_map hswap hg).symm
    _ = ∫⁻ p : X × X, c p.2 p.1 ∂Measure.map Prod.swap π₁ := by
          rw [hxy]
    _ = ∫⁻ z : X × X, c z.1 z.2 ∂π₁ := by
          simpa [Function.comp_def] using
            (lintegral_map hswap measurable_swap :
              ∫⁻ p : X × X, c p.2 p.1 ∂Measure.map Prod.swap π₁ =
                ∫⁻ z : X × X, c (Prod.swap z).2 (Prod.swap z).1 ∂π₁)

lemma lintegral_glueTriple_yz (hπ₂f : π₂.fst = η)
    {c : X → X → ℝ≥0∞} (hc : Measurable (fun z : X × X => c z.1 z.2)) :
    ∫⁻ q : X × (X × X), c q.1 q.2.2 ∂glueTriple η π₁ π₂ =
      ∫⁻ z : X × X, c z.1 z.2 ∂π₂ := by
  have hyz := glueTriple_map_yz (η := η) (π₁ := π₁) (π₂ := π₂) hπ₂f
  have hg : Measurable (fun q : X × (X × X) => (q.1, q.2.2)) :=
    measurable_fst.prodMk (measurable_snd.comp measurable_snd)
  calc
    ∫⁻ q : X × (X × X), c q.1 q.2.2 ∂glueTriple η π₁ π₂
      = ∫⁻ p : X × X, c p.1 p.2
          ∂Measure.map (fun q : X × (X × X) => (q.1, q.2.2))
            (glueTriple η π₁ π₂) := by
          exact (lintegral_map hc hg).symm
    _ = ∫⁻ z : X × X, c z.1 z.2 ∂π₂ := by
          rw [hyz]

omit [IsFiniteMeasure η] in
lemma lintegral_gluePlan {c : X → X → ℝ≥0∞}
    (hc : Measurable (fun z : X × X => c z.1 z.2)) :
    ∫⁻ z : X × X, c z.1 z.2 ∂gluePlan η π₁ π₂ =
      ∫⁻ q : X × (X × X), c q.2.1 q.2.2 ∂glueTriple η π₁ π₂ := by
  have hpair : Measurable (fun q : X × (X × X) => (q.2.1, q.2.2)) :=
    (measurable_fst.comp measurable_snd).prodMk (measurable_snd.comp measurable_snd)
  rw [gluePlan]
  exact lintegral_map hc hpair

/-! ### Cost inequalities from gluing -/

/-- Gluing a subadditive cost: the `lintegral` cost of the glued plan is at
most the sum of the two input-plan costs. -/
theorem gluePlan_lintegral_le_of_triangle
    (hπ₁s : π₁.snd = η) (hπ₂f : π₂.fst = η)
    {c : X → X → ℝ≥0∞} (hc : Measurable (fun z : X × X => c z.1 z.2))
    (htri : ∀ x y z, c x z ≤ c x y + c y z) :
    ∫⁻ z : X × X, c z.1 z.2 ∂gluePlan η π₁ π₂ ≤
      ∫⁻ z : X × X, c z.1 z.2 ∂π₁ + ∫⁻ z : X × X, c z.1 z.2 ∂π₂ := by
  have hxy : Measurable (fun q : X × (X × X) => c q.2.1 q.1) :=
    hc.comp ((measurable_fst.comp measurable_snd).prodMk measurable_fst)
  have hyz : Measurable (fun q : X × (X × X) => c q.1 q.2.2) :=
    hc.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
  rw [lintegral_gluePlan hc]
  calc
    ∫⁻ q : X × (X × X), c q.2.1 q.2.2 ∂glueTriple η π₁ π₂
      ≤ ∫⁻ q : X × (X × X), (c q.2.1 q.1 + c q.1 q.2.2)
          ∂glueTriple η π₁ π₂ := by
          apply lintegral_mono
          intro q
          exact htri q.2.1 q.1 q.2.2
    _ = ∫⁻ q : X × (X × X), c q.2.1 q.1 ∂glueTriple η π₁ π₂ +
        ∫⁻ q : X × (X × X), c q.1 q.2.2 ∂glueTriple η π₁ π₂ := by
          rw [lintegral_add_left hxy]
    _ = ∫⁻ z : X × X, c z.1 z.2 ∂π₁ + ∫⁻ z : X × X, c z.1 z.2 ∂π₂ := by
          rw [lintegral_glueTriple_xy (η := η) (π₁ := π₁) (π₂ := π₂) hπ₁s hc,
            lintegral_glueTriple_yz (η := η) (π₁ := π₁) (π₂ := π₂) hπ₂f hc]

/-- Minkowski gluing for a cost with the triangle inequality at the level of
the underlying `ℝ≥0∞` function `f`: the `L^p` cost of the glued plan is at
most the sum of the two `L^p` costs (rooted at `1/p`). -/
theorem gluePlan_lintegral_Lp_le
    (hπ₁s : π₁.snd = η) (hπ₂f : π₂.fst = η)
    {f : X → X → ℝ≥0∞} (hf : Measurable (fun z : X × X => f z.1 z.2))
    {p : ℝ} (hp : 1 ≤ p) (htri : ∀ x y z, f x z ≤ f x y + f y z) :
    (∫⁻ z : X × X, f z.1 z.2 ^ p ∂gluePlan η π₁ π₂) ^ (1 / p) ≤
      (∫⁻ z : X × X, f z.1 z.2 ^ p ∂π₁) ^ (1 / p) +
        (∫⁻ z : X × X, f z.1 z.2 ^ p ∂π₂) ^ (1 / p) := by
  have hp0 : 0 ≤ p := by linarith
  have hpn : 0 ≤ 1 / p := one_div_nonneg.mpr hp0
  have hfpow : Measurable (fun z : X × X => f z.1 z.2 ^ p) :=
    ENNReal.continuous_rpow_const.measurable.comp hf
  have hA : Measurable (fun q : X × (X × X) => f q.2.1 q.1) :=
    hf.comp ((measurable_fst.comp measurable_snd).prodMk measurable_fst)
  have hB : Measurable (fun q : X × (X × X) => f q.1 q.2.2) :=
    hf.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
  have hC : Measurable (fun q : X × (X × X) => f q.2.1 q.2.2) :=
    hf.comp ((measurable_fst.comp measurable_snd).prodMk
      (measurable_snd.comp measurable_snd))
  have hpoint : ∀ q : X × (X × X), f q.2.1 q.2.2 ^ p ≤
      (f q.2.1 q.1 + f q.1 q.2.2) ^ p := by
    intro q
    exact ENNReal.rpow_le_rpow (htri q.2.1 q.1 q.2.2) hp0
  calc
    (∫⁻ z : X × X, f z.1 z.2 ^ p ∂gluePlan η π₁ π₂) ^ (1 / p)
      = (∫⁻ q : X × (X × X), f q.2.1 q.2.2 ^ p
          ∂glueTriple η π₁ π₂) ^ (1 / p) := by
          rw [lintegral_gluePlan (η := η) (π₁ := π₁) (π₂ := π₂)
            (c := fun x y => f x y ^ p) hfpow]
    _ ≤ (∫⁻ q : X × (X × X), (f q.2.1 q.1 + f q.1 q.2.2) ^ p
          ∂glueTriple η π₁ π₂) ^ (1 / p) := by
          exact ENNReal.rpow_le_rpow (lintegral_mono hpoint) hpn
    _ ≤ (∫⁻ q : X × (X × X), f q.2.1 q.1 ^ p
          ∂glueTriple η π₁ π₂) ^ (1 / p) +
        (∫⁻ q : X × (X × X), f q.1 q.2.2 ^ p
          ∂glueTriple η π₁ π₂) ^ (1 / p) := by
          exact ENNReal.lintegral_Lp_add_le hA.aemeasurable hB.aemeasurable hp
    _ = (∫⁻ z : X × X, f z.1 z.2 ^ p ∂π₁) ^ (1 / p) +
        (∫⁻ z : X × X, f z.1 z.2 ^ p ∂π₂) ^ (1 / p) := by
          rw [lintegral_glueTriple_xy (η := η) (π₁ := π₁) (π₂ := π₂)
              (c := fun x y => f x y ^ p) hπ₁s hfpow,
            lintegral_glueTriple_yz (η := η) (π₁ := π₁) (π₂ := π₂)
              (c := fun x y => f x y ^ p) hπ₂f hfpow]

end
end SharpTorus
