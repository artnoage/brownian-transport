module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.Pi
public import Torus.LineCoupling
public import Torus.Compat

@[expose] public section

namespace SharpTorus

open OMA.S_arxiv_2307_10325
open MeasureTheory

open scoped Interval ENNReal NNReal

noncomputable section

variable {α : Type*} [MeasurableSpace α]

/-- Push a one-coordinate coupling along an independent parameter. -/
def liftLineCoupling (π : Measure (ℝ × ℝ)) (ρ : Measure α) :
    Measure ((ℝ × α) × (ℝ × α)) :=
  Measure.map (fun z : (ℝ × ℝ) × α => ((z.1.1, z.2), (z.1.2, z.2)))
    (π.prod ρ)

lemma measurable_liftMap :
    Measurable (fun z : (ℝ × ℝ) × α => ((z.1.1, z.2), (z.1.2, z.2))) := by
  have h1 : Measurable (fun z : (ℝ × ℝ) × α => ((z.1.1 : ℝ), (z.2 : α))) :=
    (measurable_fst.comp measurable_fst).prodMk measurable_snd
  have h2 : Measurable (fun z : (ℝ × ℝ) × α => ((z.1.2 : ℝ), (z.2 : α))) :=
    (measurable_snd.comp measurable_fst).prodMk measurable_snd
  exact h1.prodMk h2

lemma liftLineCoupling_fst (π : Measure (ℝ × ℝ)) (ρ : Measure α)
    [SFinite π] [SFinite ρ] :
    Measure.map Prod.fst (liftLineCoupling π ρ) =
      (Measure.map Prod.fst π).prod ρ := by
  unfold liftLineCoupling
  rw [Measure.map_map measurable_fst measurable_liftMap]
  have hcomp :
      (Prod.fst ∘ fun z : (ℝ × ℝ) × α =>
        ((z.1.1, z.2), (z.1.2, z.2))) =
        Prod.map (Prod.fst : ℝ × ℝ → ℝ) (id : α → α) := by
    funext z
    rfl
  rw [hcomp, ← Measure.map_prod_map π ρ measurable_fst measurable_id]
  simp

lemma liftLineCoupling_snd (π : Measure (ℝ × ℝ)) (ρ : Measure α)
    [SFinite π] [SFinite ρ] :
    Measure.map Prod.snd (liftLineCoupling π ρ) =
      (Measure.map Prod.snd π).prod ρ := by
  unfold liftLineCoupling
  rw [Measure.map_map measurable_snd measurable_liftMap]
  have hcomp :
      (Prod.snd ∘ fun z : (ℝ × ℝ) × α =>
        ((z.1.1, z.2), (z.1.2, z.2))) =
        Prod.map (Prod.snd : ℝ × ℝ → ℝ) (id : α → α) := by
    funext z
    rfl
  rw [hcomp, ← Measure.map_prod_map π ρ measurable_snd measurable_id]
  simp

/-- Cost of the lifted coupling factors by the total mass of the parameter
measure (Fubini). -/
lemma liftLineCoupling_cost (π : Measure (ℝ × ℝ)) (ρ : Measure α)
    [SFinite π] [SFinite ρ] {p : ℝ} (hp : 0 ≤ p) :
    ∫ z : (ℝ × α) × (ℝ × α), |z.1.1 - z.2.1| ^ p
        ∂(liftLineCoupling π ρ) =
      (∫ q : ℝ × ℝ, |q.1 - q.2| ^ p ∂π) * (ρ Set.univ).toReal := by
  unfold liftLineCoupling
  have hreal : Measurable (fun y : ℝ => |y| ^ p) :=
    ((Real.continuous_rpow_const hp).comp continuous_abs).measurable
  have hdiff : Measurable (fun z : (ℝ × α) × (ℝ × α) =>
      z.1.1 - z.2.1) :=
    (measurable_fst.comp measurable_fst).sub
      (measurable_fst.comp measurable_snd)
  have hmeas : Measurable (fun z : (ℝ × α) × (ℝ × α) =>
      |z.1.1 - z.2.1| ^ p) :=
    hreal.comp hdiff
  have hint := integral_map (μ := π.prod ρ)
    (φ := fun z : (ℝ × ℝ) × α => ((z.1.1, z.2), (z.1.2, z.2)))
    measurable_liftMap.aemeasurable hmeas.aestronglyMeasurable
  rw [hint]
  have hfun :
      (fun z : (ℝ × ℝ) × α =>
        |(((fun z : (ℝ × ℝ) × α =>
            ((z.1.1, z.2), (z.1.2, z.2))) z).1.1) -
          (((fun z : (ℝ × ℝ) × α =>
            ((z.1.1, z.2), (z.1.2, z.2))) z).2.1)| ^ p) =
        (fun z : (ℝ × ℝ) × α => |z.1.1 - z.1.2| ^ p) := rfl
  rw [hfun]
  have hFubini := integral_fun_fst (μ := π) (ν := ρ)
    (f := fun q : ℝ × ℝ => |q.1 - q.2| ^ p)
  rw [hFubini]
  simp [measureReal_def, smul_eq_mul, mul_comm]

/-- The product map from coordinate pairs to a pair of `Vec d` vectors. -/
def productSplit (d : ℕ) (x : Fin d → ℝ × ℝ) : Vec d × Vec d :=
  (fun j => (x j).1, fun j => (x j).2)

lemma measurable_productSplit (d : ℕ) : Measurable (productSplit d) := by
  unfold productSplit
  have hfst : Measurable (fun x : Fin d → ℝ × ℝ =>
      fun j : Fin d => (x j).1) :=
    measurable_pi_iff.mpr fun j => measurable_fst.comp (measurable_pi_apply j)
  have hsnd : Measurable (fun x : Fin d → ℝ × ℝ =>
      fun j : Fin d => (x j).2) :=
    measurable_pi_iff.mpr fun j => measurable_snd.comp (measurable_pi_apply j)
  exact hfst.prodMk hsnd

/-- Product of finitely many one-coordinate couplings, as a coupling on
`Vec d`. -/
def productCoupling {d : ℕ} (π : Fin d → Measure (ℝ × ℝ)) :
    Measure (Vec d × Vec d) :=
  Measure.map (productSplit d) (Measure.pi π)

lemma productCoupling_fst {d : ℕ} {π : Fin d → Measure (ℝ × ℝ)}
    [∀ j, IsFiniteMeasure (π j)] :
    Measure.map Prod.fst (productCoupling π) =
      Measure.pi (fun j => Measure.map Prod.fst (π j)) := by
  unfold productCoupling
  rw [Measure.map_map measurable_fst (measurable_productSplit d)]
  have hcomp : (Prod.fst ∘ productSplit d) =
      (fun x : Fin d → ℝ × ℝ => fun j : Fin d => (x j).1) := by
    funext x
    rfl
  rw [hcomp]
  exact Measure.pi_map_pi (μ := π)
    (f := fun _ : Fin d => (Prod.fst : ℝ × ℝ → ℝ))
    (fun _ => measurable_fst.aemeasurable)

lemma productCoupling_snd {d : ℕ} {π : Fin d → Measure (ℝ × ℝ)}
    [∀ j, IsFiniteMeasure (π j)] :
    Measure.map Prod.snd (productCoupling π) =
      Measure.pi (fun j => Measure.map Prod.snd (π j)) := by
  unfold productCoupling
  rw [Measure.map_map measurable_snd (measurable_productSplit d)]
  have hcomp : (Prod.snd ∘ productSplit d) =
      (fun x : Fin d → ℝ × ℝ => fun j : Fin d => (x j).2) := by
    funext x
    rfl
  rw [hcomp]
  exact Measure.pi_map_pi (μ := π)
    (f := fun _ : Fin d => (Prod.snd : ℝ × ℝ → ℝ))
    (fun _ => measurable_snd.aemeasurable)

end

end SharpTorus
