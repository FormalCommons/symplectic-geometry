/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.ContinuousAlternatingMap
public import TauCeti.Geometry.Manifold.DifferentialForm.PointwiseRegularity
import TauCeti.Data.Fin.VecNotation

/-!
# Rough differential forms

Facts about Tau Ceti's rough forms `TauCeti.RoughForm` that Tau Ceti does not state.

A rough `k`-form `φ` on `M` with values in `F` is a section of the bundle of continuous
alternating maps on the tangent spaces. If that section is differentiable at `x`, then
evaluating `φ` on `k` vector fields that are differentiable at `x` gives an `F`-valued function
differentiable at `x` (Tau Ceti's `TauCeti.RoughForm.IsMDifferentiableAt.apply_vectorField`). This
file states the case of a two-form on two vector fields.

Taking the `0`-form of a function commutes with addition and subtraction
(`TauCeti.RoughForm.ofFunction_add`, `TauCeti.RoughForm.ofFunction_sub`), as Tau Ceti's
`TauCeti.RoughForm.ofFunction_smul` and `TauCeti.RoughForm.ofFunction_neg` say for scalar
multiplication and negation.

On a manifold modelled on a zero-dimensional space, every form of positive degree is zero
(`TauCeti.RoughForm.eq_zero_of_subsingleton`), since an alternating map of positive degree
vanishes on the zero vector space.

## Main results

* `TauCeti.RoughForm.mdifferentiableAt_apply_two`: a rough two-form differentiable at `x`,
  evaluated on two vector fields differentiable at `x`, is differentiable at `x`, as the function
  `y ↦ φ y ![A y, B y]`.
* `TauCeti.RoughForm.ofFunction_add`, `TauCeti.RoughForm.ofFunction_sub`: the `0`-form of
  `f + g` and `f - g`.
* `TauCeti.RoughForm.eq_zero_of_subsingleton`: a form of positive degree on a manifold modelled
  on a zero-dimensional space is zero.
-/

public section

open Bundle
open scoped Manifold

namespace TauCeti.RoughForm

section OfFunction

variable {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]

/-- The `0`-form of a sum of functions is the sum of their `0`-forms. -/
theorem ofFunction_add [ContinuousAdd F] (f g : M → F) :
    ofFunction I (f + g) = ofFunction I f + ofFunction I g :=
  funext fun x ↦ ContinuousAlternatingMap.ext fun v ↦ by simp

variable [IsTopologicalAddGroup F]

/-- The `0`-form of a difference of functions is the difference of their `0`-forms. -/
theorem ofFunction_sub (f g : M → F) :
    ofFunction I (f - g) = ofFunction I f - ofFunction I g :=
  funext fun x ↦ ContinuousAlternatingMap.ext fun v ↦ by simp

end OfFunction

section Subsingleton

variable {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [AddCommGroup F] [Module ℝ F] [TopologicalSpace F] {k : ℕ}

/-- On a manifold modelled on a zero-dimensional space, every form of positive degree is zero. -/
theorem eq_zero_of_subsingleton [Subsingleton E] (σ : RoughForm I M F (k + 1)) : σ = 0 := by
  funext x
  ext v
  exact (σ x).map_coord_zero 0 (Subsingleton.elim (α := E) _ 0)

instance [Subsingleton E] : Subsingleton (RoughForm I M F (k + 1)) :=
  ⟨fun σ τ ↦ (eq_zero_of_subsingleton σ).trans (eq_zero_of_subsingleton τ).symm⟩

end Subsingleton

section VectorField

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ}

/-- If a rough two-form `φ` is differentiable at `x`, as a section of the bundle of alternating
maps, then its values `y ↦ φ y ![A y, B y]` on two vector fields `A` and `B` differentiable at
`x` form a function differentiable at `x`. -/
theorem mdifferentiableAt_apply_two {φ : RoughForm I M F 2}
    {A B : (y : M) → TangentSpace I y} {x : M}
    (hφ : φ.IsMDifferentiableAt x)
    (hA : MDifferentiableAt I I.tangent (fun y ↦ (A y : TangentBundle I M)) x)
    (hB : MDifferentiableAt I I.tangent (fun y ↦ (B y : TangentBundle I M)) x) :
    MDifferentiableAt I 𝓘(ℝ, F) (fun y ↦ φ y ![A y, B y]) x := by
  simpa [Matrix.vec2_apply_apply] using hφ.apply_vectorField (V := ![A, B])
    (fun k ↦ by fin_cases k; exacts [hA, hB])

end VectorField

end TauCeti.RoughForm

end
