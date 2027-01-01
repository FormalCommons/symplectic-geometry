/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Geometry.Manifold.MFDeriv.Defs
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import SymplecticGeometry.Analysis.Calculus.FDeriv.OfReal

/-!
# Differentiability of the coercion to `K` of a real function on a manifold

For an `RCLike` field `K`, such as `ℝ` or `ℂ`, and a real function `f` on a manifold `M` over
`ℝ`, the function `fun y ↦ (f y : K)` is differentiable for the models `I` and `𝓘(ℝ, K)`
wherever `f` is differentiable for `I` and `𝓘(ℝ)`, since the coercion `ℝ → K` is real
differentiable (`RCLike.differentiable_ofReal`).

These are the manifold counterparts of `Differentiable.ofReal` and its variants, and the
differentiability counterparts of `ContMDiff.ofReal` and its variants, for use with dot
notation. They are not tagged `@[fun_prop]`: Mathlib registers `MDifferentiable` and
`MDifferentiableAt` with `fun_prop` only in
`Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita`, which this file does
not import.

## Main results

* `MDifferentiable.ofReal`, `MDifferentiableAt.ofReal`, `MDifferentiableOn.ofReal`,
  `MDifferentiableWithinAt.ofReal`: the coercion to `K` of a differentiable real function on a
  manifold is differentiable.
-/

public section

open scoped Manifold

variable {K : Type*} [RCLike K] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {f : M → ℝ} {s : Set M} {x : M}

/-- The coercion to `K` of a real function on a manifold that is differentiable within `s` at
`x` is differentiable within `s` at `x`. -/
theorem MDifferentiableWithinAt.ofReal (hf : MDifferentiableWithinAt I 𝓘(ℝ) f s x) :
    MDifferentiableWithinAt I 𝓘(ℝ, K) (fun y ↦ (f y : K)) s x :=
  RCLike.differentiable_ofReal.comp_mdifferentiableWithinAt hf

/-- The coercion to `K` of a real function on a manifold that is differentiable at `x` is
differentiable at `x`. -/
theorem MDifferentiableAt.ofReal (hf : MDifferentiableAt I 𝓘(ℝ) f x) :
    MDifferentiableAt I 𝓘(ℝ, K) (fun y ↦ (f y : K)) x :=
  RCLike.differentiable_ofReal.comp_mdifferentiableAt hf

/-- The coercion to `K` of a real function on a manifold that is differentiable on `s` is
differentiable on `s`. -/
theorem MDifferentiableOn.ofReal (hf : MDifferentiableOn I 𝓘(ℝ) f s) :
    MDifferentiableOn I 𝓘(ℝ, K) (fun y ↦ (f y : K)) s :=
  fun y hy ↦ (hf y hy).ofReal

/-- The coercion to `K` of a differentiable real function on a manifold is differentiable. -/
theorem MDifferentiable.ofReal (hf : MDifferentiable I 𝓘(ℝ) f) :
    MDifferentiable I 𝓘(ℝ, K) (fun y ↦ (f y : K)) :=
  RCLike.differentiable_ofReal.comp_mdifferentiable hf

end
