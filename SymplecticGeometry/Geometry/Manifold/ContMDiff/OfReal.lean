/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Geometry.Manifold.ContMDiff.Defs
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import SymplecticGeometry.Analysis.Calculus.ContDiff.OfReal

/-!
# Smoothness of the coercion to `K` of a real function on a manifold

For an `RCLike` field `K`, such as `ℝ` or `ℂ`, and a real function `f` on a manifold `M` over
`ℝ`, the function `fun y ↦ (f y : K)` is `C^n` for the models `I` and `𝓘(ℝ, K)` wherever `f` is
`C^n` for `I` and `𝓘(ℝ)`, since the coercion `ℝ → K` is `C^n` (`RCLike.contDiff_ofReal`).

These are the manifold counterparts of `ContDiff.ofReal` and its variants, for use with dot
notation. They are not tagged `@[fun_prop]`: Mathlib does not register `ContMDiff` as a
property that `fun_prop` handles.

## Main results

* `ContMDiff.ofReal`, `ContMDiffAt.ofReal`, `ContMDiffOn.ofReal`, `ContMDiffWithinAt.ofReal`:
  the coercion to `K` of a `C^n` real function on a manifold is `C^n`.
-/

public section

open scoped Manifold

variable {K : Type*} [RCLike K] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {n : WithTop ℕ∞} {f : M → ℝ} {s : Set M} {x : M}

/-- The coercion to `K` of a real function on a manifold that is `C^n` within `s` at `x` is
`C^n` within `s` at `x`. -/
theorem ContMDiffWithinAt.ofReal (hf : ContMDiffWithinAt I 𝓘(ℝ) n f s x) :
    ContMDiffWithinAt I 𝓘(ℝ, K) n (fun y ↦ (f y : K)) s x :=
  RCLike.contDiff_ofReal.comp_contMDiffWithinAt hf

/-- The coercion to `K` of a real function on a manifold that is `C^n` at `x` is `C^n`
at `x`. -/
theorem ContMDiffAt.ofReal (hf : ContMDiffAt I 𝓘(ℝ) n f x) :
    ContMDiffAt I 𝓘(ℝ, K) n (fun y ↦ (f y : K)) x :=
  RCLike.contDiff_ofReal.comp_contMDiffAt hf

/-- The coercion to `K` of a real function on a manifold that is `C^n` on `s` is `C^n`
on `s`. -/
theorem ContMDiffOn.ofReal (hf : ContMDiffOn I 𝓘(ℝ) n f s) :
    ContMDiffOn I 𝓘(ℝ, K) n (fun y ↦ (f y : K)) s :=
  fun y hy ↦ (hf y hy).ofReal

/-- The coercion to `K` of a `C^n` real function on a manifold is `C^n`. -/
theorem ContMDiff.ofReal (hf : ContMDiff I 𝓘(ℝ) n f) :
    ContMDiff I 𝓘(ℝ, K) n (fun y ↦ (f y : K)) :=
  RCLike.contDiff_ofReal.comp_contMDiff hf

end
