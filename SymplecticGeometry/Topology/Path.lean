/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Topology.Path

/-!
# Paths and maps on the real line

Mathlib's `Path.ofLine` turns a map `f : ℝ → X`, continuous on `[0, 1]`, with `f 0 = x` and
`f 1 = y`, into a path from `x` to `y` by restricting `f` to the unit interval. This file gives
the value of that path at a point of the unit interval, and that a map `γ : ℝ → X` agreeing on the
unit interval with a path from `x` has `γ 0 = x`.

## Main results

* `Path.ofLine_apply`: the path `Path.ofLine hf h₀ h₁` takes the value `f t` at `t`.
* `Path.apply_zero_eq_source_of_forall_apply_eq`: a map that agrees on the unit interval with a
  path from `x` takes the value `x` at `0`.
-/

public section

open scoped unitInterval

namespace Path

variable {X : Type*} [TopologicalSpace X] {x y : X}

/-- The path obtained by restricting `f : ℝ → X` to the unit interval takes the value `f t` at
`t`. -/
@[simp]
theorem ofLine_apply {f : ℝ → X} (hf : ContinuousOn f I) (h₀ : f 0 = x) (h₁ : f 1 = y)
    (t : I) : ofLine hf h₀ h₁ t = f t :=
  (rfl)

/-- A map `γ : ℝ → X` that agrees on the unit interval with a path from `x` takes the value `x`
at `0`. -/
theorem apply_zero_eq_source_of_forall_apply_eq {p : Path x y} {γ : ℝ → X}
    (hp : ∀ t : I, p t = γ t) : γ 0 = x := by
  simpa using (hp 0).symm

end Path

end
