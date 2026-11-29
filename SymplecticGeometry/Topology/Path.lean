/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Topology.Path

/-!
# Paths obtained from maps on the real line

Mathlib's `Path.ofLine` turns a map `f : ℝ → X`, continuous on `[0, 1]`, with `f 0 = x` and
`f 1 = y`, into a path from `x` to `y` by restricting `f` to the unit interval. This file gives
the value of that path at a point of the unit interval.

## Main results

* `Path.ofLine_apply`: the path `Path.ofLine hf h₀ h₁` takes the value `f t` at `t`.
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

end Path

end
