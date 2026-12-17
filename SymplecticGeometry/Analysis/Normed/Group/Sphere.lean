/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Normed.Group.Basic

/-!
# Sets disjoint from a sphere around zero

A set misses the sphere of radius `r` around `0` in a seminormed group exactly when none of its
points has norm `r`. This turns a condition on norms, such as a spectrum avoiding the unit
circle, into the disjointness hypothesis that the Riesz-idempotent API takes.

## Main results

* `disjoint_sphere_zero_left_iff`: `Disjoint (sphere 0 r) s ↔ ∀ z ∈ s, ‖z‖ ≠ r`.
-/

public section

open Metric Set

/-- A set `s` is disjoint from the sphere of radius `r` around `0` if and only if no point of `s`
has norm `r`. -/
theorem disjoint_sphere_zero_left_iff {E : Type*} [SeminormedAddGroup E] {r : ℝ} {s : Set E} :
    Disjoint (sphere (0 : E) r) s ↔ ∀ z ∈ s, ‖z‖ ≠ r := by
  simp only [disjoint_right, mem_sphere_zero_iff_norm, ne_eq]

end
