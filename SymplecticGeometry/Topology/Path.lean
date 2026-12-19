/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Topology.Path
public import Mathlib.Topology.Subpath

/-!
# Paths and maps on the real line

Mathlib's `Path.ofLine` turns a map `f : ℝ → X`, continuous on `[0, 1]`, with `f 0 = x` and
`f 1 = y`, into a path from `x` to `y` by restricting `f` to the unit interval; Tau Ceti's
`Path.ofLine_apply` gives its value at a point of the unit interval. This file shows that a map
`γ : ℝ → X` agreeing on the unit interval with a path from `x` has `γ 0 = x`. It also shows that
the image of a subpath under a continuous map is the subpath of the image.

## Main results

* `Path.apply_zero_eq_source_of_forall_apply_eq`: a map that agrees on the unit interval with a
  path from `x` takes the value `x` at `0`.
* `Path.map_subpath`: the image of a subpath is the subpath of the image.
-/

public section

open scoped unitInterval

namespace Path

variable {X : Type*} [TopologicalSpace X] {x y : X}

/-- A map `γ : ℝ → X` that agrees on the unit interval with a path from `x` takes the value `x`
at `0`. -/
theorem apply_zero_eq_source_of_forall_apply_eq {p : Path x y} {γ : ℝ → X}
    (hp : ∀ t : I, p t = γ t) : γ 0 = x := by
  simpa using (hp 0).symm

/-- The image under a continuous map of the subpath of `γ` between two times is the subpath of the
image of `γ` between the same times. -/
@[simp]
theorem map_subpath {Y : Type*} [TopologicalSpace Y] {f : X → Y} (hf : Continuous f)
    (γ : Path x y) (s t : I) : (γ.subpath s t).map hf = (γ.map hf).subpath s t :=
  (rfl)

end Path

end
