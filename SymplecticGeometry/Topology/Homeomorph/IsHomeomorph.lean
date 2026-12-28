/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Topology.Homeomorph.Defs

/-!
# The homeomorphism bundled from a homeomorphism

For `e : X ≃ₜ Y`, Mathlib's `IsHomeomorph.homeomorph` applied to `e` and `e.isHomeomorph` builds
a homeomorphism whose inverse is `Function.surjInv`, not `e.symm`, so it is equal to `e` only
by extensionality and not by definition. `Homeomorph.isHomeomorph_homeomorph` records that
equality, so that it can be rewritten with.

It is stated with `e.toContinuousMap`, the form in which the function appears where a lemma
about a continuous map with `IsHomeomorph` is applied to a homeomorphism. It is not a `simp`
lemma, since `simp` first rewrites `⇑e.toContinuousMap` to `⇑e`.
-/

public section

namespace Homeomorph

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- The homeomorphism that `IsHomeomorph.homeomorph` bundles from a homeomorphism `e` is `e`. -/
theorem isHomeomorph_homeomorph (e : X ≃ₜ Y) :
    e.isHomeomorph.homeomorph e.toContinuousMap = e := by
  ext
  simp

end Homeomorph

end
