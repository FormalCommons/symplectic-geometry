/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Geometry.Convex.ConvexSpace.Defs

/-!
# Mapping the standard simplex along an equivalence and back

Supplements to Mathlib's `Convexity.StdSimplex.map`: mapping a point of the standard simplex along
an equivalence `e` and then along `e.symm`, or in the other order, gives the point back. As
`simp` lemmas they let `simp` cancel such round trips, which `Convexity.StdSimplex.map_map` (not a
`simp` lemma) and `Convexity.StdSimplex.map_id` do not do by themselves.

## Main results

* `Convexity.StdSimplex.map_symm_map`, `Convexity.StdSimplex.map_map_symm`: the maps along an
  equivalence and its inverse cancel.
-/

public section

namespace Convexity.StdSimplex

variable {R : Type*} [PartialOrder R] [Semiring R] [IsStrictOrderedRing R] {X Y : Type*}

/-- Mapping a point of the standard simplex along an equivalence `e` and then along `e.symm`
gives the point back. -/
@[simp]
theorem map_symm_map (e : X ≃ Y) (x : StdSimplex R X) : (x.map e).map e.symm = x := by
  rw [← map_comp, Equiv.symm_comp_self, map_id]

/-- Mapping a point of the standard simplex along `e.symm` and then along the equivalence `e`
gives the point back. -/
@[simp]
theorem map_map_symm (e : X ≃ Y) (y : StdSimplex R Y) : (y.map e.symm).map e = y := by
  rw [← map_comp, Equiv.self_comp_symm, map_id]

end Convexity.StdSimplex

end
