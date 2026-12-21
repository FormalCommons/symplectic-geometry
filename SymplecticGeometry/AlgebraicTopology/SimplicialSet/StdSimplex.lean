/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.AlgebraicTopology.SimplicialSet.StdSimplex

/-!
# Standard simplices

Lemmas on the standard simplices `Δ[n]` that Mathlib and Tau Ceti do not state.

## Main results

* `SSet.stdSimplex.δ_app_apply`: the face map `δ j : Δ[a] ⟶ Δ[a + 1]` acts on the vertices of a
  simplex by `j.succAbove`. It is the counterpart for face maps of Tau Ceti's
  `SSet.stdSimplex.σ_app_apply`.
-/

public section

open Simplicial

universe w

namespace SSet.stdSimplex

/-- The face map `Δ[a] ⟶ Δ[a + 1]` that misses the vertex `j` sends each vertex `v` of a simplex to
`j.succAbove v`. -/
@[simp]
lemma δ_app_apply {a m : ℕ} (j : Fin (a + 2)) (x : (Δ[a] : SSet.{w}) _⦋m⦌) (i : Fin (m + 1)) :
    (stdSimplex.δ j).app _ x i = j.succAbove (x i) :=
  (rfl)

end SSet.stdSimplex

end
