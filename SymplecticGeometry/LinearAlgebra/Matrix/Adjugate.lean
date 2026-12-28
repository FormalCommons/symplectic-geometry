/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# The adjugate of a unipotent upper triangular `2 × 2` matrix

The matrix `!![1, a; 0, 1]` acts on homogeneous coordinates as the translation `u ↦ a + u`, and
its adjugate as the inverse translation. This file computes the action of the adjugate on a
vector: it sends `v` to `![v 0 - a * v 1, v 1]` (`Matrix.adjugate_affine_mulVec`), a consequence
of Mathlib's `Matrix.adjugate_fin_two_of`.
-/

public section

namespace Matrix

variable {R : Type*} [CommRing R]

/-- The adjugate of the matrix `!![1, a; 0, 1]` of the affine coordinate `u ↦ a + u` sends `v` to
`![v 0 - a * v 1, v 1]`. -/
theorem adjugate_affine_mulVec (a : R) (v : Fin 2 → R) :
    (!![1, a; 0, 1] : Matrix (Fin 2) (Fin 2) R).adjugate *ᵥ v = ![v 0 - a * v 1, v 1] := by
  ext k
  fin_cases k <;> simp [adjugate_fin_two_of, mulVec, dotProduct, Fin.sum_univ_two, sub_eq_add_neg]

end Matrix

end
