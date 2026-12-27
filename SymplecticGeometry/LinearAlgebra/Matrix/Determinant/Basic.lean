/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Rows of a `2 × 2` matrix with nonzero determinant

A matrix with a zero row has determinant zero (`Matrix.det_eq_zero_of_row_eq_zero`). For the
`2 × 2` matrix `Matrix.of ![u, v]` with rows `u` and `v`, this file states the contrapositive:
if its determinant is nonzero, both rows are nonzero (`Matrix.left_ne_zero_of_det_ne_zero`,
`Matrix.right_ne_zero_of_det_ne_zero`).
-/

public section

namespace Matrix

variable {R : Type*} [CommRing R] {u v : Fin 2 → R}

/-- If the matrix with rows `u` and `v` has nonzero determinant, its first row `u` is nonzero. -/
theorem left_ne_zero_of_det_ne_zero (h : (of ![u, v]).det ≠ 0) : u ≠ 0 :=
  fun hu ↦ h (det_eq_zero_of_row_eq_zero 0 fun j ↦ by simp [hu])

/-- If the matrix with rows `u` and `v` has nonzero determinant, its second row `v` is
nonzero. -/
theorem right_ne_zero_of_det_ne_zero (h : (of ![u, v]).det ≠ 0) : v ≠ 0 :=
  fun hv ↦ h (det_eq_zero_of_row_eq_zero 1 fun j ↦ by simp [hv])

end Matrix

end
