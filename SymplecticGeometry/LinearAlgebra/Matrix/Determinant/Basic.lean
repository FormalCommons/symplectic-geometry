/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Rows of a square matrix with nonzero determinant

A matrix with a zero row has determinant zero (`Matrix.det_eq_zero_of_row_eq_zero`). This file
states the contrapositive: every row of a square matrix with nonzero determinant is nonzero
(`Matrix.row_ne_zero_of_det_ne_zero`). For the `2 × 2` matrix `Matrix.of ![u, v]` with rows `u`
and `v` it gives both `u ≠ 0` and `v ≠ 0` (`Matrix.left_ne_zero_of_det_ne_zero`,
`Matrix.right_ne_zero_of_det_ne_zero`), which `simp` does not reach from the general statement.
Swapping the two rows of such a matrix negates its determinant (`Matrix.det_of_swap`). Any vector
`w` of the plane is a combination of `u` and `v` with coefficients given by such determinants
(`Matrix.det_of_smul_eq_add`, Cramer's rule).
-/

public section

namespace Matrix

variable {R : Type*} [CommRing R]

/-- Every row of a square matrix with nonzero determinant is nonzero. -/
theorem row_ne_zero_of_det_ne_zero {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n R}
    (h : A.det ≠ 0) (i : n) : A i ≠ 0 :=
  fun hi ↦ h (det_eq_zero_of_row_eq_zero i fun j ↦ by simp [hi])

variable {u v : Fin 2 → R}

/-- If the matrix with rows `u` and `v` has nonzero determinant, its first row `u` is nonzero. -/
theorem left_ne_zero_of_det_ne_zero (h : (of ![u, v]).det ≠ 0) : u ≠ 0 :=
  row_ne_zero_of_det_ne_zero h 0

/-- If the matrix with rows `u` and `v` has nonzero determinant, its second row `v` is
nonzero. -/
theorem right_ne_zero_of_det_ne_zero (h : (of ![u, v]).det ≠ 0) : v ≠ 0 :=
  row_ne_zero_of_det_ne_zero h 1

/-- Swapping the two rows `u` and `v` of a `2 × 2` matrix negates its determinant. -/
theorem det_of_swap : (of ![u, v]).det = -(of ![v, u]).det := by
  simp only [det_fin_two, of_apply, cons_val_zero, cons_val_one]
  ring

/-- **Cramer's rule in the plane**: for vectors `u`, `v` and `w` of the plane,
`det (u, v) • w = det (w, v) • u + det (u, w) • v`, where `det (u, v)` is the determinant of the
matrix with rows `u` and `v`. -/
theorem det_of_smul_eq_add (w : Fin 2 → R) :
    (of ![u, v]).det • w = (of ![w, v]).det • u + (of ![u, w]).det • v := by
  ext i
  fin_cases i <;> simp [det_fin_two] <;> ring

end Matrix

end
