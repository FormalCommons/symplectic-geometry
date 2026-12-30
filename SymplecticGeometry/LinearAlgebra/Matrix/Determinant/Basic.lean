/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.Tactic.LinearCombination
import TauCeti.LinearAlgebra.Matrix.Determinant.FinTwo

/-!
# Rows of a square matrix with nonzero determinant

A matrix with a zero row has determinant zero (`Matrix.det_eq_zero_of_row_eq_zero`). This file
states the contrapositive: every row of a square matrix with nonzero determinant is nonzero
(`Matrix.row_ne_zero_of_det_ne_zero`). For the `2 × 2` matrix `Matrix.of ![u, v]` with rows `u`
and `v` it gives both `u ≠ 0` and `v ≠ 0` (`Matrix.left_ne_zero_of_det_ne_zero`,
`Matrix.right_ne_zero_of_det_ne_zero`), which `simp` does not reach from the general statement.
Every nonzero `u` is the first row of such a matrix with nonzero determinant
(`Matrix.exists_det_ne_zero_of_ne_zero`).
Swapping the two rows of such a matrix negates its determinant (`Matrix.det_of_swap`), two equal
rows give determinant zero (`Matrix.det_of_self`), and
scaling its second row by `c` multiplies its determinant by `c` (`Matrix.det_of_smul_right`, the
case of Tau Ceti's `Matrix.det_of_smul_smul` that leaves the first row as it is).
Over a ring without zero divisors, a vector `w` that is dependent on each of two independent vectors
`u` and `v` is zero (`Matrix.eq_zero_of_det_ne_zero_of_det_eq_zero`). In the plane,
`det (w, u) • v = det (w, v) • u - det (u, v) • w` (`Matrix.det_of_smul_eq_det_of_smul_sub`), so
over a field a vector `w` dependent on `u` is `(det (k, w) / det (k, u)) • u` for every `k`
independent of `u` (`Matrix.eq_det_div_det_smul_of_det_eq_zero`), over a ring without zero
divisors a matrix that kills a nonzero `u` kills every `v` dependent on `u`
(`Matrix.mulVec_eq_zero_of_det_eq_zero`), and two vectors dependent on one nonzero `u` are
dependent (`Matrix.det_of_eq_zero_of_det_eq_zero`). Along a line `t ↦ a + t • k` the
determinant `det (b, a + t • k)` is affine in `t` (`Matrix.det_of_add_smul_right`). Over a ring
without zero divisors, a `2 × 2` matrix with nonzero determinant sends no vector `![c, 1]` to `0`
(`Matrix.mulVec_vecCons_one_ne_zero`, from Mathlib's `Matrix.eq_zero_of_mulVec_eq_zero`).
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

/-- A nonzero vector `u` of `R²` is the first row of a `2 × 2` matrix with nonzero determinant:
one of the coordinate vectors `![1, 0]` and `![0, 1]` serves as the second row. -/
theorem exists_det_ne_zero_of_ne_zero (hu : u ≠ 0) : ∃ w : Fin 2 → R, (of ![u, w]).det ≠ 0 := by
  by_cases h0 : u 0 = 0
  · have h1 : u 1 ≠ 0 := fun h1 ↦ hu (funext fun i ↦ by fin_cases i <;> simp [h0, h1])
    exact ⟨![1, 0], by simpa [det_fin_two, h0] using h1⟩
  · exact ⟨![0, 1], by simpa [det_fin_two] using h0⟩

/-- Swapping the two rows `u` and `v` of a `2 × 2` matrix negates its determinant. -/
theorem det_of_swap : (of ![u, v]).det = -(of ![v, u]).det := by
  simp only [det_fin_two, of_apply, cons_val_zero, cons_val_one]
  ring

/-- The `2 × 2` matrix with two equal rows `u` has determinant zero. -/
@[simp]
theorem det_of_self : (of ![u, u]).det = 0 := by
  simp [det_fin_two, mul_comm]

/-- Scaling the second row `v` of a `2 × 2` matrix by `c` multiplies its determinant by `c`. -/
theorem det_of_smul_right (c : R) : (of ![u, c • v]).det = c * (of ![u, v]).det := by
  simpa only [one_smul, one_mul] using det_of_smul_smul (1 : R) c u v

/-- Over a ring without zero divisors, if `u` and `v` are independent (the matrix with rows `u`
and `v` has nonzero determinant) and `w` is dependent on each of them, then `w = 0`. -/
theorem eq_zero_of_det_ne_zero_of_det_eq_zero [NoZeroDivisors R] {w : Fin 2 → R}
    (h : (of ![u, v]).det ≠ 0) (hu : (of ![u, w]).det = 0) (hv : (of ![v, w]).det = 0) :
    w = 0 := by
  simp only [det_fin_two, of_apply, cons_val_zero, cons_val_one] at h hu hv
  ext i
  fin_cases i
  · have : (u 0 * v 1 - u 1 * v 0) * w 0 = 0 := by linear_combination v 0 * hu - u 0 * hv
    exact (mul_eq_zero.1 this).resolve_left h
  · have : (u 0 * v 1 - u 1 * v 0) * w 1 = 0 := by linear_combination v 1 * hu - u 1 * hv
    exact (mul_eq_zero.1 this).resolve_left h

/-- **Cramer's rule in the plane**: for vectors `u`, `v` and `w` of `R²`,
`det (w, u) • v = det (w, v) • u - det (u, v) • w`, writing `det (a, b)` for the determinant
of the matrix with rows `a` and `b`. -/
theorem det_of_smul_eq_det_of_smul_sub (w : Fin 2 → R) :
    (of ![w, u]).det • v = (of ![w, v]).det • u - (of ![u, v]).det • w := by
  ext i
  fin_cases i <;> simp [det_fin_two] <;> ring

/-- Along a line, the determinant of a `2 × 2` matrix is affine in its second row:
`det (b, a + t • k) = det (b, a) + t * det (b, k)`. -/
theorem det_of_add_smul_right (b a k : Fin 2 → R) (t : R) :
    (of ![b, a + t • k]).det = (of ![b, a]).det + t * (of ![b, k]).det := by
  simp only [det_fin_two, of_apply, cons_val_zero, cons_val_one, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul]
  ring

/-- Over a field, if `k` and `u` are independent and `w` depends on `u`, then `w` is the multiple
`(det (k, w) / det (k, u)) • u` of `u`. -/
theorem eq_det_div_det_smul_of_det_eq_zero {F : Type*} [Field F] {k u w : Fin 2 → F}
    (hk : (of ![k, u]).det ≠ 0) (hw : (of ![u, w]).det = 0) :
    w = ((of ![k, w]).det / (of ![k, u]).det) • u := by
  have := det_of_smul_eq_det_of_smul_sub (u := u) (v := w) k
  rw [hw, zero_smul, sub_zero] at this
  rw [div_eq_inv_mul, mul_smul, ← this, inv_smul_smul₀ hk]

/-- Over a ring without zero divisors, if `u` is nonzero and `v` depends on `u`, a matrix `A`
that sends `u` to `0` sends `v` to `0`. -/
theorem mulVec_eq_zero_of_det_eq_zero [NoZeroDivisors R] {A : Matrix (Fin 2) (Fin 2) R}
    (huv : (of ![u, v]).det = 0) (hu0 : u ≠ 0) (hu : A *ᵥ u = 0) : A *ᵥ v = 0 := by
  -- Some vector `w` is independent of `u`.
  obtain ⟨w, huw⟩ := exists_det_ne_zero_of_ne_zero hu0
  have hwu : (of ![w, u]).det ≠ 0 := by rwa [det_of_swap, neg_ne_zero]
  have h := congrArg (A *ᵥ ·) (det_of_smul_eq_det_of_smul_sub (u := u) (v := v) w)
  simp only [huv, zero_smul, sub_zero, mulVec_smul, hu, smul_zero] at h
  exact (smul_eq_zero.1 h).resolve_left hwu

/-- Over a ring without zero divisors, two vectors `v` and `w` that are both dependent on a
nonzero vector `u` are dependent: the matrix with rows `v` and `w` has determinant zero. -/
theorem det_of_eq_zero_of_det_eq_zero [NoZeroDivisors R] {w : Fin 2 → R}
    (huv : (of ![u, v]).det = 0) (huw : (of ![u, w]).det = 0) (hu : u ≠ 0) :
    (of ![v, w]).det = 0 := by
  have h := det_of_smul_eq_det_of_smul_sub (u := v) (v := w) u
  rw [huv, huw, zero_smul, zero_smul, zero_sub, eq_comm, neg_eq_zero] at h
  exact (smul_eq_zero.1 h).resolve_right hu

/-- Over a ring without zero divisors, a `2 × 2` matrix `A` with nonzero determinant sends no
vector `![c, 1]` to `0`. -/
theorem mulVec_vecCons_one_ne_zero [NoZeroDivisors R] {A : Matrix (Fin 2) (Fin 2) R}
    (hA : A.det ≠ 0) (c : R) : A *ᵥ ![c, 1] ≠ 0 := by
  have : Nontrivial R := nontrivial_of_ne _ _ hA
  exact fun h ↦ one_ne_zero <| congrFun (eq_zero_of_mulVec_eq_zero hA h) 1

end Matrix

end
