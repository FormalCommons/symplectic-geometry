/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases

/-!
# The adjugate of a matrix acting on vectors

The matrix `!![1, a; 0, 1]` acts on homogeneous coordinates as the translation `u ↦ a + u`, and
its adjugate as the inverse translation. This file computes the action of the adjugate on a
vector: it sends `v` to `![v 0 - a * v 1, v 1]` (`Matrix.adjugate_affine_mulVec`), a consequence
of Mathlib's `Matrix.adjugate_fin_two_of`. Multiplying a `2 × 2` matrix `A` on the right by
`!![1, a; 0, 1]` keeps its determinant (`Matrix.det_mul_fin_two_of_one_zero_one`), and gives the
matrix that sends `![u, 1]` to `A *ᵥ ![a + u, 1]` (`Matrix.mul_affine_mulVec_vecCons_one`).
Likewise `A * !![c, 0; 0, 1]` is `A` after the dilation `u ↦ c * u`: it sends `![u, 1]` to
`A *ᵥ ![c * u, 1]` (`Matrix.mul_dilation_mulVec_vecCons_one`), has determinant `c * A.det`
(`Matrix.det_mul_fin_two_of_zero_zero_one`), and its adjugate multiplies the second coordinate
of `adjugate A *ᵥ v` by `c` (`Matrix.adjugate_mul_dilation_mulVec`).

For any `2 × 2` matrix `A`, moving `A` from the first row of the matrix with rows `A *ᵥ u` and
`v` to its second row, as its adjugate, does not change the determinant
(`Matrix.det_of_mulVec_eq_det_of_adjugate_mulVec`). For invertible `A` this is
`Matrix.det_of_mulVec_mulVec` applied to `u` and `A⁻¹ *ᵥ v`.
In particular the matrix with rows `A *ᵥ ![u, 1]` and `v` has determinant
`(u - a) * b 1 - b 0`, where `b = adjugate (A * !![1, a; 0, 1]) *ᵥ v`
(`Matrix.det_of_mulVec_eq_sub_mul_adjugate_mul_mulVec`); at `u = a` it is `-b 0`
(`Matrix.det_of_mulVec_eq_neg_adjugate_mul_mulVec`),
so that determinant vanishes exactly when `b 0 = 0`
(`Matrix.adjugate_mul_affine_mulVec_zero_eq_zero_iff`): the vector `v` is a multiple of
`A *ᵥ ![a, 1]` exactly when `b 0 = 0`, for invertible `A`. Over a field, for invertible `A` and
`v ≠ 0`, the vector `v` is dependent on `A *ᵥ ![u, 1]` exactly when `b 1 ≠ 0` and
`u = a + b 0 / b 1` (`Matrix.det_of_mulVec_eq_zero_iff`).

Over a commutative ring without zero divisors, the adjugate of a square matrix of nonzero
determinant has nonzero determinant (`Matrix.det_adjugate_ne_zero`), since that determinant is a
power of `A.det` (Mathlib's `Matrix.det_adjugate`). So it sends nonzero vectors to nonzero
vectors (`Matrix.adjugate_mulVec_ne_zero`).

For square matrices `A` and `B`, the vector `adjugate B *ᵥ v`, scaled by `A.det`, is the image of
`adjugate A *ᵥ v` under `adjugate B * A` (`Matrix.det_smul_adjugate_mulVec`): this passes from the
coordinates that `A` gives to those that `B` gives.

The adjugate of a square matrix `A` undoes `A` on vectors up to the factor `A.det`
(`Matrix.adjugate_mulVec_mulVec`); Mathlib's `Matrix.mulVec_cramer` is the other order.
-/

public section

namespace Matrix

/-- In homogeneous coordinates, `A * !![1, a; 0, 1]` is `A` after the translation `u ↦ a + u`:
it sends `![u, 1]` to `A *ᵥ ![a + u, 1]`. -/
theorem mul_affine_mulVec_vecCons_one {R : Type*} [Semiring R] (A : Matrix (Fin 2) (Fin 2) R)
    (a u : R) : (A * !![1, a; 0, 1]) *ᵥ ![u, 1] = A *ᵥ ![a + u, 1] := by
  simp [← mulVec_mulVec, add_comm]

/-- In homogeneous coordinates, `A * !![c, 0; 0, 1]` is `A` after the dilation `u ↦ c * u`: it
sends `![u, 1]` to `A *ᵥ ![c * u, 1]`. -/
theorem mul_dilation_mulVec_vecCons_one {R : Type*} [Semiring R] (A : Matrix (Fin 2) (Fin 2) R)
    (c u : R) : (A * !![c, 0; 0, 1]) *ᵥ ![u, 1] = A *ᵥ ![c * u, 1] := by
  simp [← mulVec_mulVec]

variable {R : Type*} [CommRing R]

/-- The adjugate of a square matrix `A` undoes `A` on vectors, up to the factor `A.det`. -/
theorem adjugate_mulVec_mulVec {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n R)
    (x : n → R) : A.adjugate *ᵥ (A *ᵥ x) = A.det • x := by
  rw [mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec]

/-- Over a commutative ring without zero divisors, the adjugate of a square matrix `A` with
`A.det ≠ 0` has nonzero determinant. -/
theorem det_adjugate_ne_zero [NoZeroDivisors R] {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n R} (hA : A.det ≠ 0) : A.adjugate.det ≠ 0 := by
  rw [det_adjugate]
  exact pow_ne_zero _ hA

/-- Over a commutative ring without zero divisors, the adjugate of a square matrix `A` with
`A.det ≠ 0` sends every nonzero vector to a nonzero vector. -/
theorem adjugate_mulVec_ne_zero [NoZeroDivisors R] {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n R} (hA : A.det ≠ 0) {w : n → R} (hw : w ≠ 0) : A.adjugate *ᵥ w ≠ 0 :=
  fun h ↦ hw <| eq_zero_of_mulVec_eq_zero (det_adjugate_ne_zero hA) h

/-- The adjugate of the matrix `!![1, a; 0, 1]` of the affine coordinate `u ↦ a + u` sends `v` to
`![v 0 - a * v 1, v 1]`. -/
theorem adjugate_affine_mulVec (a : R) (v : Fin 2 → R) :
    (!![1, a; 0, 1] : Matrix (Fin 2) (Fin 2) R).adjugate *ᵥ v = ![v 0 - a * v 1, v 1] := by
  ext k
  fin_cases k <;> simp [adjugate_fin_two_of, mulVec, dotProduct, Fin.sum_univ_two, sub_eq_add_neg]

/-- Multiplying a `2 × 2` matrix `A` on the right by `!![1, a; 0, 1]` does not change its
determinant. -/
theorem det_mul_fin_two_of_one_zero_one (A : Matrix (Fin 2) (Fin 2) R) (a : R) :
    (A * !![1, a; 0, 1]).det = A.det := by
  simp

/-- Multiplying a `2 × 2` matrix `A` on the right by `!![c, 0; 0, 1]` multiplies its determinant
by `c`. -/
theorem det_mul_fin_two_of_zero_zero_one (A : Matrix (Fin 2) (Fin 2) R) (c : R) :
    (A * !![c, 0; 0, 1]).det = c * A.det := by
  simp [mul_comm]

/-- The adjugate of `A * !![c, 0; 0, 1]` sends `v` to the vector `adjugate A *ᵥ v` with its
second coordinate multiplied by `c`. -/
theorem adjugate_mul_dilation_mulVec (A : Matrix (Fin 2) (Fin 2) R) (c : R) (v : Fin 2 → R) :
    adjugate (A * !![c, 0; 0, 1]) *ᵥ v = ![(adjugate A *ᵥ v) 0, c * (adjugate A *ᵥ v) 1] := by
  rw [adjugate_mul_distrib, ← mulVec_mulVec]
  ext k
  fin_cases k <;> simp [adjugate_fin_two_of, mulVec, dotProduct, Fin.sum_univ_two]

/-- The determinant of the matrix with rows `A *ᵥ u` and `v` is that of the matrix with rows `u`
and `adjugate A *ᵥ v`. -/
theorem det_of_mulVec_eq_det_of_adjugate_mulVec (A : Matrix (Fin 2) (Fin 2) R)
    (u v : Fin 2 → R) : (of ![A *ᵥ u, v]).det = (of ![u, A.adjugate *ᵥ v]).det := by
  simp only [det_fin_two, of_apply, cons_val_zero, cons_val_one, adjugate_fin_two, mulVec,
    dotProduct, Fin.sum_univ_two]
  ring

/-- The determinant of the matrix with rows `A *ᵥ ![u, 1]` and `v` is `(u - a) * b 1 - b 0`, for
`b = adjugate (A * !![1, a; 0, 1]) *ᵥ v`. -/
theorem det_of_mulVec_eq_sub_mul_adjugate_mul_mulVec (A : Matrix (Fin 2) (Fin 2) R) (a u : R)
    (v : Fin 2 → R) :
    (of ![A *ᵥ ![u, 1], v]).det =
      (u - a) * (adjugate (A * !![1, a; 0, 1]) *ᵥ v) 1 -
        (adjugate (A * !![1, a; 0, 1]) *ᵥ v) 0 := by
  have h : A *ᵥ ![u, 1] = (A * !![1, a; 0, 1]) *ᵥ ![u - a, 1] := by
    rw [mul_affine_mulVec_vecCons_one, add_sub_cancel]
  rw [h, det_of_mulVec_eq_det_of_adjugate_mulVec]
  simp [det_fin_two]

/-- The determinant of the matrix with rows `A *ᵥ ![a, 1]` and `v` is `-b 0`, for
`b = adjugate (A * !![1, a; 0, 1]) *ᵥ v`. -/
theorem det_of_mulVec_eq_neg_adjugate_mul_mulVec (A : Matrix (Fin 2) (Fin 2) R) (a : R)
    (v : Fin 2 → R) :
    (of ![A *ᵥ ![a, 1], v]).det = -(adjugate (A * !![1, a; 0, 1]) *ᵥ v) 0 := by
  rw [det_of_mulVec_eq_sub_mul_adjugate_mul_mulVec, sub_self, zero_mul, zero_sub]

/-- For `b = adjugate (A * !![1, a; 0, 1]) *ᵥ v`, the coordinate `b 0` vanishes exactly when the
matrix with rows `A *ᵥ ![a, 1]` and `v` has determinant zero. -/
theorem adjugate_mul_affine_mulVec_zero_eq_zero_iff (A : Matrix (Fin 2) (Fin 2) R) (a : R)
    (v : Fin 2 → R) :
    (adjugate (A * !![1, a; 0, 1]) *ᵥ v) 0 = 0 ↔ (of ![A *ᵥ ![a, 1], v]).det = 0 := by
  rw [det_of_mulVec_eq_neg_adjugate_mul_mulVec, neg_eq_zero]

/-- **The affine coordinate of a point of the line of `A *ᵥ ![u, 1]`.** For an invertible
`A` and `p ≠ 0`, with `a = adjugate (A * !![1, σ; 0, 1]) *ᵥ p`, the vector `p` is dependent on
`A *ᵥ ![u, 1]` exactly when `a 1 ≠ 0` and `u = σ + a 0 / a 1`. -/
theorem det_of_mulVec_eq_zero_iff {K : Type*} [Field K] {A : Matrix (Fin 2) (Fin 2) K}
    (hA : A.det ≠ 0) (σ u : K) {p : Fin 2 → K} (hp : p ≠ 0) :
    (of ![A *ᵥ ![u, 1], p]).det = 0 ↔
      (adjugate (A * !![1, σ; 0, 1]) *ᵥ p) 1 ≠ 0 ∧
        u = σ + (adjugate (A * !![1, σ; 0, 1]) *ᵥ p) 0 /
          (adjugate (A * !![1, σ; 0, 1]) *ᵥ p) 1 := by
  rw [det_of_mulVec_eq_sub_mul_adjugate_mul_mulVec A σ u]
  set a := adjugate (A * !![1, σ; 0, 1]) *ᵥ p
  have ha : a ≠ 0 := adjugate_mulVec_ne_zero (by rwa [det_mul_fin_two_of_one_zero_one]) hp
  constructor
  · intro h
    have h1 : a 1 ≠ 0 := by
      intro h1
      refine ha (funext fun i ↦ ?_)
      fin_cases i
      · simpa [h1] using h
      · exact h1
    refine ⟨h1, ?_⟩
    field_simp
    rw [← sub_eq_zero.1 h]
    ring
  · rintro ⟨h1, rfl⟩
    field_simp
    ring

/-- For square matrices `A` and `B`, the vector `adjugate B *ᵥ v` scaled by `A.det` is the image
of `adjugate A *ᵥ v` under `adjugate B * A`. -/
theorem det_smul_adjugate_mulVec {n : Type*} [Fintype n] [DecidableEq n] (A B : Matrix n n R)
    (v : n → R) : A.det • (adjugate B *ᵥ v) = (adjugate B * A) *ᵥ (adjugate A *ᵥ v) := by
  rw [← mulVec_mulVec, mulVec_mulVec _ A, mul_adjugate, smul_mulVec, one_mulVec, mulVec_smul]

end Matrix

end
