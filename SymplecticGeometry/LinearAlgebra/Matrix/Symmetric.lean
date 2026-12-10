/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.SesquilinearForm

/-!
# Symmetric matrices

Facts about symmetric matrices that Mathlib does not have.

For a symmetric `X` and `P = 1 - u vᵀ`, the difference `X - Pᵀ X P` is a sum of three rank-one
matrices.

## Main results

* `Matrix.isSelfAdjoint_one_iff_isSymm`: the matrices that are self-adjoint for the bilinear form
  of the identity matrix, which make up Mathlib's `selfAdjointMatricesSubmodule 1`, are the
  symmetric matrices.
* `Matrix.IsSymm.sub_transpose_one_sub_vecMulVec_mul_mul`: for a symmetric `X`,
  `P = 1 - u vᵀ` and `w = X u`, the difference `X - Pᵀ X P` is `w vᵀ + v wᵀ - (u ⬝ w) v vᵀ`.
-/

public section

namespace Matrix

variable {n : Type*}

/-- A matrix is self-adjoint for the bilinear form of the identity matrix, `Aᵀ * 1 = 1 * A`,
exactly when it is symmetric. With `mem_selfAdjointMatricesSubmodule`, `simp` reduces membership
in `selfAdjointMatricesSubmodule 1` to symmetry. -/
@[simp]
theorem isSelfAdjoint_one_iff_isSymm [Fintype n] {R : Type*} [CommRing R] [DecidableEq n]
    {A : Matrix n n R} : (1 : Matrix n n R).IsSelfAdjoint A ↔ A.IsSymm := by
  rw [Matrix.IsSelfAdjoint, Matrix.IsAdjointPair, Matrix.mul_one, Matrix.one_mul, IsSymm]

/-- For a symmetric `X`, `P = 1 - u vᵀ` and `w = X u`:
`X - Pᵀ X P = w vᵀ + v wᵀ - (u ⬝ w) v vᵀ`. -/
theorem IsSymm.sub_transpose_one_sub_vecMulVec_mul_mul [Fintype n] [DecidableEq n] {R : Type*}
    [CommRing R] {X : Matrix n n R} (hX : X.IsSymm) (u v : n → R) :
    X - (1 - vecMulVec u v)ᵀ * X * (1 - vecMulVec u v) =
      vecMulVec (X *ᵥ u) v + vecMulVec v (X *ᵥ u) - (u ⬝ᵥ X *ᵥ u) • vecMulVec v v := by
  have hvec : u ᵥ* X = X *ᵥ u := by rw [← mulVec_transpose, hX.eq]
  rw [transpose_sub, transpose_one, transpose_vecMulVec, sub_mul, one_mul, vecMulVec_mul, hvec,
    mul_sub, mul_one, sub_mul, mul_vecMulVec, vecMulVec_mul_vecMulVec, dotProduct_comm (X *ᵥ u) u]
  refine Matrix.ext fun i j ↦ ?_
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, vecMulVec_apply,
    Pi.smul_apply, smul_eq_mul]
  ring

end Matrix

end
