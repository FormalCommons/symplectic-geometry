/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.LinearAlgebra.AffineSpace.Matrix

/-!
# Matrices of barycentric coordinates

Complements to Mathlib's `Mathlib/LinearAlgebra/AffineSpace/Matrix.lean`.

## Main results

* `AffineBasis.toMatrix_mul_toMatrix_eq_toMatrix`: the matrix of barycentric coordinates of a
  family with respect to one affine basis, times the matrix of a second affine basis with respect
  to the first, is the matrix of the family with respect to the second.
-/

public section

namespace AffineBasis

variable {k V P ι ι' κ : Type*} [Ring k] [AddCommGroup V] [Module k V] [AddTorsor V P]

/-- The barycentric coordinates of a family `q` with respect to an affine basis `b` are those of
`q` with respect to another affine basis `b₂`, multiplied by the matrix of the coordinates of
`b₂` with respect to `b`. -/
theorem toMatrix_mul_toMatrix_eq_toMatrix [Fintype ι'] (b : AffineBasis ι k P)
    (b₂ : AffineBasis ι' k P) (q : κ → P) :
    b₂.toMatrix q * b.toMatrix b₂ = b.toMatrix q := by
  ext l m
  exact congr_fun (b.toMatrix_vecMul_coords b₂ (q l)) m

end AffineBasis

end
