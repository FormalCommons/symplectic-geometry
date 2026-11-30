/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.LinearAlgebra.QuadraticForm.Basic

/-!
# The associated bilinear form of the quadratic form of a matrix

For a square matrix `H` over a commutative ring in which `2` is invertible, the bilinear form
associated with the quadratic form `H.toQuadraticForm'` is that of the symmetric part
`⅟2 • (H + Hᵀ)`.

## Main results

* `Matrix.associated_toQuadraticForm'_apply`: the associated form of `H.toQuadraticForm'` at
  `(x, y)` is `⅟2 * ((H + Hᵀ) *ᵥ x ⬝ᵥ y)`.
-/

public section

namespace Matrix

variable {R n : Type*} [Fintype n] [DecidableEq n]

/-- Over a commutative ring in which `2` is invertible, the bilinear form associated with the
quadratic form `H.toQuadraticForm'` of a square matrix `H` is that of the symmetric part
`⅟2 • (H + Hᵀ)`: its value at `(x, y)` is `⅟2 * ((H + Hᵀ) *ᵥ x ⬝ᵥ y)`. -/
theorem associated_toQuadraticForm'_apply [CommRing R] [Invertible (2 : R)] (H : Matrix n n R)
    (x y : n → R) :
    QuadraticMap.associated H.toQuadraticForm' x y = ⅟2 * ((H + Hᵀ) *ᵥ x ⬝ᵥ y) := by
  simp [toQuadraticForm', QuadraticMap.associated_toQuadraticMap, toLinearMap₂'_apply',
    add_mulVec, mulVec_transpose, ← dotProduct_mulVec, dotProduct_comm (H *ᵥ x)]
  ring

end Matrix

end
