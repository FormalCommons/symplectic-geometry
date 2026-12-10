/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.PosSemidef

/-!
# Diagonal blocks of positive definite matrices

The diagonal blocks of a positive definite matrix on `m ⊕ n` are positive definite, since they are
its submatrices along `Sum.inl` and `Sum.inr`. Tau Ceti's
`Matrix.posDef_fromBlocks_zero₁₂_zero₂₁_iff` and `Matrix.posSemidef_fromBlocks_zero₁₂_zero₂₁_iff`
characterize the positive (semi)definite block diagonal matrices.

## Main results

* `Matrix.PosDef.toBlocks₁₁`, `Matrix.PosDef.toBlocks₂₂`: the diagonal blocks of a positive
  definite matrix on `m ⊕ n` are positive definite, as Tau Ceti's `Matrix.PosSemidef.toBlocks₁₁`
  and `Matrix.PosSemidef.toBlocks₂₂` say for positive semidefinite ones.
-/

public section

namespace Matrix

variable {m n R : Type*} [Ring R] [StarRing R] [PartialOrder R]

/-- The upper-left diagonal block of a positive definite matrix is positive definite. -/
theorem PosDef.toBlocks₁₁ {M : Matrix (m ⊕ n) (m ⊕ n) R} (h : M.PosDef) :
    M.toBlocks₁₁.PosDef := by
  simpa only [toBlocks₁₁_eq_submatrix] using h.submatrix Sum.inl_injective

/-- The lower-right diagonal block of a positive definite matrix is positive definite. -/
theorem PosDef.toBlocks₂₂ {M : Matrix (m ⊕ n) (m ⊕ n) R} (h : M.PosDef) :
    M.toBlocks₂₂.PosDef := by
  simpa only [toBlocks₂₂_eq_submatrix] using h.submatrix Sum.inr_injective

end Matrix

end
