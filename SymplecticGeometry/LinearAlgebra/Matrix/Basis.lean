/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Vectors given by their coordinate matrix in a basis

Over an integral domain, vectors `v j = ∑ₖ A j k • b k` whose coordinate matrix `A` in a basis
`b` has a nonzero determinant are linearly independent.

## Main results

* `Module.Basis.linearIndependent_of_det_ne_zero`: the statement above. It is Mathlib's
  `Matrix.linearIndependent_rows_of_det_ne_zero`, carried to `M` by the linear equivalence
  `b.equivFun.symm`.
-/

public section

namespace Module.Basis

variable {ι R M : Type*} [Fintype ι] [DecidableEq ι] [CommRing R] [IsDomain R]
  [AddCommMonoid M] [Module R M]

/-- Vectors `v j = ∑ₖ A j k • b k`, whose coordinate matrix `A` in the basis `b` has a nonzero
determinant, are linearly independent. -/
theorem linearIndependent_of_det_ne_zero (b : Basis ι R M) {v : ι → M} {A : Matrix ι ι R}
    (hv : ∀ j, v j = ∑ k, A j k • b k) (hA : A.det ≠ 0) : LinearIndependent R v := by
  convert (Matrix.linearIndependent_rows_of_det_ne_zero hA).map_injOn
    b.equivFun.symm.toLinearMap b.equivFun.symm.injective.injOn using 1
  funext j
  simp [hv j, b.equivFun_symm_apply]

end Module.Basis

end
