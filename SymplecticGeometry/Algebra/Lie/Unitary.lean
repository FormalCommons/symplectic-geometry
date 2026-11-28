/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import TauCeti.Algebra.Lie.Unitary

/-!
# Hermitian matrices from the unitary Lie algebra

Tau Ceti's `TauCeti.unitaryLieAlgebra ι` is the real Lie algebra `𝔲(n)` of skew-Hermitian complex
matrices. This file shows that `i • X` is Hermitian for each `X` in it, so that the spectral
theory of Hermitian matrices applies to `i • X`. It follows from Mathlib's
`Complex.isSelfAdjoint_I_smul_iff_mem_skewAdjoint`.

## Main results

* `TauCeti.isHermitian_I_smul_coe_unitaryLieAlgebra`: `(i • X).IsHermitian` for
  `X : unitaryLieAlgebra ι`.
-/

public section

namespace TauCeti

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- For `X` in the unitary Lie algebra `𝔲(n)`, a skew-Hermitian matrix, the matrix `i • X` is
Hermitian. -/
theorem isHermitian_I_smul_coe_unitaryLieAlgebra (X : unitaryLieAlgebra ι) :
    Matrix.IsHermitian (Complex.I • (X : Matrix ι ι ℂ)) := by
  refine (Complex.isSelfAdjoint_I_smul_iff_mem_skewAdjoint.mpr ?_).isHermitian
  rw [skewAdjoint.mem_iff, Matrix.star_eq_conjTranspose]
  exact conjTranspose_coe_unitaryLieAlgebra X

end TauCeti

end
