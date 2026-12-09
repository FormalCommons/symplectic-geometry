/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Linear maps of matrices and polynomials

* `Matrix.aeval_toLin'`: evaluating a polynomial `p` at the linear map `Matrix.toLin' D` of a
  square matrix gives the linear map of the matrix `p(D)`, since `Matrix.toLinAlgEquiv'` is an
  algebra isomorphism.
-/

public section

namespace Matrix

variable {m R : Type*} [Fintype m] [CommSemiring R] [DecidableEq m]

open Polynomial in
/-- Evaluating a polynomial `p` at the linear map of a square matrix `D` gives the linear map of
the matrix `p(D)`. -/
theorem aeval_toLin' (D : Matrix m m R) (p : R[X]) :
    aeval (toLin' D) p = toLin' (aeval D p) := by
  have hD (D : Matrix m m R) : toLin' D = toLinAlgEquiv' D :=
    LinearMap.ext fun v => by rw [toLin'_apply', mulVecLin_apply, toLinAlgEquiv'_apply]
  rw [hD, hD, ← AlgEquiv.coe_toAlgHom, aeval_algHom_apply]

end Matrix

end
