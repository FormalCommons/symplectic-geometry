/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.LinearAlgebra.Matrix.ToLin
import SymplecticGeometry.Data.Matrix.Mul

/-!
# Linear maps of matrices: injectivity and polynomials

* `Matrix.toLin'_injective_of_mul_eq_one`: if a (possibly rectangular) matrix `A` has a left
  inverse, `B * A = 1`, then the linear map `Matrix.toLin' A` is injective. This is
  `Matrix.mulVec_injective_of_mul_eq_one`, in `SymplecticGeometry/Data/Matrix/Mul.lean`, read
  through `Matrix.toLin'_apply'`; it sits here because `Matrix.toLin'` is defined in Mathlib's
  `Mathlib/LinearAlgebra/Matrix/ToLin.lean`.
* `Matrix.aeval_toLin'`: evaluating a polynomial `p` at the linear map `Matrix.toLin' D` of a
  square matrix gives the linear map of the matrix `p(D)`, since `Matrix.toLinAlgEquiv'` is an
  algebra isomorphism.
-/

public section

namespace Matrix

variable {l m R : Type*} [Fintype l] [Fintype m] [CommSemiring R] [DecidableEq m]

/-- A matrix with a left inverse, `B * A = 1`, gives an injective linear map `Matrix.toLin' A`. -/
theorem toLin'_injective_of_mul_eq_one {A : Matrix l m R} {B : Matrix m l R} (h : B * A = 1) :
    Function.Injective (toLin' A) := by
  rw [toLin'_apply', coe_mulVecLin]
  exact mulVec_injective_of_mul_eq_one h

open Polynomial in
/-- Evaluating a polynomial `p` at the linear map of a square matrix `D` gives the linear map of
the matrix `p(D)`. -/
theorem aeval_toLin' (D : Matrix m m R) (p : R[X]) :
    aeval (toLin' D) p = toLin' (aeval D p) := by
  have hD (D : Matrix m m R) : toLin' D = toLinAlgEquiv' D :=
    LinearMap.ext fun v => by rw [toLin'_apply, toLinAlgEquiv'_apply]
  rw [hD, hD, ← AlgEquiv.coe_toAlgHom, aeval_algHom_apply]

end Matrix

end
