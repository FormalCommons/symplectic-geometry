/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import SymplecticGeometry.Analysis.Complex.Euclidean.Space
public import TauCeti.Analysis.Complex.Euclidean.Matrix
public import TauCeti.LinearAlgebra.TotallyReal.RealCoord

/-!
# Complex matrices in the real coordinates of complex vectors

A complex matrix `A : Matrix ι ι ℂ` acts on `ι → ℂ`. Read in real coordinates, through Tau
Ceti's `TauCeti.complexToRealEuclidean ι`, it acts on `EuclideanSpace ℝ (ι ⊕ ι)` as its
realification `Matrix.realify A`; this is Tau Ceti's `TauCeti.complexToRealEuclidean_mulVec`.

* `TauCeti.complexToRealEuclideanIsometry_toEuclideanCLM`: the same statement through the
  isometry `complexToRealEuclideanIsometry ι` on `EuclideanSpace ℂ ι`, vector by vector.
* `TauCeti.complexToRealEuclideanIsometry_realCoordLin`: through the same isometry, Tau Ceti's
  real-linear map `Matrix.realCoordLin P` acts as the real matrix `P`.
-/

public section

namespace TauCeti

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Through `complexToRealEuclideanIsometry ι`, a complex matrix acts on
`EuclideanSpace ℝ (ι ⊕ ι)` as its realification. -/
theorem complexToRealEuclideanIsometry_toEuclideanCLM (A : Matrix ι ι ℂ)
    (v : EuclideanSpace ℂ ι) :
    complexToRealEuclideanIsometry ι (Matrix.toEuclideanCLM (𝕜 := ℂ) A v) =
      Matrix.toEuclideanLin A.realify (complexToRealEuclideanIsometry ι v) := by
  rw [complexToRealEuclideanIsometry_apply, complexToRealEuclideanIsometry_apply]
  exact complexToRealEuclidean_mulVec A v.ofLp

/-- Through `complexToRealEuclideanIsometry ι`, Tau Ceti's real-linear map
`Matrix.realCoordLin P` of `EuclideanSpace ℂ ι` acts on `EuclideanSpace ℝ (ι ⊕ ι)` as the real
matrix `P`. -/
theorem complexToRealEuclideanIsometry_realCoordLin
    (P : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ) (v : EuclideanSpace ℂ ι) :
    complexToRealEuclideanIsometry ι (Matrix.realCoordLin P v) =
      Matrix.toEuclideanLin P (complexToRealEuclideanIsometry ι v) := by
  apply WithLp.ofLp_injective
  rw [complexToRealEuclideanIsometry_apply, complexToRealEuclideanIsometry_apply,
    ofLp_complexToRealEuclidean, Matrix.complexToRealPi_realCoordLin, Matrix.ofLp_toLpLin,
    ofLp_complexToRealEuclidean]

end TauCeti

end
