/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.LinearAlgebra.TotallyReal.Lagrangian
public import Mathlib.Geometry.Manifold.Instances.UnitsOfNormedAlgebra
import TauCeti.Analysis.Matrix.Exponential.Log
import SymplecticGeometry.Topology.Algebra.Matrix.Complex

/-!
# Smoothness of the real orthonormalization of a frame

Tau Ceti's `Matrix.GeneralLinearGroup.realOrthonormalize` sends an invertible complex matrix `M`
to `M Re (Mᴴ M) ^ (-1/2)`, whose columns span the same real subspace as those of `M` and are
orthonormal for the real part of the Hermitian inner product. This file proves that it is a
smooth function of `M`, for the manifold structure of `GL n ℂ` as an open subset of the matrix
algebra with the `ℓ²` operator norm.

The proof follows Tau Ceti's `Matrix.GeneralLinearGroup.contMDiff_coe_polarUnitary`
(`TauCeti/Analysis/Matrix/Polar/Deformation.lean`): the real Gram matrix `Re (Mᴴ M)` is a smooth
function of `M` with positive definite values, and real powers of positive definite matrices are
smooth (`Matrix.contDiffOn_rpow`).

## Main results

* `Matrix.GeneralLinearGroup.contMDiff_coe_realOrthonormalize`: the real orthonormalization,
  as a matrix, is a smooth function of the invertible matrix.
-/

public section

open scoped Manifold ContDiff Matrix.Norms.L2Operator

namespace Matrix.GeneralLinearGroup

variable {n : Type*} [Fintype n] [DecidableEq n]

attribute [local instance] Matrix.l2OpNormedAlgebraReal

/-- The real orthonormalization `M ↦ M Re (Mᴴ M) ^ (-1/2)` of an invertible complex matrix,
viewed as a matrix, is a smooth function of `M`. -/
theorem contMDiff_coe_realOrthonormalize {k : ℕ∞ω} :
    ContMDiff 𝓘(ℝ, Matrix n n ℂ) 𝓘(ℝ, Matrix n n ℂ) k
      (fun M : GL n ℂ ↦ (realOrthonormalize M : Matrix n n ℂ)) := by
  let ofReal : Matrix n n ℝ →L[ℝ] Matrix n n ℂ :=
    LinearMap.toContinuousLinearMap Complex.ofRealAm.toLinearMap.mapMatrix
  have hstar := (starL' ℝ : Matrix n n ℂ ≃L[ℝ] Matrix n n ℂ).contDiff (n := k)
  have hre : ContDiff ℝ k fun W : Matrix n n ℂ ↦ W.map Complex.re := by
    simpa only [coe_reCLM] using (reCLM : Matrix n n ℂ →L[ℝ] Matrix n n ℝ).contDiff
  have hgram : ContMDiff 𝓘(ℝ, Matrix n n ℂ) 𝓘(ℝ, Matrix n n ℝ) k
      (fun M : GL n ℂ ↦ ((M : Matrix n n ℂ)ᴴ * M).map Complex.re) :=
    hre.comp_contMDiff (contDiff_mul.comp_contMDiff
      ((hstar.comp_contMDiff Units.contMDiff_val).prodMk_space Units.contMDiff_val))
  have hpow := (Matrix.contDiffOn_rpow (n := n) (𝕜 := ℝ) (-(1 / 2)) (k := k)).contMDiffOn
    |>.comp_contMDiff hgram fun M ↦
      PosDef.map_re_conjTranspose_mul_self _ (mulVec_injective_of_isUnit M.isUnit)
  refine (contDiff_mul.comp_contMDiff (Units.contMDiff_val.prodMk_space
    (ofReal.contDiff.comp_contMDiff hpow))).congr fun M ↦ ?_
  simp [ofReal, coe_realOrthonormalize]

end Matrix.GeneralLinearGroup

end
