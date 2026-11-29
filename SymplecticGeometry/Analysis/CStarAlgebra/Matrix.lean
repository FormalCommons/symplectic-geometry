/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Analysis.InnerProductSpace.LinearMap
import SymplecticGeometry.Analysis.Normed.Lp.PiLp
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Matrices of continuous endomorphisms of a Euclidean space

Mathlib identifies the matrices over `𝕜` with the linear endomorphisms of
`EuclideanSpace 𝕜 n` by `Matrix.toEuclideanLin`, and with its continuous endomorphisms by
`Matrix.toEuclideanCLM`. This file shows that the two give the same matrix of a linear
endomorphism, made continuous by `LinearMap.toContinuousLinearMap`. It also makes
`Matrix.toEuclideanCLM` a continuous linear equivalence, so that its smoothness and its
derivative are those of a continuous linear equivalence. Last, it bounds the operator norm of
`Matrix.toEuclideanCLM M`: for a rank-one matrix `u vᵀ` it is `‖u‖ ‖v‖`, by Mathlib's
`InnerProductSpace.norm_rankOne`, and for any `M` it is at most the sum of the norms of the
entries, by Tau Ceti's `Matrix.l2_opNorm_single`.

## Main definitions

* `Matrix.toEuclideanCLMContinuousLinearEquiv`: `Matrix.toEuclideanCLM` as a continuous linear
  equivalence between the matrices, with their product topology, and the continuous linear
  endomorphisms of `EuclideanSpace 𝕜 n`, with the operator norm topology.

## Main results

* `Matrix.toEuclideanCLM_symm_toContinuousLinearMap`: the matrix of a linear endomorphism of
  `EuclideanSpace 𝕜 n` is the same through `Matrix.toEuclideanCLM` and `Matrix.toEuclideanLin`.
* `Matrix.norm_toEuclideanCLM_vecMulVec`: `‖u vᵀ‖ = ‖u‖ ‖v‖`.
* `Matrix.norm_toEuclideanCLM_one_sub_vecMulVec_le`: `‖1 - u vᵀ‖ ≤ 1 + ‖u‖ ‖v‖`.
* `Matrix.norm_toEuclideanCLM_le_sum_norm_apply`: `‖M‖ ≤ ∑ᵢ ∑ⱼ ‖M i j‖`.
-/

public section

open WithLp

namespace Matrix

variable {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [RCLike 𝕜]

/-- The matrix of a linear endomorphism of `EuclideanSpace 𝕜 n`, read through
`Matrix.toEuclideanCLM` after making it continuous, is its matrix through
`Matrix.toEuclideanLin`. -/
theorem toEuclideanCLM_symm_toContinuousLinearMap
    (f : EuclideanSpace 𝕜 n →ₗ[𝕜] EuclideanSpace 𝕜 n) :
    (toEuclideanCLM (n := n) (𝕜 := 𝕜)).symm (LinearMap.toContinuousLinearMap f) =
      toEuclideanLin.symm f := by
  rw [LinearEquiv.eq_symm_apply, ← coe_toEuclideanCLM_eq_toEuclideanLin,
    StarAlgEquiv.apply_symm_apply, LinearMap.coe_toContinuousLinearMap]

/-- `Matrix.toEuclideanCLM` as a continuous linear equivalence from the matrices, with their
product topology, to the continuous linear endomorphisms of `EuclideanSpace 𝕜 n`. Both spaces are
finite dimensional, so the linear equivalence is continuous in both directions. -/
noncomputable def toEuclideanCLMContinuousLinearEquiv :
    Matrix n n 𝕜 ≃L[𝕜] (EuclideanSpace 𝕜 n →L[𝕜] EuclideanSpace 𝕜 n) :=
  (toEuclideanCLM (n := n) (𝕜 := 𝕜)).toAlgEquiv.toLinearEquiv.toContinuousLinearEquiv

@[simp]
theorem coe_toEuclideanCLMContinuousLinearEquiv :
    ⇑(toEuclideanCLMContinuousLinearEquiv (n := n) (𝕜 := 𝕜)) = toEuclideanCLM (n := n) (𝕜 := 𝕜) :=
  (rfl)

@[simp]
theorem coe_toEuclideanCLMContinuousLinearEquiv_symm :
    ⇑(toEuclideanCLMContinuousLinearEquiv (n := n) (𝕜 := 𝕜)).symm =
      (toEuclideanCLM (n := n) (𝕜 := 𝕜)).symm :=
  (rfl)


/-- The rank-one matrix `u vᵀ` has operator norm `‖u‖ ‖v‖` on `EuclideanSpace 𝕜 n`: it is the
map `InnerProductSpace.rankOne 𝕜 u (star v)`. -/
theorem norm_toEuclideanCLM_vecMulVec (u v : n → 𝕜) :
    ‖toEuclideanCLM (n := n) (𝕜 := 𝕜) (vecMulVec u v)‖ = ‖toLp 2 u‖ * ‖toLp 2 v‖ := by
  have h := toEuclideanCLM_symm_toContinuousLinearMap
    (InnerProductSpace.rankOne 𝕜 (toLp 2 u) (toLp 2 (star v)) :
      EuclideanSpace 𝕜 n →ₗ[𝕜] EuclideanSpace 𝕜 n)
  rw [InnerProductSpace.symm_toEuclideanLin_rankOne, ofLp_toLp, ofLp_toLp, star_star,
    StarAlgEquiv.symm_apply_eq, ← LinearMap.coe_toContinuousLinearMap_symm,
    LinearEquiv.apply_symm_apply] at h
  rw [← h, InnerProductSpace.norm_rankOne, PiLp.norm_toLp_star]

/-- The matrix `1 - u vᵀ` has operator norm at most `1 + ‖u‖ ‖v‖` on `EuclideanSpace 𝕜 n`. -/
theorem norm_toEuclideanCLM_one_sub_vecMulVec_le (u v : n → 𝕜) :
    ‖toEuclideanCLM (n := n) (𝕜 := 𝕜) (1 - vecMulVec u v)‖ ≤ 1 + ‖toLp 2 u‖ * ‖toLp 2 v‖ := by
  rw [map_sub, map_one, ← norm_toEuclideanCLM_vecMulVec]
  exact (norm_sub_le _ _).trans (add_le_add_left ContinuousLinearMap.norm_id_le _)

open scoped Matrix.Norms.L2Operator in
/-- The operator norm of a matrix on `EuclideanSpace 𝕜 n` is at most the sum of the norms of its
entries. -/
theorem norm_toEuclideanCLM_le_sum_norm_apply (M : Matrix n n 𝕜) :
    ‖toEuclideanCLM (n := n) (𝕜 := 𝕜) M‖ ≤ ∑ i, ∑ j, ‖M i j‖ := by
  rw [l2_opNorm_toEuclideanCLM]
  conv_lhs => rw [matrix_eq_sum_single M]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ (norm_sum_le _ _).trans ?_)
  simp

end Matrix

end
