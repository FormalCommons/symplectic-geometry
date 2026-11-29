/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Geometry.Manifold.Algebra.SMul
public import TauCeti.Analysis.Matrix.Normed
import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear

/-!
# Matrices with the `L∞` operator norm act smoothly on column vectors

Give `Matrix n n 𝕜` the `L∞` operator norm (`open scoped Matrix.Norms.Operator`) and the topology
`Matrix.linftyOpTopologicalSpace` that this norm induces, as Tau Ceti does for its matrix Lie
groups, for instance in the scope `TauCeti.Lie.MatrixUnitary` of this library. Then the action
`A • v = A *ᵥ v` of the matrices on column vectors `n → 𝕜` is smooth, of every order: this is the
instance `Matrix.instContMDiffSMulMulVecLinftyOp`. It is found wherever
`Matrix.linftyOpTopologicalSpace` is an instance.

The proof adapts Tau Ceti's `Matrix.instContMDiffSMulMulVec`, the same instance for the `L²`
operator norm: `(A, v) ↦ A *ᵥ v` is the real bilinear map `Matrix.mulVecBilin` of
finite-dimensional spaces, hence a bounded bilinear map, hence smooth.
-/

public section

open scoped ContDiff Manifold Matrix Matrix.Norms.Operator

attribute [local instance] Matrix.linftyOpTopologicalSpace

namespace Matrix

variable {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [NormedField 𝕜]
  [NormedAlgebra ℝ 𝕜] [FiniteDimensional ℝ 𝕜]

/-- For the `L∞` operator norm and its topology on the matrices, the matrices act smoothly on
column vectors, `A • v = A *ᵥ v` (`Matrix.smul_eq_mulVec`). -/
instance instContMDiffSMulMulVecLinftyOp {k : ℕ∞ω} :
    ContMDiffSMul 𝓘(ℝ, Matrix n n 𝕜) 𝓘(ℝ, n → 𝕜) k (Matrix n n 𝕜) (n → 𝕜) where
  contMDiff_smul := by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    -- The action is the real bilinear map `(A, v) ↦ A *ᵥ v`.
    exact (Matrix.mulVecBilin ℝ ℝ : Matrix n n 𝕜 →ₗ[ℝ] (n → 𝕜) →ₗ[ℝ] (n → 𝕜))
      |>.toContinuousBilinearMap.isBoundedBilinearMap.contDiff.contMDiff

end Matrix

end
