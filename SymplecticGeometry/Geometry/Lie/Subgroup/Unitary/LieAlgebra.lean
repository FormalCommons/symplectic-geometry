/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Lie.Subgroup.Unitary.UnitaryGroup
import TauCeti.Geometry.Manifold.Instances.Unitary

/-!
# The derivative of a unitary representation

Tau Ceti identifies the Lie algebra of the unitary group `unitary (Matrix n n ℂ)`, for the `ℓ²`
operator norm on the matrices, with the skew-Hermitian matrices `unitaryLieAlgebra n`, by the
derivative at `1` of the inclusion into the matrices (`TauCeti.unitaryLieAlgebraEquiv`,
`TauCeti.coe_unitaryLieAlgebraEquiv_apply`). This file reads the derivative of a homomorphism
`φ : G →* unitary (Matrix n n ℂ)` through it: the derivative at `1` of `g ↦ (φ g : Matrix n n ℂ)`
at `ξ` is the skew-Hermitian matrix `unitaryLieAlgebraEquiv n (dφ ξ)`, by the chain rule.

## Main results

* `TauCeti.mfderiv_coe_eq_unitaryLieAlgebraEquiv`: for a homomorphism `φ` into the unitary group,
  differentiable at `1`, the derivative at `1` of `g ↦ (φ g : Matrix n n ℂ)` is
  `unitaryLieAlgebraEquiv n` of the Lie algebra map of `φ`.

## References

* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Springer GTM 218 (2013), Chapter 8.
-/

public section

noncomputable section

open Manifold
open scoped ContDiff Manifold Matrix.Norms.L2Operator

attribute [local instance] Matrix.l2OpNormedAlgebraReal
  LieGroup.minSmoothness_of_isRCLikeNormedField

namespace TauCeti

variable {n : Type*} [Fintype n] [DecidableEq n]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]

/-- **The derivative of a unitary representation.** For a homomorphism
`φ : G →* unitary (Matrix n n ℂ)` that is differentiable at `1`, and `ξ` in the Lie algebra of
`G`, the derivative at `1` of `g ↦ (φ g : Matrix n n ℂ)` at `ξ` is the skew-Hermitian matrix
`unitaryLieAlgebraEquiv n (dφ ξ)`. -/
theorem mfderiv_coe_eq_unitaryLieAlgebraEquiv (φ : G →* unitary (Matrix n n ℂ))
    (hφ : MDifferentiableAt I (Unitary.model (Matrix n n ℂ)) φ 1) (ξ : GroupLieAlgebra I G) :
    mfderiv I 𝓘(ℝ, Matrix n n ℂ) (fun g ↦ (φ g : Matrix n n ℂ)) 1 ξ =
      (unitaryLieAlgebraEquiv n (φ.groupLieAlgebraMap I (Unitary.model (Matrix n n ℂ)) ξ) :
        Matrix n n ℂ) := by
  rw [coe_unitaryLieAlgebraEquiv_apply, MonoidHom.groupLieAlgebraMap_apply]
  -- `tangentSpaceCastModel` is the identity of the model space.
  exact mfderiv_comp_apply_of_eq 1 ((Unitary.contMDiff_val 1).mdifferentiableAt (by simp)) hφ
    (map_one φ) ξ

end TauCeti
