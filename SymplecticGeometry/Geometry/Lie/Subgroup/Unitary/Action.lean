/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Lie.FundamentalVectorField
public import TauCeti.Geometry.Lie.Subgroup.Unitary.UnitaryGroup
import TauCeti.Geometry.Manifold.Instances.Unitary

/-!
# The linear action of the unitary group

The unitary group `unitary (Matrix n n ℂ)`, with Tau Ceti's Lie group structure
(`Unitary.instLieGroup`) for the `ℓ²` operator norm on the matrices, acts on column vectors
`n → ℂ` by `U • v = U *ᵥ v`; Tau Ceti shows this action smooth (`Unitary.instContMDiffSMul`, from
`Matrix.instContMDiffSMulMulVec`). This file computes its fundamental vector fields: the
generator of `ξ` at `y` is `X *ᵥ y`, for the skew-Hermitian matrix
`X = TauCeti.unitaryLieAlgebraEquiv n ξ`.

The fundamental vector fields are computed for any action through a map `f` into the matrices
that is differentiable at `1`: the orbit map of `w` is `f` followed by the continuous linear map
`A ↦ A *ᵥ w`, whose differential is itself. This splitting of the orbit map, with
`A ↦ A *ᵥ w` built from `Matrix.mulVecBilin`, follows Tau Ceti's
`fundamentalLinearMap_symplecticGroup`, for the symplectic group acting on its model space. The
chain-rule rewriting in `fundamentalVectorField_eq_mfderiv_mulVec` is adapted from Tau Ceti's
`TauCeti.fundamentalVectorField_eq_mfderiv_apply`, for an action through continuous linear maps,
with `A ↦ A *ᵥ w` in place of evaluation at a vector. The unitary action is the case where `f`
is the inclusion of the group into the matrices, whose differential at `1` is
`TauCeti.unitaryLieAlgebraEquiv` (`TauCeti.coe_unitaryLieAlgebraEquiv_apply`).

## Main results

* `TauCeti.Lie.fundamentalVectorField_eq_mfderiv_mulVec`: for an action through any map
  `f : G → Matrix n n 𝕜` differentiable at `1`, `g • v = f g *ᵥ v`, the fundamental vector field
  of `ξ` at `w` is `df₁(ξ) *ᵥ w`.
* `TauCeti.Lie.fundamentalVectorField_unitary`: for the action of the unitary group, the
  fundamental vector field of `ξ` at `y` is `unitaryLieAlgebraEquiv n ξ *ᵥ y`.

## References

* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Springer GTM 218 (2013), Chapter 20
  (fundamental vector fields of a Lie group action).
-/

public section

open Manifold
open scoped ContDiff Manifold Matrix Matrix.Norms.L2Operator

attribute [local instance] Matrix.l2OpNormedAlgebraReal

namespace TauCeti.Lie

variable {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [RCLike 𝕜]

/-- **Generators of a matrix action.** If `G` acts on column vectors through a map
`f : G → Matrix n n 𝕜`, that is `g • v = f g *ᵥ v`, and `f` is differentiable at `1`, then the
fundamental vector field of `ξ` takes at `w` the value `df₁(ξ) *ᵥ w`. -/
theorem fundamentalVectorField_eq_mfderiv_mulVec {E H G : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace G]
    [ChartedSpace H G] [Group G] [MulAction G (n → 𝕜)] {f : G → Matrix n n 𝕜}
    (hsmul : ∀ g v, g • v = f g *ᵥ v) (hf : MDifferentiableAt I 𝓘(ℝ, Matrix n n 𝕜) f 1)
    (ξ : GroupLieAlgebra I G) (w : n → 𝕜) :
    (fundamentalVectorField 𝓘(ℝ, n → 𝕜) ξ w : n → 𝕜) =
      (mfderiv I 𝓘(ℝ, Matrix n n 𝕜) f 1 ξ : Matrix n n 𝕜) *ᵥ w := by
  -- The orbit map of `w` is `f` followed by the continuous linear map `A ↦ A *ᵥ w`.
  let L : Matrix n n 𝕜 →L[ℝ] n → 𝕜 :=
    LinearMap.toContinuousLinearMap ((Matrix.mulVecBilin ℝ ℝ).flip w)
  have hL : (fun g : G ↦ g • w) = L ∘ f := funext fun g ↦ by simp [L, hsmul]
  rw [fundamentalVectorField_apply, hL, mfderiv_comp 1 L.mdifferentiableAt hf, L.mfderiv_eq]
  -- Both sides apply `A ↦ A *ᵥ w` to `df₁(ξ)`; the tangent spaces are the model spaces.
  rfl

/-- **Generators of the linear unitary action.** For the action of the unitary group
`unitary (Matrix n n ℂ)` on column vectors, the fundamental vector field of `ξ` takes at `y` the
value `X *ᵥ y`, where `X` is the skew-Hermitian matrix `unitaryLieAlgebraEquiv n ξ`. -/
theorem fundamentalVectorField_unitary
    (ξ : GroupLieAlgebra (Unitary.model (Matrix n n ℂ)) (unitary (Matrix n n ℂ))) (y : n → ℂ) :
    fundamentalVectorField 𝓘(ℝ, n → ℂ) ξ y = (unitaryLieAlgebraEquiv n ξ : Matrix n n ℂ) *ᵥ y := by
  rw [fundamentalVectorField_eq_mfderiv_mulVec
      (fun g v ↦ by simp [Submonoid.smul_def])
      ((Unitary.contMDiff_val 1).mdifferentiableAt (by simp)),
    coe_unitaryLieAlgebraEquiv_apply]
  -- `tangentSpaceCastModel` is the identity of the model space.
  rfl

end TauCeti.Lie

end
