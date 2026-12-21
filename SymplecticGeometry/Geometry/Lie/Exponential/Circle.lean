/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Geometry.Manifold.Instances.Icc
public import TauCeti.Geometry.Lie.Exponential.Circle
public import TauCeti.Geometry.Lie.FundamentalVectorField.Circle
import TauCeti.Geometry.Manifold.Instances.Sphere.Basic

/-!
# The generator of the Lie algebra of the circle

The Lie algebra of `Circle`, as the tangent space `GroupLieAlgebra (𝓡 1) Circle` at `1`, is
spanned by the velocity of `Circle.exp` at `0`, `SymplecticGeometry.circleLieGenerator`. It is the
fundamental vector field of this element that a connection form on a principal circle bundle
takes to `1`. Tau Ceti describes the same element as a left-invariant derivation,
`circleExpGenerator`, the generator of the one-parameter subgroup `Circle.exp`; the two agree
under Tau Ceti's `leftInvariantDerivationEquivGroupLieAlgebra`. This agreement is Tau Ceti's
`leftInvariantDerivationLinearIsometryEquivModelVectorSpace_circleLieAlgebraEquiv_symm` at `1`.

## Main definitions

* `SymplecticGeometry.circleLieGenerator`: the velocity of `Circle.exp` at `0`, in the Lie algebra
  of `Circle`.
* `SymplecticGeometry.circleLieGeneratorModel`: the same element, typed in
  `EuclideanSpace ℝ (Fin 1)`, the model vector space of `𝓡 1`.

## Main results

* `SymplecticGeometry.finrank_groupLieAlgebra_circle`: the Lie algebra of `Circle` has
  dimension one.
* `SymplecticGeometry.circleLieGenerator_ne_zero`: the generator is nonzero.
* `SymplecticGeometry.toSpanSingleton_circleLieGenerator_injective`: the map `r ↦ r • ξ₀` from
  `ℝ` to `EuclideanSpace ℝ (Fin 1)`, the model vector space of `𝓡 1`, with
  `ξ₀ = circleLieGenerator`, is injective.
* `SymplecticGeometry.circleLieGeneratorEquiv`: the same map as a continuous linear equivalence
  `ℝ ≃L[ℝ] EuclideanSpace ℝ (Fin 1)`.
* `SymplecticGeometry.circleLieGeneratorEquiv_symm_apply`: its inverse, the coordinate along
  `circleLieGenerator`, is Tau Ceti's `imCircleLieAlgebra`, the imaginary part of the derivative
  at `1` of the inclusion `Circle → ℂ`.
* `SymplecticGeometry.mvfderiv_coe_circle_eq_circleLieGeneratorEquiv_symm_smul_I`: read in `ℂ`
  through that derivative, `ξ` is its coordinate along `circleLieGenerator` times `i`.
* `SymplecticGeometry.leftInvariantDerivationEquivGroupLieAlgebra_circleExpGenerator`: Tau Ceti's
  `circleExpGenerator` corresponds to `circleLieGenerator`.
* `SymplecticGeometry.mulInvariantExp_smul_circleLieGenerator`: the one-parameter subgroup of
  `circleLieGenerator` is `Circle.exp`.

## References

* [John M. Lee, *Introduction to Smooth Manifolds*][Lee2013], 2nd ed., Chapter 20 (one-parameter
  subgroups and the exponential map of a Lie group).
-/

public section

noncomputable section

open Manifold TauCeti
open scoped Manifold ContDiff

namespace SymplecticGeometry

/-- The generator of the Lie algebra of `Circle` that corresponds to `1 ∈ ℝ` under `Circle.exp`:
the velocity of `Circle.exp` at `0`. -/
def circleLieGenerator : GroupLieAlgebra (𝓡 1) Circle :=
  mfderiv 𝓘(ℝ) (𝓡 1) Circle.exp 0 1

theorem circleLieGenerator_def : circleLieGenerator = mfderiv 𝓘(ℝ) (𝓡 1) Circle.exp 0 1 :=
  (rfl)

/-- The generator of the Lie algebra of `Circle` is nonzero. -/
theorem circleLieGenerator_ne_zero : circleLieGenerator ≠ 0 := fun h ↦
  one_ne_zero (α := ℝ) <| injective_mfderiv_circleExp 0 (h.trans (map_zero _).symm)

/-! The declarations below state `r ↦ r ξ₀`, with `ξ₀ = circleLieGenerator`, as a
continuous linear map into `EuclideanSpace ℝ (Fin 1)`, the model vector space of the model with
corners `𝓡 1`, which is `GroupLieAlgebra (𝓡 1) Circle` by definition. The forms that this map is
applied to by `SmoothForm.mapCoeff` need a normed coefficient space, and the tangent space carries
no norm, so the codomain is the model vector space. The map is written
`ContinuousLinearMap.toSpanSingleton ℝ circleLieGeneratorModel`, with the generator typed in the
model vector space, so that Mathlib's `ContinuousLinearMap.toSpanSingleton_apply` rewrites it and
the scalar action in its values is that of `EuclideanSpace ℝ (Fin 1)`. -/

/-- The generator `circleLieGenerator` of the Lie algebra of `Circle`, as an element of
`EuclideanSpace ℝ (Fin 1)`, the model vector space of the model with corners `𝓡 1`. This is the
same element, since `GroupLieAlgebra (𝓡 1) Circle` is that space by definition; only its type
differs, so that scalar multiples of it and equations about them are read in the model vector
space. -/
abbrev circleLieGeneratorModel : EuclideanSpace ℝ (Fin 1) :=
  circleLieGenerator

/-- A scalar multiple of `circleLieGeneratorModel` in `EuclideanSpace ℝ (Fin 1)` is the same
scalar multiple of `circleLieGenerator` in the Lie algebra `GroupLieAlgebra (𝓡 1) Circle`. -/
theorem smul_circleLieGeneratorModel (r : ℝ) :
    r • circleLieGeneratorModel = (r • circleLieGenerator : GroupLieAlgebra (𝓡 1) Circle) :=
  rfl

/-- The map `r ↦ r ξ₀` from `ℝ` to `EuclideanSpace ℝ (Fin 1)`, the model vector space of the
model with corners `𝓡 1`, with `ξ₀ = circleLieGenerator`, is injective. -/
theorem toSpanSingleton_circleLieGenerator_injective :
    Function.Injective (ContinuousLinearMap.toSpanSingleton ℝ circleLieGeneratorModel) :=
  fun a b h ↦ smul_left_injective ℝ circleLieGenerator_ne_zero
    ((ContinuousLinearMap.toSpanSingleton_apply ℝ circleLieGeneratorModel a).symm.trans
      (h.trans (ContinuousLinearMap.toSpanSingleton_apply ℝ circleLieGeneratorModel b)))

/-- The map `r ↦ r ξ₀`, with `ξ₀ = circleLieGenerator`, as a continuous linear equivalence from
`ℝ` to `EuclideanSpace ℝ (Fin 1)`, the model vector space of the model with corners `𝓡 1`. -/
def circleLieGeneratorEquiv : ℝ ≃L[ℝ] EuclideanSpace ℝ (Fin 1) :=
  (LinearMap.linearEquivOfInjective
    (ContinuousLinearMap.toSpanSingleton ℝ circleLieGeneratorModel :
      ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin 1))
    toSpanSingleton_circleLieGenerator_injective
    (by rw [Module.finrank_self, finrank_euclideanSpace_fin])).toContinuousLinearEquiv

/-- `circleLieGeneratorEquiv`, as a continuous linear map, is the map `r ↦ r ξ₀`, with
`ξ₀ = circleLieGenerator`. -/
theorem coe_circleLieGeneratorEquiv :
    (circleLieGeneratorEquiv : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1)) =
      ContinuousLinearMap.toSpanSingleton ℝ circleLieGeneratorModel :=
  (rfl)

/-- The inverse of `circleLieGeneratorEquiv` is a left inverse of `r ↦ r ξ₀`, with
`ξ₀ = circleLieGeneratorModel`. -/
theorem circleLieGeneratorEquiv_symm_comp_toSpanSingleton :
    (circleLieGeneratorEquiv.symm : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).comp
        (ContinuousLinearMap.toSpanSingleton ℝ circleLieGeneratorModel) =
      ContinuousLinearMap.id ℝ ℝ := by
  rw [← coe_circleLieGeneratorEquiv, ContinuousLinearEquiv.coe_symm_comp_coe]

/-- `circleLieGeneratorEquiv` sends `r` to `r • ξ₀`, a scalar multiple in the model vector
space, with `ξ₀ = circleLieGeneratorModel`. -/
@[simp]
theorem circleLieGeneratorEquiv_apply (r : ℝ) :
    circleLieGeneratorEquiv r = r • circleLieGeneratorModel :=
  ContinuousLinearMap.toSpanSingleton_apply _ _ _

/-- The inverse of `circleLieGeneratorEquiv` sends `r • ξ₀` to `r`, with
`ξ₀ = circleLieGeneratorModel`. -/
theorem circleLieGeneratorEquiv_symm_smul (r : ℝ) :
    circleLieGeneratorEquiv.symm (r • circleLieGeneratorModel) = r := by
  rw [← circleLieGeneratorEquiv_apply, ContinuousLinearEquiv.symm_apply_apply]

/-- The inverse of `circleLieGeneratorEquiv` sends `ξ₀ = circleLieGeneratorModel` to `1`. -/
@[simp]
theorem circleLieGeneratorEquiv_symm_circleLieGeneratorModel :
    circleLieGeneratorEquiv.symm circleLieGeneratorModel = 1 := by
  simpa using circleLieGeneratorEquiv_symm_smul 1

/-- The coordinate of `ξ` along `circleLieGenerator`, given by the inverse of
`circleLieGeneratorEquiv`, is Tau Ceti's `imCircleLieAlgebra ξ`: the imaginary part of the image
of `ξ` under the derivative at `1` of the inclusion `Circle → ℂ`. -/
theorem circleLieGeneratorEquiv_symm_apply (ξ : GroupLieAlgebra (𝓡 1) Circle) :
    circleLieGeneratorEquiv.symm ξ = imCircleLieAlgebra ξ := by
  have h (r : ℝ) : imCircleLieAlgebra (circleLieGeneratorEquiv r) = r := by
    rw [circleLieGeneratorEquiv_apply, smul_circleLieGeneratorModel, map_smul, smul_eq_mul]
    -- `circleLieGenerator` is typed in the Lie algebra, and Tau Ceti's value on it as a tangent
    -- vector at `Circle.exp 0`, so `rw` cannot match them and the two are chained as terms.
    exact (congrArg (r * ·) imCircleLieAlgebra_mfderiv_circleExp).trans (mul_one r)
  -- `circleLieGeneratorEquiv.symm` takes its argument in the model vector space, the type of
  -- `GroupLieAlgebra (𝓡 1) Circle` by definition, so the equations are chained as terms.
  exact (h _).symm.trans (congrArg imCircleLieAlgebra (circleLieGeneratorEquiv.apply_symm_apply ξ))

/-- Read in `ℂ` through the derivative at `1` of the inclusion `Circle → ℂ`, an element `ξ` of the
Lie algebra of `Circle` is `r i`, where `r` is the coordinate of `ξ` along `circleLieGenerator`. -/
theorem mvfderiv_coe_circle_eq_circleLieGeneratorEquiv_symm_smul_I
    (ξ : GroupLieAlgebra (𝓡 1) Circle) :
    mvfderiv (𝓡 1) (fun z : Circle ↦ (z : ℂ)) 1 ξ = circleLieGeneratorEquiv.symm ξ • Complex.I := by
  rw [circleLieGeneratorEquiv_symm_apply, mvfderiv_coe_circle_eq_smul_I]

/-- The Lie algebra of `Circle` is a real vector space of dimension one. -/
theorem finrank_groupLieAlgebra_circle :
    Module.finrank ℝ (GroupLieAlgebra (𝓡 1) Circle) = 1 :=
  (groupLieAlgebraEquivModelVectorSpace (I := 𝓡 1) (G := Circle)).finrank_eq.trans
    finrank_euclideanSpace_fin

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField in
/-- Tau Ceti's generator `circleExpGenerator` of `Circle.exp`, a left-invariant derivation, is
sent to `circleLieGenerator` by the identification of left-invariant derivations with the tangent
space at `1`. -/
theorem leftInvariantDerivationEquivGroupLieAlgebra_circleExpGenerator :
    leftInvariantDerivationEquivGroupLieAlgebra BoundarylessManifold.isInteriorPoint
      circleExpGenerator = circleLieGenerator := by
  have h := leftInvariantDerivationLinearIsometryEquivModelVectorSpace_circleLieAlgebraEquiv_symm 1
  rw [circleLieAlgebraEquiv_symm_one,
    leftInvariantDerivationLinearIsometryEquivModelVectorSpace_apply] at h
  rw [circleLieGenerator_def]
  exact h

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField in
/-- The one-parameter subgroup of `Circle` generated by `circleLieGenerator` is `Circle.exp`:
`mulInvariantExp (t • circleLieGenerator) = Circle.exp t` for every `t : ℝ`. -/
@[simp] theorem mulInvariantExp_smul_circleLieGenerator (t : ℝ) :
    mulInvariantExp (I := 𝓡 1) (G := Circle) (t • circleLieGenerator) = Circle.exp t := by
  rw [← leftInvariantDerivationEquivGroupLieAlgebra_circleExpGenerator, ← map_smul,
    ← lieExp_eq_mulInvariantExp, lieExp_circleExpGenerator]

end SymplecticGeometry

end
