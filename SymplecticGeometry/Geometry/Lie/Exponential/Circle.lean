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
* `SymplecticGeometry.realToCircleLieAlgebra_apply_eq_smul`: Tau Ceti's `realToCircleLieAlgebra`,
  the inverse of its `circleGroupLieAlgebraEquiv`, is `r ↦ r • ξ₀`, with
  `ξ₀ = circleLieGenerator` typed in `EuclideanSpace ℝ (Fin 1)`, the model vector space of `𝓡 1`.
* `SymplecticGeometry.circleGroupLieAlgebraEquiv_apply_eq_imCircleLieAlgebra`: the coordinate
  `circleGroupLieAlgebraEquiv` is Tau Ceti's `imCircleLieAlgebra`, the imaginary part of the
  derivative at `1` of the inclusion `Circle → ℂ`.
* `SymplecticGeometry.mvfderiv_coe_circle_eq_circleGroupLieAlgebraEquiv_smul_I`: read in `ℂ`
  through that derivative, `ξ` is its coordinate times `i`.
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

/-! The declarations below relate `circleLieGenerator` to Tau Ceti's `realToCircleLieAlgebra`,
the map `r ↦ r ξ₀` with `ξ₀ = circleLieGenerator`, and to its inverse, the coordinate
`circleGroupLieAlgebraEquiv`. Both take values in `EuclideanSpace ℝ (Fin 1)`, the model vector
space of the model with corners `𝓡 1`, which is `GroupLieAlgebra (𝓡 1) Circle` by definition: the
forms that these maps are applied to by `SmoothForm.mapCoeff` need a normed coefficient space, and
the tangent space carries no norm. The generator is typed in the model vector space as
`circleLieGeneratorModel`, so that the scalar action in the values of these maps is that of
`EuclideanSpace ℝ (Fin 1)`. -/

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

/-- Tau Ceti's `realToCircleLieAlgebra` sends `r` to `r • ξ₀`, a scalar multiple in the model
vector space, with `ξ₀ = circleLieGeneratorModel`. -/
theorem realToCircleLieAlgebra_apply_eq_smul (r : ℝ) :
    realToCircleLieAlgebra r = r • circleLieGeneratorModel := by
  rw [realToCircleLieAlgebra_apply, smul_circleLieGeneratorModel, circleLieGenerator_def]
  -- The velocity of `Circle.exp` is a map between tangent spaces, which `rw` does not match with
  -- the scalar action of the Lie algebra, so the two sides are chained as terms.
  exact (congrArg (mfderiv 𝓘(ℝ) (𝓡 1) Circle.exp 0) (mul_one r).symm).trans
    ((mfderiv 𝓘(ℝ) (𝓡 1) Circle.exp 0).map_smul r (1 : ℝ))

/-- As a continuous linear map, the inverse of Tau Ceti's `circleGroupLieAlgebraEquiv` is
`realToCircleLieAlgebra`, the map `r ↦ r • ξ₀` with `ξ₀ = circleLieGeneratorModel`. -/
theorem coe_circleGroupLieAlgebraEquiv_symm_eq_realToCircleLieAlgebra :
    (circleGroupLieAlgebraEquiv.symm : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1)) =
      realToCircleLieAlgebra :=
  ContinuousLinearMap.ext fun r ↦ by
    rw [ContinuousLinearEquiv.coe_coe, circleGroupLieAlgebraEquiv_symm_apply,
      realToCircleLieAlgebra_apply]

/-- Tau Ceti's `realToCircleLieAlgebra` is Mathlib's `ContinuousLinearMap.toSpanSingleton` of
`ξ₀ = circleLieGeneratorModel`. -/
theorem realToCircleLieAlgebra_eq_toSpanSingleton :
    realToCircleLieAlgebra = ContinuousLinearMap.toSpanSingleton ℝ circleLieGeneratorModel :=
  ContinuousLinearMap.ext fun r ↦ (realToCircleLieAlgebra_apply_eq_smul r).trans
    (ContinuousLinearMap.toSpanSingleton_apply ℝ circleLieGeneratorModel r).symm

/-- The inverse of Tau Ceti's `circleGroupLieAlgebraEquiv` sends `r` to `r • ξ₀`, with
`ξ₀ = circleLieGeneratorModel`. -/
theorem circleGroupLieAlgebraEquiv_symm_apply_eq_smul (r : ℝ) :
    circleGroupLieAlgebraEquiv.symm r = r • circleLieGeneratorModel := by
  rw [← realToCircleLieAlgebra_apply_eq_smul,
    ← coe_circleGroupLieAlgebraEquiv_symm_eq_realToCircleLieAlgebra, ContinuousLinearEquiv.coe_coe]

/-- The map `r ↦ r ξ₀` from `ℝ` to the model vector space, with `ξ₀ = circleLieGenerator`, is
injective. -/
theorem realToCircleLieAlgebra_injective : Function.Injective realToCircleLieAlgebra := by
  rw [← coe_circleGroupLieAlgebraEquiv_symm_eq_realToCircleLieAlgebra,
    ContinuousLinearEquiv.coe_coe]
  exact circleGroupLieAlgebraEquiv.symm.injective

/-- Tau Ceti's `circleGroupLieAlgebraEquiv` is a left inverse of `realToCircleLieAlgebra`. -/
theorem circleGroupLieAlgebraEquiv_comp_realToCircleLieAlgebra :
    (circleGroupLieAlgebraEquiv : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).comp realToCircleLieAlgebra =
      ContinuousLinearMap.id ℝ ℝ := by
  rw [← coe_circleGroupLieAlgebraEquiv_symm_eq_realToCircleLieAlgebra,
    ContinuousLinearEquiv.coe_comp_coe_symm]

/-- Tau Ceti's `circleGroupLieAlgebraEquiv` sends `r • ξ₀` to `r`, with
`ξ₀ = circleLieGeneratorModel`. -/
theorem circleGroupLieAlgebraEquiv_smul_circleLieGeneratorModel (r : ℝ) :
    circleGroupLieAlgebraEquiv (r • circleLieGeneratorModel) = r := by
  rw [← circleGroupLieAlgebraEquiv_symm_apply_eq_smul, ContinuousLinearEquiv.apply_symm_apply]

/-- Tau Ceti's `circleGroupLieAlgebraEquiv` sends `ξ₀ = circleLieGeneratorModel` to `1`. -/
@[simp]
theorem circleGroupLieAlgebraEquiv_circleLieGeneratorModel :
    circleGroupLieAlgebraEquiv circleLieGeneratorModel = 1 := by
  simpa using circleGroupLieAlgebraEquiv_smul_circleLieGeneratorModel 1

/-- The coordinate of `ξ` given by Tau Ceti's `circleGroupLieAlgebraEquiv` is Tau Ceti's
`imCircleLieAlgebra ξ`: the imaginary part of the image of `ξ` under the derivative at `1` of the
inclusion `Circle → ℂ`. -/
theorem circleGroupLieAlgebraEquiv_apply_eq_imCircleLieAlgebra
    (ξ : GroupLieAlgebra (𝓡 1) Circle) :
    circleGroupLieAlgebraEquiv ξ = imCircleLieAlgebra ξ := by
  have h (r : ℝ) : imCircleLieAlgebra (circleGroupLieAlgebraEquiv.symm r) = r := by
    rw [circleGroupLieAlgebraEquiv_symm_apply_eq_smul, smul_circleLieGeneratorModel, map_smul,
      smul_eq_mul]
    -- `circleLieGenerator` is typed in the Lie algebra, and Tau Ceti's value on it as a tangent
    -- vector at `Circle.exp 0`, so `rw` cannot match them and the two are chained as terms.
    exact (congrArg (r * ·) imCircleLieAlgebra_mfderiv_circleExp).trans (mul_one r)
  -- `circleGroupLieAlgebraEquiv` takes its argument in the model vector space, the type of
  -- `GroupLieAlgebra (𝓡 1) Circle` by definition, so the equations are chained as terms.
  exact (h _).symm.trans
    (congrArg imCircleLieAlgebra (circleGroupLieAlgebraEquiv.symm_apply_apply ξ))

/-- Read in `ℂ` through the derivative at `1` of the inclusion `Circle → ℂ`, an element `ξ` of the
Lie algebra of `Circle` is `r i`, where `r` is the coordinate of `ξ` given by Tau Ceti's
`circleGroupLieAlgebraEquiv`. -/
theorem mvfderiv_coe_circle_eq_circleGroupLieAlgebraEquiv_smul_I
    (ξ : GroupLieAlgebra (𝓡 1) Circle) :
    mvfderiv (𝓡 1) (fun z : Circle ↦ (z : ℂ)) 1 ξ = circleGroupLieAlgebraEquiv ξ • Complex.I := by
  rw [circleGroupLieAlgebraEquiv_apply_eq_imCircleLieAlgebra, mvfderiv_coe_circle_eq_smul_I]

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
