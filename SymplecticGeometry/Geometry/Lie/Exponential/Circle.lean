/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Geometry.Manifold.Instances.Icc
public import TauCeti.Geometry.Lie.Exponential.Circle
public import TauCeti.Geometry.Lie.FundamentalVectorField.Circle
import TauCeti.Geometry.Lie.MaurerCartan.Circle
import TauCeti.Geometry.Manifold.Instances.Sphere.Basic

/-!
# The generator of the Lie algebra of the circle

The Lie algebra of `Circle`, as the tangent space `GroupLieAlgebra (𝓡 1) Circle` at `1`, is
spanned by the velocity of `Circle.exp` at `0`, Tau Ceti's
`TauCeti.circleGroupLieAlgebraGenerator` (`TauCeti.circleGroupLieAlgebraGenerator_eq_mfderiv`). It
is the fundamental vector field of this element that a connection form on a principal circle
bundle takes to `1`. Tau Ceti also describes the same element as a left-invariant derivation,
`circleExpGenerator`, the generator of the one-parameter subgroup `Circle.exp`; the two agree
under Tau Ceti's `leftInvariantDerivationEquivGroupLieAlgebra`. This agreement is Tau Ceti's
`leftInvariantDerivationLinearIsometryEquivModelVectorSpace_circleLieAlgebraEquiv_symm` at `1`.

## Main definitions

* `SymplecticGeometry.circleLieGeneratorModel`: Tau Ceti's generator, typed in
  `EuclideanSpace ℝ (Fin 1)`, the model vector space of `𝓡 1`.

## Main results

* `SymplecticGeometry.finrank_groupLieAlgebra_circle`: the Lie algebra of `Circle` has
  dimension one.
* `SymplecticGeometry.circleGroupLieAlgebraGenerator_ne_zero`: the generator is nonzero.
* `SymplecticGeometry.circleGroupLieAlgebraEquiv_symm_apply_eq_smul`: the inverse of Tau Ceti's
  `circleGroupLieAlgebraEquiv` is `r ↦ r • ξ₀`, with `ξ₀` the generator typed in
  `EuclideanSpace ℝ (Fin 1)`, the model vector space of `𝓡 1`.
* `SymplecticGeometry.mvfderiv_coe_circle_eq_circleGroupLieAlgebraEquiv_smul_I`: read in `ℂ`
  through the derivative at `1` of the inclusion `Circle → ℂ`, `ξ` is its coordinate times `i`.
* `SymplecticGeometry.leftInvariantDerivationEquivGroupLieAlgebra_circleExpGenerator`: Tau Ceti's
  `circleExpGenerator` corresponds to `TauCeti.circleGroupLieAlgebraGenerator`.
* `SymplecticGeometry.mulInvariantExp_smul_circleGroupLieAlgebraGenerator`: the one-parameter
  subgroup of the generator is `Circle.exp`.

## References

* [John M. Lee, *Introduction to Smooth Manifolds*][Lee2013], 2nd ed., Chapter 20 (one-parameter
  subgroups and the exponential map of a Lie group).
-/

public section

noncomputable section

open Manifold TauCeti
open scoped Manifold ContDiff

namespace SymplecticGeometry

/-- The generator `TauCeti.circleGroupLieAlgebraGenerator` of the Lie algebra of `Circle` is
nonzero. -/
theorem circleGroupLieAlgebraGenerator_ne_zero : circleGroupLieAlgebraGenerator ≠ 0 := fun h ↦
  one_ne_zero (α := ℝ) <| circleGroupLieAlgebraEquiv_circleGroupLieAlgebraGenerator.symm.trans
    ((congrArg circleGroupLieAlgebraEquiv h).trans (map_zero _))

/-! The declarations below relate Tau Ceti's generator `circleGroupLieAlgebraGenerator` to its
coordinate `circleGroupLieAlgebraEquiv : EuclideanSpace ℝ (Fin 1) ≃L[ℝ] ℝ` and to its inverse, the
map `r ↦ r ξ₀` with `ξ₀` the generator. The space `EuclideanSpace ℝ (Fin 1)` is the model vector
space of the model with corners `𝓡 1`, which is `GroupLieAlgebra (𝓡 1) Circle` by definition: the
forms that the inverse is applied to by `SmoothForm.mapCoeff` need a normed coefficient space, and
the tangent space carries no norm. The generator is typed in the model vector space as
`circleLieGeneratorModel`, so that the scalar action in the values of the inverse is that of
`EuclideanSpace ℝ (Fin 1)`. -/

/-- Tau Ceti's generator `circleGroupLieAlgebraGenerator` of the Lie algebra of `Circle`, as an
element of `EuclideanSpace ℝ (Fin 1)`, the model vector space of the model with corners `𝓡 1`.
This is the same element, since `GroupLieAlgebra (𝓡 1) Circle` is that space by definition; only
its type differs, so that scalar multiples of it and equations about them are read in the model
vector space. -/
abbrev circleLieGeneratorModel : EuclideanSpace ℝ (Fin 1) :=
  circleGroupLieAlgebraGenerator

/-- A scalar multiple of `circleLieGeneratorModel` in `EuclideanSpace ℝ (Fin 1)` is the same
scalar multiple of `TauCeti.circleGroupLieAlgebraGenerator` in the Lie algebra
`GroupLieAlgebra (𝓡 1) Circle`. -/
theorem smul_circleLieGeneratorModel (r : ℝ) :
    r • circleLieGeneratorModel =
      (r • circleGroupLieAlgebraGenerator : GroupLieAlgebra (𝓡 1) Circle) :=
  rfl

/-- The inverse of Tau Ceti's `circleGroupLieAlgebraEquiv` sends `r` to `r • ξ₀`, a scalar
multiple in the model vector space, with `ξ₀ = circleLieGeneratorModel`. -/
theorem circleGroupLieAlgebraEquiv_symm_apply_eq_smul (r : ℝ) :
    circleGroupLieAlgebraEquiv.symm r = r • circleLieGeneratorModel := by
  rw [smul_circleLieGeneratorModel]
  conv_lhs => rw [← circleGroupLieAlgebraEquiv_smul_circleGroupLieAlgebraGenerator
    (circleGroupLieAlgebraEquiv.symm r), ContinuousLinearEquiv.apply_symm_apply]

/-- Tau Ceti's `circleGroupLieAlgebraEquiv` sends `r • ξ₀` to `r`, with
`ξ₀ = circleLieGeneratorModel`. -/
theorem circleGroupLieAlgebraEquiv_smul_circleLieGeneratorModel (r : ℝ) :
    circleGroupLieAlgebraEquiv (r • circleLieGeneratorModel) = r := by
  rw [← circleGroupLieAlgebraEquiv_symm_apply_eq_smul, ContinuousLinearEquiv.apply_symm_apply]

/-- Read in `ℂ` through the derivative at `1` of the inclusion `Circle → ℂ`, an element `ξ` of the
Lie algebra of `Circle` is `r i`, where `r` is the coordinate of `ξ` given by Tau Ceti's
`circleGroupLieAlgebraEquiv`. -/
theorem mvfderiv_coe_circle_eq_circleGroupLieAlgebraEquiv_smul_I
    (ξ : GroupLieAlgebra (𝓡 1) Circle) :
    mvfderiv (𝓡 1) (fun z : Circle ↦ (z : ℂ)) 1 ξ = circleGroupLieAlgebraEquiv ξ • Complex.I := by
  rw [← imCircleLieAlgebra_apply_eq_circleGroupLieAlgebraEquiv, mvfderiv_coe_circle_eq_smul_I]

/-- The Lie algebra of `Circle` is a real vector space of dimension one. -/
theorem finrank_groupLieAlgebra_circle :
    Module.finrank ℝ (GroupLieAlgebra (𝓡 1) Circle) = 1 :=
  (groupLieAlgebraEquivModelVectorSpace (I := 𝓡 1) (G := Circle)).finrank_eq.trans
    finrank_euclideanSpace_fin

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField in
/-- Tau Ceti's generator `circleExpGenerator` of `Circle.exp`, a left-invariant derivation, is
sent to `TauCeti.circleGroupLieAlgebraGenerator` by the identification of left-invariant derivations
with the tangent space at `1`. -/
theorem leftInvariantDerivationEquivGroupLieAlgebra_circleExpGenerator :
    leftInvariantDerivationEquivGroupLieAlgebra BoundarylessManifold.isInteriorPoint
      circleExpGenerator = TauCeti.circleGroupLieAlgebraGenerator := by
  have h := leftInvariantDerivationLinearIsometryEquivModelVectorSpace_circleLieAlgebraEquiv_symm 1
  rw [circleLieAlgebraEquiv_symm_one,
    leftInvariantDerivationLinearIsometryEquivModelVectorSpace_apply] at h
  rw [TauCeti.circleGroupLieAlgebraGenerator_eq_mfderiv]
  exact h

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField in
/-- The one-parameter subgroup of `Circle` generated by `TauCeti.circleGroupLieAlgebraGenerator` is
`Circle.exp`: `mulInvariantExp (t • TauCeti.circleGroupLieAlgebraGenerator) = Circle.exp t` for
every `t : ℝ`. -/
@[simp] theorem mulInvariantExp_smul_circleGroupLieAlgebraGenerator (t : ℝ) :
    mulInvariantExp (I := 𝓡 1) (G := Circle) (t •
        circleGroupLieAlgebraGenerator) = Circle.exp t := by
  rw [← leftInvariantDerivationEquivGroupLieAlgebra_circleExpGenerator, ← map_smul,
    ← lieExp_eq_mulInvariantExp, lieExp_circleExpGenerator]

end SymplecticGeometry

end
