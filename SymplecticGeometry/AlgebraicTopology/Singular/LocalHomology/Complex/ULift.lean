/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.LinearAlgebra.Complex.Orientation
public import SymplecticGeometry.Analysis.Complex.RadialProjection
public import SymplecticGeometry.AlgebraicTopology.SimplicialSet.Homology.Relative.RestrictScalars
public import SymplecticGeometry.AlgebraicTopology.Singular.Circle.ULift.Basic
public import SymplecticGeometry.AlgebraicTopology.Singular.RelativeMapCoefficients
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Linear.Basic
import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.Orientation.Linear
import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.Orientation.MapCoefficients
import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.Orientation.Plane

/-!
# The local homology of `ULift ℂ` at the origin

This file carries
`SymplecticGeometry/AlgebraicTopology/Singular/LocalHomology/Complex/Basic.lean` to the complex
line lifted to an arbitrary universe, `ULift.{u} ℂ`, oriented by `Complex.orientation` carried
along `ContinuousLinearEquiv.ulift`. The oriented local homology isomorphism
`H₂(ULift ℂ, ULift ℂ ∖ {0}; A) ≅ A` of the identity chart is the degree
`SymplecticGeometry.uliftComplexLocalDegree A`: the connecting morphism of the pair, followed by
radial projection `Circle.uliftRadialProjection` onto `ULift Circle` and by the identification
`Circle.uliftSingularHomologyOneIso` of `H₁(ULift Circle; A)` with `A`. With integral
coefficients, a class of `H₂(ULift ℂ, ULift ℂ ∖ {0}; ℤ)` is therefore its degree times the local
orientation selected by the orientation.

This is the case `p = 0`, `φ = id` of the description of the oriented local homology isomorphism
of a plane through `ULift Circle`
(`TauCeti.singularHomologyComplSingletonIsoOfOrientation_refl_hom_eq_uliftRadialProjectionAt`).

## Main definitions

* `SymplecticGeometry.uliftComplexLocalDegree`: the degree `H₂(ULift ℂ, ULift ℂ ∖ {0}; A) ⟶ A`.

## Main results

* `SymplecticGeometry.singularHomologyComplSingletonIsoOfOrientation_ulift_refl_zero_hom`: the
  oriented local homology isomorphism of the identity chart of `ULift ℂ` at `0` is the degree.
* `SymplecticGeometry.eq_zsmul_localOrientation_ulift_complexOrientation`: a class of
  `H₂(ULift ℂ, ULift ℂ ∖ {0}; ℤ)` of degree `k` is `k` times the local orientation.
* `SymplecticGeometry.uliftComplexLocalDegree_functor_naturality` and
  `SymplecticGeometry.uliftComplexLocalDegree_restrictScalars_naturality`: the degree commutes
  with an exact functor of coefficients and with a change of rings.
* `SymplecticGeometry.uliftComplexLocalDegree_intCastHomologyMap` and
  `SymplecticGeometry.uliftComplexLocalDegree_homologyπ_intCastCyclesMap`: it commutes with the
  cast of integral coefficients to a ring `K`, on classes and on relative cycles. The degree of an
  integral class, computed with coefficients in a ring, is its integral degree cast to that ring.

The results on a change of coefficients are those of the oriented local homology isomorphism of
any oriented chart
(`TauCeti.singularHomologyComplSingletonIsoOfOrientation_hom_functor_naturality`,
`TauCeti.singularHomologyComplSingletonIsoOfOrientation_hom_restrictScalars_naturality` and
`TauCeti.singularHomologyComplSingletonIsoOfOrientation_hom_intCastHomologyMap`), read through
`SymplecticGeometry.singularHomologyComplSingletonIsoOfOrientation_ulift_refl_zero_hom`.

## References

* [A. Hatcher, *Algebraic Topology*][Hatcher2002]
  ([free copy](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf)), Section 2.1 (the long exact
  sequence of a pair), Section 3.3 (local orientations) and Section 3.A (change of coefficients).
-/

public section

noncomputable section

open CategoryTheory Limits TauCeti AlgebraicTopology Module

namespace SymplecticGeometry

universe u v w v' w'

variable {C : Type v} [Category.{w} C] [HasCoproducts.{u} C] [Abelian C] (A : C)

/-- **The degree on the local homology of `ULift ℂ` at the origin.** The morphism
`H₂(ULift ℂ, ULift ℂ ∖ {0}; A) ⟶ A` given by the connecting morphism of the pair
`(ULift ℂ, ULift ℂ ∖ {0})`, followed by the map of radial projection
`Circle.uliftRadialProjection` onto `ULift Circle` on `H₁`, and by
`Circle.uliftSingularHomologyOneIso`. It is the oriented local homology isomorphism of the
identity chart
(`singularHomologyComplSingletonIsoOfOrientation_ulift_refl_zero_hom`). -/
def uliftComplexLocalDegree :
    (TopPair.ofSubset (X := TopCat.of (ULift.{u} ℂ)) ({0}ᶜ : Set (ULift.{u} ℂ))).singularHomology
      A 2 ⟶ A :=
  (TopPair.ofSubset (X := TopCat.of (ULift.{u} ℂ)) ({0}ᶜ : Set (ULift.{u} ℂ))).singularHomologyδ
      A 2 1 rfl ≫
    ((singularHomologyFunctor C 1).obj A).map (TopCat.ofHom Circle.uliftRadialProjection.{u}) ≫
    (Circle.uliftSingularHomologyOneIso.{u} A).hom

theorem uliftComplexLocalDegree_def :
    uliftComplexLocalDegree.{u} A =
      ((TopPair.ofSubset (X := TopCat.of (ULift.{u} ℂ)) ({0}ᶜ : Set (ULift.{u} ℂ)))
          |>.singularHomologyδ A 2 1 rfl) ≫
        ((singularHomologyFunctor C 1).obj A).map
          (TopCat.ofHom Circle.uliftRadialProjection.{u}) ≫
        (Circle.uliftSingularHomologyOneIso.{u} A).hom :=
  (rfl)

/-- The degree of a class with coefficients in a module: apply the connecting morphism of the pair,
then the map of `Circle.uliftRadialProjection` on `H₁`, then `Circle.uliftSingularHomologyOneIso`.
It is the elementwise form of `uliftComplexLocalDegree_def`. -/
theorem uliftComplexLocalDegree_apply {R : Type u} [Ring R] (M : ModuleCat.{u} R)
    (x : ((TopPair.ofSubset (X := TopCat.of (ULift.{u} ℂ)) ({0}ᶜ : Set (ULift.{u} ℂ)))
      |>.singularHomology M 2 : ModuleCat.{u} R)) :
    uliftComplexLocalDegree.{u} M x =
      (Circle.uliftSingularHomologyOneIso.{u} M).hom
        (((singularHomologyFunctor (ModuleCat.{u} R) 1).obj M).map
          (TopCat.ofHom Circle.uliftRadialProjection.{u})
          ((TopPair.ofSubset (X := TopCat.of (ULift.{u} ℂ)) ({0}ᶜ : Set (ULift.{u} ℂ)))
            |>.singularHomologyδ M 2 1 rfl x)) :=
  (rfl)

/-- **The oriented local homology isomorphism of `ULift ℂ` is the degree.** Orient
`ULift.{u} ℂ` by `Complex.orientation` carried along `ContinuousLinearEquiv.ulift`. The isomorphism
`H₂(ULift ℂ, ULift ℂ ∖ {0}; A) ≅ A` of the identity chart is `uliftComplexLocalDegree A`: the
connecting morphism of the pair, followed by radial projection onto `ULift Circle` on `H₁` and by
`Circle.uliftSingularHomologyOneIso`. -/
theorem singularHomologyComplSingletonIsoOfOrientation_ulift_refl_zero_hom :
    (singularHomologyComplSingletonIsoOfOrientation A (OpenPartialHomeomorph.refl (ULift.{u} ℂ))
        (OpenPartialHomeomorph.mem_refl_source 0) (n := 1)
        (Complex.orientation.map (Fin 2)
          (ContinuousLinearEquiv.ulift : ULift.{u} ℂ ≃L[ℝ] ℂ).symm.toLinearEquiv)
        (finrank_ulift.trans Complex.finrank_real_complex)).hom =
      uliftComplexLocalDegree.{u} A := by
  rw [uliftComplexLocalDegree_def, ← Circle.uliftRadialProjectionAt_refl_zero]
  exact singularHomologyComplSingletonIsoOfOrientation_refl_hom_eq_uliftRadialProjectionAt A _ _ 0
    _ (by simp)

/-- **A class of the local homology of `ULift ℂ` is its degree times the local orientation.**
Orient `ULift.{u} ℂ` by `Complex.orientation` carried along `ContinuousLinearEquiv.ulift`, and let
`x` be a class of `H₂(ULift ℂ, ULift ℂ ∖ {0}; ℤ)` of degree `k` (`uliftComplexLocalDegree`). Then
`x` is `k` times the local orientation of `ULift ℂ` at the origin selected by this orientation. -/
theorem eq_zsmul_localOrientation_ulift_complexOrientation
    (x : ((TopPair.ofSubset (X := TopCat.of (ULift.{u} ℂ)) ({0}ᶜ : Set (ULift.{u} ℂ)))
      |>.singularHomology (ModuleCat.of ℤ (ULift.{u} ℤ)) 2 : ModuleCat.{u} ℤ)) (k : ℤ)
    (hx : (uliftComplexLocalDegree.{u} (ModuleCat.of ℤ (ULift.{u} ℤ)) x).down = k) :
    x = k • ((Complex.orientation.map (Fin 2)
      (ContinuousLinearEquiv.ulift : ULift.{u} ℂ ≃L[ℝ] ℂ).symm.toLinearEquiv).localOrientation
        (finrank_ulift.trans Complex.finrank_real_complex)).val := by
  rw [Orientation.eq_zsmul_localOrientation _ _ x,
    singularHomologyComplSingletonIsoOfOrientation_ulift_refl_zero_hom, hx]

section Coefficients

/-! ### The degree under a change of coefficients -/

variable {D : Type v'} [Category.{w'} D] [HasCoproducts.{u} D] [Abelian D] (F : C ⥤ D)
  [F.Additive] [∀ T : Type u, PreservesColimitsOfShape (Discrete T) F] [F.PreservesHomology]

/-- **The degree on `H₂(ULift ℂ, ULift ℂ ∖ {0})` commutes with an exact functor of
coefficients.** For an additive functor `F` that preserves coproducts and homology, the
identification `F (H₂(ULift ℂ, ULift ℂ ∖ {0}; A)) ≅ H₂(ULift ℂ, ULift ℂ ∖ {0}; F A)` followed by
the degree with coefficients `F A` is `F` applied to the degree with coefficients `A`. -/
theorem uliftComplexLocalDegree_functor_naturality :
    ((TopPair.ofSubset (X := TopCat.of (ULift.{u} ℂ)) ({0}ᶜ : Set (ULift.{u} ℂ)))
        |>.singularHomologyMapCoefficientsIso F A 2).hom ≫ uliftComplexLocalDegree.{u} (F.obj A) =
      F.map (uliftComplexLocalDegree.{u} A) := by
  simpa only [singularHomologyComplSingletonIsoOfOrientation_ulift_refl_zero_hom] using
    singularHomologyComplSingletonIsoOfOrientation_hom_functor_naturality F A
      (OpenPartialHomeomorph.refl (ULift.{u} ℂ)) (OpenPartialHomeomorph.mem_refl_source 0)
      (n := 1) (Complex.orientation.map (Fin 2)
        (ContinuousLinearEquiv.ulift : ULift.{u} ℂ ≃L[ℝ] ℂ).symm.toLinearEquiv)
      (finrank_ulift.trans Complex.finrank_real_complex)

variable {R : Type*} {S : Type*} [Ring R] [Ring S] (f : R →+* S) {M : ModuleCat.{u} R}
  {N : ModuleCat.{u} S} (g : M ⟶ (ModuleCat.restrictScalars f).obj N)

/-- **The degree on `H₂(ULift ℂ, ULift ℂ ∖ {0})` commutes with a change of rings.** For a ring
homomorphism `f : R →+* S` and an `R`-linear map `g : M ⟶ f^* N`, the change of coefficients
along `g` on relative homology (`SSetPair.restrictScalarsHomologyMap`), followed by the
restriction of scalars of the degree with coefficients `N`, is the degree with coefficients `M`
followed by `g`. -/
theorem uliftComplexLocalDegree_restrictScalars_naturality :
    SSetPair.restrictScalarsHomologyMap f g
        (TopPair.toSSetPair.obj
          (TopPair.ofSubset (X := TopCat.of (ULift.{u} ℂ)) ({0}ᶜ : Set (ULift.{u} ℂ)))) 2 ≫
      (ModuleCat.restrictScalars f).map (uliftComplexLocalDegree.{u} N) =
      uliftComplexLocalDegree.{u} M ≫ g := by
  simpa only [singularHomologyComplSingletonIsoOfOrientation_ulift_refl_zero_hom] using
    singularHomologyComplSingletonIsoOfOrientation_hom_restrictScalars_naturality f g
      (OpenPartialHomeomorph.refl (ULift.{u} ℂ)) (OpenPartialHomeomorph.mem_refl_source 0)
      (n := 1) (Complex.orientation.map (Fin 2)
        (ContinuousLinearEquiv.ulift : ULift.{u} ℂ ≃L[ℝ] ℂ).symm.toLinearEquiv)
      (finrank_ulift.trans Complex.finrank_real_complex)

variable (K : Type u) [Ring K]

/-- **The degree on `H₂(ULift ℂ, ULift ℂ ∖ {0})` commutes with the cast of integers to a ring.**
Let `z` be an integral class of `H₂(ULift ℂ, ULift ℂ ∖ {0})`, with coefficients in the `ℤ`-module
`ULift ℤ`, of degree `m`. Then the degree with coefficients in the ring `K` sends the class `z`
cast to `K` (`SSetPair.intCastHomologyMap`) to `(m : K)`. -/
theorem uliftComplexLocalDegree_intCastHomologyMap
    (z : ((TopPair.ofSubset (X := TopCat.of (ULift.{u} ℂ)) ({0}ᶜ : Set (ULift.{u} ℂ)))
      |>.singularHomology (ModuleCat.of ℤ (ULift.{u} ℤ)) 2 : ModuleCat.{u} ℤ)) :
    uliftComplexLocalDegree.{u} (ModuleCat.of K K)
        (SSetPair.intCastHomologyMap K
          (TopPair.toSSetPair.obj
            (TopPair.ofSubset (X := TopCat.of (ULift.{u} ℂ)) ({0}ᶜ : Set (ULift.{u} ℂ)))) 2 z) =
      ((uliftComplexLocalDegree.{u} (ModuleCat.of ℤ (ULift.{u} ℤ)) z).down : K) := by
  simpa only [singularHomologyComplSingletonIsoOfOrientation_ulift_refl_zero_hom] using
    singularHomologyComplSingletonIsoOfOrientation_hom_intCastHomologyMap K
      (OpenPartialHomeomorph.refl (ULift.{u} ℂ)) (OpenPartialHomeomorph.mem_refl_source 0)
      (n := 1) (Complex.orientation.map (Fin 2)
        (ContinuousLinearEquiv.ulift : ULift.{u} ℂ ≃L[ℝ] ℂ).symm.toLinearEquiv)
      (finrank_ulift.trans Complex.finrank_real_complex) z

/-- **The degree of a relative cycle commutes with the cast of integers to a ring.** Let `z` be an
integral relative `2`-cycle of `(ULift ℂ, ULift ℂ ∖ {0})`, with coefficients in the `ℤ`-module
`ULift ℤ`, whose class has degree `m`. Then the degree with coefficients in the ring `K` sends the
class of `z` with its coefficients cast to `K` (`SSetPair.intCastCyclesMap`) to `(m : K)`. -/
theorem uliftComplexLocalDegree_homologyπ_intCastCyclesMap
    (z : ((TopPair.toSSetPair.obj
      (TopPair.ofSubset (X := TopCat.of (ULift.{u} ℂ)) ({0}ᶜ : Set (ULift.{u} ℂ))))
        |>.chainComplex
        (ModuleCat.of ℤ (ULift.{u} ℤ))).cycles 2) :
    uliftComplexLocalDegree.{u} (ModuleCat.of K K)
        (((TopPair.toSSetPair.obj
          (TopPair.ofSubset (X := TopCat.of (ULift.{u} ℂ)) ({0}ᶜ : Set (ULift.{u} ℂ))))
            |>.chainComplex
            (ModuleCat.of K K)).homologyπ 2
          (SSetPair.intCastCyclesMap K
            (TopPair.toSSetPair.obj
              (TopPair.ofSubset (X := TopCat.of (ULift.{u} ℂ)) ({0}ᶜ : Set (ULift.{u} ℂ)))) 2 z)) =
      ((uliftComplexLocalDegree.{u} (ModuleCat.of ℤ (ULift.{u} ℤ))
        (((TopPair.toSSetPair.obj
          (TopPair.ofSubset (X := TopCat.of (ULift.{u} ℂ)) ({0}ᶜ : Set (ULift.{u} ℂ))))
            |>.chainComplex
            (ModuleCat.of ℤ (ULift.{u} ℤ))).homologyπ 2 z)).down : K) := by
  rw [← uliftComplexLocalDegree_intCastHomologyMap]
  -- The class of the cast cycle is the cast class, read in the restriction of scalars.
  exact congrArg _ ((SSetPair.homologyπ_intCastHomologyMap_apply (k := K) _ 2 z).trans
    (ModuleCat.restrictScalars.map_apply _ _ _)).symm

end Coefficients

end SymplecticGeometry

end
