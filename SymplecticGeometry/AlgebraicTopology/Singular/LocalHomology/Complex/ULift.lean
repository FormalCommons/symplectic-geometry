/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.LinearAlgebra.Complex.Orientation
public import SymplecticGeometry.Analysis.Complex.RadialProjection
public import SymplecticGeometry.AlgebraicTopology.SimplicialSet.Homology.Relative.RestrictScalars
public import SymplecticGeometry.AlgebraicTopology.Singular.Circle.ULift
public import SymplecticGeometry.AlgebraicTopology.Singular.RelativeMapCoefficients
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Linear.Basic
import SymplecticGeometry.AlgebraicTopology.Singular.Circle.MapCoefficients
import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.Orientation.Linear
import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.Orientation.Plane

/-!
# The local homology of `ULift ℂ` at the origin

This file carries
`SymplecticGeometry/AlgebraicTopology/Singular/LocalHomology/Complex/Basic.lean` to the complex
line lifted to an arbitrary universe, `ULift.{u} ℂ`, oriented by `Complex.orientation` carried
along `ContinuousLinearEquiv.ulift`. The oriented local homology isomorphism
`H₂(ULift ℂ, ULift ℂ ∖ {0}; A) ≅ A` of the identity chart is the connecting morphism of the pair,
followed by radial projection `Circle.uliftRadialProjection` onto `ULift Circle` and by the
identification `Circle.uliftSingularHomologyOneIso` of `H₁(ULift Circle; A)` with `A`. With
integral coefficients, a class of `H₂(ULift ℂ, ULift ℂ ∖ {0}; ℤ)` is therefore the integer that
this composite gives it, times the local orientation selected by the orientation.

This is the case `p = 0`, `φ = id` of the description of the oriented local homology isomorphism
of a plane through `ULift Circle`
(`TauCeti.singularHomologyComplSingletonIsoOfOrientation_refl_hom_eq_uliftRadialProjectionAt`).

## Main results

* `SymplecticGeometry.singularHomologyComplSingletonIsoOfOrientation_ulift_refl_zero_hom`: the
  oriented local homology isomorphism of the identity chart of `ULift ℂ` at `0`, read through the
  connecting morphism and radial projection in `H₁(ULift Circle; A) ≅ A`.
* `SymplecticGeometry.eq_zsmul_localOrientation_ulift_complexOrientation`: a class of
  `H₂(ULift ℂ, ULift ℂ ∖ {0}; ℤ)` that this composite sends to `k` is `k` times the local
  orientation.
* `SymplecticGeometry.singularHomologyδ_ulift_uliftRadialProjection_functor_naturality` and
  `SymplecticGeometry.singularHomologyδ_ulift_uliftRadialProjection_restrictScalars_naturality`:
  the composite commutes with an exact functor of coefficients and with a change of rings.
* `SymplecticGeometry.singularHomologyδ_ulift_uliftRadialProjection_intCastHomologyMap` and
  `SymplecticGeometry.singularHomologyδ_ulift_uliftRadialProjection_homologyπ_intCastCyclesMap`:
  it commutes with the cast of integral coefficients to a ring `K`, on classes and on relative
  cycles. The degree of an integral class, computed with coefficients in a ring, is its integral
  degree cast to that ring.

The change of coefficients is handled one factor of the composite at a time: the connecting
morphism (`TopPair.map_singularHomologyδ_comp_singularHomologyFunctorObjCompIso_hom` and Tau
Ceti's `TopPair.singularHomologyδ_coefficient_naturality`), the map of radial projection, and
`Circle.uliftSingularHomologyOneIso` (`Circle.uliftSingularHomologyOneIso_hom_functor_naturality`
and `Circle.uliftSingularHomologyOneIso_hom_coefficient_naturality`). The case of a change of rings
follows the proof of `Circle.uliftSingularHomologyOneIso_hom_restrictScalars_naturality`.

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

/-- **The oriented local homology isomorphism of `ULift ℂ` through `ULift Circle`.** Orient
`ULift.{u} ℂ` by `Complex.orientation` carried along `ContinuousLinearEquiv.ulift`. The isomorphism
`H₂(ULift ℂ, ULift ℂ ∖ {0}; A) ≅ A` of the identity chart is the connecting morphism of the pair
`(ULift ℂ, ULift ℂ ∖ {0})`, followed by the map of radial projection
`Circle.uliftRadialProjection` onto `ULift Circle` on `H₁`, and by
`Circle.uliftSingularHomologyOneIso`. -/
theorem singularHomologyComplSingletonIsoOfOrientation_ulift_refl_zero_hom :
    (singularHomologyComplSingletonIsoOfOrientation A (OpenPartialHomeomorph.refl (ULift.{u} ℂ))
        (OpenPartialHomeomorph.mem_refl_source 0) (n := 1)
        (Complex.orientation.map (Fin 2)
          (ContinuousLinearEquiv.ulift : ULift.{u} ℂ ≃L[ℝ] ℂ).symm.toLinearEquiv)
        (finrank_ulift.trans Complex.finrank_real_complex)).hom =
      (TopPair.ofSubset ({0}ᶜ : Set (TopCat.of (ULift.{u} ℂ)))).singularHomologyδ A 2 1 rfl ≫
        ((singularHomologyFunctor C 1).obj A).map
          (TopCat.ofHom Circle.uliftRadialProjection.{u}) ≫
        (Circle.uliftSingularHomologyOneIso.{u} A).hom := by
  rw [← Circle.uliftRadialProjectionAt_refl_zero]
  exact singularHomologyComplSingletonIsoOfOrientation_refl_hom_eq_uliftRadialProjectionAt A _ _ 0
    _ (by simp)

/-- **A class of the local homology of `ULift ℂ` is its degree times the local orientation.**
Orient `ULift.{u} ℂ` by `Complex.orientation` carried along `ContinuousLinearEquiv.ulift`, and let
`x` be a class of `H₂(ULift ℂ, ULift ℂ ∖ {0}; ℤ)` that the connecting morphism of the pair,
followed by radial projection `Circle.uliftRadialProjection` onto `ULift Circle` and
`Circle.uliftSingularHomologyOneIso`, sends to `k`. Then `x` is `k` times the local orientation of
`ULift ℂ` at the origin selected by this orientation. -/
theorem eq_zsmul_localOrientation_ulift_complexOrientation
    (x : ((TopPair.ofSubset ({0}ᶜ : Set (TopCat.of (ULift.{u} ℂ)))).singularHomology
      (ModuleCat.of ℤ (ULift.{u} ℤ)) 2 : ModuleCat.{u} ℤ)) (k : ℤ)
    (hx : ((Circle.uliftSingularHomologyOneIso.{u} (ModuleCat.of ℤ (ULift.{u} ℤ))).hom
      (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj (ModuleCat.of ℤ (ULift.{u} ℤ))).map
        (TopCat.ofHom Circle.uliftRadialProjection.{u})
        ((TopPair.ofSubset ({0}ᶜ : Set (TopCat.of (ULift.{u} ℂ)))).singularHomologyδ
          (ModuleCat.of ℤ (ULift.{u} ℤ)) 2 1 rfl x))).down = k) :
    x = k • ((Complex.orientation.map (Fin 2)
      (ContinuousLinearEquiv.ulift : ULift.{u} ℂ ≃L[ℝ] ℂ).symm.toLinearEquiv).localOrientation
        (finrank_ulift.trans Complex.finrank_real_complex)).val := by
  have he := ConcreteCategory.congr_hom
    (singularHomologyComplSingletonIsoOfOrientation_ulift_refl_zero_hom.{u}
      (ModuleCat.of ℤ (ULift.{u} ℤ))) x
  rw [← hx]
  -- `he` evaluates the composite of the three morphisms at `x`, the goal applies them one after
  -- the other. `ConcreteCategory.comp_apply` cannot rewrite one into the other, since the
  -- subspace of the pair is written as `(ofSubset {0}ᶜ).snd` in one and as the source of radial
  -- projection in the other, so the two are matched by `exact`.
  exact (Orientation.eq_zsmul_localOrientation _ _ x).trans (congrArg (fun y ↦ y.down • _) he)

section Coefficients

/-! ### The degree under a change of coefficients -/

variable {D : Type v'} [Category.{w'} D] [HasCoproducts.{u} D] [Abelian D] (F : C ⥤ D)
  [F.Additive] [∀ T : Type u, PreservesColimitsOfShape (Discrete T) F] [F.PreservesHomology]

/-- **The degree on `H₂(ULift ℂ, ULift ℂ ∖ {0})` commutes with an exact functor of
coefficients.** For an additive functor `F` that preserves coproducts and homology, the
identification `F (H₂(ULift ℂ, ULift ℂ ∖ {0}; A)) ≅ H₂(ULift ℂ, ULift ℂ ∖ {0}; F A)` followed by
the composite of the connecting morphism, radial projection `Circle.uliftRadialProjection` on `H₁`
and `Circle.uliftSingularHomologyOneIso` with coefficients `F A` is `F` applied to the same
composite with coefficients `A`. -/
theorem singularHomologyδ_ulift_uliftRadialProjection_functor_naturality :
    ((TopPair.ofSubset ({0}ᶜ : Set (TopCat.of (ULift.{u} ℂ)))).singularHomologyMapCoefficientsIso
        F A 2).hom ≫
      (TopPair.ofSubset ({0}ᶜ : Set (TopCat.of (ULift.{u} ℂ)))).singularHomologyδ (F.obj A) 2 1
          rfl ≫
        ((singularHomologyFunctor D 1).obj (F.obj A)).map
          (TopCat.ofHom Circle.uliftRadialProjection.{u}) ≫
        (Circle.uliftSingularHomologyOneIso.{u} (F.obj A)).hom =
      F.map ((TopPair.ofSubset ({0}ᶜ : Set (TopCat.of (ULift.{u} ℂ)))).singularHomologyδ A 2 1
          rfl ≫
        ((singularHomologyFunctor C 1).obj A).map
          (TopCat.ofHom Circle.uliftRadialProjection.{u}) ≫
        (Circle.uliftSingularHomologyOneIso.{u} A).hom) := by
  -- The source of radial projection is the subspace of the pair, written differently, so `rw`
  -- cannot rewrite inside these composites; the steps are composed as terms.
  refine (Category.assoc _ _ _).symm.trans <| (congrArg (· ≫ _)
    (TopPair.map_singularHomologyδ_comp_singularHomologyFunctorObjCompIso_hom F A _ 2 1
      rfl).symm).trans <| (Category.assoc _ _ _).trans <| (congrArg (_ ≫ ·) ?_).trans
    (F.map_comp _ _).symm
  exact ((F.singularHomologyFunctorObjCompIso A 1).hom.naturality_assoc _ _).symm.trans
    ((congrArg (_ ≫ ·) (Circle.uliftSingularHomologyOneIso_hom_functor_naturality F A)).trans
      (F.map_comp _ _).symm)

variable {R : Type*} {S : Type*} [Ring R] [Ring S] (f : R →+* S) {M : ModuleCat.{u} R}
  {N : ModuleCat.{u} S} (g : M ⟶ (ModuleCat.restrictScalars f).obj N)

/-- **The degree on `H₂(ULift ℂ, ULift ℂ ∖ {0})` commutes with a change of rings.** For a ring
homomorphism `f : R →+* S` and an `R`-linear map `g : M ⟶ f^* N`, the change of coefficients
along `g` on relative homology (`SSetPair.restrictScalarsHomologyMap`), followed by the
restriction of scalars of the composite of the connecting morphism, radial projection
`Circle.uliftRadialProjection` on `H₁` and `Circle.uliftSingularHomologyOneIso` with coefficients
`N`, is the same composite with coefficients `M` followed by `g`. -/
theorem singularHomologyδ_ulift_uliftRadialProjection_restrictScalars_naturality :
    SSetPair.restrictScalarsHomologyMap f g
        (TopPair.toSSetPair.obj (TopPair.ofSubset ({0}ᶜ : Set (TopCat.of (ULift.{u} ℂ))))) 2 ≫
      (ModuleCat.restrictScalars f).map
        ((TopPair.ofSubset ({0}ᶜ : Set (TopCat.of (ULift.{u} ℂ)))).singularHomologyδ N 2 1 rfl ≫
          ((singularHomologyFunctor (ModuleCat.{u} S) 1).obj N).map
            (TopCat.ofHom Circle.uliftRadialProjection.{u}) ≫
          (Circle.uliftSingularHomologyOneIso.{u} N).hom) =
      (TopPair.ofSubset ({0}ᶜ : Set (TopCat.of (ULift.{u} ℂ)))).singularHomologyδ M 2 1 rfl ≫
        ((singularHomologyFunctor (ModuleCat.{u} R) 1).obj M).map
          (TopCat.ofHom Circle.uliftRadialProjection.{u}) ≫
        (Circle.uliftSingularHomologyOneIso.{u} M).hom ≫ g := by
  rw [SSetPair.restrictScalarsHomologyMap_eq_homologyMap_comp_homologyMapCoefficientsIso_inv,
    ← TopPair.singularHomologyMapCoefficientsIso_def,
    ← singularHomologyδ_ulift_uliftRadialProjection_functor_naturality, Category.assoc,
    Iso.inv_hom_id_assoc, ← TopPair.singularHomologyCoefficientMap_def]
  -- As above, the steps through the source of radial projection are composed as terms.
  exact (Category.assoc _ _ _).symm.trans <| (congrArg (· ≫ _)
    (TopPair.singularHomologyδ_coefficient_naturality g _ 2 1 rfl).symm).trans <|
    (Category.assoc _ _ _).trans <| (congrArg (_ ≫ ·)
      ((((singularHomologyFunctor (ModuleCat.{u} R) 1).map g).naturality_assoc _ _).symm.trans
        (congrArg (_ ≫ ·) (Circle.uliftSingularHomologyOneIso_hom_coefficient_naturality g))))

variable (K : Type u) [Ring K]

/-- **The degree on `H₂(ULift ℂ, ULift ℂ ∖ {0})` commutes with the cast of integers to a ring.**
Let `z` be an integral class of `H₂(ULift ℂ, ULift ℂ ∖ {0})`, with coefficients in the `ℤ`-module
`ULift ℤ`, that the connecting morphism, radial projection `Circle.uliftRadialProjection` on `H₁`
and `Circle.uliftSingularHomologyOneIso` send to the integer `m`. Then the same composite with
coefficients in the ring `K` sends the class `z` cast to `K` (`SSetPair.intCastHomologyMap`) to
`(m : K)`. -/
theorem singularHomologyδ_ulift_uliftRadialProjection_intCastHomologyMap
    (z : ((TopPair.ofSubset ({0}ᶜ : Set (TopCat.of (ULift.{u} ℂ)))).singularHomology
      (ModuleCat.of ℤ (ULift.{u} ℤ)) 2 : ModuleCat.{u} ℤ)) :
    (Circle.uliftSingularHomologyOneIso.{u} (ModuleCat.of K K)).hom
        (((singularHomologyFunctor (ModuleCat.{u} K) 1).obj (ModuleCat.of K K)).map
          (TopCat.ofHom Circle.uliftRadialProjection.{u})
          ((TopPair.ofSubset ({0}ᶜ : Set (TopCat.of (ULift.{u} ℂ)))).singularHomologyδ
            (ModuleCat.of K K) 2 1 rfl
            (SSetPair.intCastHomologyMap K
              (TopPair.toSSetPair.obj (TopPair.ofSubset ({0}ᶜ : Set (TopCat.of (ULift.{u} ℂ)))))
              2 z))) =
      (((Circle.uliftSingularHomologyOneIso.{u} (ModuleCat.of ℤ (ULift.{u} ℤ))).hom
        (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj (ModuleCat.of ℤ (ULift.{u} ℤ))).map
          (TopCat.ofHom Circle.uliftRadialProjection.{u})
          ((TopPair.ofSubset ({0}ᶜ : Set (TopCat.of (ULift.{u} ℂ)))).singularHomologyδ
            (ModuleCat.of ℤ (ULift.{u} ℤ)) 2 1 rfl z))).down : K) := by
  have h := ConcreteCategory.congr_hom
    (singularHomologyδ_ulift_uliftRadialProjection_restrictScalars_naturality (algebraMap ℤ K)
      (ModuleCat.uliftUnitToRestrictScalarsMax (algebraMap ℤ K))) z
  rw [SSetPair.intCastHomologyMap_def]
  -- The composites in `h` pass through the subspace of the pair and through `H₁` written in two
  -- ways, so `rw` cannot apply `ConcreteCategory.comp_apply` to them; applied as terms, the
  -- lemmas unify up to these definitions.
  refine Eq.trans ?_ (h.trans ?_)
  · exact (ConcreteCategory.comp_apply _ _ _).symm
  · refine (ConcreteCategory.comp_apply _ _ _).trans <| (ConcreteCategory.comp_apply _ _ _).trans <|
      (ConcreteCategory.comp_apply _ _ _).trans ?_
    -- The goal is an equation in the carrier of the restriction of scalars, which has no `Ring`
    -- instance: elaborate the two lemmas without the goal as expected type, so that the cast in
    -- `eq_intCast` is the one of `K`.
    exact ((ModuleCat.uliftUnitToRestrictScalarsMax_apply _ _).trans
      (eq_intCast (algebraMap ℤ K) _) :)

/-- **The degree of a relative cycle commutes with the cast of integers to a ring.** Let `z` be an
integral relative `2`-cycle of `(ULift ℂ, ULift ℂ ∖ {0})`, with coefficients in the `ℤ`-module
`ULift ℤ`, whose class the connecting morphism, radial projection `Circle.uliftRadialProjection`
on `H₁` and `Circle.uliftSingularHomologyOneIso` send to the integer `m`. Then the same composite
with coefficients in the ring `K` sends the class of `z` with its coefficients cast to `K`
(`SSetPair.intCastCyclesMap`) to `(m : K)`. -/
theorem singularHomologyδ_ulift_uliftRadialProjection_homologyπ_intCastCyclesMap
    (z : ((TopPair.toSSetPair.obj
      (TopPair.ofSubset ({0}ᶜ : Set (TopCat.of (ULift.{u} ℂ))))).chainComplex
        (ModuleCat.of ℤ (ULift.{u} ℤ))).cycles 2) :
    (Circle.uliftSingularHomologyOneIso.{u} (ModuleCat.of K K)).hom
        (((singularHomologyFunctor (ModuleCat.{u} K) 1).obj (ModuleCat.of K K)).map
          (TopCat.ofHom Circle.uliftRadialProjection.{u})
          ((TopPair.ofSubset ({0}ᶜ : Set (TopCat.of (ULift.{u} ℂ)))).singularHomologyδ
            (ModuleCat.of K K) 2 1 rfl
            (((TopPair.toSSetPair.obj
              (TopPair.ofSubset ({0}ᶜ : Set (TopCat.of (ULift.{u} ℂ))))).chainComplex
                (ModuleCat.of K K)).homologyπ 2
              (SSetPair.intCastCyclesMap K
                (TopPair.toSSetPair.obj (TopPair.ofSubset ({0}ᶜ : Set (TopCat.of (ULift.{u} ℂ)))))
                2 z)))) =
      (((Circle.uliftSingularHomologyOneIso.{u} (ModuleCat.of ℤ (ULift.{u} ℤ))).hom
        (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj (ModuleCat.of ℤ (ULift.{u} ℤ))).map
          (TopCat.ofHom Circle.uliftRadialProjection.{u})
          ((TopPair.ofSubset ({0}ᶜ : Set (TopCat.of (ULift.{u} ℂ)))).singularHomologyδ
            (ModuleCat.of ℤ (ULift.{u} ℤ)) 2 1 rfl
            (((TopPair.toSSetPair.obj
              (TopPair.ofSubset ({0}ᶜ : Set (TopCat.of (ULift.{u} ℂ))))).chainComplex
                (ModuleCat.of ℤ (ULift.{u} ℤ))).homologyπ 2 z)))).down : K) := by
  convert singularHomologyδ_ulift_uliftRadialProjection_intCastHomologyMap K _ using 4
  -- The class of the cast cycle is the cast class (`SSetPair.homologyπ_intCastHomologyMap`), read
  -- in the restriction of scalars; composites are evaluated as terms, as above.
  exact congrArg _ (congrArg _ (((ConcreteCategory.congr_hom
    (SSetPair.homologyπ_intCastHomologyMap (k := K) _ 2) z).trans
      (ConcreteCategory.comp_apply _ _ _)).symm.trans (ConcreteCategory.comp_apply _ _ _)))

end Coefficients

end SymplecticGeometry

end
