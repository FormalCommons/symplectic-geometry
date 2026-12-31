/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.Circle.ULift.Basic
public import SymplecticGeometry.AlgebraicTopology.Singular.ReducedMapCoefficients
public import SymplecticGeometry.AlgebraicTopology.SimplicialSet.Homology.RestrictScalars
import SymplecticGeometry.AlgebraicTopology.Singular.SphereMapCoefficients
import TauCeti.AlgebraicTopology.Singular.Coefficients.Disk

/-!
# The first homology of the circle under a change of coefficients

`Circle.uliftSingularHomologyOneIso` identifies `H₁(ULift Circle; A)` with the coefficient object
`A`. This file shows that the identification commutes with every change of coefficients:

* with the map induced by a morphism `φ : A ⟶ A'` of coefficients in one category
  (`Circle.uliftSingularHomologyOneIso_hom_coefficient_naturality`);
* with an exact coproduct-preserving functor of coefficients `F`, through Tau Ceti's comparison
  `F (H₁(X; A)) ≅ H₁(X; F A)` (`Circle.uliftSingularHomologyOneIso_hom_functor_naturality`);
* with a change of rings `f : R →+* S` along an `R`-linear map `g : M ⟶ f^* N`
  (`Circle.uliftSingularHomologyOneIso_hom_restrictScalars_naturality`).

The case of interest is the cast of integral coefficients to a ring `K`. On homology, casting to
`K` (`SSet.intCastHomologyMap`) corresponds under the identifications to the cast of integers
(`Circle.uliftSingularHomologyOneIso_hom_intCast_naturality`). On cycles: an integral `1`-cycle of
`ULift Circle` whose class is the integer `m` has, once its coefficients are cast to `K`
(`SSet.intCastCyclesMap`), a class that the identification over `K` sends to `(m : K)`
(`Circle.uliftSingularHomologyOneIso_hom_homologyπ_intCastCyclesMap`). This holds for every ring
`K` of the universe of the circle, `K = ULift ℤ` included.

Each step of the definition of `Circle.uliftSingularHomologyOneIso` (the map of the homeomorphism
`TauCeti.sphereOneIsoCircle`, the identification of reduced with ordinary homology in positive
degree, and the standard generator of the sphere) is natural in each of these senses. The proofs
follow those of `TauCeti.singularHomologyDiskBoundaryPairIso_hom_coefficient_naturality` (Tau
Ceti) and of `TauCeti.singularHomologyDiskBoundaryPairIso_hom_functor_naturality` and
`TauCeti.singularHomologyDiskBoundaryPairIso_hom_restrictScalars_naturality`
(`SymplecticGeometry/AlgebraicTopology/Singular/DiskMapCoefficients.lean`), which do the same for
the disk pair; the generator of the sphere is handled by Tau Ceti's
`TauCeti.reducedSingularHomologyTopCatSphereIso_hom_coefficient_naturality` and the library's
`TauCeti.reducedSingularHomologyTopCatSphereIso_hom_functor_naturality`.

## References

* [A. Hatcher, *Algebraic Topology*][Hatcher2002]
  ([free copy](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf)), Section 2.2 (the homology of
  spheres and homology with coefficients) and Section 3.A (change of coefficients).
-/

public section

noncomputable section

open CategoryTheory Limits TauCeti AlgebraicTopology

namespace Circle

universe w v v' u u' w'

section Coefficient

variable {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Abelian C] {A A' : C} (φ : A ⟶ A')

/-- **The identification `H₁(ULift Circle; A) ≅ A` is natural in the coefficients.** For a
morphism `φ : A ⟶ A'`, the map `H₁(ULift Circle; A) ⟶ H₁(ULift Circle; A')` that `φ` induces
corresponds to `φ` under `Circle.uliftSingularHomologyOneIso`. -/
@[reassoc]
theorem uliftSingularHomologyOneIso_hom_coefficient_naturality :
    ((singularHomologyFunctor C 1).map φ).app (TopCat.of (ULift.{w} Circle)) ≫
        (uliftSingularHomologyOneIso.{w} A').hom =
      (uliftSingularHomologyOneIso.{w} A).hom ≫ φ := by
  have hS := reducedSingularHomologyTopCatSphereIso_hom_coefficient_naturality.{w} φ 1
  rw [uliftSingularHomologyOneIso_hom, uliftSingularHomologyOneIso_hom, Category.assoc,
    Category.assoc, ← hS, reducedSingularHomologySuccIso_inv_coefficient_naturality_assoc]
  exact (((singularHomologyFunctor C 1).map φ).naturality_assoc sphereOneIsoCircle.{w}.inv _).symm

end Coefficient

section Functor

variable {C : Type u} {D : Type u'} [Category.{v} C] [Category.{v'} D] [Abelian C] [Abelian D]
  [HasCoproducts.{w} C] [HasCoproducts.{w} D] (F : C ⥤ D) [F.Additive]
  [∀ T : Type w, PreservesColimitsOfShape (Discrete T) F] [F.PreservesHomology] (A : C)

/-- **The identification `H₁(ULift Circle; A) ≅ A` commutes with an exact functor of
coefficients.** For an additive functor `F` that preserves coproducts and homology, Tau Ceti's
comparison `F (H₁(ULift Circle; A)) ≅ H₁(ULift Circle; F A)` followed by the identification
`H₁(ULift Circle; F A) ≅ F A` is `F` applied to the identification `H₁(ULift Circle; A) ≅ A`. -/
@[reassoc]
theorem uliftSingularHomologyOneIso_hom_functor_naturality :
    (F.singularHomologyFunctorObjCompIso A 1).hom.app (TopCat.of (ULift.{w} Circle)) ≫
        (uliftSingularHomologyOneIso.{w} (F.obj A)).hom =
      F.map (uliftSingularHomologyOneIso.{w} A).hom := by
  have hS := reducedSingularHomologyTopCatSphereIso_hom_functor_naturality.{w} F A 1
  rw [Functor.reducedSingularHomologyFunctorCompIso_succ_hom_app] at hS
  rw [uliftSingularHomologyOneIso_hom, uliftSingularHomologyOneIso_hom]
  simp only [Functor.map_comp]
  rw [← hS]
  simp only [Category.assoc]
  rw [← F.map_comp_assoc ((reducedSingularHomologySuccIso A 0).inv.app _), Iso.inv_hom_id_app,
    F.map_id, Category.id_comp]
  exact ((F.singularHomologyFunctorObjCompIso A 1).hom.naturality_assoc
    sphereOneIsoCircle.{w}.inv _).symm

end Functor

section RestrictScalars

variable {R : Type v} {S : Type w'} [Ring R] [Ring S] (f : R →+* S) {M : ModuleCat.{w} R}
  {N : ModuleCat.{w} S} (g : M ⟶ (ModuleCat.restrictScalars f).obj N)

/-- **The identification `H₁(ULift Circle; M) ≅ M` commutes with a change of rings.** For a ring
homomorphism `f : R →+* S` and an `R`-linear map `g : M ⟶ f^* N`, the change of coefficients
`H₁(ULift Circle; M) ⟶ f^* H₁(ULift Circle; N)` along `g` (`SSet.restrictScalarsHomologyMap`),
followed by the restriction of scalars of the identification `H₁(ULift Circle; N) ≅ N`, is the
identification `H₁(ULift Circle; M) ≅ M` followed by `g`. -/
@[reassoc]
theorem uliftSingularHomologyOneIso_hom_restrictScalars_naturality :
    SSet.restrictScalarsHomologyMap f g (TopCat.toSSet.obj (TopCat.of (ULift.{w} Circle))) 1 ≫
        (ModuleCat.restrictScalars f).map (uliftSingularHomologyOneIso.{w} N).hom =
      (uliftSingularHomologyOneIso.{w} M).hom ≫ g := by
  have hF := uliftSingularHomologyOneIso_hom_functor_naturality.{w} (ModuleCat.restrictScalars f) N
  rw [Functor.singularHomologyFunctorObjCompIso_hom_app_eq_homologyMapCoefficientsIso_hom] at hF
  have hF' := (Iso.inv_comp_eq _).2 hF.symm
  rw [SSet.restrictScalarsHomologyMap_eq_homologyMap_comp_homologyMapCoefficientsIso_inv,
    Category.assoc]
  refine (congrArg (_ ≫ ·) hF').trans ?_
  exact uliftSingularHomologyOneIso_hom_coefficient_naturality g

end RestrictScalars

section IntCast

variable (K : Type w) [Ring K]

/-- **The identification `H₁(ULift Circle) ≅ coefficients` commutes with the cast of integers to a
ring.** Casting integral first homology classes of `ULift Circle` to the ring `K`
(`SSet.intCastHomologyMap`), followed by the restriction of scalars of the identification
`H₁(ULift Circle; K) ≅ K`, is the identification `H₁(ULift Circle; ULift ℤ) ≅ ULift ℤ` followed by
the cast of integers to `K`. -/
@[reassoc]
theorem uliftSingularHomologyOneIso_hom_intCast_naturality :
    SSet.intCastHomologyMap K (TopCat.toSSet.obj (TopCat.of (ULift.{w} Circle))) 1 ≫
        (ModuleCat.restrictScalars.{w} (algebraMap ℤ K)).map
          (uliftSingularHomologyOneIso.{w} (ModuleCat.of K K)).hom =
      (uliftSingularHomologyOneIso.{w} (ModuleCat.of ℤ (ULift.{w} ℤ))).hom ≫
        ModuleCat.uliftUnitToRestrictScalarsMax (algebraMap ℤ K) := by
  rw [SSet.intCastHomologyMap_def]
  exact uliftSingularHomologyOneIso_hom_restrictScalars_naturality _ _

/-- **The identification `H₁(ULift Circle) ≅ coefficients` commutes with the cast of integers to a
ring, on cycles.** Let `a` be an integral singular `1`-cycle of `ULift Circle`, with coefficients
in the `ℤ`-module `ULift ℤ`, whose class `Circle.uliftSingularHomologyOneIso` sends to the integer
`m`. Then the class of `a` with its coefficients cast to the ring `K` (`SSet.intCastCyclesMap`) is
sent by the identification `H₁(ULift Circle; K) ≅ K` to `(m : K)`. -/
theorem uliftSingularHomologyOneIso_hom_homologyπ_intCastCyclesMap
    (a : ((TopCat.toSSet.obj (TopCat.of (ULift.{w} Circle))).chainComplex
      (ModuleCat.of ℤ (ULift.{w} ℤ))).cycles 1) :
    (uliftSingularHomologyOneIso.{w} (ModuleCat.of K K)).hom
        (((TopCat.toSSet.obj (TopCat.of (ULift.{w} Circle))).chainComplex
          (ModuleCat.of K K)).homologyπ 1
          (SSet.intCastCyclesMap K (TopCat.toSSet.obj (TopCat.of (ULift.{w} Circle))) 1 a)) =
      (((uliftSingularHomologyOneIso.{w} (ModuleCat.of ℤ (ULift.{w} ℤ))).hom
        (((TopCat.toSSet.obj (TopCat.of (ULift.{w} Circle))).chainComplex
          (ModuleCat.of ℤ (ULift.{w} ℤ))).homologyπ 1 a)).down : K) := by
  have h := ConcreteCategory.congr_hom
    ((SSet.homologyπ_intCastHomologyMap_assoc _ 1 _).symm.trans
      (congrArg (_ ≫ ·) (uliftSingularHomologyOneIso_hom_intCast_naturality K))) a
  -- The composites in `h` pass through `H₁` written both through the singular homology functor
  -- and through the singular simplicial set, so `rw` cannot apply `ConcreteCategory.comp_apply`;
  -- applied as terms, the lemmas unify up to the definition of the singular homology functor.
  refine h.trans <| (ConcreteCategory.comp_apply _ _ a).trans <|
    (ConcreteCategory.comp_apply _ _ _).trans ?_
  -- The goal is an equation in the carrier of the restriction of scalars, which has no `Ring`
  -- instance, while the two lemmas are equations in `K`: elaborate them without the goal as
  -- expected type, so that the cast in `eq_intCast` is the one of `K`.
  exact ((ModuleCat.uliftUnitToRestrictScalarsMax_apply _ _).trans
    (eq_intCast (algebraMap ℤ K) _) :)

end IntCast

end Circle
