/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.Circle.ULift
public import SymplecticGeometry.AlgebraicTopology.Singular.ULift
import SymplecticGeometry.Analysis.Normed.Operator.LinearIsometryEquiv
import SymplecticGeometry.AlgebraicTopology.Singular.Circle.MapCoefficients
import SymplecticGeometry.AlgebraicTopology.Singular.SphereULift

/-!
# The first homology of the circle under a change of universe

`Circle.uliftSingularHomologyOneIso.{w}` identifies `H₁(ULift.{w} Circle; A)` with `A` in each
universe `w`. This file shows that these identifications agree across universes. For a module
`M : ModuleCat.{v} k`, the universe lift of the identification for `ULift.{v} Circle` with
coefficients `M` is the comparison `TopCat.uliftSingularHomologyIso` of singular homology across
universes, followed by the map of the homeomorphism `Circle.uliftFunctorObjHom` from the lift of
`ULift.{v} Circle` to `ULift.{max v u} Circle`, and by the identification for
`ULift.{max v u} Circle` with coefficients the lifted module
(`Circle.uliftFunctor_map_uliftSingularHomologyOneIso_hom`). With coefficients the ring
`ULift k`, the lifted module is identified with `ULift.{max v u} k` by
`ModuleCat.uliftFunctorObjULiftIso`, and the statement becomes one about the coefficients
`ULift.{v} k` and `ULift.{max v u} k`
(`Circle.uliftFunctor_map_uliftSingularHomologyOneIso_hom_comp_uliftFunctorObjULiftIso_hom`).

The proof compares the inverses, which are the generators selected by the orientation of `ℂ`
(`Circle.uliftSingularHomologyOneIso_inv_eq_complexOrientation`): the orthonormal basis `1, I` of
`ℂ`, carried to `ULift.{v} ℂ` and to `ULift.{max v u} ℂ`, is compatible with these orientations,
and the generators of spheres selected by orthonormal bases correspond across universes along a
linear isometry that matches the bases
(`TauCeti.map_reducedSingularHomologySphereIso_inv_ι_comp_uliftSingularHomologyIso_hom`).

## Main declarations

* `Circle.uliftFunctorObjHom`: the homeomorphism from the universe lift of `ULift.{v} Circle` to
  `ULift.{max v u} Circle`, as a morphism of `TopCat`.
* `Circle.uliftSingularHomologyOneIso_uliftFunctor_obj_inv`,
  `Circle.uliftFunctor_map_uliftSingularHomologyOneIso_hom`: the identifications of `H₁` of the
  circle with the coefficients agree across universes.
* `Circle.uliftFunctor_map_uliftSingularHomologyOneIso_hom_comp_uliftFunctorObjULiftIso_hom`:
  the same with coefficients `ULift k`.

## References

* [A. Hatcher, *Algebraic Topology*][Hatcher2002]
  ([free copy](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf)), Section 2.2 (the homology of
  spheres).
-/

public section

noncomputable section

open CategoryTheory Limits Metric TauCeti AlgebraicTopology

namespace Circle

universe w v u

/-- The homeomorphism from the universe lift of `ULift.{v} Circle` to `ULift.{max v u} Circle`,
as a morphism of topological spaces. -/
def uliftFunctorObjHom :
    TopCat.uliftFunctor.{u}.obj (TopCat.of (ULift.{v} Circle)) ⟶
      TopCat.of (ULift.{max v u} Circle) :=
  TopCat.ofHom (((TopCat.of (ULift.{v} Circle)).uliftFunctorObjHomeo.{u}.symm.trans
    Homeomorph.ulift).trans Homeomorph.ulift.symm).toContinuousMap

/-- `Circle.uliftFunctorObjHom` sends a point of the lift of `ULift.{v} Circle` to the point of
`ULift.{max v u} Circle` over the same point of the circle. -/
lemma down_uliftFunctorObjHom_apply
    (x : TopCat.uliftFunctor.{u}.obj (TopCat.of (ULift.{v} Circle))) :
    (uliftFunctorObjHom.{v, u} x).down =
      ((TopCat.of (ULift.{v} Circle)).uliftFunctorObjHomeo.symm x).down :=
  (rfl)

/-- The orthonormal basis `1, I` of `ℂ`, carried to `ULift ℂ`. -/
private def uliftBasisOneI : OrthonormalBasis (Fin 2) ℝ (ULift.{w} ℂ) :=
  Complex.orthonormalBasisOneI.map (LinearIsometryEquiv.ulift ℝ ℂ).symm

/-- The basis `uliftBasisOneI` induces the orientation of `ℂ` carried to `ULift ℂ`. -/
private lemma uliftBasisOneI_orientation : uliftBasisOneI.{w}.toBasis.orientation =
    Complex.orientation.map (Fin 2)
      (ContinuousLinearEquiv.ulift : ULift.{w} ℂ ≃L[ℝ] ℂ).symm.toLinearEquiv := by
  rw [uliftBasisOneI, OrthonormalBasis.toBasis_map, Module.Basis.orientation_map,
    Complex.toBasis_orthonormalBasisOneI]
  -- `Complex.orientation` is the orientation of `Complex.basisOneI`, and the two linear
  -- equivalences `ULift ℂ ≃ ℂ` agree, both by definition.
  rfl

/-- The linear isometry from `ULift.{v} ℂ` to `ULift.{max v u} ℂ` over the identity of `ℂ`. -/
private def uliftLinearIsometry : ULift.{v} ℂ →ₗᵢ[ℝ] ULift.{max v u} ℂ :=
  ((LinearIsometryEquiv.ulift ℝ ℂ).trans (LinearIsometryEquiv.ulift ℝ ℂ).symm).toLinearIsometry

variable {k : Type w} [Ring k] (M : ModuleCat.{v} k)

/-- **The generators of `H₁` of the circle agree across universes.** The generator of
`H₁(ULift.{max v u} Circle; M')`, for `M'` the universe lift of `M`, is the universe lift of the
generator of `H₁(ULift.{v} Circle; M)`, followed by the comparison
`TopCat.uliftSingularHomologyIso` and the map of `Circle.uliftFunctorObjHom`. -/
theorem uliftSingularHomologyOneIso_uliftFunctor_obj_inv :
    (uliftSingularHomologyOneIso.{max v u} ((ModuleCat.uliftFunctor.{u} k).obj M)).inv =
      (ModuleCat.uliftFunctor.{u} k).map (uliftSingularHomologyOneIso.{v} M).inv ≫
        ((TopCat.of (ULift.{v} Circle)).uliftSingularHomologyIso M 1).hom ≫
          SSet.homologyMap (TopCat.toSSet.map uliftFunctorObjHom.{v, u}) _ 1 := by
  rw [uliftSingularHomologyOneIso_inv_eq_complexOrientation,
    uliftSingularHomologyOneIso_inv_eq_complexOrientation,
    reducedSingularHomologySphereIsoOfOrientation_eq _ _ _ _ uliftBasisOneI_orientation,
    reducedSingularHomologySphereIsoOfOrientation_eq _ _ _ _ uliftBasisOneI_orientation]
  have hT : TopCat.uliftFunctor.{u}.map
        (TopCat.ofHom uliftHomeomorphSphere.{v}.symm.toContinuousMap) ≫ uliftFunctorObjHom.{v, u} =
      uliftLinearIsometry.{v, u}.uliftUnitSphereHom ≫
        TopCat.ofHom uliftHomeomorphSphere.{max v u}.symm.toContinuousMap := by
    ext x
    simp only [CategoryTheory.comp_apply, LinearIsometry.uliftUnitSphereHom_apply]
    rw [down_uliftFunctorObjHom_apply, TopCat.uliftFunctorObjHomeo_symm_naturality_apply,
      ConcreteCategory.hom_ofHom, ConcreteCategory.hom_ofHom]
    simp [coe_down_uliftHomeomorphSphere_symm_apply, uliftLinearIsometry]
  have h := map_reducedSingularHomologySphereIso_inv_ι_comp_uliftSingularHomologyIso_hom_assoc M
    uliftBasisOneI.{v} uliftBasisOneI.{max v u} uliftLinearIsometry.{v, u}
    (fun i ↦ by
      rw [uliftBasisOneI, uliftBasisOneI, OrthonormalBasis.map_apply, OrthonormalBasis.map_apply]
      rfl)
    (SSet.homologyMap (TopCat.toSSet.map
      (TopCat.ofHom uliftHomeomorphSphere.{max v u}.symm.toContinuousMap)) _ 1)
  have key : (ModuleCat.uliftFunctor.{u} k).map (((singularHomologyFunctor _ 1).obj M).map
        (TopCat.ofHom uliftHomeomorphSphere.{v}.symm.toContinuousMap)) ≫
        ((TopCat.of (ULift.{v} Circle)).uliftSingularHomologyIso M 1).hom ≫
          SSet.homologyMap (TopCat.toSSet.map uliftFunctorObjHom.{v, u}) _ 1 =
      ((TopCat.of (sphere (0 : ULift.{v} ℂ) 1)).uliftSingularHomologyIso M 1).hom ≫
        SSet.homologyMap (TopCat.toSSet.map uliftLinearIsometry.{v, u}.uliftUnitSphereHom) _ 1 ≫
          SSet.homologyMap (TopCat.toSSet.map
            (TopCat.ofHom uliftHomeomorphSphere.{max v u}.symm.toContinuousMap)) _ 1 := by
    refine (TopCat.map_homologyMap_comp_uliftSingularHomologyIso_hom_assoc _ M 1 _).trans
      (congrArg (_ ≫ ·) ?_)
    rw [← SSet.homologyMap_comp, ← SSet.homologyMap_comp, ← Functor.map_comp, ← Functor.map_comp,
      hT]
  rw [← Category.assoc (reducedSingularHomologySphereIso M uliftBasisOneI).inv, Functor.map_comp,
    Category.assoc, key]
  -- The two sides differ in how the maps of singular homology are written
  -- (`singularHomologyFunctor` against `SSet.homologyMap`), which agree by definition.
  refine Eq.trans ?_ h.symm
  rfl

/-- **The identifications of `H₁` of the circle agree across universes.** The universe lift of
`Circle.uliftSingularHomologyOneIso.{v} M` is the comparison `TopCat.uliftSingularHomologyIso`,
followed by the map of `Circle.uliftFunctorObjHom` and by
`Circle.uliftSingularHomologyOneIso.{max v u}` with coefficients the universe lift of `M`. -/
theorem uliftFunctor_map_uliftSingularHomologyOneIso_hom :
    (ModuleCat.uliftFunctor.{u} k).map (uliftSingularHomologyOneIso.{v} M).hom =
      ((TopCat.of (ULift.{v} Circle)).uliftSingularHomologyIso M 1).hom ≫
        SSet.homologyMap (TopCat.toSSet.map uliftFunctorObjHom.{v, u}) _ 1 ≫
          (uliftSingularHomologyOneIso.{max v u} ((ModuleCat.uliftFunctor.{u} k).obj M)).hom :=
  (Iso.comp_inv_eq _).1 ((Iso.eq_inv_comp ((ModuleCat.uliftFunctor.{u} k).mapIso _)).1
    (uliftSingularHomologyOneIso_uliftFunctor_obj_inv M))

/-- **The identifications of `H₁` of the circle with coefficients `ULift k` agree across
universes.** For a ring `k : Type`, the universe lift of `Circle.uliftSingularHomologyOneIso.{v}`
with coefficients `ULift.{v} k`, followed by the identification
`ModuleCat.uliftFunctorObjULiftIso` of the lift of `ULift.{v} k` with `ULift.{max v u} k`, is the
comparison `TopCat.uliftSingularHomologyIso`, followed by the map of `Circle.uliftFunctorObjHom`,
the change of coefficients along `ModuleCat.uliftFunctorObjULiftIso`, and
`Circle.uliftSingularHomologyOneIso.{max v u}` with coefficients `ULift.{max v u} k`. -/
theorem uliftFunctor_map_uliftSingularHomologyOneIso_hom_comp_uliftFunctorObjULiftIso_hom
    (k : Type) [Ring k] :
    (ModuleCat.uliftFunctor.{u} k).map
        (uliftSingularHomologyOneIso.{v} (ModuleCat.of k (ULift.{v} k))).hom ≫
        (ModuleCat.uliftFunctorObjULiftIso.{0, v, u} k).hom =
      ((TopCat.of (ULift.{v} Circle)).uliftSingularHomologyIso (ModuleCat.of k (ULift.{v} k))
          1).hom ≫
        SSet.homologyMap (TopCat.toSSet.map uliftFunctorObjHom.{v, u}) _ 1 ≫
          ((singularHomologyFunctor _ 1).map
              (ModuleCat.uliftFunctorObjULiftIso.{0, v, u} k).hom).app
              (TopCat.of (ULift.{max v u} Circle)) ≫
            (uliftSingularHomologyOneIso.{max v u} (ModuleCat.of k (ULift.{max v u} k))).hom :=
  -- The equations meet singular homology in its two definitionally equal forms, so they are
  -- composed as terms.
  (eq_whisker (uliftFunctor_map_uliftSingularHomologyOneIso_hom _) _).trans <|
    (Category.assoc _ _ _).trans <| congrArg (_ ≫ ·) <| (Category.assoc _ _ _).trans <|
      congrArg (_ ≫ ·) (uliftSingularHomologyOneIso_hom_coefficient_naturality _).symm

end Circle

end
