/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.LinearAlgebra.Complex.Orientation
public import SymplecticGeometry.Analysis.InnerProductSpace.ULift
public import TauCeti.AlgebraicTopology.Singular.Circle
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Chart
public import SymplecticGeometry.Topology.Circle.ULift
import SymplecticGeometry.Analysis.Normed.Operator.LinearIsometryEquiv
import TauCeti.Analysis.InnerProductSpace.Euclidean.Complex
import TauCeti.Analysis.InnerProductSpace.TwoDim
import TauCeti.Topology.Homeomorph.ULift

/-!
# The first homology of the circle in every universe

Tau Ceti identifies `H₁(Circle; A)` with `A` only for `Circle : Type`
(`Circle.singularHomologyOneIso`). This file gives the same identification for the circle lifted
to an arbitrary universe, `Circle.uliftSingularHomologyOneIso : H₁(ULift.{w} Circle; A) ≅ A`, for
coefficients in an abelian category with coproducts indexed by `Type w`. It is built as
`Circle.singularHomologyOneIso` is, from the standard generator of the reduced homology of
`TopCat.sphere.{w} 1`, with Tau Ceti's `TauCeti.sphereOneIsoCircle` in place of
`TauCeti.sphereOneIsoCircleUnlifted`.

As `SymplecticGeometry/AlgebraicTopology/Singular/Circle/Basic.lean` does for `Circle`, the
inverse is then read in the complex line, here `ULift.{w} ℂ`: it is the generator of the reduced
homology of the unit circle of `ULift ℂ` selected by `Complex.orientation` carried to `ULift ℂ`
along `ContinuousLinearEquiv.ulift` (`TauCeti.reducedSingularHomologySphereIsoOfOrientation`),
carried to `ULift Circle` by the homeomorphism `Circle.uliftHomeomorphSphere` of
`SymplecticGeometry/Topology/Circle/ULift.lean`
(`Circle.uliftSingularHomologyOneIso_inv_eq_complexOrientation`). In the proof, the
identification of `TopCat.sphere 1` with `ULift Circle` is induced by a linear isometry from the
Euclidean model of the plane to `ULift ℂ` that carries the standard orientation to the lifted
orientation of `ℂ`, and oriented sphere generators are natural under such isometries
(`TauCeti.reducedSingularHomologySphereIsoOfOrientation_hom_naturality`).

At `w = 0`, `Circle.uliftSingularHomologyOneIso` is `Circle.singularHomologyOneIso` read through
`Homeomorph.ulift` (`Circle.singularHomologyOneIso_eq_uliftSingularHomologyOneIso`), since Tau
Ceti defines `TauCeti.sphereOneIsoCircleUnlifted` from `TauCeti.sphereOneIsoCircle` and
`Homeomorph.ulift`; `SymplecticGeometry/AlgebraicTopology/Singular/Circle/Basic.lean` derives its
statement in `ℂ` from the one here in this way.

## Main declarations

* `Circle.uliftSingularHomologyOneIso`: `H₁(ULift.{w} Circle; A) ≅ A`, unfolded by
  `Circle.uliftSingularHomologyOneIso_hom`;
  `Circle.uliftSingularHomologyOneIso_inv`: its inverse is the standard generator of the sphere.
* `Circle.uliftSingularHomologyOneIso_inv_eq_complexOrientation`: its inverse is the generator of
  the unit circle of `ULift ℂ` selected by the orientation of `ℂ`.
* `Circle.singularHomologyOneIso_eq_uliftSingularHomologyOneIso`: at `w = 0` it is Tau Ceti's
  `Circle.singularHomologyOneIso`, up to `Homeomorph.ulift`.

## References

* [A. Hatcher, *Algebraic Topology*][Hatcher2002]
  ([free copy](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf)), Section 3.3 (local orientations and
  the generators of the homology of spheres).
-/

public section

noncomputable section

open CategoryTheory Limits Metric TauCeti AlgebraicTopology

namespace Circle

universe w u v

variable {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Abelian C] (A : C)

/-- `H₁(S¹; A) ≅ A` for the circle `ULift.{w} Circle` lifted to the universe `w`, through the
standard generator of the homology of `TopCat.sphere.{w} 1`
(`TauCeti.reducedSingularHomologyTopCatSphereIso`), transported along
`TauCeti.sphereOneIsoCircle`. -/
def uliftSingularHomologyOneIso :
    ((singularHomologyFunctor C 1).obj A).obj (TopCat.of (ULift.{w} Circle)) ≅ A :=
  ((singularHomologyFunctor C 1).obj A).mapIso sphereOneIsoCircle.symm ≪≫
    ((reducedSingularHomologySuccIso A 0).app _).symm ≪≫ reducedSingularHomologyTopCatSphereIso A 1

/-- `Circle.uliftSingularHomologyOneIso` is the map of `TauCeti.sphereOneIsoCircle.inv` on `H₁`,
followed by the identification of `H₁(TopCat.sphere 1; A)` with reduced homology and the standard
generator `TauCeti.reducedSingularHomologyTopCatSphereIso`. -/
theorem uliftSingularHomologyOneIso_hom :
    (uliftSingularHomologyOneIso.{w} A).hom =
      ((singularHomologyFunctor C 1).obj A).map sphereOneIsoCircle.inv ≫
        (reducedSingularHomologySuccIso A 0).inv.app _ ≫
          (reducedSingularHomologyTopCatSphereIso A 1).hom := by
  rw [uliftSingularHomologyOneIso]
  simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, Iso.app_inv]

/-- The inverse of `Circle.uliftSingularHomologyOneIso` is the standard generator of the reduced
homology of `TopCat.sphere 1` (`TauCeti.reducedSingularHomologyTopCatSphereIso`), read in
unreduced homology and pushed to `ULift Circle` along `TauCeti.sphereOneIsoCircle`. -/
theorem uliftSingularHomologyOneIso_inv :
    (uliftSingularHomologyOneIso.{w} A).inv =
      (reducedSingularHomologyTopCatSphereIso A 1).inv ≫ (reducedSingularHomologyι A 1).app _ ≫
        ((singularHomologyFunctor C 1).obj A).map sphereOneIsoCircle.hom := by
  rw [uliftSingularHomologyOneIso]
  simp only [Iso.trans_inv, Iso.symm_inv, Functor.mapIso_inv, Iso.app_hom,
    reducedSingularHomologySuccIso_hom, Category.assoc]

/-- The linear isometry from the Euclidean model of the plane to `ULift ℂ` that sends the standard
basis to `1, I`. -/
private def modelEquiv : EuclideanSpace ℝ (ULift.{w} (Fin 2)) ≃ₗᵢ[ℝ] ULift.{w} ℂ :=
  (Complex.isometryOfOrthonormal
    ((EuclideanSpace.basisFun (ULift.{w} (Fin 2)) ℝ).reindex Equiv.ulift)).symm.trans
    (LinearIsometryEquiv.ulift ℝ ℂ).symm

private lemma down_modelEquiv_apply (x : EuclideanSpace ℝ (ULift.{w} (Fin 2))) :
    (modelEquiv x).down = euclideanULiftComplexEquiv x := by
  simp [modelEquiv, Complex.isometryOfOrthonormal_symm_apply]

/-- `modelEquiv` carries the standard orientation of the Euclidean model to the orientation of
`ℂ` carried to `ULift ℂ`. -/
private lemma map_modelEquiv_orientation :
    Orientation.map (Fin 2) modelEquiv.{w}.toLinearEquiv
        ((EuclideanSpace.basisFun (ULift.{w} (Fin 2)) ℝ).reindex Equiv.ulift).toBasis.orientation =
      Complex.orientation.map (Fin 2)
        (ContinuousLinearEquiv.ulift : ULift.{w} ℂ ≃L[ℝ] ℂ).symm.toLinearEquiv := by
  rw [← Complex.map_isometryOfOrthonormal_symm_orientation
      ((EuclideanSpace.basisFun (ULift.{w} (Fin 2)) ℝ).reindex Equiv.ulift),
    ← Module.Basis.orientation_map, ← Module.Basis.orientation_map,
    ← Module.Basis.orientation_map]
  congr 1

/-- The map `TauCeti.sphereOneIsoCircle` from `TopCat.sphere 1` to `ULift Circle` is the
homeomorphism `diskBoundaryHomeomorph` with the unit circle of the Euclidean model, followed by
`modelEquiv` and `Circle.uliftHomeomorphSphere.symm`. -/
private lemma sphereOneIsoCircle_hom_eq :
    sphereOneIsoCircle.{w}.hom =
      TopCat.ofHom (diskBoundaryHomeomorph.{w} 2).toHomotopyEquiv.toFun ≫
        TopCat.ofHom ⟨modelEquiv.toLinearIsometry.unitSphereMap,
          modelEquiv.toLinearIsometry.continuous_unitSphereMap⟩ ≫
        TopCat.ofHom uliftHomeomorphSphere.symm.toContinuousMap := by
  ext x
  -- The right side is a composite of continuous maps evaluated at `x`.
  change _ = ((uliftHomeomorphSphere.symm
    (modelEquiv.toLinearIsometry.unitSphereMap (diskBoundaryHomeomorph.{w} 2 x))).down : ℂ)
  rw [sphereOneIsoCircle_hom_apply, sphereOneHomeomorphCircle_apply_down,
    coe_down_uliftHomeomorphSphere_symm_apply, LinearIsometry.coe_unitSphereMap_apply,
    EuclideanSpace.coe_sphereHomeomorphCircle_apply, LinearIsometryEquiv.coe_toLinearIsometry,
    down_modelEquiv_apply]
  -- `x` is a point of `TopCat.sphere 1`, which is `TopCat.diskBoundary 2` only after unfolding.
  erw [coe_diskBoundaryHomeomorph_apply]
  simp

/-- **The generator of `H₁(ULift Circle)` is the oriented generator of the unit circle of
`ULift ℂ`.** The inverse of `Circle.uliftSingularHomologyOneIso` is the generator of the reduced
homology of the unit circle of `ULift ℂ` selected by `Complex.orientation` carried to `ULift ℂ`
along `ContinuousLinearEquiv.ulift`, read in unreduced homology and carried to `ULift Circle` by
`Circle.uliftHomeomorphSphere`. -/
theorem uliftSingularHomologyOneIso_inv_eq_complexOrientation :
    (uliftSingularHomologyOneIso.{w} A).inv =
      (reducedSingularHomologySphereIsoOfOrientation A
          (Complex.orientation.map (Fin 2)
            (ContinuousLinearEquiv.ulift : ULift.{w} ℂ ≃L[ℝ] ℂ).symm.toLinearEquiv)
          (finrank_ulift.trans Complex.finrank_real_complex)).inv ≫
        (reducedSingularHomologyι A 1).app _ ≫
          ((singularHomologyFunctor C 1).obj A).map
            (TopCat.ofHom uliftHomeomorphSphere.{w}.symm.toContinuousMap) := by
  have hφ := reducedSingularHomologySphereIsoOfOrientation_hom_naturality A _ _
    modelEquiv map_modelEquiv_orientation (finrank_euclideanSpace_ulift_fin 2)
  dsimp only at hφ
  rw [reducedSingularHomologySphereIsoOfOrientation_eq A _ (finrank_euclideanSpace_ulift_fin 2)
    _ rfl] at hφ
  have hsphere : (reducedSingularHomologyTopCatSphereIso A 1).inv ≫
      (reducedSingularHomologyFunctor A 1).map
        (TopCat.ofHom (diskBoundaryHomeomorph.{w} 2).toHomotopyEquiv.toFun) ≫
      (reducedSingularHomologyFunctor A 1).map
        (TopCat.ofHom ⟨modelEquiv.toLinearIsometry.unitSphereMap,
          modelEquiv.toLinearIsometry.continuous_unitSphereMap⟩) =
      (reducedSingularHomologySphereIsoOfOrientation A
          (Complex.orientation.map (Fin 2)
            (ContinuousLinearEquiv.ulift : ULift.{w} ℂ ≃L[ℝ] ℂ).symm.toLinearEquiv)
          (finrank_ulift.trans Complex.finrank_real_complex)).inv := by
    rw [← cancel_mono (reducedSingularHomologySphereIsoOfOrientation A _
      (finrank_ulift.trans Complex.finrank_real_complex)).hom, Iso.inv_hom_id,
      Category.assoc, Category.assoc, hφ]
    -- `reducedSingularHomologyTopCatSphereIso_hom` is stated on `TopCat.sphere 1`, whose maps out
    -- of it are written on `TopCat.diskBoundary 2` here, so it is applied by transport.
    exact (reducedSingularHomologyTopCatSphereIso_hom A 1 ▸
      (reducedSingularHomologyTopCatSphereIso A 1).inv_hom_id :)
  rw [uliftSingularHomologyOneIso_inv, sphereOneIsoCircle_hom_eq, ← hsphere]
  -- The source of the composite is `TopCat.sphere 1` on one side and `TopCat.diskBoundary 2` on
  -- the other, which agree only after unfolding; hence `erw` and the closing `rfl`.
  erw [Functor.map_comp, Functor.map_comp]
  simp only [Category.assoc]
  erw [(reducedSingularHomologyι A 1).naturality_assoc,
    (reducedSingularHomologyι A 1).naturality_assoc]
  rfl

/-- At `w = 0`, `Circle.uliftSingularHomologyOneIso` is Tau Ceti's `Circle.singularHomologyOneIso`
read through the homeomorphism `Homeomorph.ulift : ULift Circle ≃ₜ Circle`. -/
theorem singularHomologyOneIso_eq_uliftSingularHomologyOneIso {C : Type u} [Category.{v} C]
    [HasCoproducts.{0} C] [Abelian C] (A : C) :
    singularHomologyOneIso A =
      ((singularHomologyFunctor C 1).obj A).mapIso (TopCat.isoOfHomeo Homeomorph.ulift).symm ≪≫
        uliftSingularHomologyOneIso.{0} A := by
  have h : sphereOneIsoCircleUnlifted.hom =
      sphereOneIsoCircle.hom ≫ (TopCat.isoOfHomeo Homeomorph.ulift).hom := by
    ext x
    rw [sphereOneIsoCircleUnlifted_hom_apply, TopCat.comp_app, sphereOneIsoCircle_hom_apply,
      TopCat.isoOfHomeo_hom, ConcreteCategory.hom_ofHom]
    simp [sphereOneHomeomorphCircle_apply_down]
  refine Iso.ext ?_
  rw [← Iso.inv_eq_inv, Iso.trans_inv, singularHomologyOneIso_inv,
    uliftSingularHomologyOneIso_inv, h]
  simp

end Circle
