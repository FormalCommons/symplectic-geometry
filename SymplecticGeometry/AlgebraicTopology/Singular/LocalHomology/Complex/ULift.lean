/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.LinearAlgebra.Complex.Orientation
public import SymplecticGeometry.Analysis.Complex.RadialProjection
public import SymplecticGeometry.AlgebraicTopology.Singular.Circle.ULift
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Linear.Basic
import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.Orientation.Linear
import SymplecticGeometry.AlgebraicTopology.Singular.ReducedRelative

/-!
# The local homology of `ULift ℂ` at the origin

This file carries
`SymplecticGeometry/AlgebraicTopology/Singular/LocalHomology/Complex/Basic.lean` to the complex
line lifted to an arbitrary universe, `ULift.{u} ℂ`, oriented by `Complex.orientation` carried
along `ContinuousLinearEquiv.ulift`. The oriented local homology isomorphism
`H₂(ULift ℂ, ULift ℂ ∖ {0}; A) ≅ A` of the identity chart is the connecting morphism of the pair,
followed by radial projection `z ↦ ⟨z.down / |z.down|⟩` onto `ULift Circle` and by the
identification `Circle.uliftSingularHomologyOneIso` of `H₁(ULift Circle; A)` with `A`. With
integral coefficients, a class of `H₂(ULift ℂ, ULift ℂ ∖ {0}; ℤ)` is therefore the integer that
this composite gives it, times the local orientation selected by the orientation.

The proof follows that of
`TauCeti.singularHomologyComplSingletonIsoOfOrientation_refl_hom_eq_radialProjection`
(`SymplecticGeometry/AlgebraicTopology/Singular/LocalHomology/Orientation/Plane.lean`), with the
identity of `ULift ℂ` in place of the isometry to `ℂ`, and
`Circle.uliftSingularHomologyOneIso_inv_eq_complexOrientation` in place of
`Circle.singularHomologyOneIso_inv_eq_complexOrientation`.

## Main results

* `SymplecticGeometry.singularHomologyComplSingletonIsoOfOrientation_ulift_refl_zero_hom`: the
  oriented local homology isomorphism of the identity chart of `ULift ℂ` at `0`, read through the
  connecting morphism and radial projection in `H₁(ULift Circle; A) ≅ A`.
* `SymplecticGeometry.eq_zsmul_localOrientation_ulift_complexOrientation`: a class of
  `H₂(ULift ℂ, ULift ℂ ∖ {0}; ℤ)` that this composite sends to `k` is `k` times the local
  orientation.

## References

* [A. Hatcher, *Algebraic Topology*][Hatcher2002]
  ([free copy](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf)), Section 2.1 (the long exact
  sequence of a pair) and Section 3.3 (local orientations).
-/

public section

noncomputable section

open CategoryTheory Limits Metric TauCeti AlgebraicTopology Module

namespace SymplecticGeometry

universe u v w

variable {C : Type v} [Category.{w} C] [HasCoproducts.{u} C] [Abelian C] (A : C)

/-- **The oriented local homology isomorphism of `ULift ℂ` through `ULift Circle`.** Orient
`ULift.{u} ℂ` by `Complex.orientation` carried along `ContinuousLinearEquiv.ulift`. The isomorphism
`H₂(ULift ℂ, ULift ℂ ∖ {0}; A) ≅ A` of the identity chart is the connecting morphism of the pair
`(ULift ℂ, ULift ℂ ∖ {0})`, followed by the map of radial projection
`z ↦ ⟨Circle.radialProjection z.down⟩` onto `ULift Circle` on `H₁`, and by
`Circle.uliftSingularHomologyOneIso`. -/
theorem singularHomologyComplSingletonIsoOfOrientation_ulift_refl_zero_hom :
    (singularHomologyComplSingletonIsoOfOrientation A (OpenPartialHomeomorph.refl (ULift.{u} ℂ))
        (OpenPartialHomeomorph.mem_refl_source 0) (n := 1)
        (Complex.orientation.map (Fin 2)
          (ContinuousLinearEquiv.ulift : ULift.{u} ℂ ≃L[ℝ] ℂ).symm.toLinearEquiv)
        (finrank_ulift.trans Complex.finrank_real_complex)).hom =
      (TopPair.ofSubset ({0}ᶜ : Set (TopCat.of (ULift.{u} ℂ)))).singularHomologyδ A 2 1 rfl ≫
        ((singularHomologyFunctor C 1).obj A).map
          (TopCat.ofHom ⟨fun z ↦ ⟨Circle.radialProjection
              ⟨z.val.down, fun h ↦ z.property (ULift.ext h)⟩⟩, by fun_prop⟩ :
            (TopPair.ofSubset ({0}ᶜ : Set (TopCat.of (ULift.{u} ℂ)))).snd ⟶
              TopCat.of (ULift.{u} Circle)) ≫
        (Circle.uliftSingularHomologyOneIso.{u} A).hom := by
  set sC := reducedSingularHomologySphereIsoOfOrientation A
    (Complex.orientation.map (Fin 2)
      (ContinuousLinearEquiv.ulift : ULift.{u} ℂ ≃L[ℝ] ℂ).symm.toLinearEquiv)
    (finrank_ulift.trans Complex.finrank_real_complex)
  set h := TopCat.ofHom Circle.uliftHomeomorphSphere.{u}.symm.toContinuousMap
  -- Radial projection onto `ULift Circle` is radial projection onto the unit sphere, then `h`.
  have hdir : (TopCat.ofHom ⟨fun z ↦ ⟨Circle.radialProjection
        ⟨z.val.down, fun h ↦ z.property (ULift.ext h)⟩⟩, by fun_prop⟩ :
      (TopPair.ofSubset ({0}ᶜ : Set (TopCat.of (ULift.{u} ℂ)))).snd ⟶
        TopCat.of (ULift.{u} Circle)) =
      TopCat.ofHom (complSingletonHomotopyEquivSphere (0 : ULift.{u} ℂ)).toFun ≫ h := by
    ext z
    simp [h, Circle.coe_radialProjection_apply, coe_complSingletonHomotopyEquivSphere_apply]
  -- The oriented generator of the unit circle of `ULift ℂ`, read in `ULift Circle`.
  have hC : sC.hom = (reducedSingularHomologyι A 1).app _ ≫
      ((singularHomologyFunctor C 1).obj A).map h ≫
      (Circle.uliftSingularHomologyOneIso A).hom := by
    rw [← cancel_epi sC.inv, Iso.inv_hom_id, ← Category.assoc, ← Category.assoc,
      Category.assoc sC.inv, ← Circle.uliftSingularHomologyOneIso_inv_eq_complexOrientation,
      Iso.inv_hom_id]
  refine (singularHomologyComplSingletonIsoOfOrientation_refl_hom _ _ _ _).trans ?_
  have hι := (reducedSingularHomologyι A 1).naturality
    (TopCat.ofHom (complSingletonHomotopyEquivSphere (0 : ULift.{u} ℂ)).toFun)
  rw [hC, reassoc_of% hι, ← Functor.map_comp_assoc,
    TopPair.reducedSingularHomologyδ_ofSubset_comp_ι_comp_map_assoc, ← hdir,
    singularHomologyFunctor_obj_map]
  -- The degrees of the two connecting morphisms are written `1 + 1` and `2`.
  rfl

/-- **A class of the local homology of `ULift ℂ` is its degree times the local orientation.**
Orient `ULift.{u} ℂ` by `Complex.orientation` carried along `ContinuousLinearEquiv.ulift`, and let
`x` be a class of `H₂(ULift ℂ, ULift ℂ ∖ {0}; ℤ)` that the connecting morphism of the pair,
followed by radial projection `z ↦ ⟨Circle.radialProjection z.down⟩` onto `ULift Circle` and
`Circle.uliftSingularHomologyOneIso`, sends to `k`. Then `x` is `k` times the local orientation of
`ULift ℂ` at the origin selected by this orientation. -/
theorem eq_zsmul_localOrientation_ulift_complexOrientation
    (x : ((TopPair.ofSubset ({0}ᶜ : Set (TopCat.of (ULift.{u} ℂ)))).singularHomology
      (ModuleCat.of ℤ (ULift.{u} ℤ)) 2 : ModuleCat.{u} ℤ)) (k : ℤ)
    (hx : ((Circle.uliftSingularHomologyOneIso.{u} (ModuleCat.of ℤ (ULift.{u} ℤ))).hom
      (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj (ModuleCat.of ℤ (ULift.{u} ℤ))).map
        (TopCat.ofHom ⟨fun z ↦ ⟨Circle.radialProjection
            ⟨z.val.down, fun h ↦ z.property (ULift.ext h)⟩⟩, by fun_prop⟩ :
          (TopPair.ofSubset ({0}ᶜ : Set (TopCat.of (ULift.{u} ℂ)))).snd ⟶
            TopCat.of (ULift.{u} Circle))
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

end SymplecticGeometry
