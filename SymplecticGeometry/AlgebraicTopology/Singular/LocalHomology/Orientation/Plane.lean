/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Analysis.Complex.RadialProjection
public import SymplecticGeometry.AlgebraicTopology.Singular.Circle.ULift.Basic
public import TauCeti.AlgebraicTopology.Singular.Circle
public import Mathlib.LinearAlgebra.Complex.Orientation
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Chart
import SymplecticGeometry.AlgebraicTopology.Singular.ReducedRelative
import SymplecticGeometry.Analysis.Normed.Operator.LinearIsometryEquiv
import TauCeti.LinearAlgebra.Orientation.Basic

/-!
# The local homology of an oriented plane, read in `Circle`

Let `E : Type w` be a real inner product space of dimension two, oriented by `o`, and
`φ : E ≃ₗᵢ[ℝ] ULift.{w} ℂ` a linear isometry carrying `o` to `Complex.orientation` carried to
`ULift ℂ`, and let `A` be an object of an abelian category with coproducts indexed by `Type w`.
For a point `p` of `E`, Tau Ceti's oriented local homology isomorphism
`H₂(E, E ∖ {p}; A) ≅ A` of the identity chart
(`TauCeti.singularHomologyComplSingletonIsoOfOrientation`) is the connecting morphism of the pair
`(E, E ∖ {p})`, followed by the map `Circle.uliftRadialProjectionAt φ p : E ∖ {p} → ULift Circle`,
`y ↦ φ (y - p) / |φ (y - p)|`, and then by `Circle.uliftSingularHomologyOneIso`. For `E : Type`
and an isometry to `ℂ` itself, this reads `Circle.radialProjectionAt φ p : E ∖ {p} → Circle`
followed by Tau Ceti's `Circle.singularHomologyOneIso`.

The proof combines the description of the isomorphism of the identity chart through radial
projection onto the unit sphere (`TauCeti.singularHomologyComplSingletonIsoOfOrientation_refl_hom`),
the naturality of the oriented generator of the sphere under linear isometries
(`TauCeti.reducedSingularHomologySphereIsoOfOrientation_hom_naturality`), and the identification
of the generator of `Circle.uliftSingularHomologyOneIso` with the one selected by
`Complex.orientation` (`Circle.uliftSingularHomologyOneIso_inv_eq_complexOrientation`). The form
in `Circle` follows by `Circle.singularHomologyOneIso_eq_uliftSingularHomologyOneIso`.

## Main results

* `TauCeti.singularHomologyComplSingletonIsoOfOrientation_refl_hom_eq_uliftRadialProjectionAt`:
  the oriented local homology isomorphism of the identity chart of `E` at `p`, read through the
  connecting morphism and `Circle.uliftRadialProjectionAt φ p` in `H₁(ULift Circle; A) ≅ A`.
* `TauCeti.singularHomologyComplSingletonIsoOfOrientation_refl_hom_eq_radialProjection`: the same
  for `E : Type` and `φ : E ≃ₗᵢ[ℝ] ℂ`, read through `Circle.radialProjectionAt φ p` in
  `H₁(Circle; A) ≅ A`.

## References

* [A. Hatcher, *Algebraic Topology*][Hatcher2002]
  ([free copy](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf)), Section 2.1 (the long exact
  sequence of a pair) and Section 3.3 (local orientations).
-/

public section

noncomputable section

open CategoryTheory Limits AlgebraicTopology Metric Module

namespace TauCeti

universe u v w

variable {C : Type u} [Category.{v} C] [Abelian C] (A : C)

/-- **The local homology of an oriented plane, read in `ULift Circle`.** Let `E : Type w` be a
real inner product space of dimension two, oriented by `o`, and `φ : E ≃ₗᵢ[ℝ] ULift ℂ` a linear
isometry carrying `o` to `Complex.orientation` carried to `ULift ℂ` along
`ContinuousLinearEquiv.ulift`, and `A` an object of an abelian category with coproducts indexed by
`Type w`. At a point `p` of `E`, the oriented local homology isomorphism
`H₂(E, E ∖ {p}; A) ≅ A` of the identity chart is the connecting morphism of `(E, E ∖ {p})`,
followed by the map `Circle.uliftRadialProjectionAt φ p : E ∖ {p} → ULift Circle`,
`y ↦ φ (y - p) / |φ (y - p)|`, and by `Circle.uliftSingularHomologyOneIso`. -/
theorem singularHomologyComplSingletonIsoOfOrientation_refl_hom_eq_uliftRadialProjectionAt
    [HasCoproducts.{w} C] {E : Type w} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (o : Orientation ℝ E (Fin 2)) (hE : finrank ℝ E = 2) (p : E) (φ : E ≃ₗᵢ[ℝ] ULift.{w} ℂ)
    (hφ : o.map (Fin 2) φ.toLinearEquiv = Complex.orientation.map (Fin 2)
      (ContinuousLinearEquiv.ulift : ULift.{w} ℂ ≃L[ℝ] ℂ).symm.toLinearEquiv) :
    (singularHomologyComplSingletonIsoOfOrientation A
        (OpenPartialHomeomorph.refl E) (x := p) (by simp) (n := 1) o hE).hom =
      (TopPair.ofSubset ({p}ᶜ : Set (TopCat.of E))).singularHomologyδ A 2 1 rfl ≫
        ((singularHomologyFunctor C 1).obj A).map
          (TopCat.ofHom (Circle.uliftRadialProjectionAt φ p)) ≫
        (Circle.uliftSingularHomologyOneIso.{w} A).hom := by
  set sC := reducedSingularHomologySphereIsoOfOrientation A
    (Complex.orientation.map (Fin 2)
      (ContinuousLinearEquiv.ulift : ULift.{w} ℂ ≃L[ℝ] ℂ).symm.toLinearEquiv)
    (finrank_ulift.trans Complex.finrank_real_complex)
  set h := TopCat.ofHom Circle.uliftHomeomorphSphere.{w}.symm.toContinuousMap
  -- The map to `ULift Circle` is radial projection about `p`, then `φ` on unit spheres, then `h`.
  have hdir : TopCat.ofHom (Circle.uliftRadialProjectionAt φ p) =
      TopCat.ofHom (complSingletonHomotopyEquivSphere p).toFun ≫
        TopCat.ofHom ⟨φ.toLinearIsometry.unitSphereMap,
          φ.toLinearIsometry.continuous_unitSphereMap⟩ ≫ h := by
    ext y
    simp [h, map_smul, -map_sub]
  -- The oriented generator of the unit circle of `ULift ℂ`, read in `ULift Circle`.
  have hC : sC.hom = (reducedSingularHomologyι A 1).app _ ≫
      ((singularHomologyFunctor C 1).obj A).map h ≫
      (Circle.uliftSingularHomologyOneIso A).hom := by
    rw [← cancel_epi sC.inv, Iso.inv_hom_id, ← Category.assoc, ← Category.assoc,
      Category.assoc sC.inv, ← Circle.uliftSingularHomologyOneIso_inv_eq_complexOrientation,
      Iso.inv_hom_id]
  have hnat := reducedSingularHomologySphereIsoOfOrientation_hom_naturality A o
    _ φ hφ hE
  dsimp only at hnat
  refine (singularHomologyComplSingletonIsoOfOrientation_refl_hom _ _ _ _).trans ?_
  -- Naturality of the inclusion of reduced homology, taken at a map out of `TopCat.of {p}ᶜ`: the
  -- rewrite by the `ofSubset` form of `reducedSingularHomologyδ_comp_ι` below needs the punctured
  -- plane written as a space, not as the subspace of the pair.
  have hι := (reducedSingularHomologyι A 1).naturality
    (TopCat.ofHom (complSingletonHomotopyEquivSphere p).toFun ≫
      TopCat.ofHom ⟨φ.toLinearIsometry.unitSphereMap, φ.toLinearIsometry.continuous_unitSphereMap⟩)
  rw [← hnat, hC, ← Functor.map_comp_assoc, reassoc_of% hι, ← Functor.map_comp_assoc,
    TopPair.reducedSingularHomologyδ_ofSubset_comp_ι_comp_map_assoc, Category.assoc, ← hdir,
    singularHomologyFunctor_obj_map]
  -- The degrees of the two connecting morphisms are written `1 + 1` and `2`.
  rfl

/-- **The local homology of an oriented plane, read in `Circle`.** Let `E` be a real inner
product space of dimension two, oriented by `o`, and `φ : E ≃ₗᵢ[ℝ] ℂ` a linear isometry carrying
`o` to `Complex.orientation`, and `A` an object of an abelian category with coproducts. At a
point `p` of `E`, the oriented local homology isomorphism
`H₂(E, E ∖ {p}; A) ≅ A` of the identity chart is the connecting morphism of `(E, E ∖ {p})`,
followed by the map `Circle.radialProjectionAt φ p : E ∖ {p} → Circle`,
`y ↦ φ (y - p) / |φ (y - p)|`, and by `Circle.singularHomologyOneIso`. -/
theorem singularHomologyComplSingletonIsoOfOrientation_refl_hom_eq_radialProjection
    [HasCoproducts.{0} C] {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (o : Orientation ℝ E (Fin 2)) (hE : finrank ℝ E = 2) (p : E) (φ : E ≃ₗᵢ[ℝ] ℂ)
    (hφ : o.map (Fin 2) φ.toLinearEquiv = Complex.orientation) :
    (singularHomologyComplSingletonIsoOfOrientation A
        (OpenPartialHomeomorph.refl E) (x := p) (by simp) (n := 1) o hE).hom =
      (TopPair.ofSubset ({p}ᶜ : Set (TopCat.of E))).singularHomologyδ A 2 1 rfl ≫
        ((singularHomologyFunctor C 1).obj A).map
          (TopCat.ofHom (Circle.radialProjectionAt φ p)) ≫
        (Circle.singularHomologyOneIso A).hom := by
  have hψ : o.map (Fin 2) (φ.trans (LinearIsometryEquiv.ulift ℝ ℂ).symm).toLinearEquiv =
      Complex.orientation.map (Fin 2)
        (ContinuousLinearEquiv.ulift : ULift.{0} ℂ ≃L[ℝ] ℂ).symm.toLinearEquiv := by
    rw [← hφ, LinearIsometryEquiv.toLinearEquiv_trans, Orientation.map_trans,
      ← LinearIsometryEquiv.toContinuousLinearEquiv_ulift,
      ← LinearIsometryEquiv.toContinuousLinearEquiv_symm]
    exact congrArg (Orientation.map (Fin 2) · _) (LinearEquiv.ext fun x ↦ by simp)
  rw [singularHomologyComplSingletonIsoOfOrientation_refl_hom_eq_uliftRadialProjectionAt A o hE p
    _ hψ, Circle.uliftRadialProjectionAt_trans_ulift_symm,
    Circle.singularHomologyOneIso_eq_uliftSingularHomologyOneIso]
  simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, TopCat.isoOfHomeo_inv,
    TopCat.ofHom_comp, Functor.map_comp]
  exact congrArg (_ ≫ ·) (Category.assoc _ _ _)

end TauCeti

end
