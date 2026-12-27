/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Analysis.Complex.RadialProjection
public import TauCeti.AlgebraicTopology.Singular.Circle
public import Mathlib.LinearAlgebra.Complex.Orientation
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Chart
import SymplecticGeometry.AlgebraicTopology.Singular.Circle.Basic
import SymplecticGeometry.AlgebraicTopology.Singular.ReducedRelative

/-!
# The local homology of an oriented plane, read in `Circle`

Let `E` be a real inner product space of dimension two, oriented by `o`, and `φ : E ≃ₗᵢ[ℝ] ℂ` a
linear isometry carrying `o` to `Complex.orientation`, and let `A` be an object of an abelian
category with coproducts. For a point `p` of `E`, Tau Ceti's oriented local homology isomorphism
`H₂(E, E ∖ {p}; A) ≅ A` of the identity chart
(`TauCeti.singularHomologyComplSingletonIsoOfOrientation`) is the connecting morphism of the pair
`(E, E ∖ {p})`, followed by the map `Circle.radialProjectionAt φ p : E ∖ {p} → Circle`,
`y ↦ φ (y - p) / |φ (y - p)|`, and then by `Circle.singularHomologyOneIso`.

The proof combines the description of the isomorphism of the identity chart through radial
projection onto the unit sphere (`TauCeti.singularHomologyComplSingletonIsoOfOrientation_refl_hom`),
the naturality of the oriented generator of the sphere under linear isometries
(`TauCeti.reducedSingularHomologySphereIsoOfOrientation_hom_naturality`), and the identification
of the generator of `Circle.singularHomologyOneIso` with the one selected by `Complex.orientation`
(`Circle.singularHomologyOneIso_inv_eq_complexOrientation`).

## Main results

* `TauCeti.singularHomologyComplSingletonIsoOfOrientation_refl_hom_eq_radialProjection`: the
  oriented local homology isomorphism of the identity chart of `E` at `p`, read through the
  connecting morphism and `Circle.radialProjectionAt φ p` in `H₁(Circle; A) ≅ A`.

## References

* [A. Hatcher, *Algebraic Topology*][Hatcher2002]
  ([free copy](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf)), Section 2.1 (the long exact
  sequence of a pair) and Section 3.3 (local orientations).
-/

public section

noncomputable section

open CategoryTheory Limits AlgebraicTopology Metric Module

namespace TauCeti

universe u v

variable {C : Type u} [Category.{v} C] [HasCoproducts.{0} C] [Abelian C] (A : C)
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **The local homology of an oriented plane, read in `Circle`.** Let `E` be a real inner
product space of dimension two, oriented by `o`, and `φ : E ≃ₗᵢ[ℝ] ℂ` a linear isometry carrying
`o` to `Complex.orientation`, and `A` an object of an abelian category with coproducts. At a
point `p` of `E`, the oriented local homology isomorphism
`H₂(E, E ∖ {p}; A) ≅ A` of the identity chart is the connecting morphism of `(E, E ∖ {p})`,
followed by the map `Circle.radialProjectionAt φ p : E ∖ {p} → Circle`,
`y ↦ φ (y - p) / |φ (y - p)|`, and by `Circle.singularHomologyOneIso`. -/
theorem singularHomologyComplSingletonIsoOfOrientation_refl_hom_eq_radialProjection
    (o : Orientation ℝ E (Fin 2)) (hE : finrank ℝ E = 2) (p : E) (φ : E ≃ₗᵢ[ℝ] ℂ)
    (hφ : o.map (Fin 2) φ.toLinearEquiv = Complex.orientation) :
    (singularHomologyComplSingletonIsoOfOrientation A
        (OpenPartialHomeomorph.refl E) (x := p) (by simp) (n := 1) o hE).hom =
      (TopPair.ofSubset ({p}ᶜ : Set (TopCat.of E))).singularHomologyδ A 2 1 rfl ≫
        ((singularHomologyFunctor C 1).obj A).map
          (TopCat.ofHom (Circle.radialProjectionAt φ p)) ≫
        (Circle.singularHomologyOneIso A).hom := by
  set sC := reducedSingularHomologySphereIsoOfOrientation A Complex.orientation
    Complex.finrank_real_complex
  set h := TopCat.ofHom Circle.homeomorphSphere.symm.toContinuousMap
  -- The map to `Circle` is radial projection about `p`, then `φ` on unit spheres, then `h`.
  have hdir : TopCat.ofHom (Circle.radialProjectionAt φ p) =
      TopCat.ofHom (complSingletonHomotopyEquivSphere p).toFun ≫
        TopCat.ofHom ⟨φ.toLinearIsometry.unitSphereMap,
          φ.toLinearIsometry.continuous_unitSphereMap⟩ ≫ h := by
    ext y
    simp [h, map_smul, -map_sub]
  -- The oriented generator of the unit circle of `ℂ`, read in `Circle`.
  have hC : sC.hom = (reducedSingularHomologyι A 1).app _ ≫
      ((singularHomologyFunctor C 1).obj A).map h ≫
      (Circle.singularHomologyOneIso A).hom := by
    rw [← cancel_epi sC.inv, Iso.inv_hom_id, ← Category.assoc, ← Category.assoc,
      Category.assoc sC.inv, ← Circle.singularHomologyOneIso_inv_eq_complexOrientation,
      Iso.inv_hom_id]
  have hnat := reducedSingularHomologySphereIsoOfOrientation_hom_naturality A o
    Complex.orientation φ hφ hE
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
  -- The middle object of the composite on the right is the homology of the subspace of the pair,
  -- which is that of `{p}ᶜ` only after unfolding, so the reassociation is closed by a term.
  exact Category.assoc _ _ _

end TauCeti

end
