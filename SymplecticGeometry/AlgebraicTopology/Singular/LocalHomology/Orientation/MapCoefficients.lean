/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Chart
public import SymplecticGeometry.AlgebraicTopology.Singular.RelativeMapCoefficients
public import SymplecticGeometry.AlgebraicTopology.SimplicialSet.Homology.Relative.RestrictScalars
import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.MapCoefficients
import SymplecticGeometry.AlgebraicTopology.Singular.SphereMapCoefficients
import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Coefficients

/-!
# The oriented local homology isomorphism under a change of coefficients

Let `φ : M ⇀ E` be a chart at a point `x` of a `T₁` space `M`, into a real inner product space
`E` of dimension `n + 1` with an orientation `o`. Tau Ceti identifies the local homology
`Hₙ₊₁(M, M ∖ {x}; R)` with the coefficient object `R`
(`TauCeti.singularHomologyComplSingletonIsoOfOrientation`), and shows that this identification is
natural for a morphism of coefficients within one abelian category
(`TauCeti.singularHomologyComplSingletonIsoOfOrientation_hom_coefficient_naturality`). This file
shows that it also commutes with the changes of coefficients that leave the category:

* an additive functor `F : C ⥤ D` that preserves coproducts and homology, through the comparison
  `F (Hₙ₊₁(M, M ∖ {x}; R)) ≅ Hₙ₊₁(M, M ∖ {x}; F R)` of `TopPair.singularHomologyMapCoefficientsIso`;
* a change of rings `f : R →+* S` with an `R`-linear map `g : N₁ ⟶ f^* N₂`, through
  `SSetPair.restrictScalarsHomologyMap`;
* the cast of integral coefficients `ULift ℤ` to a ring `K`, through
  `SSetPair.intCastHomologyMap`: the integer that the isomorphism gives an integral class, cast to
  `K`, is what it gives the class cast to `K`.

## Main results

* `TauCeti.singularHomologyComplSingletonIsoOfOrientation_hom_functor_naturality`,
  `TauCeti.singularHomologyComplSingletonIsoOfOrientation_hom_restrictScalars_naturality` and
  `TauCeti.singularHomologyComplSingletonIsoOfOrientation_hom_intCastHomologyMap`: the oriented
  isomorphism commutes with an exact functor of coefficients, with a change of rings and with the
  cast of integral coefficients.
* `TauCeti.singularHomologyComplSingletonIsoOfOrientation_inv_functor_naturality` and
  `TauCeti.singularHomologyComplSingletonIsoOfOrientation_inv_restrictScalars_naturality`: the
  inverse forms of the first two, as Tau Ceti's
  `TauCeti.singularHomologyComplSingletonIsoOfOrientation_inv_coefficient_naturality` is of its
  same-category naturality.

The functor case follows Tau Ceti's proof of
`TauCeti.singularHomologyComplSingletonIsoOfOrientation_hom_coefficient_naturality`: the
identification with the homology of the sphere by
`TauCeti.singularHomologyComplSingletonIso_hom_functor_naturality`, and the generator of the
sphere by `TauCeti.reducedSingularHomologySphereIso_hom_functor_naturality`. The change of rings
is the functor case for restriction of scalars combined with Tau Ceti's same-category
naturality, as in the proof of
`TauCeti.singularHomologyDiskBoundaryPairIso_hom_restrictScalars_naturality`.

## References

* [A. Hatcher, *Algebraic Topology*][Hatcher2002]
  ([free copy](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf)), Section 3.3 (local orientations,
  with coefficients in a ring) and Section 3.A (change of coefficients).
-/

public section

noncomputable section

open CategoryTheory Limits Module AlgebraicTopology

universe w v v' u u' w'

namespace TauCeti

variable {C : Type u} {D : Type u'} [Category.{v} C] [Category.{v'} D] [Abelian C] [Abelian D]
  [HasCoproducts.{w} C] [HasCoproducts.{w} D] (F : C ⥤ D) [F.Additive]
  [∀ T : Type w, PreservesColimitsOfShape (Discrete T) F] [F.PreservesHomology] (R : C)

variable {M E : Type w} [TopologicalSpace M] [T1Space M] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E]

/-- **The oriented local homology isomorphism commutes with an exact functor of coefficients.**
For a chart `φ` at `x` into a real inner product space `E` of dimension `n + 1` with an orientation
`o`, the comparison `F (Hₙ₊₁(M, M ∖ {x}; R)) ≅ Hₙ₊₁(M, M ∖ {x}; F R)` followed by the
identification `Hₙ₊₁(M, M ∖ {x}; F R) ≅ F R` selected by `o` is `F` applied to the identification
`Hₙ₊₁(M, M ∖ {x}; R) ≅ R` selected by `o`. -/
@[reassoc]
theorem singularHomologyComplSingletonIsoOfOrientation_hom_functor_naturality
    (φ : OpenPartialHomeomorph M E) {x : M} (hx : x ∈ φ.source) {n : ℕ}
    (o : Orientation ℝ E (Fin (n + 1))) (hE : finrank ℝ E = n + 1) :
    ((TopPair.ofSubset ({x}ᶜ : Set (TopCat.of M))).singularHomologyMapCoefficientsIso F R
          (n + 1)).hom ≫
        (singularHomologyComplSingletonIsoOfOrientation (F.obj R) φ hx o hE).hom =
      F.map (singularHomologyComplSingletonIsoOfOrientation R φ hx o hE).hom := by
  rw [singularHomologyComplSingletonIsoOfOrientation_hom,
    singularHomologyComplSingletonIsoOfOrientation_hom,
    singularHomologyComplSingletonIso_hom_functor_naturality_assoc, F.map_comp,
    reducedSingularHomologySphereIsoOfOrientation_eq R o hE _
      (o.finOrthonormalBasis_orientation (Nat.succ_pos n) hE),
    reducedSingularHomologySphereIsoOfOrientation_eq (F.obj R) o hE _
      (o.finOrthonormalBasis_orientation (Nat.succ_pos n) hE),
    reducedSingularHomologySphereIso_hom_functor_naturality]

/-- **Inverse form of the functor naturality of the oriented local homology isomorphism.** For a
chart `φ` at `x` into a real inner product space `E` of dimension `n + 1` with an orientation `o`,
`F` applied to the inverse of the identification `Hₙ₊₁(M, M ∖ {x}; R) ≅ R` selected by `o`,
followed by the comparison `F (Hₙ₊₁(M, M ∖ {x}; R)) ≅ Hₙ₊₁(M, M ∖ {x}; F R)`, is the inverse of
the identification `Hₙ₊₁(M, M ∖ {x}; F R) ≅ F R` selected by `o`. -/
@[reassoc]
theorem singularHomologyComplSingletonIsoOfOrientation_inv_functor_naturality
    (φ : OpenPartialHomeomorph M E) {x : M} (hx : x ∈ φ.source) {n : ℕ}
    (o : Orientation ℝ E (Fin (n + 1))) (hE : finrank ℝ E = n + 1) :
    F.map (singularHomologyComplSingletonIsoOfOrientation R φ hx o hE).inv ≫
        ((TopPair.ofSubset ({x}ᶜ : Set (TopCat.of M))).singularHomologyMapCoefficientsIso F R
          (n + 1)).hom =
      (singularHomologyComplSingletonIsoOfOrientation (F.obj R) φ hx o hE).inv := by
  rw [← cancel_mono (singularHomologyComplSingletonIsoOfOrientation (F.obj R) φ hx o hE).hom,
    Category.assoc, singularHomologyComplSingletonIsoOfOrientation_hom_functor_naturality,
    ← F.map_comp, Iso.inv_hom_id, F.map_id, Iso.inv_hom_id]

section RestrictScalars

variable {R : Type v} {S : Type w'} [Ring R] [Ring S] (f : R →+* S) {N₁ : ModuleCat.{w} R}
  {N₂ : ModuleCat.{w} S} (g : N₁ ⟶ (ModuleCat.restrictScalars f).obj N₂)

/-- **The oriented local homology isomorphism commutes with a change of rings.** For a ring
homomorphism `f : R →+* S` and an `R`-linear map `g : N₁ ⟶ f^* N₂`, the change of coefficients
`Hₙ₊₁(M, M ∖ {x}; N₁) ⟶ f^* Hₙ₊₁(M, M ∖ {x}; N₂)` along `g`, followed by the restriction of
scalars of the identification `Hₙ₊₁(M, M ∖ {x}; N₂) ≅ N₂` selected by an orientation `o`, is the
identification `Hₙ₊₁(M, M ∖ {x}; N₁) ≅ N₁` selected by `o`, followed by `g`. -/
@[reassoc]
theorem singularHomologyComplSingletonIsoOfOrientation_hom_restrictScalars_naturality
    (φ : OpenPartialHomeomorph M E) {x : M} (hx : x ∈ φ.source) {n : ℕ}
    (o : Orientation ℝ E (Fin (n + 1))) (hE : finrank ℝ E = n + 1) :
    SSetPair.restrictScalarsHomologyMap f g
        (TopPair.toSSetPair.obj (TopPair.ofSubset ({x}ᶜ : Set (TopCat.of M)))) (n + 1) ≫
        (ModuleCat.restrictScalars f).map
          (singularHomologyComplSingletonIsoOfOrientation N₂ φ hx o hE).hom =
      (singularHomologyComplSingletonIsoOfOrientation N₁ φ hx o hE).hom ≫ g := by
  rw [SSetPair.restrictScalarsHomologyMap_eq_homologyMap_comp_homologyMapCoefficientsIso_inv,
    Category.assoc, ← TopPair.singularHomologyMapCoefficientsIso_def,
    ← singularHomologyComplSingletonIsoOfOrientation_hom_functor_naturality, Iso.inv_hom_id_assoc,
    ← singularHomologyComplSingletonIsoOfOrientation_hom_coefficient_naturality,
    TopPair.singularHomologyCoefficientMap_def]

/-- **Inverse form of the change-of-rings naturality of the oriented local homology isomorphism.**
For a ring homomorphism `f : R →+* S` and an `R`-linear map `g : N₁ ⟶ f^* N₂`, the inverse of the
identification `Hₙ₊₁(M, M ∖ {x}; N₁) ≅ N₁` selected by an orientation `o`, followed by the change
of coefficients `Hₙ₊₁(M, M ∖ {x}; N₁) ⟶ f^* Hₙ₊₁(M, M ∖ {x}; N₂)` along `g`, is `g` followed by
the restriction of scalars of the inverse of the identification `Hₙ₊₁(M, M ∖ {x}; N₂) ≅ N₂`
selected by `o`. -/
@[reassoc]
theorem singularHomologyComplSingletonIsoOfOrientation_inv_restrictScalars_naturality
    (φ : OpenPartialHomeomorph M E) {x : M} (hx : x ∈ φ.source) {n : ℕ}
    (o : Orientation ℝ E (Fin (n + 1))) (hE : finrank ℝ E = n + 1) :
    (singularHomologyComplSingletonIsoOfOrientation N₁ φ hx o hE).inv ≫
        SSetPair.restrictScalarsHomologyMap f g
          (TopPair.toSSetPair.obj (TopPair.ofSubset ({x}ᶜ : Set (TopCat.of M)))) (n + 1) =
      g ≫ (ModuleCat.restrictScalars f).map
        (singularHomologyComplSingletonIsoOfOrientation N₂ φ hx o hE).inv := by
  rw [← cancel_mono ((ModuleCat.restrictScalars f).map
      (singularHomologyComplSingletonIsoOfOrientation N₂ φ hx o hE).hom), Category.assoc,
    singularHomologyComplSingletonIsoOfOrientation_hom_restrictScalars_naturality,
    Iso.inv_hom_id_assoc, Category.assoc, ← Functor.map_comp, Iso.inv_hom_id,
    CategoryTheory.Functor.map_id, Category.comp_id]

end RestrictScalars

variable (K : Type w) [Ring K]

/-- **The oriented local homology isomorphism commutes with the cast of integers to a ring.** Let
`z` be a class of `Hₙ₊₁(M, M ∖ {x})` with coefficients in the `ℤ`-module `ULift ℤ`, which the
identification selected by an orientation `o` sends to the integer `m`. Then the identification
selected by `o` with coefficients in the ring `K` sends the class `z` cast to `K`
(`SSetPair.intCastHomologyMap`) to `(m : K)`. -/
theorem singularHomologyComplSingletonIsoOfOrientation_hom_intCastHomologyMap
    (φ : OpenPartialHomeomorph M E) {x : M} (hx : x ∈ φ.source) {n : ℕ}
    (o : Orientation ℝ E (Fin (n + 1))) (hE : finrank ℝ E = n + 1)
    (z : ((TopPair.ofSubset ({x}ᶜ : Set (TopCat.of M))).singularHomology
      (ModuleCat.of ℤ (ULift.{w} ℤ)) (n + 1) : ModuleCat.{w} ℤ)) :
    (singularHomologyComplSingletonIsoOfOrientation (ModuleCat.of K K) φ hx o hE).hom
        (SSetPair.intCastHomologyMap K
          (TopPair.toSSetPair.obj (TopPair.ofSubset ({x}ᶜ : Set (TopCat.of M)))) (n + 1) z) =
      (((singularHomologyComplSingletonIsoOfOrientation (ModuleCat.of ℤ (ULift.{w} ℤ)) φ hx o
        hE).hom z).down : K) := by
  have h := ConcreteCategory.congr_hom
    (singularHomologyComplSingletonIsoOfOrientation_hom_restrictScalars_naturality
      (algebraMap ℤ K) (ModuleCat.uliftUnitToRestrictScalarsMax (algebraMap ℤ K)) φ hx o hE) z
  rw [SSetPair.intCastHomologyMap_def]
  refine ((ConcreteCategory.comp_apply _ _ _).symm.trans h).trans
    ((ConcreteCategory.comp_apply _ _ _).trans ?_)
  -- The goal is an equation in the carrier of the restriction of scalars, which has no `Ring`
  -- instance: elaborate the two lemmas without the goal as expected type, so that the cast in
  -- `eq_intCast` is the one of `K`.
  exact ((ModuleCat.uliftUnitToRestrictScalarsMax_apply _ _).trans
    (eq_intCast (algebraMap ℤ K) _) :)

end TauCeti

end
