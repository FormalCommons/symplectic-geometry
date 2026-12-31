/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Chart
public import SymplecticGeometry.AlgebraicTopology.Singular.RelativeMapCoefficients
public import SymplecticGeometry.AlgebraicTopology.SimplicialSet.Homology.Relative.RestrictScalars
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
* a change of rings `f : R →+* S` with an `R`-linear map `g : M ⟶ f^* N`, through
  `SSetPair.restrictScalarsHomologyMap`;
* the cast of integral coefficients `ULift ℤ` to a ring `K`, through
  `SSetPair.intCastHomologyMap`: the integer that the isomorphism gives an integral class, cast to
  `K`, is what it gives the class cast to `K`.

## Main results

* `TauCeti.singularHomologyComplSingletonIsoOfChart_hom_functor_naturality`: the excision onto the
  chart commutes with an exact functor of coefficients.
* `TauCeti.singularHomologyComplSingletonIso_hom_functor_naturality`: so does the identification
  of local homology with the reduced homology of the unit sphere of `E`.
* `TauCeti.singularHomologyComplSingletonIsoOfOrientation_hom_functor_naturality`,
  `TauCeti.singularHomologyComplSingletonIsoOfOrientation_hom_restrictScalars_naturality` and
  `TauCeti.singularHomologyComplSingletonIsoOfOrientation_hom_intCastHomologyMap`: the oriented
  isomorphism commutes with an exact functor of coefficients, with a change of rings and with the
  cast of integral coefficients.

Each step of the construction is checked against the comparison of `F`, following Tau Ceti's
proofs of `TauCeti.singularHomologyComplSingletonIsoOfChart_hom_coefficient_naturality`,
`TauCeti.singularHomologyComplSingletonIso_hom_coefficient_naturality` and
`TauCeti.singularHomologyComplSingletonIsoOfOrientation_hom_coefficient_naturality`: the excision
by naturality of the comparison in the pair, the reduced connecting morphism by
`TopPair.map_reducedSingularHomologyδ_comp_reducedSingularHomologyFunctorCompIso_hom`, and the
generator of the sphere by `TauCeti.reducedSingularHomologySphereIso_hom_functor_naturality`. The
change of rings is the functor case for restriction of scalars combined with Tau Ceti's
same-category naturality, as in the proof of
`TauCeti.singularHomologyDiskBoundaryPairIso_hom_restrictScalars_naturality`.

## References

* [A. Hatcher, *Algebraic Topology*][Hatcher2002]
  ([free copy](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf)), Section 3.3 (local orientations,
  with coefficients in a ring) and Section 3.A (change of coefficients).
-/

public section

noncomputable section

open CategoryTheory Limits Metric Module AlgebraicTopology

universe w v v' u u' w'

namespace TauCeti

variable {C : Type u} {D : Type u'} [Category.{v} C] [Category.{v'} D] [Abelian C] [Abelian D]
  [HasCoproducts.{w} C] [HasCoproducts.{w} D] (F : C ⥤ D) [F.Additive]
  [∀ T : Type w, PreservesColimitsOfShape (Discrete T) F] [F.PreservesHomology] (R : C)

section Functor

variable {M : Type w} [TopologicalSpace M] [T1Space M]

/-- **The excision of a chart commutes with an exact functor of coefficients.** For a chart `φ` at
`x`, the comparison `F (Hₖ(M, M ∖ {x}; R)) ≅ Hₖ(M, M ∖ {x}; F R)` followed by the excision
`Hₖ(M, M ∖ {x}; F R) ≅ Hₖ(E, E ∖ {φ x}; F R)` is `F` applied to the excision with coefficients
`R`, followed by the comparison for `(E, E ∖ {φ x})`. -/
@[reassoc]
theorem singularHomologyComplSingletonIsoOfChart_hom_functor_naturality {E : Type w}
    [TopologicalSpace E] [T1Space E] (φ : OpenPartialHomeomorph M E) {x : M} (hx : x ∈ φ.source)
    (k : ℕ) :
    ((TopPair.ofSubset ({x}ᶜ : Set (TopCat.of M))).singularHomologyMapCoefficientsIso F R k).hom ≫
        (singularHomologyComplSingletonIsoOfChart (F.obj R) φ hx k).hom =
      F.map (singularHomologyComplSingletonIsoOfChart R φ hx k).hom ≫
        ((TopPair.ofSubset ({φ x}ᶜ : Set (TopCat.of E))).singularHomologyMapCoefficientsIso
          F R k).hom := by
  -- Both sides are determined on the image of the excision `Hₖ(U, U ∖ {x}) ⟶ Hₖ(M, M ∖ {x})`.
  have := TopPair.isIso_singularHomologyMap_excisionMap_of_isClosed_subset R
    (X := TopCat.of M) φ.open_source isClosed_singleton (Set.singleton_subset_iff.2 hx) k
  rw [← cancel_epi (F.map (TopPair.singularHomologyMap
      (TopPair.excisionMap (X := TopCat.of M) φ.source {x}ᶜ) R k)),
    TopPair.singularHomologyMapCoefficientsIso_hom_naturality_assoc,
    singularHomologyMap_excisionMap_comp_singularHomologyComplSingletonIsoOfChart_hom,
    ← F.map_comp_assoc,
    singularHomologyMap_excisionMap_comp_singularHomologyComplSingletonIsoOfChart_hom,
    F.map_comp_assoc, TopPair.singularHomologyMapCoefficientsIso_hom_naturality,
    TopPair.singularHomologyMapCoefficientsIso_hom_naturality_assoc]

variable {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **The identification of local homology with the homology of a sphere commutes with an exact
functor of coefficients.** For a chart `φ` at `x` into a real normed space `E`, the comparison
`F (Hₖ₊₁(M, M ∖ {x}; R)) ≅ Hₖ₊₁(M, M ∖ {x}; F R)` followed by the identification with
`H̃ₖ(S; F R)`, for the unit sphere `S` of `E`, is `F` applied to the identification with
`H̃ₖ(S; R)`, followed by the comparison `F (H̃ₖ(S; R)) ≅ H̃ₖ(S; F R)`. -/
@[reassoc]
theorem singularHomologyComplSingletonIso_hom_functor_naturality (φ : OpenPartialHomeomorph M E)
    {x : M} (hx : x ∈ φ.source) (k : ℕ) :
    ((TopPair.ofSubset ({x}ᶜ : Set (TopCat.of M))).singularHomologyMapCoefficientsIso F R
          (k + 1)).hom ≫
        (singularHomologyComplSingletonIso (F.obj R) φ hx k).hom =
      F.map (singularHomologyComplSingletonIso R φ hx k).hom ≫
        (F.reducedSingularHomologyFunctorCompIso R k).hom.app (TopCat.of (sphere (0 : E) 1)) := by
  -- The radial projection, with source the subspace of the pair `(E, E ∖ {φ x})`.
  have h := (F.reducedSingularHomologyFunctorCompIso R k).hom.naturality
    (X := (TopPair.ofSubset ({φ x}ᶜ : Set (TopCat.of E))).snd)
    (TopCat.ofHom (complSingletonHomotopyEquivSphere (φ x)).toFun)
  have hδ := TopPair.map_reducedSingularHomologyδ_comp_reducedSingularHomologyFunctorCompIso_hom F R
    (TopPair.ofSubset ({φ x}ᶜ : Set (TopCat.of E))) k
  simp only [singularHomologyComplSingletonIso_hom, F.map_comp, Category.assoc,
    singularHomologyComplSingletonIsoOfChart_hom_functor_naturality_assoc]
  -- The subspace of the pair and the source of radial projection are written differently, so the
  -- square of the connecting morphism and that of radial projection are composed as terms.
  exact congrArg (_ ≫ ·) (((reassoc_of% hδ) _).symm.trans (congrArg (_ ≫ ·) h.symm))

end Functor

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
