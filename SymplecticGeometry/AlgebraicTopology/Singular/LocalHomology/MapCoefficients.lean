/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Basic
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.System
public import SymplecticGeometry.AlgebraicTopology.Singular.RelativeMapCoefficients

/-!
# The local homology isomorphisms under an exact functor of coefficients

Let `φ : M ⇀ E` be a chart at a point `x` of a `T₁` space `M`. Tau Ceti identifies the local
homology `Hₖ(M, M ∖ {x}; R)` with `Hₖ(E, E ∖ {φ x}; R)` by excision
(`TauCeti.singularHomologyComplSingletonIsoOfChart`) and, for a real normed space `E`,
`Hₖ₊₁(M, M ∖ {x}; R)` with the reduced homology `H̃ₖ(S; R)` of the unit sphere `S` of `E`
(`TauCeti.singularHomologyComplSingletonIso`), and shows that both identifications are natural
for a morphism of coefficients within one abelian category. This file shows that both also
commute with an additive functor `F : C ⥤ D` that preserves coproducts and homology, through the
comparisons `F (Hₖ(X, A; R)) ≅ Hₖ(X, A; F R)` of `TopPair.singularHomologyMapCoefficientsIso` and
`F (H̃ₖ(X; R)) ≅ H̃ₖ(X; F R)` of `Functor.reducedSingularHomologyFunctorCompIso`.

## Main results

* `TauCeti.localHomologyPointClass_functor_naturality`: the class of a point in
  `H₀(M, M ∖ S; R)` commutes with an exact functor of coefficients.
* `TauCeti.singularHomologyComplSingletonIsoOfChart_hom_functor_naturality`: the excision onto the
  chart commutes with an exact functor of coefficients.
* `TauCeti.singularHomologyComplSingletonIso_hom_functor_naturality`: so does the identification
  of local homology with the reduced homology of the unit sphere of `E`.

The class of a point is the class of the point in `H₀(M; R)` followed by the quotient map, and
each of the two commutes with the comparisons, by
`CategoryTheory.Functor.map_singularHomology₀Section_comp_singularHomologyFunctorObjCompIso_hom`
and `TopPair.map_singularHomologyπ_comp_singularHomologyMapCoefficientsIso_hom`, as in Tau Ceti's
proof of `TauCeti.localHomologyPointClass_coefficient_naturality`.

The proofs of the two chart results follow Tau Ceti's proofs of
`TauCeti.singularHomologyComplSingletonIsoOfChart_hom_coefficient_naturality` and
`TauCeti.singularHomologyComplSingletonIso_hom_coefficient_naturality`: the excision by
naturality of the comparison in the pair, and the connecting morphism by
`TopPair.map_reducedSingularHomologyδ_comp_reducedSingularHomologyFunctorCompIso_hom`.

## References

* [A. Hatcher, *Algebraic Topology*][Hatcher2002]
  ([free copy](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf)), Section 3.3 (local homology)
  and Section 3.A (change of coefficients).
-/

public section

noncomputable section

open CategoryTheory Limits Metric

universe w v v' u u'

namespace TauCeti

variable {C : Type u} {D : Type u'} [Category.{v} C] [Category.{v'} D] [Abelian C] [Abelian D]
  [HasCoproducts.{w} C] [HasCoproducts.{w} D] (F : C ⥤ D) [F.Additive]
  [∀ T : Type w, PreservesColimitsOfShape (Discrete T) F] [F.PreservesHomology] (R : C)

variable {M : Type w} [TopologicalSpace M]

/-- **The class of a point in local homology commutes with an exact functor of coefficients.**
`F` applied to the class of `x` in `H₀(M, M ∖ S; R)`, followed by the comparison
`F (H₀(M, M ∖ S; R)) ≅ H₀(M, M ∖ S; F R)`, is the class of `x` in `H₀(M, M ∖ S; F R)`. -/
@[reassoc]
theorem localHomologyPointClass_functor_naturality (S : Set M) (x : M) :
    F.map (localHomologyPointClass R S x) ≫
        ((TopPair.ofSubset (Sᶜ : Set (TopCat.of M))).singularHomologyMapCoefficientsIso F R
          0).hom =
      localHomologyPointClass (F.obj R) S x := by
  rw [localHomologyPointClass_def, localHomologyPointClass_def]
  -- The point section is typed on the homology of the singular simplicial set of `M` and the
  -- quotient map on that of the pair's ambient space, which agree only up to unfolding, so the
  -- squares are composed as terms, as in Tau Ceti's
  -- `TauCeti.localHomologyPointClass_coefficient_naturality`.
  refine (congrArg (· ≫ _) (F.map_comp _ _)).trans ?_
  refine (Category.assoc _ _ _).trans ?_
  refine (congrArg (F.map (singularHomology₀Section R (X := TopCat.of M) x) ≫ ·)
    (TopPair.map_singularHomologyπ_comp_singularHomologyMapCoefficientsIso_hom F R
      (TopPair.ofSubset (Sᶜ : Set (TopCat.of M))) 0)).trans ?_
  exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _)
    (Functor.map_singularHomology₀Section_comp_singularHomologyFunctorObjCompIso_hom F R
      (X := TopCat.of M) x))

variable [T1Space M]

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


end TauCeti

end
