/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Relative
public import SymplecticGeometry.AlgebraicTopology.SimplicialSet.Homology.Relative.ULift

/-!
# Singular homology across universes

A topological pair `P : TopPair.{v}` and a module `M : ModuleCat.{v} k` can be moved to a larger
universe by wrapping the spaces and the module in `ULift`. This file shows that relative singular
homology commutes with this change of universe: the universe lift of `Hₙ(P; M)` is
`Hₙ(P'; M')`, where `P'` is the lifted pair and `M'` the lifted module
(`TopPair.uliftSingularHomologyIso`), naturally in maps of pairs
(`TopPair.map_singularHomologyMap_comp_uliftSingularHomologyIso_hom`). With the same comparison for
the singular homology of a space (`TopCat.uliftSingularHomologyIso`, natural in the space by
`TopCat.map_homologyMap_comp_uliftSingularHomologyIso_hom`) it commutes with the connecting
morphisms of the long exact sequences
(`TopPair.map_singularHomologyδ_comp_uliftSingularHomologyIso_hom`).

The comparison is built in two steps.

* A singular simplex of the lift of a space `X` is a singular simplex of `X` followed by the
  homeomorphism `X ≃ₜ TopCat.uliftFunctor.obj X`, so the singular simplicial set of the lift is the
  lift of the singular simplicial set (`TopCat.toSSetUliftIso`), and likewise for pairs
  (`TopPair.toSSetPairUliftIso`).
* The homology of simplicial sets and of their pairs commutes with the universe lift
  (`SSet.uliftHomologyIso`, `SSetPair.uliftHomologyIso`, and the compatibility of the latter with
  connecting morphisms `SSetPair.map_homologyδ_comp_uliftHomologyIso_hom`); combining it with the
  first step gives the comparisons of singular homology.

## Main definitions

* `TopPair.uliftFunctor`: the universe lift of topological pairs.
* `TopCat.uliftSingularHomologyIso`, `TopPair.uliftSingularHomologyIso`: the comparison for
  singular homology and for relative singular homology.

## References

* [A. Hatcher, *Algebraic Topology*][Hatcher2002]
  ([free copy](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf)), Section 2.1.
-/

public section

noncomputable section

open CategoryTheory Limits Simplicial

universe w v u

namespace TopCat

/-- The singular simplicial set of the universe lift of a space `X` is the universe lift of the
singular simplicial set of `X`: a singular simplex of the lift is a singular simplex of `X`
followed by the homeomorphism `X ≃ₜ TopCat.uliftFunctor.obj X`. -/
def toSSetUliftIso (X : TopCat.{v}) :
    toSSet.obj (uliftFunctor.{u}.obj X) ≅ SSet.uliftFunctor.{u}.obj (toSSet.obj X) :=
  NatIso.ofComponents (fun n ↦ Equiv.toIso
    (((uliftFunctor.{u}.obj X).toSSetObjEquiv n).trans
      (((Homeomorph.refl _).continuousMapCongr X.uliftFunctorObjHomeo.{u}.symm).trans
        ((X.toSSetObjEquiv n).symm.trans Equiv.ulift.symm))))
    (fun _ ↦ (rfl))

/-- On singular simplices, `TopCat.toSSetUliftIso` composes a simplex of the lift of `X` with the
homeomorphism `TopCat.uliftFunctor.obj X ≃ₜ X`. -/
@[simp]
lemma toSSetUliftIso_hom_app_apply (X : TopCat.{v}) (n : SimplexCategoryᵒᵖ)
    (σ : (toSSet.obj (uliftFunctor.{u}.obj X)).obj n) :
    dsimp% ((toSSetUliftIso X).hom.app n) σ =
      (toSSet.obj X).uliftFunctorObjEquiv n ((X.toSSetObjEquiv n).symm
        (X.uliftFunctorObjHomeo.{u}.symm.toContinuousMap.comp
          ((uliftFunctor.{u}.obj X).toSSetObjEquiv n σ))) :=
  ULift.ext (SSet.uliftFunctorObjEquiv_down ..).symm

/-- On singular simplices, the inverse of `TopCat.toSSetUliftIso` composes a simplex of `X` with
the homeomorphism `X ≃ₜ TopCat.uliftFunctor.obj X`. -/
@[simp]
lemma toSSetUliftIso_inv_app_apply (X : TopCat.{v}) (n : SimplexCategoryᵒᵖ)
    (σ : (SSet.uliftFunctor.{u}.obj (toSSet.obj X)).obj n) :
    dsimp% ((toSSetUliftIso X).inv.app n) σ =
      ((uliftFunctor.{u}.obj X).toSSetObjEquiv n).symm
        (X.uliftFunctorObjHomeo.{u}.toContinuousMap.comp
          (X.toSSetObjEquiv n (((toSSet.obj X).uliftFunctorObjEquiv n).symm σ))) := by
  rw [SSet.uliftFunctorObjEquiv_symm_eq_down]
  rfl

/-- The comparison `TopCat.toSSetUliftIso` is natural in the space. -/
@[reassoc]
lemma toSSet_map_uliftFunctor_map_comp_toSSetUliftIso_hom {X Y : TopCat.{v}} (f : X ⟶ Y) :
    toSSet.map (uliftFunctor.{u}.map f) ≫ (toSSetUliftIso Y).hom =
      (toSSetUliftIso X).hom ≫ SSet.uliftFunctor.map (toSSet.map f) :=
  (rfl)

/-- The inverse of the comparison `TopCat.toSSetUliftIso` is natural in the space. -/
@[reassoc]
lemma uliftFunctor_map_toSSet_map_comp_toSSetUliftIso_inv {X Y : TopCat.{v}} (f : X ⟶ Y) :
    SSet.uliftFunctor.map (toSSet.map f) ≫ (toSSetUliftIso Y).inv =
      (toSSetUliftIso X).inv ≫ toSSet.map (uliftFunctor.{u}.map f) := by
  rw [Iso.comp_inv_eq, Category.assoc, toSSet_map_uliftFunctor_map_comp_toSSetUliftIso_hom,
    Iso.inv_hom_id_assoc]

end TopCat

namespace TopPair

/-- The universe lift of a topological pair: both spaces are lifted by `TopCat.uliftFunctor`. -/
-- Reducible and exposed, so that the sides of a lifted pair are, also for `rw` and `simp`, the
-- lifted sides, as the comparisons of chains and of singular simplicial sets need.
@[expose, reducible]
def uliftFunctor : TopPair.{v} ⥤ TopPair.{max v u} where
  obj P := TopPair.of (TopCat.uliftFunctor.{u}.map P.map)
    (P.fst.uliftFunctorObjHomeo.isEmbedding.comp
      (P.isEmbedding_map.comp P.snd.uliftFunctorObjHomeo.symm.isEmbedding))
  map f := TopPair.ofHom (TopCat.uliftFunctor.map (Hom.fst f)) (TopCat.uliftFunctor.map (Hom.snd f))
    ((Functor.map_comp ..).symm.trans ((congrArg TopCat.uliftFunctor.{u}.map (Arrow.w f.hom)).trans
      (Functor.map_comp ..)))

/-- The singular pair of the universe lift of a topological pair `P` is the universe lift of the
singular pair of `P`. -/
def toSSetPairUliftIso (P : TopPair.{v}) :
    toSSetPair.obj (uliftFunctor.{v, u}.obj P) ≅
      SSetPair.uliftFunctor.{v, u}.obj (toSSetPair.obj P) :=
  MorphismProperty.Comma.isoMk (TopCat.toSSetUliftIso P.snd) (TopCat.toSSetUliftIso P.fst)
    (TopCat.toSSet_map_uliftFunctor_map_comp_toSSetUliftIso_hom P.map).symm

/-- The comparison `TopPair.toSSetPairUliftIso` is natural in the pair. -/
@[reassoc]
lemma toSSetPair_map_uliftFunctor_map_comp_toSSetPairUliftIso_hom {P Q : TopPair.{v}}
    (f : P ⟶ Q) :
    toSSetPair.map (uliftFunctor.{v, u}.map f) ≫ (toSSetPairUliftIso Q).hom =
      (toSSetPairUliftIso P).hom ≫ SSetPair.uliftFunctor.map (toSSetPair.map f) :=
  (rfl)

/-- The inverse of the comparison `TopPair.toSSetPairUliftIso` is natural in the pair. -/
@[reassoc]
lemma uliftFunctor_map_toSSetPair_map_comp_toSSetPairUliftIso_inv {P Q : TopPair.{v}}
    (f : P ⟶ Q) :
    SSetPair.uliftFunctor.map (toSSetPair.map f) ≫ (toSSetPairUliftIso Q).inv =
      (toSSetPairUliftIso P).inv ≫ toSSetPair.map (uliftFunctor.{v, u}.map f) := by
  rw [Iso.comp_inv_eq, Category.assoc,
    toSSetPair_map_uliftFunctor_map_comp_toSSetPairUliftIso_hom, Iso.inv_hom_id_assoc]

variable {k : Type w} [Ring k]

/-- **Relative singular homology across universes.** The universe lift of the relative singular
homology of a pair `P : TopPair.{v}` with coefficients in `M : ModuleCat.{v} k` is the relative
singular homology of the universe lift of `P` with coefficients in the universe lift of `M`. -/
def uliftSingularHomologyIso (P : TopPair.{v}) (M : ModuleCat.{v} k) (n : ℕ) :
    (ModuleCat.uliftFunctor.{u} k).obj (P.singularHomology M n) ≅
      (uliftFunctor.{v, u}.obj P).singularHomology ((ModuleCat.uliftFunctor.{u} k).obj M) n :=
  (toSSetPair.obj P).uliftHomologyIso M n ≪≫
    (HomologicalComplex.homologyFunctor _ _ n).mapIso
      (((SSetPair.chainComplexFunctor _).obj _).mapIso (toSSetPairUliftIso P).symm)

/-- The comparison `TopPair.uliftSingularHomologyIso` is the comparison `SSetPair.uliftHomologyIso`
for the singular pair of `P`, followed by the map on relative homology of the inverse of
`TopPair.toSSetPairUliftIso`. -/
lemma uliftSingularHomologyIso_hom (P : TopPair.{v}) (M : ModuleCat.{v} k) (n : ℕ) :
    (P.uliftSingularHomologyIso M n).hom =
      ((toSSetPair.obj P).uliftHomologyIso M n).hom ≫
        SSetPair.homologyMap (toSSetPairUliftIso P).inv ((ModuleCat.uliftFunctor.{u} k).obj M) n :=
  (rfl)

/-- The comparison `TopPair.uliftSingularHomologyIso` is natural in maps of pairs. -/
@[reassoc]
lemma map_singularHomologyMap_comp_uliftSingularHomologyIso_hom {P Q : TopPair.{v}} (f : P ⟶ Q)
    (M : ModuleCat.{v} k) (n : ℕ) :
    (ModuleCat.uliftFunctor.{u} k).map (TopPair.singularHomologyMap f M n) ≫
        (Q.uliftSingularHomologyIso M n).hom =
      (P.uliftSingularHomologyIso M n).hom ≫
        TopPair.singularHomologyMap (uliftFunctor.{v, u}.map f) _ n := by
  rw [uliftSingularHomologyIso_hom, uliftSingularHomologyIso_hom, TopPair.singularHomologyMap,
    TopPair.singularHomologyMap, Category.assoc,
    SSetPair.map_homologyMap_comp_uliftHomologyIso_hom_assoc, ← SSetPair.homologyMap_comp,
    ← SSetPair.homologyMap_comp, uliftFunctor_map_toSSetPair_map_comp_toSSetPairUliftIso_inv]

end TopPair

namespace TopCat

variable {k : Type w} [Ring k]

/-- **Singular homology across universes.** The universe lift of the singular homology of a space
`X : TopCat.{v}` with coefficients in `M : ModuleCat.{v} k` is the singular homology of the
universe lift of `X` with coefficients in the universe lift of `M`. -/
def uliftSingularHomologyIso (X : TopCat.{v}) (M : ModuleCat.{v} k) (n : ℕ) :
    (ModuleCat.uliftFunctor.{u} k).obj ((toSSet.obj X).homology M n) ≅
      (toSSet.obj (uliftFunctor.{u}.obj X)).homology ((ModuleCat.uliftFunctor.{u} k).obj M) n :=
  (toSSet.obj X).uliftHomologyIso M n ≪≫
    (SSet.homologyFunctor ((ModuleCat.uliftFunctor.{u} k).obj M) n).mapIso
      (toSSetUliftIso X).symm

/-- The comparison `TopCat.uliftSingularHomologyIso` is the comparison `SSet.uliftHomologyIso` for
the singular simplicial set of `X`, followed by the map on homology of the inverse of
`TopCat.toSSetUliftIso`. -/
lemma uliftSingularHomologyIso_hom (X : TopCat.{v}) (M : ModuleCat.{v} k) (n : ℕ) :
    (X.uliftSingularHomologyIso M n).hom =
      ((toSSet.obj X).uliftHomologyIso M n).hom ≫
        SSet.homologyMap (toSSetUliftIso X).inv ((ModuleCat.uliftFunctor.{u} k).obj M) n :=
  (rfl)

/-- The comparison `TopCat.uliftSingularHomologyIso` is natural in the space. -/
@[reassoc]
lemma map_homologyMap_comp_uliftSingularHomologyIso_hom {X Y : TopCat.{v}} (f : X ⟶ Y)
    (M : ModuleCat.{v} k) (n : ℕ) :
    (ModuleCat.uliftFunctor.{u} k).map (SSet.homologyMap (toSSet.map f) M n) ≫
        (Y.uliftSingularHomologyIso M n).hom =
      (X.uliftSingularHomologyIso M n).hom ≫
        SSet.homologyMap (toSSet.map (uliftFunctor.{u}.map f)) _ n := by
  rw [uliftSingularHomologyIso_hom, uliftSingularHomologyIso_hom, Category.assoc,
    SSet.map_homologyMap_comp_uliftHomologyIso_hom_assoc, ← SSet.homologyMap_comp,
    ← SSet.homologyMap_comp, uliftFunctor_map_toSSet_map_comp_toSSetUliftIso_inv]

end TopCat

namespace TopPair

variable {k : Type w} [Ring k]

/-- The comparison `TopPair.uliftSingularHomologyIso` commutes with the connecting morphisms of
the long exact sequences of the pairs, the singular homology of the subspaces being compared by
`TopCat.uliftSingularHomologyIso`. -/
@[reassoc]
lemma map_singularHomologyδ_comp_uliftSingularHomologyIso_hom (P : TopPair.{v})
    (M : ModuleCat.{v} k) (n m : ℕ) (h : m + 1 = n) :
    (ModuleCat.uliftFunctor.{u} k).map (P.singularHomologyδ M n m h) ≫
        (TopCat.uliftSingularHomologyIso.{w, v, u} P.snd M m).hom =
      (P.uliftSingularHomologyIso M n).hom ≫
        (uliftFunctor.{v, u}.obj P).singularHomologyδ _ n m h := by
  have h₁ := SSetPair.map_homologyδ_comp_uliftHomologyIso_hom (toSSetPair.obj P) M n m h
  have h₂ := SSetPair.homologyδ_naturality (toSSetPairUliftIso.{v, u} P).inv
    ((ModuleCat.uliftFunctor.{u} k).obj M) n m h
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₁).trans
    ((Category.assoc _ _ _).trans ((congrArg (((toSSetPair.obj P).uliftHomologyIso M n).hom ≫ ·)
      h₂).trans (Category.assoc _ _ _).symm)))

end TopPair

end
