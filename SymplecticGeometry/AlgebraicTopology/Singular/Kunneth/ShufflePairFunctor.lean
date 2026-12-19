/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.Category.TopPair
public import TauCeti.AlgebraicTopology.Singular.Kunneth.Pair
import TauCeti.Algebra.Homology.Bifunctor.Basic
import TauCeti.Algebra.Homology.Monoidal.Basic

/-!
# The shuffle map of a product of pairs, in the values of the relative chain functor

Tau Ceti's shuffle map of a product of pairs `TopCat.shufflePair` is stated for the relative chain
complexes `TopPair.singularChainComplex`, which agree with the values of the relative singular
chain functor `TopPair.singularChainComplexFunctor` only up to `eqToHom`
(`TopPair.singularChainComplexFunctor_obj_obj`). This file reads the shuffle map in the values of
that functor (`TopCat.singularChainComplexFunctorShufflePair`), so that it composes with the maps
the functor induces, and transfers its naturality in maps of pairs
(`TopCat.singularChainComplexFunctorShufflePair_naturality`, from Tau Ceti's
`TopCat.shufflePair_naturality`).

It then gives the shuffle map of a pair `(X, A)` with an arbitrary topological pair `Q`, which
Tau Ceti's `TopPair.isoOfSubsetRange` identifies with the pair `(Q.fst, Set.range Q.map)`,
followed by a map of coefficients `R ⊗ S ⟶ T`
(`TopCat.singularChainComplexFunctorShuffleTopPair`), with its naturality in both pairs. It has
the shape of Tau Ceti's `TopPair.shufflePairMap`, which is stated for
`TopPair.singularChainComplex` and has no naturality in the pairs. Reading the first pair through
`TopPair.isoOfSubsetRange` as well gives the shuffle map of two topological pairs
(`TopCat.singularChainComplexFunctorShuffleTopPairs`), with target the pair of
`TopPair.prodSubspace`, again with its naturality in both pairs.

## Main definitions

* `TopCat.singularChainComplexFunctorShufflePair`: the shuffle map of a product of pairs, between
  values of `TopPair.singularChainComplexFunctor`.
* `TopCat.singularChainComplexFunctorShuffleTopPair`: the shuffle map of `(X, A)` with a
  topological pair, followed by a map of coefficients.
* `TopCat.singularChainComplexFunctorShuffleTopPairs`: the shuffle map of two topological pairs,
  followed by a map of coefficients.

## Main results

* `TopCat.singularChainComplexFunctorShufflePair_naturality`,
  `TopCat.singularChainComplexFunctorShuffleTopPair_naturality`,
  `TopCat.singularChainComplexFunctorShuffleTopPairs_naturality`: their naturality in maps of
  pairs.
* `TopCat.singularChainComplexFunctorShuffleTopPairs_ofSubset`: for a first pair `(X, A)`, the
  shuffle map of two pairs is that of `TopCat.singularChainComplexFunctorShuffleTopPair`.
-/

public noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory HomologicalComplex

namespace TopCat

variable {C : Type*} [Category* C] [Abelian C] [MonoidalCategory C] [MonoidalPreadditive C]
  [HasCoproducts.{u} C]
  [∀ (T : C) (J : Type u), PreservesColimitsOfShape (Discrete J) (tensorLeft T)]
  [∀ (T : C) (J : Type u), PreservesColimitsOfShape (Discrete J) (tensorRight T)]
  (X Y : TopCat.{u}) (A : Set X) (B : Set Y) (R S : C)

/-- Tau Ceti's shuffle map of a product of pairs `TopCat.shufflePair`, read in the values of the
relative singular chain functor `TopPair.singularChainComplexFunctor`. -/
def singularChainComplexFunctorShufflePair :
    ((TopPair.singularChainComplexFunctor C).obj R).obj (TopPair.ofSubset A) ⊗
        ((TopPair.singularChainComplexFunctor C).obj S).obj (TopPair.ofSubset B) ⟶
      ((TopPair.singularChainComplexFunctor C).obj (R ⊗ S)).obj
        (TopPair.ofSubset (fst X Y ⁻¹' A ∪ snd X Y ⁻¹' B)) :=
  (eqToHom (TopPair.singularChainComplexFunctor_obj_obj _ R) ⊗ₘ
      eqToHom (TopPair.singularChainComplexFunctor_obj_obj _ S)) ≫
    shufflePair X Y A B R S ≫
      eqToHom (TopPair.singularChainComplexFunctor_obj_obj _ (R ⊗ S)).symm

lemma singularChainComplexFunctorShufflePair_def :
    singularChainComplexFunctorShufflePair X Y A B R S =
      (eqToHom (TopPair.singularChainComplexFunctor_obj_obj _ R) ⊗ₘ
          eqToHom (TopPair.singularChainComplexFunctor_obj_obj _ S)) ≫
        shufflePair X Y A B R S ≫
          eqToHom (TopPair.singularChainComplexFunctor_obj_obj _ (R ⊗ S)).symm :=
  (rfl)

/-- Naturality of `TopCat.singularChainComplexFunctorShufflePair` in maps of both pairs, from
`TopCat.shufflePair_naturality`. -/
@[reassoc]
theorem singularChainComplexFunctorShufflePair_naturality {X' Y' : TopCat.{u}} {A' : Set X'}
    {B' : Set Y'} (f : X ⟶ X') (hf : Set.MapsTo f A A') (g : Y ⟶ Y') (hg : Set.MapsTo g B B') :
    (((TopPair.singularChainComplexFunctor C).obj R).map (TopPair.ofSubsetMap f hf) ⊗ₘ
        ((TopPair.singularChainComplexFunctor C).obj S).map (TopPair.ofSubsetMap g hg)) ≫
        singularChainComplexFunctorShufflePair X' Y' A' B' R S =
      singularChainComplexFunctorShufflePair X Y A B R S ≫
        ((TopPair.singularChainComplexFunctor C).obj (R ⊗ S)).map
          (TopPair.ofSubsetMap (f ⊗ₘ g) (mapsTo_tensorHom_preimage_union f g hf hg)) := by
  have h := shufflePair_naturality X Y A B R S f hf g hg
  simp only [tensorHom_eq_mapBifunctorMap] at h ⊢
  simp only [singularChainComplexFunctorShufflePair_def,
    TopPair.singularChainComplexFunctor_obj_map, tensorHom_eq_mapBifunctorMap,
    ← mapBifunctorMap_comp_assoc, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id,
    eqToHom_trans_assoc, Category.id_comp]
  rw [mapBifunctorMap_comp_assoc, reassoc_of% h]

/-- The shuffle map of the pair `(X, A)` with a topological pair `Q`, followed by a map of
coefficients `μ : R ⊗ S ⟶ T`: `TopCat.singularChainComplexFunctorShufflePair` for `(X, A)` and
the pair `(Q.fst, Set.range Q.map)`, which `TopPair.isoOfSubsetRange` identifies with `Q`. -/
def singularChainComplexFunctorShuffleTopPair (Q : TopPair.{u}) {T : C} (μ : R ⊗ S ⟶ T) :
    ((TopPair.singularChainComplexFunctor C).obj R).obj (TopPair.ofSubset A) ⊗
        ((TopPair.singularChainComplexFunctor C).obj S).obj Q ⟶
      ((TopPair.singularChainComplexFunctor C).obj T).obj
        (TopPair.ofSubset (fst X Q.fst ⁻¹' A ∪ snd X Q.fst ⁻¹' Set.range Q.map)) :=
  (𝟙 _ ⊗ₘ ((TopPair.singularChainComplexFunctor C).obj S).map (TopPair.isoOfSubsetRange Q).hom) ≫
    singularChainComplexFunctorShufflePair X Q.fst A (Set.range Q.map) R S ≫
      ((TopPair.singularChainComplexFunctor C).map μ).app _

lemma singularChainComplexFunctorShuffleTopPair_def (Q : TopPair.{u}) {T : C} (μ : R ⊗ S ⟶ T) :
    singularChainComplexFunctorShuffleTopPair X A R S Q μ =
      (𝟙 _ ⊗ₘ
          ((TopPair.singularChainComplexFunctor C).obj S).map (TopPair.isoOfSubsetRange Q).hom) ≫
        singularChainComplexFunctorShufflePair X Q.fst A (Set.range Q.map) R S ≫
          ((TopPair.singularChainComplexFunctor C).map μ).app _ :=
  (rfl)

/-- Naturality of `TopCat.singularChainComplexFunctorShuffleTopPair` in maps `(X, A) ⟶ (X', A')`
and `Q ⟶ Q'`. -/
@[reassoc]
theorem singularChainComplexFunctorShuffleTopPair_naturality {X' : TopCat.{u}} {A' : Set X'}
    {Q Q' : TopPair.{u}} {T : C} (μ : R ⊗ S ⟶ T) (h : X ⟶ X') (hh : Set.MapsTo h A A')
    (f : Q ⟶ Q') :
    (((TopPair.singularChainComplexFunctor C).obj R).map (TopPair.ofSubsetMap h hh) ⊗ₘ
        ((TopPair.singularChainComplexFunctor C).obj S).map f) ≫
        singularChainComplexFunctorShuffleTopPair X' A' R S Q' μ =
      singularChainComplexFunctorShuffleTopPair X A R S Q μ ≫
        ((TopPair.singularChainComplexFunctor C).obj T).map
          (TopPair.ofSubsetMap (h ⊗ₘ TopPair.Hom.fst f)
            (mapsTo_tensorHom_preimage_union _ _ hh (TopPair.mapsTo_range_map f))) := by
  have hn := singularChainComplexFunctorShufflePair_naturality X Q.fst A (Set.range Q.map) R S h hh
    (TopPair.Hom.fst f) (TopPair.mapsTo_range_map f)
  simp only [tensorHom_eq_mapBifunctorMap] at hn ⊢
  rw [singularChainComplexFunctorShuffleTopPair_def, singularChainComplexFunctorShuffleTopPair_def,
    tensorHom_eq_mapBifunctorMap, tensorHom_eq_mapBifunctorMap, ← mapBifunctorMap_comp_assoc,
    Category.comp_id, ← CategoryTheory.Functor.map_comp, TopPair.isoOfSubsetRange_hom_naturality,
    CategoryTheory.Functor.map_comp,
    ← Category.id_comp (((TopPair.singularChainComplexFunctor C).obj R).map _),
    mapBifunctorMap_comp_assoc, reassoc_of% hn, NatTrans.naturality]
  simp only [Category.assoc]

/-- The shuffle map of two topological pairs `P = (X, A)` and `Q = (Y, B)`, followed by a map of
coefficients `μ : R ⊗ S ⟶ T`, with target the pair `(X × Y, A × Y ∪ X × B)` of
`TopPair.prodSubspace`: `TopCat.singularChainComplexFunctorShuffleTopPair` for the pair
`(X, Set.range P.map)`, which `TopPair.isoOfSubsetRange` identifies with `P`. -/
def singularChainComplexFunctorShuffleTopPairs (P Q : TopPair.{u}) {T : C} (μ : R ⊗ S ⟶ T) :
    ((TopPair.singularChainComplexFunctor C).obj R).obj P ⊗
        ((TopPair.singularChainComplexFunctor C).obj S).obj Q ⟶
      ((TopPair.singularChainComplexFunctor C).obj T).obj (TopPair.ofSubset (P.prodSubspace Q)) :=
  ((TopPair.singularChainComplexFunctor C).obj R).map (TopPair.isoOfSubsetRange P).hom ▷ _ ≫
    singularChainComplexFunctorShuffleTopPair P.fst (Set.range P.map) R S Q μ

lemma singularChainComplexFunctorShuffleTopPairs_def (P Q : TopPair.{u}) {T : C}
    (μ : R ⊗ S ⟶ T) :
    singularChainComplexFunctorShuffleTopPairs R S P Q μ =
      ((TopPair.singularChainComplexFunctor C).obj R).map (TopPair.isoOfSubsetRange P).hom ▷ _ ≫
        singularChainComplexFunctorShuffleTopPair P.fst (Set.range P.map) R S Q μ :=
  (rfl)

/-- For a pair of the form `(X, A)`, `TopCat.singularChainComplexFunctorShuffleTopPairs` is
`TopCat.singularChainComplexFunctorShuffleTopPair` for `X` and `A`, followed by the identity of
`X × Y` read as a map from the pair `(X × Y, A × Y ∪ X × B)` to that of `TopPair.prodSubspace`,
whose subspace is written with the range of the inclusion of `A`. -/
theorem singularChainComplexFunctorShuffleTopPairs_ofSubset (Q : TopPair.{u}) {T : C}
    (μ : R ⊗ S ⟶ T) :
    singularChainComplexFunctorShuffleTopPairs R S (TopPair.ofSubset A) Q μ =
      singularChainComplexFunctorShuffleTopPair X A R S Q μ ≫
        ((TopPair.singularChainComplexFunctor C).obj T).map
          (TopPair.ofSubsetMap (𝟙 X ⊗ₘ 𝟙 Q.fst)
            (mapsTo_tensorHom_preimage_union _ _
              (fun x hx ↦ by rwa [TopPair.range_ofSubset_map]) (Set.mapsTo_id _))) := by
  have hA' : Set.MapsTo (𝟙 X) A (Set.range (TopPair.ofSubset A).map) := fun x hx ↦ by
    rwa [TopPair.range_ofSubset_map]
  have hA : (TopPair.isoOfSubsetRange (TopPair.ofSubset A)).hom = TopPair.ofSubsetMap (𝟙 X) hA' :=
    TopPair.hom_ext_of_fst _ <|
      (TopPair.isoOfSubsetRange_hom_fst _).trans (TopPair.ofSubsetMap_fst (𝟙 X) hA').symm
  have h := singularChainComplexFunctorShuffleTopPair_naturality X A R S μ (𝟙 X) hA' (𝟙 Q)
  simp only [CategoryTheory.Functor.map_id, TopPair.Hom.fst_id] at h
  rw [singularChainComplexFunctorShuffleTopPairs_def, hA, ← h]
  simp only [tensorHom_eq_mapBifunctorMap, whiskerRight_eq_mapBifunctorMap]
  -- The ambient space of `TopPair.ofSubset A`, which `singularChainComplexFunctorShuffleTopPairs`
  -- uses, is `X` by definition.
  rfl

/-- Naturality of `TopCat.singularChainComplexFunctorShuffleTopPairs` in maps of pairs `P ⟶ P'`
and `Q ⟶ Q'`: the target map is the one that the product of their maps of ambient spaces induces
on the pairs of `TopPair.prodSubspace`. -/
@[reassoc]
theorem singularChainComplexFunctorShuffleTopPairs_naturality {P P' Q Q' : TopPair.{u}} {T : C}
    (μ : R ⊗ S ⟶ T) (f : P ⟶ P') (g : Q ⟶ Q') :
    (((TopPair.singularChainComplexFunctor C).obj R).map f ⊗ₘ
        ((TopPair.singularChainComplexFunctor C).obj S).map g) ≫
        singularChainComplexFunctorShuffleTopPairs R S P' Q' μ =
      singularChainComplexFunctorShuffleTopPairs R S P Q μ ≫
        ((TopPair.singularChainComplexFunctor C).obj T).map
          (TopPair.ofSubsetMap (TopPair.Hom.fst f ⊗ₘ TopPair.Hom.fst g)
            (mapsTo_tensorHom_preimage_union _ _ (TopPair.mapsTo_range_map f)
              (TopPair.mapsTo_range_map g))) := by
  rw [singularChainComplexFunctorShuffleTopPairs_def,
    singularChainComplexFunctorShuffleTopPairs_def, Category.assoc,
    ← singularChainComplexFunctorShuffleTopPair_naturality (hh := TopPair.mapsTo_range_map f)]
  simp only [tensorHom_eq_mapBifunctorMap, whiskerRight_eq_mapBifunctorMap,
    ← mapBifunctorMap_comp_assoc, Category.comp_id, Category.id_comp,
    ← CategoryTheory.Functor.map_comp, TopPair.isoOfSubsetRange_hom_naturality]

end TopCat
