/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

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

## Main definitions

* `TopCat.singularChainComplexFunctorShufflePair`: the shuffle map of a product of pairs, between
  values of `TopPair.singularChainComplexFunctor`.

## Main results

* `TopCat.singularChainComplexFunctorShufflePair_naturality`: its naturality in maps of pairs.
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
  simp only [singularChainComplexFunctorShufflePair, TopPair.singularChainComplexFunctor_obj_map,
    tensorHom_eq_mapBifunctorMap, ← mapBifunctorMap_comp_assoc, Category.assoc, eqToHom_trans,
    eqToHom_refl, Category.comp_id, eqToHom_trans_assoc, Category.id_comp]
  rw [mapBifunctorMap_comp_assoc, reassoc_of% h]

end TopCat
