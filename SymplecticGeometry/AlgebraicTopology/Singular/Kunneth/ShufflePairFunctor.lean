/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.Kunneth.Assoc
public import SymplecticGeometry.Topology.Category.TopPair
public import TauCeti.AlgebraicTopology.Singular.Kunneth.Pair
import SymplecticGeometry.Algebra.Homology.Monoidal.Abelian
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
`TopPair.singularChainComplex` and has no naturality in the pairs.

## Main definitions

* `TopCat.singularChainComplexFunctorShufflePair`: the shuffle map of a product of pairs, between
  values of `TopPair.singularChainComplexFunctor`.
* `TopCat.singularChainComplexFunctorShuffleTopPair`: the shuffle map of `(X, A)` with a
  topological pair, followed by a map of coefficients.

## Main results

* `TopCat.singularChainComplexFunctorShufflePair_naturality`,
  `TopCat.singularChainComplexFunctorShuffleTopPair_naturality`: their naturality in maps of
  pairs.
-/

public noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory HomologicalComplex

open scoped ChainComplex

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

/-- Naturality of `TopCat.singularChainComplexFunctorShufflePair` in the coefficients, from
`TopCat.shufflePair_coefficient_naturality`. -/
@[reassoc]
theorem singularChainComplexFunctorShufflePair_coefficient_naturality {R' S' : C} (f : R ⟶ R')
    (g : S ⟶ S') :
    (((TopPair.singularChainComplexFunctor C).map f).app (TopPair.ofSubset A) ⊗ₘ
        ((TopPair.singularChainComplexFunctor C).map g).app (TopPair.ofSubset B)) ≫
        singularChainComplexFunctorShufflePair X Y A B R' S' =
      singularChainComplexFunctorShufflePair X Y A B R S ≫
        ((TopPair.singularChainComplexFunctor C).map (f ⊗ₘ g)).app _ := by
  have h := shufflePair_coefficient_naturality X Y A B R S f g
  simp only [tensorHom_eq_mapBifunctorMap] at h ⊢
  simp only [singularChainComplexFunctorShufflePair_def,
    TopPair.singularChainComplexFunctor_map_app, tensorHom_eq_mapBifunctorMap,
    ← mapBifunctorMap_comp_assoc, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id,
    eqToHom_trans_assoc, Category.id_comp]
  rw [mapBifunctorMap_comp_assoc, reassoc_of% h]

/-- **Associativity of the shuffle map of pairs**, `TopCat.shufflePair_assoc`, read in the values
of `TopPair.singularChainComplexFunctor`. -/
@[reassoc]
theorem singularChainComplexFunctorShufflePair_assoc (Z : TopCat.{u}) (D : Set Z) (T : C) :
    (singularChainComplexFunctorShufflePair X Y A B R S ▷
        ((TopPair.singularChainComplexFunctor C).obj T).obj (TopPair.ofSubset D)) ≫
      singularChainComplexFunctorShufflePair (X ⊗ Y) Z (fst X Y ⁻¹' A ∪ snd X Y ⁻¹' B) D
          (R ⊗ S) T ≫
        ((TopPair.singularChainComplexFunctor C).map (α_ R S T).hom).app _ ≫
          ((TopPair.singularChainComplexFunctor C).obj (R ⊗ (S ⊗ T))).map
            (TopPair.ofSubsetMap (α_ X Y Z).hom
              (mapsTo_associator_hom_preimage_union X Y Z A B D)) =
      (α_ _ _ _).hom ≫
        (((TopPair.singularChainComplexFunctor C).obj R).obj (TopPair.ofSubset A) ◁
          singularChainComplexFunctorShufflePair Y Z B D S T) ≫
        singularChainComplexFunctorShufflePair X (Y ⊗ Z) A (fst Y Z ⁻¹' B ∪ snd Y Z ⁻¹' D)
          R (S ⊗ T) := by
  rw [← cancel_epi ((eqToIso (TopPair.singularChainComplexFunctor_obj_obj (C := C) (TopPair.ofSubset A) R).symm ⊗ᵢ
      eqToIso (TopPair.singularChainComplexFunctor_obj_obj (C := C) (TopPair.ofSubset B) S).symm) ⊗ᵢ
      eqToIso (TopPair.singularChainComplexFunctor_obj_obj (C := C) (TopPair.ofSubset D) T).symm).hom,
    tensorIso_hom, tensorIso_hom, eqToIso.hom, eqToIso.hom, eqToIso.hom,
    associator_naturality_assoc]
  simp only [singularChainComplexFunctorShufflePair_def,
    TopPair.singularChainComplexFunctor_map_app, TopPair.singularChainComplexFunctor_obj_map,
    Category.assoc, whiskerRight_comp_tensorHom_assoc, whiskerLeft_comp_tensorHom_assoc,
    tensorHom_comp_tensorHom_assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl,
    Category.id_comp, Category.comp_id, tensorHom_id, id_tensorHom, id_whiskerRight]
  exact shufflePair_assoc_assoc X Y Z A B D R S T _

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

/-- The shuffle map of `(X, A)` with a pair of the form `(Y, B)` is
`TopCat.singularChainComplexFunctorShufflePair` followed by the map of coefficients, read in the
pair `(Y, Set.range (TopPair.ofSubset B).map)` that `TopCat.singularChainComplexFunctorShuffleTopPair`
lands in, which is `(Y, B)` by `TopPair.range_ofSubset_map`. -/
lemma singularChainComplexFunctorShuffleTopPair_ofSubset {T : C} (μ : R ⊗ S ⟶ T) :
    singularChainComplexFunctorShuffleTopPair X A R S (TopPair.ofSubset B) μ =
      singularChainComplexFunctorShufflePair X Y A B R S ≫
        ((TopPair.singularChainComplexFunctor C).map μ).app _ ≫
          ((TopPair.singularChainComplexFunctor C).obj T).map (TopPair.ofSubsetMap (𝟙 _)
            (by rw [TopPair.range_ofSubset_map]; exact fun _ h ↦ h)) := by
  have hB : Set.MapsTo (𝟙 Y) B (Set.range (TopPair.ofSubset B).map) := by
    rw [TopPair.range_ofSubset_map]
    exact fun _ h ↦ h
  have hι : (TopPair.isoOfSubsetRange (TopPair.ofSubset B)).hom = TopPair.ofSubsetMap (𝟙 Y) hB :=
    TopPair.hom_ext_of_fst _ <| by
      rw [TopPair.isoOfSubsetRange_hom_fst, TopPair.ofSubsetMap_fst]
      -- the ambient space of `TopPair.ofSubset B` is `Y`, by definition
      rfl
  have hA : Set.MapsTo (𝟙 X) A A := fun _ h ↦ h
  have hn := singularChainComplexFunctorShufflePair_naturality X Y A B R S (𝟙 X) hA (𝟙 Y) hB
  rw [TopPair.ofSubsetMap_id hA, CategoryTheory.Functor.map_id] at hn
  rw [singularChainComplexFunctorShuffleTopPair_def, hι]
  -- `hn` is stated for `Y`, which is the ambient space of `TopPair.ofSubset B` by definition
  refine ((reassoc_of% hn) _).trans ?_
  rw [NatTrans.naturality]
  simp only [id_tensorHom_id]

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

/-- The shuffle map of two topological pairs `Q` and `Q'`, followed by a map of coefficients
`μ : R ⊗ S ⟶ T`, into the chains of the product pair `(Q.fst × Q'.fst, TopPair.prodSubspace Q Q')`:
`TopCat.singularChainComplexFunctorShufflePair` for the pairs `(Q.fst, Set.range Q.map)` and
`(Q'.fst, Set.range Q'.map)`, which `TopPair.isoOfSubsetRange` identifies with `Q` and `Q'`. -/
def _root_.TopPair.singularChainComplexFunctorShuffle (Q Q' : TopPair.{u}) {T : C}
    (μ : R ⊗ S ⟶ T) :
    ((TopPair.singularChainComplexFunctor C).obj R).obj Q ⊗
        ((TopPair.singularChainComplexFunctor C).obj S).obj Q' ⟶
      ((TopPair.singularChainComplexFunctor C).obj T).obj (TopPair.ofSubset (Q.prodSubspace Q')) :=
  (((TopPair.singularChainComplexFunctor C).obj R).map (TopPair.isoOfSubsetRange Q).hom ⊗ₘ
      ((TopPair.singularChainComplexFunctor C).obj S).map (TopPair.isoOfSubsetRange Q').hom) ≫
    singularChainComplexFunctorShufflePair Q.fst Q'.fst (Set.range Q.map) (Set.range Q'.map) R S ≫
      ((TopPair.singularChainComplexFunctor C).map μ).app _

lemma _root_.TopPair.singularChainComplexFunctorShuffle_def (Q Q' : TopPair.{u}) {T : C}
    (μ : R ⊗ S ⟶ T) :
    TopPair.singularChainComplexFunctorShuffle R S Q Q' μ =
      (((TopPair.singularChainComplexFunctor C).obj R).map (TopPair.isoOfSubsetRange Q).hom ⊗ₘ
          ((TopPair.singularChainComplexFunctor C).obj S).map (TopPair.isoOfSubsetRange Q').hom) ≫
        singularChainComplexFunctorShufflePair Q.fst Q'.fst (Set.range Q.map) (Set.range Q'.map)
          R S ≫
          ((TopPair.singularChainComplexFunctor C).map μ).app _ :=
  (rfl)

/-- Naturality of `TopPair.singularChainComplexFunctorShuffle` in maps of both pairs
`Q₁ ⟶ Q₂` and `Q₁' ⟶ Q₂'`. -/
@[reassoc]
theorem _root_.TopPair.singularChainComplexFunctorShuffle_naturality {Q₁ Q₂ Q₁' Q₂' : TopPair.{u}}
    {T : C} (μ : R ⊗ S ⟶ T) (f : Q₁ ⟶ Q₂) (g : Q₁' ⟶ Q₂') :
    (((TopPair.singularChainComplexFunctor C).obj R).map f ⊗ₘ
        ((TopPair.singularChainComplexFunctor C).obj S).map g) ≫
        TopPair.singularChainComplexFunctorShuffle R S Q₂ Q₂' μ =
      TopPair.singularChainComplexFunctorShuffle R S Q₁ Q₁' μ ≫
        ((TopPair.singularChainComplexFunctor C).obj T).map
          (TopPair.ofSubsetMap (TopPair.Hom.fst f ⊗ₘ TopPair.Hom.fst g)
            (mapsTo_tensorHom_preimage_union _ _ (TopPair.mapsTo_range_map f)
              (TopPair.mapsTo_range_map g))) := by
  rw [TopPair.singularChainComplexFunctorShuffle_def,
    TopPair.singularChainComplexFunctorShuffle_def, tensorHom_comp_tensorHom_assoc,
    ← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp,
    TopPair.isoOfSubsetRange_hom_naturality, TopPair.isoOfSubsetRange_hom_naturality,
    CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp,
    ← tensorHom_comp_tensorHom_assoc, singularChainComplexFunctorShufflePair_naturality_assoc,
    NatTrans.naturality]
  simp only [Category.assoc]

end TopCat
