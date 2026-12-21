/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.Kunneth.Assoc
public import SymplecticGeometry.Topology.Category.TopPair
public import TauCeti.AlgebraicTopology.Singular.EquivariantChains.Shuffle
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic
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
`TopCat.shufflePair_naturality`), its naturality in the coefficients
(`TopCat.singularChainComplexFunctorShufflePair_coefficient_naturality`, from Tau Ceti's
`TopCat.shufflePair_coefficient_naturality`) and its associativity
(`TopCat.singularChainComplexFunctorShufflePair_assoc`, from the library's
`TopCat.shufflePair_assoc`).

It then gives the shuffle map of a pair `(X, A)` with an arbitrary topological pair `Q`, which
Tau Ceti's `TopPair.isoOfSubsetRange` identifies with the pair `(Q.fst, Set.range Q.map)`,
followed by a map of coefficients `R ⊗ S ⟶ T`
(`TopCat.singularChainComplexFunctorShuffleTopPair`), with its naturality in both pairs. It is
Tau Ceti's `TopPair.shufflePairMap`, stated for `TopPair.singularChainComplex` and pairs given
by fixed subsets, read in the values of `TopPair.singularChainComplexFunctor` through `eqToHom`
and for an arbitrary pair `Q` through `TopPair.isoOfSubsetRange`, and its naturality comes from
Tau Ceti's `TopPair.shufflePairMap_naturality`. The shuffle map of two
topological pairs `Q` and `Q'`, both read through `TopPair.isoOfSubsetRange`, is
`TopPair.singularChainComplexFunctorShuffle`: the cross product of chains
`C(Q) ⊗ C(Q') ⟶ C(Q × Q')`, with values in the pair `TopPair.prodSubspace Q Q'`.

The two are associative (`TopCat.singularChainComplexFunctorShuffleTopPair_assoc`): for maps of
coefficients that satisfy the corresponding associativity, taking the shuffle map of `(X, A)` with
`Q` and then with `Q'` agrees, up to the associators of chain complexes and of `TopCat`, with
taking the shuffle map of `Q` and `Q'` and then that of `(X, A)` with the product pair, with no
sign. This is `TopCat.shufflePair_assoc` for the pairs `(X, A)`, `(Q.fst, Set.range Q.map)` and
`(Q'.fst, Set.range Q'.map)`, moved along the naturality of the shuffle map in the pairs and in the
coefficients. With all coefficients the monoidal unit and all maps of coefficients its left unitor
it is `TopCat.singularChainComplexFunctorShuffleTopPair_assoc_tensorUnit`.

Both are then read for the shuffle map followed by the inverse of an isomorphism of pairs onto the
product pair, as when the product is identified with another pair by a homeomorphism:
`TopCat.singularChainComplexFunctorShuffleTopPair_comp_map_inv_naturality` and
`TopCat.singularChainComplexFunctorShuffleTopPair_comp_map_inv_assoc_tensorUnit`, which take as
hypotheses the squares of pairs that the isomorphisms make with the maps and with the associator.

## Main definitions

* `TopCat.singularChainComplexFunctorShufflePair`: the shuffle map of a product of pairs, between
  values of `TopPair.singularChainComplexFunctor`.
* `TopCat.singularChainComplexFunctorShuffleTopPair`: the shuffle map of `(X, A)` with a
  topological pair, followed by a map of coefficients.
* `TopPair.singularChainComplexFunctorShuffle`: the shuffle map of two topological pairs,
  followed by a map of coefficients.

## Main results

* `TopCat.singularChainComplexFunctorShufflePair_naturality`,
  `TopCat.singularChainComplexFunctorShuffleTopPair_naturality`,
  `TopPair.singularChainComplexFunctorShuffle_naturality`: their naturality in maps of pairs.
* `TopPair.singularChainComplexFunctorShuffle_ofSubset_left`: for a first pair `(X, A)`, the
  shuffle map of two pairs is `TopCat.singularChainComplexFunctorShuffleTopPair`.
* `TopCat.singularChainComplexFunctorShufflePair_coefficient_naturality`: naturality in the
  coefficients.
* `TopCat.singularChainComplexFunctorShufflePair_assoc`,
  `TopCat.singularChainComplexFunctorShuffleTopPair_assoc`: associativity.
* `TopCat.singularChainComplexFunctorShuffleTopPair_comp_map_inv_naturality`,
  `TopCat.singularChainComplexFunctorShuffleTopPair_comp_map_inv_assoc_tensorUnit`: naturality
  and associativity of the shuffle map followed by the inverse of an isomorphism of pairs.

## References

* [A. Hatcher, *Algebraic Topology*][Hatcher2002]
  ([free copy](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf)), Section 3.B, the cross product and
  its associativity.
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
  -- precompose with the isomorphism `(C(X, A) ⊗ C(Y, B)) ⊗ C(Z, D) ≅ (F(X, A) ⊗ F(Y, B)) ⊗ F(Z, D)`
  -- of the `eqToHom`s, so that the `eqToHom`s in the definitions cancel
  have eA := TopPair.singularChainComplexFunctor_obj_obj (C := C) (TopPair.ofSubset A) R
  have eB := TopPair.singularChainComplexFunctor_obj_obj (C := C) (TopPair.ofSubset B) S
  have eD := TopPair.singularChainComplexFunctor_obj_obj (C := C) (TopPair.ofSubset D) T
  rw [← cancel_epi ((eqToIso eA.symm ⊗ᵢ eqToIso eB.symm) ⊗ᵢ eqToIso eD.symm).hom,
    tensorIso_hom, tensorIso_hom, eqToIso.hom, eqToIso.hom, eqToIso.hom,
    associator_naturality_assoc]
  simp only [singularChainComplexFunctorShufflePair_def,
    TopPair.singularChainComplexFunctor_map_app, TopPair.singularChainComplexFunctor_obj_map,
    Category.assoc, whiskerRight_comp_tensorHom_assoc, whiskerLeft_comp_tensorHom_assoc,
    tensorHom_comp_tensorHom_assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl,
    Category.id_comp, Category.comp_id, tensorHom_id, id_tensorHom, id_whiskerRight]
  exact shufflePair_assoc_assoc X Y Z A B D R S T _

/-- The shuffle map of the pair `(X, A)` with a topological pair `Q`, followed by a map of
coefficients `μ : R ⊗ S ⟶ T`: Tau Ceti's `TopPair.shufflePairMap` for `(X, A)` and the pair
`(Q.fst, Set.range Q.map)`, which `TopPair.isoOfSubsetRange` identifies with `Q`, with the
identity map of the product pair, read in the values of `TopPair.singularChainComplexFunctor`. -/
def singularChainComplexFunctorShuffleTopPair (Q : TopPair.{u}) {T : C} (μ : R ⊗ S ⟶ T) :
    ((TopPair.singularChainComplexFunctor C).obj R).obj (TopPair.ofSubset A) ⊗
        ((TopPair.singularChainComplexFunctor C).obj S).obj Q ⟶
      ((TopPair.singularChainComplexFunctor C).obj T).obj
        (TopPair.ofSubset (fst X Q.fst ⁻¹' A ∪ snd X Q.fst ⁻¹' Set.range Q.map)) :=
  (eqToHom (TopPair.singularChainComplexFunctor_obj_obj _ R) ⊗ₘ
      (((TopPair.singularChainComplexFunctor C).obj S).map (TopPair.isoOfSubsetRange Q).hom ≫
        eqToHom (TopPair.singularChainComplexFunctor_obj_obj _ S))) ≫
    TopPair.shufflePairMap A (Set.range Q.map) μ (𝟙 _) ≫
      eqToHom (TopPair.singularChainComplexFunctor_obj_obj _ T).symm

lemma singularChainComplexFunctorShuffleTopPair_def (Q : TopPair.{u}) {T : C} (μ : R ⊗ S ⟶ T) :
    singularChainComplexFunctorShuffleTopPair X A R S Q μ =
      (eqToHom (TopPair.singularChainComplexFunctor_obj_obj _ R) ⊗ₘ
          (((TopPair.singularChainComplexFunctor C).obj S).map (TopPair.isoOfSubsetRange Q).hom ≫
            eqToHom (TopPair.singularChainComplexFunctor_obj_obj _ S))) ≫
        TopPair.shufflePairMap A (Set.range Q.map) μ (𝟙 _) ≫
          eqToHom (TopPair.singularChainComplexFunctor_obj_obj _ T).symm :=
  (rfl)

/-- `TopCat.singularChainComplexFunctorShuffleTopPair` is the map of `Q` onto the pair
`(Q.fst, Set.range Q.map)`, followed by `TopCat.singularChainComplexFunctorShufflePair` and the
map of coefficients `μ`. -/
lemma singularChainComplexFunctorShuffleTopPair_eq_comp (Q : TopPair.{u}) {T : C}
    (μ : R ⊗ S ⟶ T) :
    singularChainComplexFunctorShuffleTopPair X A R S Q μ =
      (𝟙 _ ⊗ₘ
          ((TopPair.singularChainComplexFunctor C).obj S).map (TopPair.isoOfSubsetRange Q).hom) ≫
        singularChainComplexFunctorShufflePair X Q.fst A (Set.range Q.map) R S ≫
          ((TopPair.singularChainComplexFunctor C).map μ).app _ := by
  rw [singularChainComplexFunctorShuffleTopPair_def, TopPair.shufflePairMap_def,
    TopPair.singularChainComplexMap_id, Category.comp_id,
    singularChainComplexFunctorShufflePair_def, TopPair.singularChainComplexFunctor_map_app,
    ← Category.id_comp (eqToHom (TopPair.singularChainComplexFunctor_obj_obj _ R)),
    ← tensorHom_comp_tensorHom_assoc]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]

/-- The shuffle map of `(X, A)` with a pair of the form `(Y, B)` is
`TopCat.singularChainComplexFunctorShufflePair` followed by the map of coefficients and by the map
of pairs that the identity of `X × Y` induces: the subspace of the pair that
`TopCat.singularChainComplexFunctorShuffleTopPair` lands in is written with
`Set.range (TopPair.ofSubset B).map`, which is `B` (`TopPair.range_ofSubset_map`). -/
lemma singularChainComplexFunctorShuffleTopPair_ofSubset {T : C} (μ : R ⊗ S ⟶ T) :
    singularChainComplexFunctorShuffleTopPair X A R S (TopPair.ofSubset B) μ =
      singularChainComplexFunctorShufflePair X Y A B R S ≫
        ((TopPair.singularChainComplexFunctor C).map μ).app _ ≫
          ((TopPair.singularChainComplexFunctor C).obj T).map (TopPair.ofSubsetMap (𝟙 _)
            (by rw [TopPair.range_ofSubset_map]; exact fun _ h ↦ h)) := by
  have hB : Set.MapsTo (𝟙 Y) B (Set.range (TopPair.ofSubset B).map) := by
    rw [TopPair.range_ofSubset_map]
    exact fun _ h ↦ h
  have hA : Set.MapsTo (𝟙 X) A A := fun _ h ↦ h
  have hn := singularChainComplexFunctorShufflePair_naturality X Y A B R S (𝟙 X) hA (𝟙 Y) hB
  rw [TopPair.ofSubsetMap_id hA, CategoryTheory.Functor.map_id] at hn
  rw [singularChainComplexFunctorShuffleTopPair_eq_comp, TopPair.isoOfSubsetRange_hom_ofSubset hB]
  -- `hn` is stated for `Y`, which is the ambient space of `TopPair.ofSubset B` by definition
  refine ((reassoc_of% hn) _).trans ?_
  rw [NatTrans.naturality]
  simp only [id_tensorHom_id]

/-- Naturality of `TopCat.singularChainComplexFunctorShuffleTopPair` in maps `(X, A) ⟶ (X', A')`
and `Q ⟶ Q'`, from Tau Ceti's `TopPair.shufflePairMap_naturality`. -/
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
  have key := TopPair.shufflePairMap_naturality h hh (TopPair.Hom.fst f)
    (TopPair.mapsTo_range_map f) μ (𝟙 _) (𝟙 _) _ (by rw [Category.id_comp, Category.comp_id])
  rw [singularChainComplexFunctorShuffleTopPair_def, singularChainComplexFunctorShuffleTopPair_def,
    tensorHom_comp_tensorHom_assoc, ← CategoryTheory.Functor.map_comp_assoc,
    TopPair.isoOfSubsetRange_hom_naturality, TopPair.toOfSubset_def,
    CategoryTheory.Functor.map_comp_assoc,
    TopPair.singularChainComplexFunctor_obj_map_comp_eqToHom,
    TopPair.singularChainComplexFunctor_obj_map_comp_eqToHom,
    ← Category.assoc (((TopPair.singularChainComplexFunctor C).obj S).map _),
    ← tensorHom_comp_tensorHom_assoc, reassoc_of% key]
  simp only [TopPair.singularChainComplexFunctor_obj_map, Category.assoc, eqToHom_trans_assoc,
    eqToHom_refl, Category.id_comp]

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
    TopPair.toOfSubset_def, TopPair.toOfSubset_def,
    CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp,
    ← tensorHom_comp_tensorHom_assoc, singularChainComplexFunctorShufflePair_naturality_assoc,
    NatTrans.naturality]
  simp only [Category.assoc]

/-- For a first pair of the form `(X, A)`, `TopPair.singularChainComplexFunctorShuffle` is
`TopCat.singularChainComplexFunctorShuffleTopPair` for `X` and `A`, followed by the map of pairs
that the identity of `X × Q.fst` induces: the subspace of `TopPair.prodSubspace` is written with
`Set.range (TopPair.ofSubset A).map`, which is `A` (`TopPair.range_ofSubset_map`). When the second
pair is also of this form, it combines with
`TopCat.singularChainComplexFunctorShuffleTopPair_ofSubset`. -/
theorem _root_.TopPair.singularChainComplexFunctorShuffle_ofSubset_left (Q : TopPair.{u}) {T : C}
    (μ : R ⊗ S ⟶ T) :
    TopPair.singularChainComplexFunctorShuffle R S (TopPair.ofSubset A) Q μ =
      singularChainComplexFunctorShuffleTopPair X A R S Q μ ≫
        ((TopPair.singularChainComplexFunctor C).obj T).map
          (TopPair.ofSubsetMap (𝟙 X ⊗ₘ 𝟙 Q.fst)
            (mapsTo_tensorHom_preimage_union _ _
              (fun x hx ↦ by rwa [TopPair.range_ofSubset_map]) (Set.mapsTo_id _))) := by
  have hA' : Set.MapsTo (𝟙 X) A (Set.range (TopPair.ofSubset A).map) := fun x hx ↦ by
    rwa [TopPair.range_ofSubset_map]
  have h := singularChainComplexFunctorShuffleTopPair_naturality X A R S μ (𝟙 X) hA' (𝟙 Q)
  simp only [CategoryTheory.Functor.map_id, TopPair.Hom.fst_id] at h
  rw [TopPair.singularChainComplexFunctorShuffle_def, TopPair.isoOfSubsetRange_hom_ofSubset hA',
    ← h, singularChainComplexFunctorShuffleTopPair_eq_comp]
  simp only [tensorHom_eq_mapBifunctorMap, ← mapBifunctorMap_comp_assoc, Category.id_comp,
    Category.comp_id]
  -- The ambient space of `TopPair.ofSubset A` is `X` by definition.
  rfl

/-- **Associativity of the shuffle map with topological pairs.** Let `Q` and `Q'` be topological
pairs and let `μ₁ : R ⊗ S ⟶ T₁`, `μ₂ : T₁ ⊗ S' ⟶ T`, `ν₁ : S ⊗ S' ⟶ T₂` and `ν₂ : R ⊗ T₂ ⟶ T` be
maps of coefficients with `(μ₁ ▷ S') ≫ μ₂ = (α_ R S S').hom ≫ (R ◁ ν₁) ≫ ν₂`. Then the shuffle
map of `(X, A)` with `Q`, followed by the shuffle map of the product pair with `Q'` and by the map
of pairs that the associator `(X × Q.fst) × Q'.fst ≅ X × (Q.fst × Q'.fst)` induces, is the
associator of chain complexes followed by the shuffle map of `Q` and `Q'`
(`TopPair.singularChainComplexFunctorShuffle`) and the shuffle map of `(X, A)` with the product
pair. There is no sign. -/
theorem singularChainComplexFunctorShuffleTopPair_assoc (Q Q' : TopPair.{u}) {S' T₁ T₂ T : C}
    (μ₁ : R ⊗ S ⟶ T₁) (μ₂ : T₁ ⊗ S' ⟶ T) (ν₁ : S ⊗ S' ⟶ T₂) (ν₂ : R ⊗ T₂ ⟶ T)
    (h : (μ₁ ▷ S') ≫ μ₂ = (α_ R S S').hom ≫ (R ◁ ν₁) ≫ ν₂) :
    (singularChainComplexFunctorShuffleTopPair X A R S Q μ₁ ▷
        ((TopPair.singularChainComplexFunctor C).obj S').obj Q') ≫
      singularChainComplexFunctorShuffleTopPair (X ⊗ Q.fst)
          (fst X Q.fst ⁻¹' A ∪ snd X Q.fst ⁻¹' Set.range Q.map) T₁ S' Q' μ₂ ≫
        ((TopPair.singularChainComplexFunctor C).obj T).map
          (TopPair.ofSubsetMap (α_ X Q.fst Q'.fst).hom (by
            rw [TopPair.range_ofSubset_map]
            exact mapsTo_associator_hom_preimage_union X Q.fst Q'.fst A (Set.range Q.map)
              (Set.range Q'.map))) =
      (α_ _ _ _).hom ≫
        (((TopPair.singularChainComplexFunctor C).obj R).obj (TopPair.ofSubset A) ◁
          TopPair.singularChainComplexFunctorShuffle S S' Q Q' ν₁) ≫
        singularChainComplexFunctorShuffleTopPair X A R T₂ (TopPair.ofSubset (Q.prodSubspace Q'))
          ν₂ := by
  have hμ := singularChainComplexFunctorShufflePair_coefficient_naturality (X ⊗ Q.fst) Q'.fst
    (fst X Q.fst ⁻¹' A ∪ snd X Q.fst ⁻¹' Set.range Q.map) (Set.range Q'.map) (R ⊗ S) S' μ₁ (𝟙 S')
  have hν := singularChainComplexFunctorShufflePair_coefficient_naturality X (Q.fst ⊗ Q'.fst) A
    (Q.prodSubspace Q') R (S ⊗ S') (𝟙 R) ν₁
  simp only [CategoryTheory.Functor.map_id, NatTrans.id_app, tensorHom_id, id_tensorHom] at hμ hν
  have hc : Set.MapsTo (𝟙 (X ⊗ (Q.fst ⊗ Q'.fst)))
      (fst X (Q.fst ⊗ Q'.fst) ⁻¹' A ∪ snd X (Q.fst ⊗ Q'.fst) ⁻¹' Q.prodSubspace Q')
      (fst X (Q.fst ⊗ Q'.fst) ⁻¹' A ∪
        snd X (Q.fst ⊗ Q'.fst) ⁻¹' Set.range (TopPair.ofSubset (Q.prodSubspace Q')).map) := by
    rw [TopPair.range_ofSubset_map]
    exact fun _ h ↦ h
  have hsplit : TopPair.ofSubsetMap (α_ X Q.fst Q'.fst).hom (B' := fst X (Q.fst ⊗ Q'.fst) ⁻¹' A ∪
      snd X (Q.fst ⊗ Q'.fst) ⁻¹' Set.range (TopPair.ofSubset (Q.prodSubspace Q')).map) (by
      rw [TopPair.range_ofSubset_map]
      exact mapsTo_associator_hom_preimage_union X Q.fst Q'.fst A (Set.range Q.map)
        (Set.range Q'.map)) =
      TopPair.ofSubsetMap (α_ X Q.fst Q'.fst).hom
          (mapsTo_associator_hom_preimage_union X Q.fst Q'.fst A (Set.range Q.map)
            (Set.range Q'.map)) ≫
        TopPair.ofSubsetMap (𝟙 _) hc :=
    (TopPair.ofSubsetMap_comp_ofSubsetMap_of_comp_eq _ _ _ (Category.comp_id _)).symm
  rw [singularChainComplexFunctorShuffleTopPair_eq_comp,
    singularChainComplexFunctorShuffleTopPair_eq_comp,
    TopPair.singularChainComplexFunctorShuffle_def,
    singularChainComplexFunctorShuffleTopPair_ofSubset]
  simp only [comp_whiskerRight, whiskerLeft_comp, id_tensorHom, Category.assoc]
  rw [← whisker_exchange_assoc, ← whisker_exchange_assoc, reassoc_of% hμ, reassoc_of% hν]
  simp only [← NatTrans.comp_app_assoc, ← CategoryTheory.Functor.map_comp]
  rw [h, CategoryTheory.Functor.map_comp (f := (α_ R S S').hom), NatTrans.comp_app_assoc, hsplit,
    CategoryTheory.Functor.map_comp ((TopPair.singularChainComplexFunctor C).obj T),
    ← NatTrans.naturality_assoc, ← NatTrans.naturality,
    singularChainComplexFunctorShufflePair_assoc_assoc, ← whisker_exchange_assoc,
    associator_naturality_middle_assoc, associator_naturality_right_assoc, tensorHom_def',
    whiskerLeft_comp_assoc]

/-- `TopCat.singularChainComplexFunctorShuffleTopPair_assoc` with every coefficient object the
unit `𝟙_ C` and every map of coefficients the left unitor `λ_ (𝟙_ C)`, for which the hypothesis
of that theorem is a coherence identity of the monoidal unit. For `C = ModuleCat R` the unit is
`ModuleCat.of R R`. -/
theorem singularChainComplexFunctorShuffleTopPair_assoc_tensorUnit (Q Q' : TopPair.{u}) :
    (singularChainComplexFunctorShuffleTopPair X A (𝟙_ C) (𝟙_ C) Q (λ_ (𝟙_ C)).hom ▷
        ((TopPair.singularChainComplexFunctor C).obj (𝟙_ C)).obj Q') ≫
      singularChainComplexFunctorShuffleTopPair (X ⊗ Q.fst)
          (fst X Q.fst ⁻¹' A ∪ snd X Q.fst ⁻¹' Set.range Q.map) (𝟙_ C) (𝟙_ C) Q'
          (λ_ (𝟙_ C)).hom ≫
        ((TopPair.singularChainComplexFunctor C).obj (𝟙_ C)).map
          (TopPair.ofSubsetMap (α_ X Q.fst Q'.fst).hom (by
            rw [TopPair.range_ofSubset_map]
            exact mapsTo_associator_hom_preimage_union X Q.fst Q'.fst A (Set.range Q.map)
              (Set.range Q'.map))) =
      (α_ _ _ _).hom ≫
        (((TopPair.singularChainComplexFunctor C).obj (𝟙_ C)).obj (TopPair.ofSubset A) ◁
          TopPair.singularChainComplexFunctorShuffle (𝟙_ C) (𝟙_ C) Q Q' (λ_ (𝟙_ C)).hom) ≫
        singularChainComplexFunctorShuffleTopPair X A (𝟙_ C) (𝟙_ C)
          (TopPair.ofSubset (Q.prodSubspace Q')) (λ_ (𝟙_ C)).hom :=
  singularChainComplexFunctorShuffleTopPair_assoc X A (𝟙_ C) (𝟙_ C) Q Q' _ _ _ _ (by monoidal)

/-- `TopCat.singularChainComplexFunctorShuffleTopPair_naturality` for the shuffle map followed by
the inverse of an isomorphism of pairs `e` from a pair `Z` to the product of `(X, A)` and `Q`: for
maps `(X, A) ⟶ (X', A')` and `f : Q ⟶ Q'`, and a map of pairs `g : Z ⟶ Z'` that `e` and `e'`
carry to the product of the two maps, the shuffle map followed by `e.inv` is natural, with `g` on
the target. -/
@[reassoc]
theorem singularChainComplexFunctorShuffleTopPair_comp_map_inv_naturality {X' : TopCat.{u}}
    {A' : Set X'} {Q Q' : TopPair.{u}} {T : C} (μ : R ⊗ S ⟶ T) (h : X ⟶ X')
    (hh : Set.MapsTo h A A') (f : Q ⟶ Q') {Z Z' : TopPair.{u}}
    (e : Z ≅ TopPair.ofSubset (fst X Q.fst ⁻¹' A ∪ snd X Q.fst ⁻¹' Set.range Q.map))
    (e' : Z' ≅ TopPair.ofSubset (fst X' Q'.fst ⁻¹' A' ∪ snd X' Q'.fst ⁻¹' Set.range Q'.map))
    (g : Z ⟶ Z')
    (hg : g ≫ e'.hom = e.hom ≫ TopPair.ofSubsetMap (h ⊗ₘ TopPair.Hom.fst f)
      (mapsTo_tensorHom_preimage_union _ _ hh (TopPair.mapsTo_range_map f))) :
    (((TopPair.singularChainComplexFunctor C).obj R).map (TopPair.ofSubsetMap h hh) ⊗ₘ
        ((TopPair.singularChainComplexFunctor C).obj S).map f) ≫
        (singularChainComplexFunctorShuffleTopPair X' A' R S Q' μ ≫
          ((TopPair.singularChainComplexFunctor C).obj T).map e'.inv) =
      (singularChainComplexFunctorShuffleTopPair X A R S Q μ ≫
        ((TopPair.singularChainComplexFunctor C).obj T).map e.inv) ≫
          ((TopPair.singularChainComplexFunctor C).obj T).map g := by
  have key : TopPair.ofSubsetMap (h ⊗ₘ TopPair.Hom.fst f)
      (mapsTo_tensorHom_preimage_union _ _ hh (TopPair.mapsTo_range_map f)) ≫ e'.inv =
        e.inv ≫ g := by
    rw [Iso.comp_inv_eq, Category.assoc, hg, Iso.inv_hom_id_assoc]
  rw [Category.assoc, singularChainComplexFunctorShuffleTopPair_naturality_assoc,
    ← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp, key]

/-- `TopCat.singularChainComplexFunctorShuffleTopPair_assoc_tensorUnit` for the shuffle maps
followed by the inverses of isomorphisms of pairs: `e` from a pair `(X₁, A₁)` to the product of
`(X, A)` and `Q`, `e₂` from a pair `Y₂` to the product of `(X₁, A₁)` and `Q'`, and `e₃` from a
pair `Y₃` to the product of `(X, A)` and the product pair of `Q` and `Q'`. If a map of pairs
`g : Y₂ ⟶ Y₃` agrees, through these inverses, with the associator of `TopCat`, then taking the
shuffle map with `Q`, then with `Q'`, then `g`, is the associator of chain complexes followed by
the shuffle map of `Q` and `Q'` and the shuffle map with their product pair. -/
theorem singularChainComplexFunctorShuffleTopPair_comp_map_inv_assoc_tensorUnit
    {X₁ : TopCat.{u}} {A₁ : Set X₁} (Q Q' : TopPair.{u}) {Y₂ Y₃ : TopPair.{u}}
    (e : TopPair.ofSubset A₁ ≅
      TopPair.ofSubset (fst X Q.fst ⁻¹' A ∪ snd X Q.fst ⁻¹' Set.range Q.map))
    (e₂ : Y₂ ≅ TopPair.ofSubset (fst X₁ Q'.fst ⁻¹' A₁ ∪ snd X₁ Q'.fst ⁻¹' Set.range Q'.map))
    (e₃ : Y₃ ≅ TopPair.ofSubset
      (fst X (TopPair.ofSubset (Q.prodSubspace Q')).fst ⁻¹' A ∪
        snd X (TopPair.ofSubset (Q.prodSubspace Q')).fst ⁻¹'
          Set.range (TopPair.ofSubset (Q.prodSubspace Q')).map))
    (g : Y₂ ⟶ Y₃)
    (hg : TopPair.ofSubsetMap (Y := X₁ ⊗ Q'.fst)
        (TopPair.Hom.fst e.inv ⊗ₘ TopPair.Hom.fst (𝟙 Q'))
        (mapsTo_tensorHom_preimage_union _ _ (TopPair.mapsTo_fst_of_hom e.inv)
          (TopPair.mapsTo_range_map (𝟙 Q'))) ≫ e₂.inv ≫ g =
      TopPair.ofSubsetMap (α_ X Q.fst Q'.fst).hom (by
          rw [TopPair.range_ofSubset_map]
          exact mapsTo_associator_hom_preimage_union X Q.fst Q'.fst A (Set.range Q.map)
            (Set.range Q'.map)) ≫ e₃.inv) :
    (singularChainComplexFunctorShuffleTopPair X A (𝟙_ C) (𝟙_ C) Q (λ_ (𝟙_ C)).hom ≫
        ((TopPair.singularChainComplexFunctor C).obj (𝟙_ C)).map e.inv) ▷
        ((TopPair.singularChainComplexFunctor C).obj (𝟙_ C)).obj Q' ≫
      (singularChainComplexFunctorShuffleTopPair X₁ A₁ (𝟙_ C) (𝟙_ C) Q' (λ_ (𝟙_ C)).hom ≫
        ((TopPair.singularChainComplexFunctor C).obj (𝟙_ C)).map e₂.inv) ≫
        ((TopPair.singularChainComplexFunctor C).obj (𝟙_ C)).map g =
      (α_ _ _ _).hom ≫
        (((TopPair.singularChainComplexFunctor C).obj (𝟙_ C)).obj (TopPair.ofSubset A) ◁
          TopPair.singularChainComplexFunctorShuffle (𝟙_ C) (𝟙_ C) Q Q' (λ_ (𝟙_ C)).hom) ≫
        singularChainComplexFunctorShuffleTopPair X A (𝟙_ C) (𝟙_ C)
          (TopPair.ofSubset (Q.prodSubspace Q')) (λ_ (𝟙_ C)).hom ≫
          ((TopPair.singularChainComplexFunctor C).obj (𝟙_ C)).map e₃.inv := by
  have hn := singularChainComplexFunctorShuffleTopPair_naturality_assoc (X ⊗ Q.fst)
    (fst X Q.fst ⁻¹' A ∪ snd X Q.fst ⁻¹' Set.range Q.map) (𝟙_ C) (𝟙_ C) (λ_ (𝟙_ C)).hom
    (TopPair.Hom.fst e.inv)
    (TopPair.mapsTo_fst_of_hom e.inv)
    (𝟙 Q') (((TopPair.singularChainComplexFunctor C).obj (𝟙_ C)).map (e₂.inv ≫ g))
  rw [TopPair.ofSubsetMap_hom_fst, CategoryTheory.Functor.map_id, tensorHom_id,
    ← CategoryTheory.Functor.map_comp, hg, CategoryTheory.Functor.map_comp,
    CategoryTheory.Functor.map_comp] at hn
  rw [comp_whiskerRight, Category.assoc, Category.assoc]
  -- `hn` reads the ambient space `X₁` as that of `TopPair.ofSubset A₁`, so it is used as a term.
  refine (congrArg (_ ≫ ·) hn).trans ?_
  exact (reassoc_of% (singularChainComplexFunctorShuffleTopPair_assoc_tensorUnit (C := C) X A Q Q'))
    (((TopPair.singularChainComplexFunctor C).obj (𝟙_ C)).map e₃.inv)

end TopCat
