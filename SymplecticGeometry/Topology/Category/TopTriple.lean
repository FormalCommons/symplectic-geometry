/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Topology.Category.TopTriple
public import SymplecticGeometry.Topology.Category.TopCat.CodRestrict
public import SymplecticGeometry.Topology.ContinuousMap.Basic
import SymplecticGeometry.Topology.Category.TopCat.RestrictMapsTo

/-!
# Maps of triples of subsets, and maps into their inner pairs

Supplements to Tau Ceti's `TauCeti/Topology/Category/TopTriple.lean`. For nested subsets
`B ⊆ A` of a space `X`, the inner pair of the triple `TopTriple.ofSubset` is `(A, B)`. A
continuous map `g : Y ⟶ X` with values in `A` that sends a subset `S ⊆ Y` into `B` is then a map
of pairs `(Y, S) ⟶ (A, B)`. A continuous map `f : X ⟶ Y` that sends `A` into `A'` and `B` into
`B'` is a map of triples `(X, A, B) ⟶ (Y, A', B')`, the counterpart for triples of
`TauCeti.TopPair.ofSubsetMap`.

## Main definitions

* `TauCeti.TopTriple.ofSubsetInnerPairMap`: the map of pairs `(Y, S) ⟶ (A, B)` into the inner
  pair of `TopTriple.ofSubset`, given by a continuous map `Y ⟶ X`, with
  `TauCeti.TopTriple.ofSubsetInnerPairMap_def`, which writes it as a corestriction and a
  restriction of that map, `TauCeti.TopTriple.ofSubsetInnerPairMap_fst_apply` and
  `_snd_apply`, which compute it, and
  `TauCeti.TopTriple.ofSubsetInnerPairMap_comp_innerToTotal`, its composite with the inclusion of
  the inner pair into the total pair, and
  `TauCeti.TopTriple.ofSubsetMap_comp_ofSubsetInnerPairMap` and
  `TauCeti.TopTriple.ofSubsetInnerPairMap_comp_innerPair_map_ofSubsetMap`, its composites with a
  map of pairs before it and with a map of inner pairs after it, and
  `TauCeti.TopTriple.ofSubsetInnerPairMap_comp_ofSubsetPreimageValIso_inv`, which reads it in the
  pair of the space `A` and the preimage of `B`.
* `TauCeti.TopTriple.ofSubsetMap`: the map of triples `(X, A, B) ⟶ (Y, A', B')` given by a
  continuous map `X ⟶ Y`, with `TauCeti.TopTriple.homFst_ofSubsetMap`,
  `TauCeti.TopTriple.homSnd_ofSubsetMap_apply` and `TauCeti.TopTriple.homThd_ofSubsetMap_apply`,
  which compute it on each of the three spaces, and
  `TauCeti.TopTriple.outerPair_map_ofSubsetMap` and
  `TauCeti.TopTriple.innerPair_map_ofSubsetMap_fst_apply`, which compute it on the outer and the
  inner pair.

## Main results

* `TauCeti.TopTriple.range_innerPair_obj_ofSubset_map`: the subspace of the inner pair `(A, B)`
  of `TopTriple.ofSubset h`, as a set of points of `A`.
-/

public section

open CategoryTheory

universe u

namespace TauCeti.TopTriple

variable {X Y : TopCat.{u}} {A B : Set X} (h : B ⊆ A) {S : Set Y}

/-- Let `g : Y ⟶ X` be a continuous map with values in `A` that sends `S` into `B`. The
restriction of `g` from `S` to `B`, followed by the subspace map of the inner pair `(A, B)` of
`TopTriple.ofSubset h`, is the inclusion of `S` into `Y` followed by the corestriction of `g` to
`A`. -/
lemma ofHom_restrictMapsTo_comp_innerPair_obj_ofSubset_map (g : Y ⟶ X) (hA : ∀ y, g y ∈ A)
    (hB : Set.MapsTo g S B) :
    TopCat.ofHom (g.hom.restrictMapsTo hB) ≫ (innerPair.obj (ofSubset h)).map =
      (TopPair.ofSubset S).map ≫ TopCat.codRestrict g A hA := by
  ext y
  apply Subtype.ext
  exact (TopCat.coe_codRestrict_apply g A hA y.val).symm

/-- A continuous map `g : Y ⟶ X` with values in `A` that sends `S` into `B` is a map of pairs
`(Y, S) ⟶ (A, B)` into the inner pair of the triple `(X, A, B)` of `TopTriple.ofSubset h`. -/
def ofSubsetInnerPairMap (g : Y ⟶ X) (hA : ∀ y, g y ∈ A) (hB : Set.MapsTo g S B) :
    TopPair.ofSubset S ⟶ innerPair.obj (ofSubset h) :=
  TopPair.ofHom (TopCat.codRestrict g A hA) (TopCat.ofHom (g.hom.restrictMapsTo hB))
    (ofHom_restrictMapsTo_comp_innerPair_obj_ofSubset_map h g hA hB)

/-- The map of pairs `TopTriple.ofSubsetInnerPairMap h g hA hB` is the corestriction of `g` to `A`
on the ambient spaces, and the restriction of `g` from `S` to `B` on the subspaces. -/
lemma ofSubsetInnerPairMap_def (g : Y ⟶ X) (hA : ∀ y, g y ∈ A) (hB : Set.MapsTo g S B) :
    ofSubsetInnerPairMap h g hA hB =
      TopPair.ofHom (TopCat.codRestrict g A hA) (TopCat.ofHom (g.hom.restrictMapsTo hB))
        (ofHom_restrictMapsTo_comp_innerPair_obj_ofSubset_map h g hA hB) :=
  (rfl)

/-- The map of pairs `TopTriple.ofSubsetInnerPairMap h g hA hB` sends `y` to `g y`. -/
-- Not `@[simp]`: the codomain of the map is the ambient space of the inner pair, which
-- `simp` reduces in goals, through `TopCat.of` and the projections of `Arrow.mk`, to a form
-- other than the one in the keys of this lemma, so `simp` would never use it.
lemma ofSubsetInnerPairMap_fst_apply (g : Y ⟶ X) (hA : ∀ y, g y ∈ A) (hB : Set.MapsTo g S B)
    (y : Y) : (TopPair.Hom.fst (ofSubsetInnerPairMap h g hA hB) y).val = g y := by
  rw [ofSubsetInnerPairMap_def]
  exact TopCat.coe_codRestrict_apply g A hA y

/-- On the subspace, the map of pairs `TopTriple.ofSubsetInnerPairMap h g hA hB` sends `y ∈ S`
to `g y`. -/
lemma ofSubsetInnerPairMap_snd_apply (g : Y ⟶ X) (hA : ∀ y, g y ∈ A) (hB : Set.MapsTo g S B)
    (y : S) : ((TopPair.Hom.snd (ofSubsetInnerPairMap h g hA hB) y).val : X) = g y := by
  rw [ofSubsetInnerPairMap_def]
  exact g.hom.coe_restrictMapsTo_apply hB y

/-- Followed by the inclusion of the inner pair `(A, B)` into the total pair `(X, B)`, the map
`TopTriple.ofSubsetInnerPairMap h g hA hB` is the map of pairs `(Y, S) ⟶ (X, B)` given by `g`,
read in the total pair of `TopTriple.ofSubset h`. -/
@[reassoc]
lemma ofSubsetInnerPairMap_comp_innerToTotal (g : Y ⟶ X) (hA : ∀ y, g y ∈ A)
    (hB : Set.MapsTo g S B) :
    ofSubsetInnerPairMap h g hA hB ≫ innerToTotal.app (ofSubset h) =
      TopPair.ofSubsetMap g hB ≫ (ofSubsetTotalPairIso h).hom :=
  TopPair.hom_ext_of_fst _ <| by
    rw [TopPair.Hom.fst_comp, TopPair.Hom.fst_comp, TopPair.ofSubsetMap_fst,
      ofSubsetTotalPairIso_hom_fst, innerToTotal_app_fst]
    ext y
    exact ofSubsetInnerPairMap_fst_apply h g hA hB y

/-- Precomposing `TopTriple.ofSubsetInnerPairMap h g hA hB` with the map of pairs
`TopPair.ofSubsetMap k hk : (Z, T) ⟶ (Y, S)` gives the map into the inner pair given by `k ≫ g`. -/
@[reassoc]
lemma ofSubsetMap_comp_ofSubsetInnerPairMap {Z : TopCat.{u}} {T : Set Z} (k : Z ⟶ Y)
    (hk : Set.MapsTo k T S) (g : Y ⟶ X) (hA : ∀ y, g y ∈ A) (hB : Set.MapsTo g S B) :
    TopPair.ofSubsetMap k hk ≫ ofSubsetInnerPairMap h g hA hB =
      ofSubsetInnerPairMap h (k ≫ g) (fun z ↦ hA (k z)) (hB.comp hk) :=
  TopPair.hom_ext_of_fst _ <| by
    ext z
    apply Subtype.ext
    rw [TopPair.Hom.fst_comp, TopPair.ofSubsetMap_fst, TopCat.comp_app,
      ofSubsetInnerPairMap_fst_apply, ofSubsetInnerPairMap_fst_apply, TopCat.comp_app]

/-- Followed by the inverse of `TopPair.ofSubsetPreimageValIso h`, which reads the inner pair
`(A, B)` as the pair of the space `A` and the preimage of `B`, the map
`TopTriple.ofSubsetInnerPairMap h g hA hB` is the map of pairs from `(Y, S)` to that pair given by
`g` with its values in `A`. -/
@[reassoc]
lemma ofSubsetInnerPairMap_comp_ofSubsetPreimageValIso_inv (g : Y ⟶ X) (hA : ∀ y, g y ∈ A)
    (hB : Set.MapsTo g S B) :
    ofSubsetInnerPairMap h g hA hB ≫ (TopPair.ofSubsetPreimageValIso h).inv =
      TopPair.ofSubsetMap (TopCat.codRestrict g A hA)
        ((TopCat.mapsTo_codRestrict_iff g A hA).2 hB) :=
  TopPair.hom_ext_of_fst _ <| by
    ext y
    apply Subtype.ext
    rw [TopPair.Hom.fst_comp, TopCat.comp_app, TopPair.ofSubsetPreimageValIso_inv_fst_apply]
    -- Term-mode steps, not `rw`: the proofs that the maps take values in `A` and in the
    -- subspaces are typed only up to unfolding the maps, so the evaluation lemmas do not match by
    -- `rw`.
    refine (ofSubsetInnerPairMap_fst_apply h g hA hB y).trans ?_
    refine (TopCat.coe_codRestrict_apply g A hA y).symm.trans ?_
    exact (congrArg Subtype.val (TopPair.ofSubsetMap_fst_apply
      (TopCat.codRestrict g A hA) _ y)).symm

section OfSubsetMap

variable {A' B' : Set Y} (h' : B' ⊆ A')

/-- A continuous map `f : X ⟶ Y` that sends `A` into `A'` and `B` into `B'` is a map of triples
`(X, A, B) ⟶ (Y, A', B')` from `TopTriple.ofSubset h` to `TopTriple.ofSubset h'`. -/
def ofSubsetMap (f : X ⟶ Y) (hA : Set.MapsTo f A A') (hB : Set.MapsTo f B B') :
    ofSubset h ⟶ ofSubset h' :=
  homMk (TopCat.restrictMapsTo f hB) (TopCat.restrictMapsTo f hA) f rfl rfl

/-- On the total spaces, `TopTriple.ofSubsetMap h h' f hA hB` is `f`. -/
@[simp]
lemma homFst_ofSubsetMap (f : X ⟶ Y) (hA : Set.MapsTo f A A') (hB : Set.MapsTo f B B') :
    homFst (ofSubsetMap h h' f hA hB) = f :=
  (rfl)

/-- On the middle spaces, `TopTriple.ofSubsetMap h h' f hA hB` sends `x ∈ A` to `f x`. -/
@[simp]
lemma homSnd_ofSubsetMap_apply (f : X ⟶ Y) (hA : Set.MapsTo f A A')
    (hB : Set.MapsTo f B B') (x : A) :
    ((homSnd (ofSubsetMap h h' f hA hB) x).val : Y) = f x :=
  (rfl)

/-- On the smallest spaces, `TopTriple.ofSubsetMap h h' f hA hB` sends `x ∈ B` to `f x`. -/
@[simp]
lemma homThd_ofSubsetMap_apply (f : X ⟶ Y) (hA : Set.MapsTo f A A')
    (hB : Set.MapsTo f B B') (x : B) :
    ((homThd (ofSubsetMap h h' f hA hB) x).val : Y) = f x :=
  (rfl)

/-- On outer pairs, `TopTriple.ofSubsetMap h h' f hA hB` is the map of pairs
`TopPair.ofSubsetMap f hA : (X, A) ⟶ (Y, A')`. -/
lemma outerPair_map_ofSubsetMap (f : X ⟶ Y) (hA : Set.MapsTo f A A')
    (hB : Set.MapsTo f B B') :
    outerPair.map (ofSubsetMap h h' f hA hB) = TopPair.ofSubsetMap f hA :=
  TopPair.hom_ext_of_fst _ (TopPair.ofSubsetMap_fst _ _).symm

/-- On inner pairs, `TopTriple.ofSubsetMap h h' f hA hB` sends `x ∈ A` to `f x`. -/
lemma innerPair_map_ofSubsetMap_fst_apply (f : X ⟶ Y) (hA : Set.MapsTo f A A')
    (hB : Set.MapsTo f B B') (x : A) :
    (TopPair.Hom.fst (innerPair.map (ofSubsetMap h h' f hA hB)) x).val = f x :=
  (rfl)

/-- Followed by the map of inner pairs of `TopTriple.ofSubsetMap h h' f hfA hfB`, the map
`TopTriple.ofSubsetInnerPairMap h g hA hB` is the map into the inner pair of
`TopTriple.ofSubset h'` given by `g ≫ f`. -/
@[reassoc]
lemma ofSubsetInnerPairMap_comp_innerPair_map_ofSubsetMap {Z : TopCat.{u}} {T : Set Z}
    (g : Z ⟶ X) (hA : ∀ z, g z ∈ A) (hB : Set.MapsTo g T B) (f : X ⟶ Y)
    (hfA : Set.MapsTo f A A') (hfB : Set.MapsTo f B B') :
    ofSubsetInnerPairMap h g hA hB ≫ innerPair.map (ofSubsetMap h h' f hfA hfB) =
      ofSubsetInnerPairMap h' (g ≫ f) (fun z ↦ hfA (hA z)) (hfB.comp hB) :=
  TopPair.hom_ext_of_fst _ <| by
    ext z
    apply Subtype.ext
    rw [TopPair.Hom.fst_comp, TopCat.comp_app, innerPair_map_ofSubsetMap_fst_apply,
      ofSubsetInnerPairMap_fst_apply, ofSubsetInnerPairMap_fst_apply, TopCat.comp_app]

end OfSubsetMap

/-- The subspace of the inner pair `(A, B)` of `TopTriple.ofSubset h` consists of the points of
`A` that lie in `B`. -/
lemma range_innerPair_obj_ofSubset_map :
    Set.range (innerPair.obj (ofSubset h)).map = {x : A | (x : X) ∈ B} :=
  Set.range_inclusion h

end TauCeti.TopTriple

end
