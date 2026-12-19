/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Topology.Category.TopTriple

/-!
# Maps of pairs into the inner pair of a triple of subsets

Supplements to Tau Ceti's `TauCeti/Topology/Category/TopTriple.lean`. For nested subsets
`B ⊆ A` of a space `X`, the inner pair of the triple `TopTriple.ofSubset` is `(A, B)`. A
continuous map `g : Y ⟶ X` with values in `A` that sends a subset `S ⊆ Y` into `B` is then a map
of pairs `(Y, S) ⟶ (A, B)`.

## Main definitions

* `TauCeti.TopTriple.ofSubsetInnerPairMap`: the map of pairs `(Y, S) ⟶ (A, B)` into the inner
  pair of `TopTriple.ofSubset`, given by a continuous map `Y ⟶ X`, and
  `TauCeti.TopTriple.ofSubsetInnerPairMap_fst_apply`, which computes it.
-/

public section

open CategoryTheory

universe u

namespace TauCeti.TopTriple

variable {X Y : TopCat.{u}} {A B : Set X} (h : B ⊆ A) {S : Set Y}

/-- A continuous map `g : Y ⟶ X` with values in `A` that sends `S` into `B` is a map of pairs
`(Y, S) ⟶ (A, B)` into the inner pair of the triple `(X, A, B)` of `TopTriple.ofSubset h`. -/
def ofSubsetInnerPairMap (g : Y ⟶ X) (hA : ∀ y, g y ∈ A) (hB : Set.MapsTo g S B) :
    TopPair.ofSubset S ⟶ innerPair.obj (ofSubset h) :=
  TopPair.ofHom (TopCat.ofHom ⟨fun y ↦ ⟨g y, hA y⟩, g.hom.continuous.subtype_mk _⟩)
    (TopCat.ofHom ⟨fun y ↦ ⟨g y, hB y.property⟩,
      (g.hom.continuous.comp continuous_subtypeVal).subtype_mk _⟩) rfl

/-- The map of pairs `TopTriple.ofSubsetInnerPairMap h g hA hB` sends `y` to `g y`. -/
@[simp]
lemma ofSubsetInnerPairMap_fst_apply (g : Y ⟶ X) (hA : ∀ y, g y ∈ A) (hB : Set.MapsTo g S B)
    (y : Y) : (TopPair.Hom.fst (ofSubsetInnerPairMap h g hA hB) y).val = g y :=
  (rfl)

end TauCeti.TopTriple

end
