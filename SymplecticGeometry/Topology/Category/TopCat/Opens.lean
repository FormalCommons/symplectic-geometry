/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Topology.Category.TopCat.Opens
public import TauCeti.Topology.Sets.Compacts

/-!
# Open subsets and open embeddings in `TopCat`: local compactness and compact subsets

An open subset `U` of a locally compact space `X` is locally compact as the object
`(Opens.toTopCat X).obj U` of `TopCat`, as it is as a subtype.

Let `f : Y ⟶ X` be an open embedding and `V` an open subset of `Y`. The compact subsets of `V`
correspond to the compact subsets of `X` inside the image `f(V)`: the image of a compact subset of
`V` is one (`TopologicalSpace.Compacts.map`), and the preimage of one is a compact subset of `V`,
since an inducing map takes compact sets inside its range back to compact sets
(`Topology.IsInducing.preimageCompacts`). These maps are inverse, and preserve inclusion both ways.

## Main definitions

* `TopologicalSpace.Opens.locallyCompactSpace_toTopCat_obj`: an open subset of a locally compact
  space is locally compact as an object of `TopCat`.
* `Topology.IsOpenEmbedding.compactsInsideOrderIso`: for an open embedding `f` and an open `V` of
  its domain, the order isomorphism between the compact subsets of `V` and those of `f(V)`.
-/

public section

open CategoryTheory TopologicalSpace

universe u

namespace TopologicalSpace.Opens

/-- An open subset of a locally compact space is locally compact, as an object of `TopCat`. -/
instance locallyCompactSpace_toTopCat_obj {X : TopCat} [LocallyCompactSpace X] (U : Opens X) :
    LocallyCompactSpace ((Opens.toTopCat X).obj U) :=
  inferInstanceAs (LocallyCompactSpace U)

end TopologicalSpace.Opens

namespace Topology.IsOpenEmbedding

variable {X Y : TopCat.{u}} {f : Y ⟶ X} (hf : IsOpenEmbedding f) (V : Opens Y)

/-- For an open embedding `f : Y ⟶ X` and an open `V ⊆ Y`, taking images along `f` is an order
isomorphism from the compact subsets of `V` to the compact subsets of `X` inside `f(V)`; its
inverse takes preimages along `f`. -/
@[expose] noncomputable def compactsInsideOrderIso :
    V.compactsInside ≃o (hf.isOpenMap.functor.obj V).compactsInside where
  toFun L := ⟨L.val.map f f.hom.continuous, Set.image_mono L.property⟩
  invFun K := ⟨hf.isInducing.preimageCompacts K.val.isCompact
      (K.property.trans (Set.image_subset_range _ _)),
    fun _ hy ↦ hf.injective.mem_set_image.1 (K.property hy)⟩
  left_inv _ := Subtype.ext <| Compacts.ext <| Set.preimage_image_eq _ hf.injective
  right_inv K := Subtype.ext <| Compacts.ext <|
    Set.image_preimage_eq_of_subset (K.property.trans (Set.image_subset_range _ _))
  map_rel_iff' := Set.image_subset_image_iff hf.injective

@[simp]
theorem coe_compactsInsideOrderIso_apply (L : V.compactsInside) :
    ((hf.compactsInsideOrderIso V L : Compacts X) : Set X) = f '' L.val :=
  (rfl)

@[simp]
theorem coe_compactsInsideOrderIso_symm_apply (K : (hf.isOpenMap.functor.obj V).compactsInside) :
    (((hf.compactsInsideOrderIso V).symm K : Compacts Y) : Set Y) = f ⁻¹' K.val :=
  (rfl)

end Topology.IsOpenEmbedding
