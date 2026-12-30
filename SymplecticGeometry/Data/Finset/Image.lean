/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Data.Finset.Image

/-!
# Images of a finite set under a map and a left inverse of it

Supplements to `Mathlib/Data/Finset/Image.lean`: carrying a finite set along a map and back along
a left inverse of it gives the set back. `Function.LeftInverse.finset_image_image` is the `Finset`
version of Mathlib's `Function.LeftInverse.image_image`. The lemmas for an equivalence are the
`Finset` versions of `Equiv.symm_image_image` and `Equiv.image_symm_image`, named with the suffix
`_of_finset` as Mathlib's `Equiv.image_symm_eq_preimage_of_finset` is.
An equivalence also carries finite sets to finite sets as an order isomorphism for inclusion.

## Main results

* `Function.LeftInverse.finset_image_image`: if `g` is a left inverse of `f`, the image under `g`
  of the image of a finite set under `f` is the set.
* `Equiv.symm_image_image_of_finset`, `Equiv.image_symm_image_of_finset`: the images of a finite
  set under an equivalence and its inverse, in either order, give the set back.
* `Equiv.symm_image_map_of_finset`, `Equiv.image_map_symm_of_finset`: the same, where the first
  map is `Finset.map` along the equivalence as an embedding, which is the form that
  `Equiv.finsetCongr_apply` gives.
* `Equiv.finset_map_symm_map`, `Equiv.finset_map_map_symm`: the same for `Finset.map` along an
  equivalence and its inverse, in either order.
* `Equiv.finsetCongrOrderIso`: an equivalence `e : α ≃ β` gives the order isomorphism
  `Finset α ≃o Finset β` whose underlying equivalence is `Equiv.finsetCongr e`. Mathlib has only
  the order embedding `Finset.mapEmbedding`.
* `Finset.image_toLex_image_ofLex`, `Finset.image_ofLex_image_toLex`,
  `Finset.image_ofLex_map_toLex`, `Finset.image_toLex_map_ofLex`: the same for the equivalences
  `toLex` and `ofLex` with the lexicographic type synonym, which `simp` does not see as an
  equivalence and its inverse.
* `Finset.sdiffMapEquiv`: an embedding `f` identifies `t \ s` with `t.map f \ s.map f`. It is
  Mathlib's `Finset.equivMap` on `t \ s`, read through `Finset.map_sdiff`.
-/

public section

variable {α β : Type*}

/-- If `g` is a left inverse of `f`, the image under `g` of the image of a finite set under `f` is
the set. The `Finset` version of `Function.LeftInverse.image_image`. -/
theorem Function.LeftInverse.finset_image_image [DecidableEq α] [DecidableEq β] {f : α → β}
    {g : β → α} (h : LeftInverse g f) (s : Finset α) : (s.image f).image g = s := by
  rw [Finset.image_image, h.comp_eq_id, Finset.image_id]

namespace Equiv

/-- The image under `e.symm` of the image of a finite set under an equivalence `e` is the set.
The `Finset` version of `Equiv.symm_image_image`. -/
@[simp]
theorem symm_image_image_of_finset [DecidableEq α] [DecidableEq β] (e : α ≃ β) (s : Finset α) :
    (s.image e).image e.symm = s :=
  e.left_inv.finset_image_image s

/-- The image under an equivalence `e` of the image of a finite set under `e.symm` is the set.
The `Finset` version of `Equiv.image_symm_image`. -/
@[simp]
theorem image_symm_image_of_finset [DecidableEq α] [DecidableEq β] (e : α ≃ β) (s : Finset β) :
    (s.image e.symm).image e = s :=
  e.right_inv.finset_image_image s

/-- The image under `e.symm` of the map of a finite set along an equivalence `e` is the set. -/
@[simp]
theorem symm_image_map_of_finset [DecidableEq α] (e : α ≃ β) (s : Finset α) :
    (s.map e.toEmbedding).image e.symm = s := by
  classical
  rw [Finset.map_eq_image, coe_toEmbedding, symm_image_image_of_finset]

/-- The image under an equivalence `e` of the map of a finite set along `e.symm` is the set. -/
@[simp]
theorem image_map_symm_of_finset [DecidableEq β] (e : α ≃ β) (s : Finset β) :
    (s.map e.symm.toEmbedding).image e = s :=
  e.symm.symm_image_map_of_finset s

/-- Mapping a finite set along an equivalence `e` and then along `e.symm` gives the set back. -/
@[simp]
theorem finset_map_symm_map (e : α ≃ β) (s : Finset α) :
    (s.map e.toEmbedding).map e.symm.toEmbedding = s := by
  simp [Finset.map_map]

/-- Mapping a finite set along `e.symm` and then along an equivalence `e` gives the set back. -/
@[simp]
theorem finset_map_map_symm (e : α ≃ β) (s : Finset β) :
    (s.map e.symm.toEmbedding).map e.toEmbedding = s := by
  simp [Finset.map_map]

/-- The order isomorphism of finite sets, ordered by inclusion, induced by an equivalence
`e : α ≃ β`: a finite set goes to its image under `e`. Its underlying equivalence is
`Equiv.finsetCongr e`. -/
def finsetCongrOrderIso (e : α ≃ β) : Finset α ≃o Finset β where
  toEquiv := e.finsetCongr
  map_rel_iff' := Finset.map_subset_map

/-- The order isomorphism `e.finsetCongrOrderIso` maps a finite set along `e`. -/
@[simp]
theorem finsetCongrOrderIso_apply (e : α ≃ β) (s : Finset α) :
    e.finsetCongrOrderIso s = s.map e.toEmbedding :=
  (rfl)

/-- The underlying equivalence of `e.finsetCongrOrderIso` is `Equiv.finsetCongr e`. -/
@[simp]
theorem toEquiv_finsetCongrOrderIso (e : α ≃ β) :
    e.finsetCongrOrderIso.toEquiv = e.finsetCongr :=
  (rfl)

/-- The inverse of `e.finsetCongrOrderIso` is `e.symm.finsetCongrOrderIso`. -/
@[simp]
theorem finsetCongrOrderIso_symm (e : α ≃ β) :
    e.finsetCongrOrderIso.symm = e.symm.finsetCongrOrderIso :=
  (rfl)

end Equiv

namespace Finset

/-- Reading a finite set of `Lex α` in `α` through `ofLex` and back through `toLex` gives the set
back. -/
@[simp]
theorem image_toLex_image_ofLex [DecidableEq α] (s : Finset (Lex α)) :
    (s.image ofLex).image toLex = s :=
  Function.LeftInverse.finset_image_image toLex_ofLex s

/-- Carrying a finite set of `α` to `Lex α` through `toLex` and back through `ofLex` gives the set
back. -/
@[simp]
theorem image_ofLex_image_toLex [DecidableEq α] (s : Finset α) :
    (s.image toLex).image ofLex = s :=
  Function.LeftInverse.finset_image_image ofLex_toLex s

/-- Mapping a finite set of `α` to `Lex α` along `toLex` and reading the result through `ofLex`
gives the set back. -/
@[simp]
theorem image_ofLex_map_toLex [DecidableEq α] (s : Finset α) :
    (s.map toLex.toEmbedding).image ofLex = s := by
  rw [map_eq_image, Equiv.coe_toEmbedding, image_ofLex_image_toLex]

/-- Mapping a finite set of `Lex α` to `α` along `ofLex` and reading the result through `toLex`
gives the set back. -/
@[simp]
theorem image_toLex_map_ofLex [DecidableEq α] (s : Finset (Lex α)) :
    (s.map ofLex.toEmbedding).image toLex = s := by
  rw [map_eq_image, Equiv.coe_toEmbedding, image_toLex_image_ofLex]

/-- For an embedding `f : α ↪ β` and finite sets `s, t` of `α`, the bijection `a ↦ f a` from
`t \ s` onto `t.map f \ s.map f`: `Finset.equivMap` on `t \ s`, followed by the equality
`(t \ s).map f = t.map f \ s.map f` (`Finset.map_sdiff`).

Its body is exposed: a family over `t \ s` read through it lives at `f a` by definition. -/
@[expose] noncomputable def sdiffMapEquiv [DecidableEq α] [DecidableEq β] (f : α ↪ β)
    (s t : Finset α) : ↥(t \ s) ≃ ↥(t.map f \ s.map f) :=
  ((t \ s).equivMap f).trans (Equiv.subtypeEquivRight fun _ ↦ by rw [map_sdiff])

/-- The bijection `Finset.sdiffMapEquiv f s t` sends `a` to `f a`. -/
@[simp]
theorem coe_sdiffMapEquiv_apply [DecidableEq α] [DecidableEq β] (f : α ↪ β) (s t : Finset α)
    (a : ↥(t \ s)) : (sdiffMapEquiv f s t a : β) = f a :=
  (rfl)

end Finset

end
