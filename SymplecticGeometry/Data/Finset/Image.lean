/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Data.Finset.Image

/-!
# Images of a finite set under an equivalence and its inverse

Supplements to `Mathlib/Data/Finset/Image.lean`: carrying a finite set along an equivalence and
back gives the set back. These are the `Finset` versions of Mathlib's `Equiv.symm_image_image`
and `Equiv.image_symm_image`, named with the suffix `_of_finset` as Mathlib's
`Equiv.image_symm_eq_preimage_of_finset` is.

## Main results

* `Equiv.symm_image_image_of_finset`, `Equiv.image_symm_image_of_finset`: the images of a finite
  set under an equivalence and its inverse, in either order, give the set back.
* `Equiv.symm_image_map_of_finset`, `Equiv.image_map_symm_of_finset`: the same, where the first
  map is `Finset.map` along the equivalence as an embedding, which is the form that
  `Equiv.finsetCongr_apply` gives.
* `Finset.image_toLex_image_ofLex`, `Finset.image_ofLex_image_toLex`,
  `Finset.image_ofLex_map_toLex`: the same for the equivalences `toLex` and `ofLex` with the
  lexicographic type synonym, which `simp` does not see as an equivalence and its inverse.
-/

public section

variable {α β : Type*}

namespace Equiv

/-- The image under `e.symm` of the image of a finite set under an equivalence `e` is the set.
The `Finset` version of `Equiv.symm_image_image`. -/
@[simp]
theorem symm_image_image_of_finset [DecidableEq α] [DecidableEq β] (e : α ≃ β) (s : Finset α) :
    (s.image e).image e.symm = s := by
  rw [Finset.image_image, e.symm_comp_self, Finset.image_id]

/-- The image under an equivalence `e` of the image of a finite set under `e.symm` is the set.
The `Finset` version of `Equiv.image_symm_image`. -/
@[simp]
theorem image_symm_image_of_finset [DecidableEq α] [DecidableEq β] (e : α ≃ β) (s : Finset β) :
    (s.image e.symm).image e = s :=
  e.symm.symm_image_image_of_finset s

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

end Equiv

namespace Finset

/-- Reading a finite set of `Lex α` in `α` through `ofLex` and back through `toLex` gives the set
back. -/
@[simp]
theorem image_toLex_image_ofLex [DecidableEq α] (s : Finset (Lex α)) :
    (s.image ofLex).image toLex = s := by
  rw [← toLex_symm_eq, Equiv.image_symm_image_of_finset]

/-- Carrying a finite set of `α` to `Lex α` through `toLex` and back through `ofLex` gives the set
back. -/
@[simp]
theorem image_ofLex_image_toLex [DecidableEq α] (s : Finset α) :
    (s.image toLex).image ofLex = s := by
  rw [← toLex_symm_eq, Equiv.symm_image_image_of_finset]

/-- Mapping a finite set of `α` to `Lex α` along `toLex` and reading the result through `ofLex`
gives the set back. -/
@[simp]
theorem image_ofLex_map_toLex [DecidableEq α] (s : Finset α) :
    (s.map toLex.toEmbedding).image ofLex = s := by
  rw [← toLex_symm_eq, Equiv.symm_image_map_of_finset]

end Finset

end
