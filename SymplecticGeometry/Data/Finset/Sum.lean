/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Data.Finset.Sum
import TauCeti.Data.Finset.Sum

/-!
# Left and right parts of the image of a finite set along `Function.Embedding.sumMap`

For embeddings `f : α ↪ γ` and `g : β ↪ δ` and a finite `s ⊆ α ⊕ β`, the left part of
`s.map (f.sumMap g)` is `s.toLeft.map f` (`Finset.toLeft_map_sumMap`), and its right part is
`s.toRight.map g` (`Finset.toRight_map_sumMap`). These are the forms along embeddings of Tau Ceti's
`Finset.toLeft_image_sumMap` and `Finset.toRight_image_sumMap`, from which they follow.
-/

public section

namespace Finset

variable {α β γ δ : Type*}

/-- The left part of the image of `s ⊆ α ⊕ β` along `f.sumMap g` is the image of its left part
along `f`. -/
@[simp]
theorem toLeft_map_sumMap (s : Finset (α ⊕ β)) (f : α ↪ γ) (g : β ↪ δ) :
    (s.map (f.sumMap g)).toLeft = s.toLeft.map f := by
  classical
  rw [map_eq_image, map_eq_image, Function.Embedding.coe_sumMap, toLeft_image_sumMap]

/-- The right part of the image of `s ⊆ α ⊕ β` along `f.sumMap g` is the image of its right part
along `g`. -/
@[simp]
theorem toRight_map_sumMap (s : Finset (α ⊕ β)) (f : α ↪ γ) (g : β ↪ δ) :
    (s.map (f.sumMap g)).toRight = s.toRight.map g := by
  classical
  rw [map_eq_image, map_eq_image, Function.Embedding.coe_sumMap, toRight_image_sumMap]

end Finset
