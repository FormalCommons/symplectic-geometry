/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Algebra.Group.Prod

/-!
# Translating the first coordinate of a pair

Adding `c` to the first coordinate of a pair `z : α × β` is adding `(c, 0)` to `z`. This file
states that once, both at a point and for a function on `α × β`, so that a function read at
`(c + s, t)` can be written as the function composed with the translation by `(c, 0)`, in the form
`fun w ↦ f (w + (c, 0))` that lemmas about translations of the domain take.

## Main results

* `Prod.mk_fst_add_snd`: `(z.1 + c, z.2) = z + (c, 0)`, with no commutativity needed.
* `Prod.mk_add_fst_snd`: `(c + z.1, z.2) = z + (c, 0)`.
* `Prod.comp_add_mk_zero`: the function `z ↦ f (c + z.1, z.2)` is `z ↦ f (z + (c, 0))`.
-/

public section

namespace Prod

variable {α β γ : Type*}

/-- Adding `c` on the right of the first coordinate of `z` is adding `(c, 0)` to `z`. -/
theorem mk_fst_add_snd [Add α] [AddZeroClass β] (c : α) (z : α × β) :
    (z.1 + c, z.2) = z + (c, 0) :=
  Prod.ext (fst_add z (c, 0)).symm (by rw [snd_add, add_zero])

variable [AddCommMagma α] [AddZeroClass β]

/-- Adding `c` to the first coordinate of `z` is adding `(c, 0)` to `z`. -/
theorem mk_add_fst_snd (c : α) (z : α × β) : (c + z.1, z.2) = z + (c, 0) :=
  Prod.ext (by rw [fst_add, add_comm]) (by rw [snd_add, add_zero])

/-- A function on `α × β` read at `(c + z.1, z.2)` is the function composed with the translation
by `(c, 0)`. -/
theorem comp_add_mk_zero (f : α × β → γ) (c : α) :
    (fun z : α × β ↦ f (c + z.1, z.2)) = fun z ↦ f (z + (c, 0)) :=
  funext fun z ↦ by rw [mk_add_fst_snd]

end Prod

end
