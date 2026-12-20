/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Order.Basic

/-!
# The strict order on a product of preorders

Facts about the strict coordinatewise order on `α × β` that Mathlib's `Prod.lt_iff` does not
state directly.

## Main results

* `Prod.snd_lt_snd_of_lt_of_not_fst_lt`: if `x < y` but not `x.fst < y.fst`, then
  `x.snd < y.snd`.
-/

public section

namespace Prod

variable {α β : Type*} [Preorder α] [Preorder β]

/-- If `x < y` in `α × β` but the first coordinate of `x` is not strictly below that of `y`, then
the second coordinate is. -/
theorem snd_lt_snd_of_lt_of_not_fst_lt {x y : α × β} (h : x < y) (h₁ : ¬ x.fst < y.fst) :
    x.snd < y.snd :=
  ((lt_iff.mp h).resolve_left fun h' => h₁ h'.left).right

end Prod

end
