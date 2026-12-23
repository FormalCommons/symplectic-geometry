/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Order.Filter.Prod

/-!
# Eventual properties on a product filter from a set of the second filter

If `p (a, b)` holds, for `a` far out along a filter `f`, for every `b` in a set `s` that belongs to
a filter `g`, then `p` holds eventually along `f ×ˢ g`. This is the step from Mathlib's
`Filter.eventually_prod_principal_iff`, about `f ×ˢ 𝓟 s`, to a filter `g` that contains `s`, such
as the neighbourhood filter of a point inside `s`.

## Main results

* `Filter.Eventually.prod_of_forall_mem`: the statement above.
-/

public section

namespace Filter

variable {α β : Type*} {f : Filter α} {g : Filter β} {s : Set β} {p : α × β → Prop}

/-- If, for `a` far out along `f`, `p (a, b)` holds for every `b ∈ s`, and `s ∈ g`, then `p` holds
eventually along `f ×ˢ g`. -/
theorem Eventually.prod_of_forall_mem (h : ∀ᶠ a in f, ∀ b ∈ s, p (a, b)) (hs : s ∈ g) :
    ∀ᶠ x in f ×ˢ g, p x :=
  (eventually_prod_principal_iff.2 h).filter_mono (prod_mono_right f (le_principal_iff.2 hs))

end Filter

end
