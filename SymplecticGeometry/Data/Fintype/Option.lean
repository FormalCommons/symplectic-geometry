/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Data.Fintype.Option

/-!
# Lower bounds on the cardinality of `Option α`

* `Fintype.le_card_option_of_le_card`: a lower bound on the number of elements of a finite type
  `α` is also one for `Option α`, which has one element more (`Fintype.card_option`).

Moduli spaces of stable curves need at least three labels, and forgetting marks on universal
curves forgets along embeddings of the form `Option L' ↪ Option L`; this lemma gives the bound
for `Option L'` from the one for `L'`.
-/

public section

namespace Fintype

variable {α : Type*} [Fintype α] {n : ℕ}

/-- If a finite type `α` has at least `n` elements, so does `Option α`. -/
theorem le_card_option_of_le_card (h : n ≤ card α) : n ≤ card (Option α) := by
  rw [card_option]
  omega

end Fintype

end
