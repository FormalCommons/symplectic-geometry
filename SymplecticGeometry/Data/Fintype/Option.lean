/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Sum

/-!
# Lower bounds on the cardinality of `Option α`

* `Fintype.le_card_option_of_le_card`: a lower bound on the number of elements of a finite type
  `α` is also one for `Option α`, which has one element more (`Fintype.card_option`).
* `Fintype.three_le_card_option_fin_two_sum`: for every finite type `α`, the type
  `Option (Fin 2 ⊕ α)` has at least three elements, since it has `card α + 3`.

Moduli spaces of stable curves need at least three labels, and forgetting marks on universal
curves forgets along embeddings of the form `Option L' ↪ Option L`; these lemmas give the bound
for `Option L'`.
-/

public section

namespace Fintype

/-- If a finite type `α` has at least `n` elements, so does `Option α`. -/
theorem le_card_option_of_le_card {α : Type*} [Fintype α] {n : ℕ} (h : n ≤ card α) :
    n ≤ card (Option α) := by
  rw [card_option]
  omega

/-- Adding one label to `Fin 2 ⊕ α` gives at least three labels, for every finite type `α`. -/
theorem three_le_card_option_fin_two_sum (α : Type*) [Fintype α] :
    3 ≤ card (Option (Fin 2 ⊕ α)) := by
  simp only [card_option, card_sum, card_fin]
  omega

end Fintype
