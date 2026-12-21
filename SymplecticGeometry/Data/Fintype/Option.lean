/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Sum

/-!
# Counting `Option (Fin 2 ⊕ α)`

* `Fintype.three_le_card_option_fin_two_sum`: for every finite type `α`, the type
  `Option (Fin 2 ⊕ α)` has at least three elements, since it has `card α + 3`.
-/

public section

namespace Fintype

/-- Adding one label to `Fin 2 ⊕ α` gives at least three labels, for every finite type `α`. -/
theorem three_le_card_option_fin_two_sum (α : Type*) [Fintype α] :
    3 ≤ card (Option (Fin 2 ⊕ α)) := by
  simp only [card_option, card_sum, card_fin]
  omega

end Fintype

end
