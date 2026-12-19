/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Logic.Equiv.Option

/-!
# The cardinality of a finite type with one element removed

Supplements to `Mathlib/SetTheory/Cardinal/NatCard.lean`.

## Main results

* `Nat.card_subtype_ne_add_one`: removing one element from a finite type lowers its cardinality
  by one.
-/

public section

namespace Nat

/-- Removing one element `a` from a finite type lowers its cardinality by one. -/
theorem card_subtype_ne_add_one {α : Type*} [Finite α] (a : α) :
    Nat.card {x // x ≠ a} + 1 = Nat.card α := by
  classical
  exact Finite.card_option.symm.trans (Nat.card_congr (Equiv.optionSubtypeNe a))

end Nat

end
