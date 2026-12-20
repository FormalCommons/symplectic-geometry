/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Logic.Equiv.Option

/-!
# Supplements on `Nat.card`

Supplements to `Mathlib/SetTheory/Cardinal/NatCard.lean`.

## Main results

* `Nat.card_subtype_ne_add_one`: removing one element from a finite type lowers its cardinality
  by one.
* `Nat.subsingleton_of_isUnit_card`: if the cardinality of an infinite type is a unit of a
  semiring, the semiring is trivial, since that cardinality is `0`. So a hypothesis
  `IsUnit (Nat.card G : R)` covers infinite `G` too, over the zero ring only.
-/

public section

namespace Nat

/-- Removing one element `a` from a finite type lowers its cardinality by one. -/
theorem card_subtype_ne_add_one {α : Type*} [Finite α] (a : α) :
    Nat.card {x // x ≠ a} + 1 = Nat.card α := by
  classical
  exact Finite.card_option.symm.trans (Nat.card_congr (Equiv.optionSubtypeNe a))

/-- If `α` is infinite and `Nat.card α` is a unit of the semiring `R`, then `R` is the zero
ring: `Nat.card α = 0`, and `0` is a unit only in the zero ring. -/
theorem subsingleton_of_isUnit_card {α R : Type*} [Infinite α] [Semiring R]
    (h : IsUnit (Nat.card α : R)) : Subsingleton R := by
  rw [Nat.card_eq_zero_of_infinite, Nat.cast_zero, isUnit_zero_iff] at h
  exact subsingleton_of_zero_eq_one h

end Nat

end
