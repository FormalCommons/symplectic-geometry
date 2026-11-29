/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Order.Defs.PartialOrder

/-!
# Basic order facts

Small facts about preorders that Mathlib does not state, such as a bound on an `if`-expression
whose `else` branch is the larger value (`ite_le_of_le`).
-/

public section

namespace SymplecticGeometry

variable {α : Type*} [Preorder α]

/-- If `a ≤ b`, then `if p then a else b` is at most `b`, whichever branch is taken. -/
theorem ite_le_of_le {p : Prop} [Decidable p] {a b : α} (h : a ≤ b) :
    (if p then a else b) ≤ b := by
  by_cases hp : p
  · rw [ite_eq_left hp]; exact h
  · rw [ite_eq_right hp]

end SymplecticGeometry

end
