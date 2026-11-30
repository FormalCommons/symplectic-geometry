/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Order.Defs.PartialOrder

/-!
# Basic order facts

Small facts about preorders that Mathlib does not state: the bounds on an `if`-expression
whose `then` branch is at most its `else` branch (`ite_le_of_le`, `le_ite_of_le`).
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

/-- If `a ≤ b`, then `if p then a else b` is at least `a`, whichever branch is taken. -/
theorem le_ite_of_le {p : Prop} [Decidable p] {a b : α} (h : a ≤ b) :
    a ≤ if p then a else b := by
  by_cases hp : p
  · rw [ite_eq_left hp]
  · rw [ite_eq_right hp]; exact h

end SymplecticGeometry

end
