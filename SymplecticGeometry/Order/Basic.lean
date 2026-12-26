/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Order.Defs.LinearOrder
import Mathlib.Order.Basic
import Mathlib.Tactic.Convert

/-!
# Basic order facts

Small facts about orders that Mathlib does not state: the bounds on an `if`-expression
whose `then` branch is at most its `else` branch (`ite_le_of_le`, `le_ite_of_le`), and a linear
order with its decidable equality replaced by another (`LinearOrder.withDecidableEq`), which is
the same order (`LinearOrder.withDecidableEq_eq`).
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

namespace LinearOrder

variable {α : Type*}

/-- The linear order `o` with `d` as its decidable equality in place of that of `o`. It has the
same `≤`, so it is `o` (`withDecidableEq_eq`), but its `DecidableEq` field is `d` by definition,
so that a structure built over `α` from it decides equality by `d`. The body is exposed, and the
definition `implicit_reducible`, so that its fields unfold when instances are unified. -/
@[expose, implicit_reducible]
def withDecidableEq (o : LinearOrder α) (d : DecidableEq α) : LinearOrder α :=
  { o with
    toDecidableEq := d
    compare_eq_compareOfLessAndEq := fun a b ↦ by
      convert o.compare_eq_compareOfLessAndEq a b }

/-- Replacing the decidable equality of a linear order gives the same order. -/
theorem withDecidableEq_eq (o : LinearOrder α) (d : DecidableEq α) : o.withDecidableEq d = o :=
  LinearOrder.ext fun _ _ ↦ Iff.rfl

end LinearOrder

end
