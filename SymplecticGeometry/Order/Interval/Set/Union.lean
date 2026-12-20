/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Order.Interval.Set.Basic
public import Mathlib.Order.SetNotation

/-!
# Unions of closed rays below or above a point

In any preorder, the union of the rays `Iic b` over all `b < a` is the open ray `Iio a`, and
dually the union of the rays `Ici b` over all `a < b` is `Ioi a`. Mathlib has the first equality
as `IsLUB.biUnion_Iic_eq_Iio` for an arbitrary set with least upper bound `a` not in it, which
needs a linear order; for the set `Iio a` itself no hypothesis is needed.

## Main results

* `Set.biUnion_Iic_eq_Iio`: `⋃ b < a, Iic b = Iio a`.
* `Set.biUnion_Ici_eq_Ioi`: `⋃ b > a, Ici b = Ioi a`.
-/

public section

namespace Set

variable {α : Type*} [Preorder α]

/-- In a preorder, the union of the closed rays `Iic b` over all `b < a` is `Iio a`. -/
theorem biUnion_Iic_eq_Iio (a : α) : ⋃ b < a, Iic b = Iio a := by
  ext x
  simp only [mem_iUnion, mem_Iic, mem_Iio, exists_prop]
  exact ⟨fun ⟨_, hb, hx⟩ ↦ hx.trans_lt hb, fun h ↦ ⟨x, h, le_rfl⟩⟩

/-- In a preorder, the union of the closed rays `Ici b` over all `b > a` is `Ioi a`. -/
theorem biUnion_Ici_eq_Ioi (a : α) : ⋃ b > a, Ici b = Ioi a :=
  biUnion_Iic_eq_Iio (α := αᵒᵈ) a

end Set

end
