/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Order.Hom.Bounded
public import Mathlib.Order.Interval.Set.OrderIso
public import Mathlib.Order.UpperLower.Principal

/-!
# Preimages of intervals below the top under order isomorphisms

An order isomorphism `e : α ≃o β` of orders with a top element sends `⊤` to `⊤`, so the preimage
of the elements strictly below `⊤` is the set of elements strictly below `⊤`. This follows from
Mathlib's `OrderIso.preimage_Iio` and `map_top`.

## Main results

* `OrderIso.preimage_Iio_top`: `e ⁻¹' Iio ⊤ = Iio ⊤`, and `OrderIso.preimage_lowerSetIio_top`, the
  same for the lower sets `LowerSet.Iio ⊤`.
-/

public section

open Set

namespace OrderIso

variable {α β : Type*} [PartialOrder α] [PartialOrder β] [OrderTop α] [OrderTop β]

/-- The preimage under an order isomorphism of the elements strictly below `⊤` is the set of
elements strictly below `⊤`. -/
theorem preimage_Iio_top (e : α ≃o β) : e ⁻¹' Iio ⊤ = Iio ⊤ := by
  rw [OrderIso.preimage_Iio, map_top]

/-- The preimage under an order isomorphism of the lower set of elements strictly below `⊤` is the
lower set of elements strictly below `⊤`. -/
theorem preimage_lowerSetIio_top (e : α ≃o β) :
    e ⁻¹' (LowerSet.Iio (⊤ : β) : Set β) = LowerSet.Iio (⊤ : α) := by
  rw [LowerSet.coe_Iio, LowerSet.coe_Iio, preimage_Iio_top]

end OrderIso

end
