/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.BigOperators.Group.List.Basic

/-!
# Products over the list of a finite set in a monoid

In a monoid that need not be commutative, the product of `f` over a finite set `s` taken in the
order of `s.toList` is not `∏ i ∈ s, f i`, which needs commutativity. This file shows that it is
`f a` when every other factor is `1` (`Finset.prod_map_toList_eq_single_of_mem`), the
noncommutative form of Mathlib's `Finset.prod_eq_single_of_mem`. The proof is
`List.prod_map_eq_pow_single`, with the count of `a` in the duplicate-free list `s.toList`
equal to `1`.
-/

public section

namespace Finset

variable {ι M : Type*} [Monoid M]

/-- In a monoid, the product of `f` over the list of a finite set `s` is `f a`, for `a ∈ s`,
when `f b = 1` for all other `b ∈ s`. -/
@[to_additive /-- In an additive monoid, the sum of `f` over the list of a finite set `s` is
`f a`, for `a ∈ s`, when `f b = 0` for all other `b ∈ s`. -/]
theorem prod_map_toList_eq_single_of_mem {s : Finset ι} {f : ι → M} (a : ι) (h : a ∈ s)
    (h₀ : ∀ b ∈ s, b ≠ a → f b = 1) : (s.toList.map f).prod = f a := by
  classical
  rw [List.prod_map_eq_pow_single a f fun b hb hbs ↦ h₀ b (mem_toList.1 hbs) hb,
    List.count_eq_one_of_mem (nodup_toList s) (mem_toList.2 h), pow_one]

end Finset

end
