/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.List.Defs
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.List.Nodup

/-!
# Products over a duplicate-free list in a monoid

In a monoid that need not be commutative, the product of `f` over a duplicate-free list `l` is
`f a`, for `a ∈ l`, when every other factor is `1` (`List.prod_map_eq_single_of_mem`). It is a
noncommutative form of Mathlib's `Finset.prod_eq_single_of_mem`, and applies to the list
`s.toList` of a finite set `s`. The proof is Mathlib's `List.prod_map_eq_pow_single`, with the
count of `a` in `l` equal to `1`.
-/

public section

namespace List

variable {ι M : Type*} [Monoid M]

/-- In a monoid, the product of `f` over a duplicate-free list `l` is `f a`, for `a ∈ l`, when
`f b = 1` for all other `b ∈ l`. -/
@[to_additive /-- In an additive monoid, the sum of `f` over a duplicate-free list `l` is `f a`,
for `a ∈ l`, when `f b = 0` for all other `b ∈ l`. -/]
theorem prod_map_eq_single_of_mem {l : List ι} {f : ι → M} (hl : l.Nodup) (a : ι) (h : a ∈ l)
    (h₀ : ∀ b ∈ l, b ≠ a → f b = 1) : (l.map f).prod = f a := by
  classical
  rw [prod_map_eq_pow_single a f fun b hb hbl ↦ h₀ b hbl hb, count_eq_one_of_mem hl h, pow_one]

end List

end
