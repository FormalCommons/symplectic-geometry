/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Algebra.Module.Defs

/-!
# Alternating sums over a powerset

If `f : Finset α → M` does not change when an element `a ∈ s` is added to a subset of `s`, then
the alternating sum `∑ t ∈ s.powerset, (-1) ^ #t • f t` vanishes: the subsets that contain `a`
cancel those that do not. This is the cancellation behind inclusion–exclusion formulas.
-/

public section

open Finset

namespace Finset

variable {α R M : Type*} [DecidableEq α] [Ring R] [AddCommGroup M] [Module R M]

/-- If `f` takes the same value on `t` and on `insert a t` for every `t ⊆ s.erase a`, with
`a ∈ s`, then the sum of `(-1) ^ #t • f t` over the subsets `t` of `s` is zero. -/
theorem sum_powerset_neg_one_pow_card_smul_eq_zero {s : Finset α} {a : α} (ha : a ∈ s)
    (f : Finset α → M) (hf : ∀ t ⊆ s.erase a, f (insert a t) = f t) :
    ∑ t ∈ s.powerset, (-1 : R) ^ #t • f t = 0 := by
  rw [← insert_erase ha, sum_powerset_insert (notMem_erase a s), ← sum_add_distrib]
  refine sum_eq_zero fun t ht ↦ ?_
  have hat : a ∉ t := fun h ↦ notMem_erase a s (mem_powerset.1 ht h)
  rw [card_insert_of_notMem hat, hf t (mem_powerset.1 ht), pow_succ, mul_neg_one, neg_smul,
    add_neg_cancel]

end Finset

end
