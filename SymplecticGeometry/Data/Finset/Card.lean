/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Basic

/-!
# Erasing a member of a finset, and fibres of a function injective off one point

Supplements to `Mathlib/Data/Finset/Card.lean`.

## Main results

* `Finset.card_erase_of_mem_of_card_eq_add_one`: removing a member of a finset of `m + 1`
  elements leaves `m` elements; this is `Finset.card_erase_of_mem` with the cardinality written
  as a successor, so that no truncated subtraction remains.
* `Set.InjOn.card_filter_eq_le_two`: a function that is injective off one point takes each value
  at most twice on a finset. Off that point the fibre has at most one element, by
  `Finset.card_le_one`.
-/

public section

namespace Finset

/-- Removing a member of a finset of `m + 1` elements leaves `m` elements. -/
theorem card_erase_of_mem_of_card_eq_add_one {α : Type*} [DecidableEq α] {s : Finset α} {a : α}
    {m : ℕ} (ha : a ∈ s) (h : #s = m + 1) : #(s.erase a) = m := by
  rw [card_erase_of_mem ha, h, Nat.add_sub_cancel]

end Finset

namespace Set

/-- A function that is injective off one point takes each value at most twice. -/
theorem InjOn.card_filter_eq_le_two {ι α : Type*} {f : ι → α} {i : ι} (hf : InjOn f {i}ᶜ)
    (s : Finset ι) (c : α) [DecidablePred (f · = c)] : (s.filter (f · = c)).card ≤ 2 := by
  classical
  refine (Finset.card_le_card (Finset.insert_erase_subset i _)).trans
    ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ (Finset.card_le_one.2 ?_)))
  intro m hm n hn
  simp only [Finset.mem_erase, Finset.mem_filter] at hm hn
  exact hf hm.1 hn.1 (hm.2.2.trans hn.2.2.symm)

end Set

end
