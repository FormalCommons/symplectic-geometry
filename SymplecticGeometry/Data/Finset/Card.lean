/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Basic

/-!
# Erasing and inserting members of a finset, and fibres of a function injective off one point

Supplements to `Mathlib/Data/Finset/Card.lean`.

## Main results

* `Finset.card_erase_of_mem_of_card_eq_add_one`: removing a member of a finset of `m + 1`
  elements leaves `m` elements; this is `Finset.card_erase_of_mem` with the cardinality written
  as a successor, so that no truncated subtraction remains.
* `Finset.ssubset_and_ssubset_insert_insert_iff`: for `a ≠ b` outside `s`, the finsets strictly
  between `s` and `insert a (insert b s)` are `insert a s` and `insert b s`.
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

/-- For distinct `a` and `b` outside `s`, the finsets strictly between `s` and
`insert a (insert b s)` are exactly `insert a s` and `insert b s`. -/
theorem ssubset_and_ssubset_insert_insert_iff {α : Type*} [DecidableEq α] {s t : Finset α}
    {a b : α} (hab : a ≠ b) (ha : a ∉ s) (hb : b ∉ s) :
    s ⊂ t ∧ t ⊂ insert a (insert b s) ↔ t = insert a s ∨ t = insert b s := by
  constructor
  · rintro ⟨hst, hts⟩
    have h₁ := card_lt_card hst
    have h₂ := card_lt_card hts
    rw [card_insert_of_notMem (by simp [hab, ha]), card_insert_of_notMem hb] at h₂
    obtain ⟨c, hc, rfl⟩ := exists_eq_insert_iff.mpr ⟨hst.subset, by omega⟩
    rcases mem_insert.mp (hts.subset (mem_insert_self c s)) with rfl | h
    · exact Or.inl rfl
    rcases mem_insert.mp h with rfl | h
    · exact Or.inr rfl
    · exact absurd h hc
  · rintro (rfl | rfl)
    · refine ⟨ssubset_insert ha, ?_⟩
      rw [insert_comm]
      exact ssubset_insert (by simp [hab.symm, hb])
    · exact ⟨ssubset_insert hb, ssubset_insert (by simp [hab, ha])⟩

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
