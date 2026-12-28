/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Basic
import SymplecticGeometry.Data.Set.Function

/-!
# Erasing and inserting members of a finset, and fibres of a function with small fibres

Supplements to `Mathlib/Data/Finset/Card.lean`.

## Main results

* `Finset.card_erase_of_mem_of_card_eq_add_one`: removing a member of a finset of `m + 1`
  elements leaves `m` elements; this is `Finset.card_erase_of_mem` with the cardinality written
  as a successor, so that no truncated subtraction remains.
* `Finset.ssubset_and_ssubset_insert_insert_iff`: for `a ≠ b` outside `s`, the finsets strictly
  between `s` and `insert a (insert b s)` are `insert a s` and `insert b s`.
* `Finset.card_filter_eq_le_two_of_forall_ne`: a function that takes no value at three distinct
  points takes each value at most twice on a finset.
* `Set.InjOn.card_filter_eq_le_two`: a function that is injective off one point takes each value
  at most twice on a finset.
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

/-- A function that takes no value at three distinct points takes each value at most twice on a
finset. -/
theorem card_filter_eq_le_two_of_forall_ne {ι α : Type*} {f : ι → α}
    (hf : ∀ x y z, x ≠ y → x ≠ z → y ≠ z → f x = f y → f y ≠ f z) (s : Finset ι) (c : α)
    [DecidablePred (f · = c)] : #(s.filter (f · = c)) ≤ 2 := by
  by_contra hlt
  obtain ⟨x, hx, y, hy, z, hz, hxy, hxz, hyz⟩ := two_lt_card.1 (not_le.1 hlt)
  simp only [mem_filter] at hx hy hz
  exact hf x y z hxy hxz hyz (hx.2.trans hy.2.symm) (hy.2.trans hz.2.symm)

end Finset

namespace Set

/-- A function that is injective off one point takes each value at most twice. -/
theorem InjOn.card_filter_eq_le_two {ι α : Type*} {f : ι → α} {i : ι} (hf : InjOn f {i}ᶜ)
    (s : Finset ι) (c : α) [DecidablePred (f · = c)] : (s.filter (f · = c)).card ≤ 2 :=
  Finset.card_filter_eq_le_two_of_forall_ne
    (fun _ _ _ ↦ hf.apply_ne_of_apply_eq_of_compl_singleton) s c

end Set

end
