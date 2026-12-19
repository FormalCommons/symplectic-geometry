/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Data.Nat.Count
import Mathlib.Data.Fintype.Fin

/-!
# Counting the elements of a set of `Fin n` below a bound

For a finset `c` of `Fin n`, the number `#{l ∈ c | l.val < k}` of its elements below `k` is
`Nat.count` of the image of `c` in `ℕ`, so Mathlib's `Nat.count` API applies to it.

## Main results

* `Finset.card_filter_val_lt_eq_count`: `#{l ∈ c | l.val < k}` is `Nat.count` of the image of
  `c` in `ℕ`.
* `Finset.card_filter_val_lt_add_card_compl_filter_val_lt`: for `k ≤ n`, the elements of `c` and
  of `cᶜ` below `k` are `k` in all.
* `Finset.card_filter_val_lt_injective`: a finset of `Fin n` is determined by its counts below
  each bound.
-/

public section

open Function

namespace Finset

variable {n : ℕ}

/-- The number of elements of a finset `c` of `Fin n` below `k` is the count, up to `k`, of the
image of `c` in `ℕ`. -/
lemma card_filter_val_lt_eq_count (c : Finset (Fin n)) (k : ℕ) :
    #{l ∈ c | l.val < k} = Nat.count (· ∈ c.map Fin.valEmbedding) k := by
  rw [Nat.count_eq_card_filter_range, ← card_map Fin.valEmbedding]
  congr 1
  ext m
  simp only [mem_map, mem_filter, mem_range, Fin.valEmbedding_apply]
  constructor
  · rintro ⟨l, ⟨hl, hlk⟩, rfl⟩
    exact ⟨hlk, l, hl, rfl⟩
  · rintro ⟨hmk, l, hl, rfl⟩
    exact ⟨l, ⟨hl, hmk⟩, rfl⟩

/-- For `k ≤ n`, the elements of `c` below `k` and those of its complement below `k` are `k` in
all. -/
lemma card_filter_val_lt_add_card_compl_filter_val_lt (c : Finset (Fin n)) {k : ℕ}
    (hk : k ≤ n) : #{l ∈ c | l.val < k} + #{l ∈ cᶜ | l.val < k} = k := by
  calc #{l ∈ c | l.val < k} + #{l ∈ cᶜ | l.val < k}
      = #{l ∈ ({l : Fin n | l.val < k} : Finset (Fin n)) | l ∈ c} +
          #{l ∈ ({l : Fin n | l.val < k} : Finset (Fin n)) | l ∉ c} := by
        congr 2 <;> ext l <;> simp [and_comm]
    _ = k := by rw [card_filter_add_card_filter_not, Fin.card_filter_val_lt, min_eq_right hk]

/-- A finset of `Fin n` is determined by the numbers of its elements below each bound. -/
lemma card_filter_val_lt_injective :
    Injective fun (c : Finset (Fin n)) (k : ℕ) ↦ #{l ∈ c | l.val < k} := by
  intro c c' h
  have h' (k : ℕ) : Nat.count (· ∈ c.map Fin.valEmbedding) k =
      Nat.count (· ∈ c'.map Fin.valEmbedding) k := by
    simpa only [card_filter_val_lt_eq_count] using congrFun h k
  have e (d : Finset (Fin n)) (l : Fin n) : l ∈ d ↔ l.val ∈ d.map Fin.valEmbedding := by
    simp [Fin.val_inj]
  ext l
  rw [e c, e c', ← Nat.count_succ_eq_succ_count_iff (p := (· ∈ c.map Fin.valEmbedding)),
    ← Nat.count_succ_eq_succ_count_iff (p := (· ∈ c'.map Fin.valEmbedding)), h', h']

end Finset

end
