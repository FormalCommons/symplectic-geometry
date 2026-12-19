/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Data.Fintype.Fin
import TauCeti.Data.Fin.PrefixCount

/-!
# Counting the elements of a set of `Fin n` below a bound

For a finset `c` of `Fin n`, Tau Ceti's `TauCeti/Data/Fin/PrefixCount.lean` describes how the
number `#{l ∈ c | l.val < k}` of its elements below `k` grows with `k`. This file adds facts
that it lacks: the counts of `c` and of its complement add up to the bound, the counts below
every bound determine `c`, and `p` elements of `Fin n`, for `n = p + q`, leave out `q`.

## Main results

* `Finset.card_filter_val_lt_add_card_compl_filter_val_lt`: for `k ≤ n`, the elements of `c` and
  of `cᶜ` below `k` are `k` in all.
* `Finset.card_filter_val_lt_injective`: a finset of `Fin n` is determined by its counts below
  each bound.
* `Finset.card_compl_of_card_eq`: for `n = p + q`, a set of `p` elements of `Fin n` leaves out `q`.
-/

public section

open Function

namespace Finset

variable {n : ℕ}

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
  ext l
  have := congrFun h (l.val + 1)
  simp only [card_filter_val_lt_add_one, congrFun h l.val] at this
  split_ifs at this <;> simp_all

/-- For `n = p + q`, a set of `p` elements of `Fin n` leaves out `q` elements. -/
lemma card_compl_of_card_eq {p q : ℕ} {c : Finset (Fin n)} (hc : #c = p) (hn : n = p + q) :
    #cᶜ = q := by
  simp [card_compl, hc, hn]

end Finset

end
