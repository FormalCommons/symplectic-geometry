/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fintype.Fin
import TauCeti.Data.Fin.PrefixCount
import TauCeti.Data.Finset.Sort

/-!
# Counting the elements of a set of `Fin n` below a bound

For a finset `c` of `Fin n`, Tau Ceti's `TauCeti/Data/Fin/PrefixCount.lean` describes how the
number `#{l ∈ c | l.val < k}` of its elements below `k` grows with `k`. This file adds facts
that it lacks: the counts of `c` and of its complement add up to the bound, the counts below
every bound determine `c`, `p` elements of `Fin n`, for `n = p + q`, leave out `q`, and the
count of an image under an increasing enumeration `Finset.orderEmbOfFin` is a count of counts.

## Main results

* `Finset.card_filter_val_lt_add_card_compl_filter_val_lt`: for `k ≤ n`, the elements of `c` and
  of `cᶜ` below `k` are `k` in all.
* `Finset.card_filter_val_lt_injective`: a finset of `Fin n` is determined by its counts below
  each bound.
* `Finset.card_compl_of_card_eq`: for `n = p + q`, a set of `p` elements of `Fin n` leaves out `q`.
* `Finset.filter_val_lt_map_orderEmbOfFin`: the elements below `k` of the image of `a` under the
  increasing enumeration of `s` are the images of those indices of `a` that lie below the number
  of elements of `s` below `k`.
* `Finset.card_filter_val_lt_map_orderEmbOfFin`: hence the number of elements below `k` of that
  image is the number of indices of `a` below the number of elements of `s` below `k`.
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

/-- Let `s` be a set of `m` elements of `Fin n`, enumerated in increasing order. The elements
below `k` of the image of a set `a` of indices are the images of the indices of `a` below the
number of elements of `s` below `k`. -/
lemma filter_val_lt_map_orderEmbOfFin {m : ℕ} {s : Finset (Fin n)} (h : #s = m)
    (a : Finset (Fin m)) (k : ℕ) :
    {l ∈ a.map (s.orderEmbOfFin h).toEmbedding | l.val < k} =
      {i ∈ a | i.val < #{l ∈ s | l.val < k}}.map (s.orderEmbOfFin h).toEmbedding := by
  rw [filter_map]
  congr 1
  refine filter_congr fun i _ ↦ ?_
  exact (lt_card_filter_iff_apply_orderEmbOfFin_of_imp s h i (fun l : Fin n ↦ l.val < k)
    fun _ _ hba hp ↦ lt_of_le_of_lt (Fin.le_iff_val_le_val.1 hba) hp).symm

/-- Let `s` be a set of `m` elements of `Fin n`, enumerated in increasing order. The number of
elements below `k` of the image of a set `a` of indices is the number of indices of `a` below the
number of elements of `s` below `k`. -/
lemma card_filter_val_lt_map_orderEmbOfFin {m : ℕ} {s : Finset (Fin n)} (h : #s = m)
    (a : Finset (Fin m)) (k : ℕ) :
    #{l ∈ a.map (s.orderEmbOfFin h).toEmbedding | l.val < k} =
      #{i ∈ a | i.val < #{l ∈ s | l.val < k}} := by
  rw [filter_val_lt_map_orderEmbOfFin, card_map]

end Finset

end
