/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Data.Fin.Tuple.Basic

/-!
# Updating the last argument of a family indexed by `Fin (k + 2)`

A family `F j u u'` indexed by `j : Fin (k + 2)` and evaluated at the entries `t j` and
`t (j + 1)` of a sequence `t : ℕ → β` splits, by `Fin.snoc`, into its first `k + 1` entries and
its last one. Changing the entry `t (k + 1)` of the sequence changes one argument of each of the
last two entries of the family. `Fin.apply_update_eq_snoc_update` states this, in the form that
reindexes a chain through `k + 2` boxes, whose box parameters and pieces are moved by such a
sequence, as a chain through `k + 1` boxes followed by one more piece.

## Main results

* `Fin.apply_update_eq_snoc_update`: the family at the updated sequence is `Fin.snoc` of the
  family of its first `k + 1` entries at `t`, with its last entry updated, and of its last entry.
-/

public section

namespace Fin

/-- A family indexed by `Fin (k + 2)`, evaluated at the arguments `Function.update t (k + 1) s`
of each index and of the next one, is `Fin.snoc` of the family indexed by `Fin (k + 1)` evaluated
at the arguments `t`, with its last entry evaluated at the arguments `t k` and `s` instead, and
of the last entry evaluated at the arguments `s` and `t (k + 2)`. -/
theorem apply_update_eq_snoc_update {α β : Type*} {k : ℕ} (F : Fin (k + 2) → β → β → α)
    (t : ℕ → β) (s : β) :
    (fun j : Fin (k + 2) ↦
        F j (Function.update t (k + 1) s j) (Function.update t (k + 1) s ((j : ℕ) + 1))) =
      Fin.snoc (Function.update (fun j : Fin (k + 1) ↦ F j.castSucc (t j) (t ((j : ℕ) + 1)))
        (Fin.last k) (F (Fin.last k).castSucc (t k) s)) (F (Fin.last (k + 1)) s (t (k + 2))) := by
  funext j
  induction j using Fin.lastCases with
  | last =>
    rw [Fin.snoc_last, Fin.val_last, Function.update_self, Function.update_of_ne (by omega)]
  | cast i =>
    rw [Fin.snoc_castSucc, Fin.val_castSucc]
    induction i using Fin.lastCases with
    | last =>
      rw [Function.update_self, Fin.val_last, Function.update_of_ne (by omega),
        Function.update_self]
    | cast i =>
      rw [Function.update_of_ne (Fin.castSucc_ne_last i), Fin.val_castSucc,
        Function.update_of_ne (by omega), Function.update_of_ne (by omega)]

end Fin

end
