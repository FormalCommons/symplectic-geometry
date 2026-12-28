/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Algebra.BigOperators.Fin
import TauCeti.Data.List.OfFn

/-!
# Telescoping along a tuple, and block numbering by partial sums

If the terms `m 0, m 1, …, m n` of a tuple in a commutative monoid satisfy
`d s * m (s + 1) = m s` for factors `d s`, then `(∏ s, d s) * m n = m 0`
(`Fin.prod_mul_apply_last`), and additively `∑ s, d s + m n = m 0` (`Fin.sum_add_apply_last`).
It is the form of Mathlib's `Fin.prod_Iic_div` without division, so that it applies in `ℕ`: for
instance to natural numbers `m s` that drop by `d s + 1` from each term to the next.

Mathlib's `finSigmaFinEquiv` numbers the pairs `⟨i, j⟩` with `j : Fin (k i)` block by block;
`Fin.val_finSigmaFinEquiv_eq_partialSum` says that the pair `⟨i, j⟩` gets the number
`Fin.partialSum k i.castSucc + j`, the lengths of the earlier blocks plus `j`. It is read off from
Tau Ceti's `List.val_finSigmaFinEquiv_eq_sum_take_ofFn`, which states it with a sum over a prefix
of a list.
-/

public section

namespace Fin

variable {M : Type*} [CommMonoid M]

/-- In a commutative monoid, if `d s * m s.succ = m s.castSucc` for every `s : Fin n`, then
`(∏ s, d s) * m (Fin.last n) = m 0`. -/
@[to_additive /-- In an additive commutative monoid, if `d s + m s.succ = m s.castSucc` for every
`s : Fin n`, then `∑ s, d s + m (Fin.last n) = m 0`. -/]
theorem prod_mul_apply_last {n : ℕ} {d : Fin n → M} {m : Fin (n + 1) → M}
    (h : ∀ s, d s * m s.succ = m s.castSucc) : (∏ s, d s) * m (Fin.last n) = m 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [prod_univ_castSucc, mul_assoc, ← succ_last, h, ← castSucc_zero]
    exact ih (m := fun s ↦ m s.castSucc) fun s ↦ by rw [← succ_castSucc, h]

/-- Mathlib's `finSigmaFinEquiv` sends the pair `⟨i, j⟩` to `j` past the start of block `i`,
which is the sum `Fin.partialSum k i.castSucc` of the lengths of the blocks before it. -/
theorem val_finSigmaFinEquiv_eq_partialSum {n : ℕ} {k : Fin n → ℕ} (i : Fin n) (j : Fin (k i)) :
    (finSigmaFinEquiv (n := k) ⟨i, j⟩ : ℕ) = partialSum k i.castSucc + j := by
  rw [List.val_finSigmaFinEquiv_eq_sum_take_ofFn, partialSum, val_castSucc]

end Fin
