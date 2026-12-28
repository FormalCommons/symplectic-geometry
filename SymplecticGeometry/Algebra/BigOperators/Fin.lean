/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Algebra.BigOperators.Fin

/-!
# Telescoping along a tuple in a commutative monoid

If the terms `m 0, m 1, …, m n` of a tuple in a commutative monoid satisfy
`d s * m (s + 1) = m s` for factors `d s`, then `(∏ s, d s) * m n = m 0`
(`Fin.prod_mul_apply_last`), and additively `∑ s, d s + m n = m 0` (`Fin.sum_add_apply_last`).
It is the form of Mathlib's `Fin.prod_Iic_div` without division, so that it applies in `ℕ`: for
instance to natural numbers `m s` that drop by `d s + 1` from each term to the next.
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

end Fin
