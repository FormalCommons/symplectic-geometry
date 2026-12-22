/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Bounding a product with at most one nontrivial factor

A supplement to `Mathlib.Algebra.Order.BigOperators.Group.Finset`:
`Finset.prod_le_of_forall_le_of_ne_one_imp_eq` bounds a finite product by `c ≥ 1` when every
factor is at most `c` and no two distinct factors differ from `1`. Its additive form
`Finset.sum_le_of_forall_le_of_ne_zero_imp_eq` bounds a finite sum by `c ≥ 0` when every term is
at most `c` and no two distinct terms are nonzero.

`Finset.two_le_card_of_prod_ne_one_of_forall_ne`, with its additive form
`Finset.two_le_card_of_sum_ne_zero_of_forall_ne`: a finite product that is not `1`, and that none
of its factors equals, has at least two factors.
-/

public section

namespace Finset

variable {ι M : Type*} [CommMonoid M] [Preorder M] {s : Finset ι} {f : ι → M} {c : M}

/-- If `1 ≤ c`, every factor `f i` with `i ∈ s` is at most `c`, and at most one of them differs
from `1`, then `∏ i ∈ s, f i ≤ c`. -/
@[to_additive /-- If `0 ≤ c`, every term `f i` with `i ∈ s` is at most `c`, and at most one of
them is nonzero, then `∑ i ∈ s, f i ≤ c`. -/]
theorem prod_le_of_forall_le_of_ne_one_imp_eq (hc : 1 ≤ c) (hle : ∀ i ∈ s, f i ≤ c)
    (hf : ∀ i ∈ s, ∀ j ∈ s, f i ≠ 1 → f j ≠ 1 → i = j) : ∏ i ∈ s, f i ≤ c := by
  by_cases! h : ∃ i ∈ s, f i ≠ 1
  · obtain ⟨i, hi, hfi⟩ := h
    rw [prod_eq_single_of_mem i hi fun j hj hji ↦ by_contra fun hfj ↦ hji (hf j hj i hi hfj hfi)]
    exact hle i hi
  · rwa [prod_eq_one h]

/-- If `∏ i ∈ s, g i ≠ 1` and no factor `g i` with `i ∈ s` equals the whole product, then `s` has
at least two elements. -/
@[to_additive /-- If `∑ i ∈ s, g i ≠ 0` and no term `g i` with `i ∈ s` equals the whole sum,
then `s` has at least two elements. -/]
theorem two_le_card_of_prod_ne_one_of_forall_ne {N : Type*} [CommMonoid N] {g : ι → N}
    (h₁ : ∏ i ∈ s, g i ≠ 1) (hne : ∀ i ∈ s, g i ≠ ∏ j ∈ s, g j) : 2 ≤ s.card := by
  by_contra! hs
  obtain h0 | h1 := (Nat.lt_succ_iff.1 hs).lt_or_eq
  · rw [Nat.lt_one_iff, card_eq_zero] at h0
    exact h₁ (by rw [h0, prod_empty])
  · obtain ⟨i, rfl⟩ := card_eq_one.1 h1
    exact hne i (mem_singleton_self i) (prod_singleton g i).symm

end Finset

end
