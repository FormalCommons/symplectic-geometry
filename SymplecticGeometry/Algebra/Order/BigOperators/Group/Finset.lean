/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Order.Basic

/-!
# Bounding a sum with at most one nonzero term

A supplement to `Mathlib.Algebra.Order.BigOperators.Group.Finset`:
`Finset.sum_le_of_forall_le_of_ne_zero_imp_eq` bounds a finite sum by `c ≥ 0` when every term is
at most `c` and no two distinct terms are nonzero.
-/

public section

namespace Finset

variable {ι M : Type*} [AddCommMonoid M] [Preorder M] {s : Finset ι} {f : ι → M} {c : M}

/-- If `0 ≤ c`, every term `f i` with `i ∈ s` is at most `c`, and at most one of them is
nonzero, then `∑ i ∈ s, f i ≤ c`. -/
theorem sum_le_of_forall_le_of_ne_zero_imp_eq (hc : 0 ≤ c) (hle : ∀ i ∈ s, f i ≤ c)
    (hf : ∀ i ∈ s, ∀ j ∈ s, f i ≠ 0 → f j ≠ 0 → i = j) : ∑ i ∈ s, f i ≤ c := by
  by_cases! h : ∃ i ∈ s, f i ≠ 0
  · obtain ⟨i, hi, hfi⟩ := h
    rw [sum_eq_single_of_mem i hi fun j hj hji ↦ by_contra fun hfj ↦ hji (hf j hj i hi hfj hfi)]
    exact hle i hi
  · rwa [sum_eq_zero h]

end Finset

end
