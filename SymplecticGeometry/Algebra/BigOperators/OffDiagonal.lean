/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Abel

/-!
# Sums over the pairs `j < k`

For a function `g` of two indices in a finite linear order, the sum of the symmetrized terms
`g j k + g k j` over the pairs `j < k` is the full double sum of `g` without its diagonal
(`Finset.sum_sum_filter_lt_add_swap`).
-/

public section

/-- Summing `g j k + g k j` over the pairs `j < k` of a finite linear order gives the full double
sum of `g` without its diagonal. -/
theorem Finset.sum_sum_filter_lt_add_swap {ι M : Type*} [Fintype ι] [LinearOrder ι]
    [AddCommGroup M] (g : ι → ι → M) :
    ∑ j, ∑ k with j < k, (g j k + g k j) = ∑ j, ∑ k, g j k - ∑ j, g j j := by
  have h : ∀ j k, g j k = ((if j < k then g j k else 0) + if k < j then g j k else 0) +
      if j = k then g j k else 0 := fun j k ↦ by
    rcases lt_trichotomy j k with h | rfl | h
    · simp [h, h.ne, h.not_gt]
    · simp
    · simp [h, h.ne', h.not_gt]
  have hd : ∑ j, ∑ k, (if j = k then g j k else 0) = ∑ j, g j j := by
    simp [Finset.sum_ite_eq]
  have hs : ∑ j, ∑ k, (if k < j then g j k else 0) = ∑ j, ∑ k with j < k, g k j := by
    rw [Finset.sum_comm]; simp [Finset.sum_filter]
  conv_rhs => enter [1, 2, j, 2, k]; rw [h j k]
  simp only [Finset.sum_add_distrib, hd, hs, Finset.sum_filter]
  abel

end
