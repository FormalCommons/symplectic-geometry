/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Order.UpperLower.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Abel

/-!
# Telescoping sums over the elements of a finite linear order

For a function `g` of the finite subsets of a linear order and a finite subset `s`, the
differences between `g` of the part of `s` above `u` and `g` of the part strictly above `u` add up,
over `u ∈ s`, to `g s - g ∅` (`Finset.sum_filter_le_sub_filter_lt`). In a finite linear order,
for an upper set `s`, the parts of `s` above `u` are the sets of all elements above `u`
(`Finset.sum_filter_le_sub_filter_lt_of_isUpperSet`). This replaces `Finset.sum_range_sub` for
types that are not ranges of natural numbers, and needs no `LocallyFiniteOrderTop` instance,
which a finite linear order does not get by itself.

The sum of a function over the elements above `a` is its value at `a` plus its sum over the
elements strictly above `a` (`Finset.sum_filter_le_eq_add_sum_filter_lt`).
-/

public section

namespace Finset

variable {α M : Type*} [LinearOrder α]

section AddCommGroup

variable [AddCommGroup M]

/-- A telescoping sum over a finite subset `s` of a linear order: the differences of `g` between
the parts of `s` above `u` and strictly above `u` add up to `g s - g ∅`. -/
theorem sum_filter_le_sub_filter_lt (g : Finset α → M) (s : Finset α) :
    ∑ u ∈ s, (g {x ∈ s | u ≤ x} - g {x ∈ s | u < x}) = g s - g ∅ := by
  classical
  induction s using Finset.induction_on_min with
  | empty => simp
  | insert a s ha ih =>
    have has : a ∉ s := fun h => lt_irrefl a (ha a h)
    have h1 : ∀ u ∈ s, {x ∈ insert a s | u ≤ x} = {x ∈ s | u ≤ x} := fun u hu => by
      simp [filter_insert, not_le.mpr (ha u hu)]
    have h2 : ∀ u ∈ s, {x ∈ insert a s | u < x} = {x ∈ s | u < x} := fun u hu => by
      simp [filter_insert, not_lt.mpr (ha u hu).le]
    have h3 : {x ∈ insert a s | a ≤ x} = insert a s :=
      filter_true_of_mem fun x hx => (mem_insert.mp hx).elim (fun h => h.ge) fun h => (ha x h).le
    have h4 : {x ∈ insert a s | a < x} = s := by
      simp [filter_insert, filter_true_of_mem ha]
    rw [sum_insert has, h3, h4, sum_congr rfl fun u hu => by rw [h1 u hu, h2 u hu], ih]
    abel

/-- A telescoping sum over an upper set `s` of a finite linear order: the differences of `g`
between the sets of elements above `u` and strictly above `u` add up to `g s - g ∅`. -/
theorem sum_filter_le_sub_filter_lt_of_isUpperSet [Fintype α] (g : Finset α → M) {s : Finset α}
    (hs : IsUpperSet (s : Set α)) :
    ∑ u ∈ s, (g {x | u ≤ x} - g {x | u < x}) = g s - g ∅ := by
  rw [← sum_filter_le_sub_filter_lt g s]
  refine sum_congr rfl fun u hu => ?_
  have h1 : ({x ∈ s | u ≤ x} : Finset α) = ({x | u ≤ x} : Finset α) := by
    ext x
    simp only [mem_filter, mem_univ, true_and, and_iff_right_iff_imp]
    exact fun h => hs h hu
  have h2 : ({x ∈ s | u < x} : Finset α) = ({x | u < x} : Finset α) := by
    ext x
    simp only [mem_filter, mem_univ, true_and, and_iff_right_iff_imp]
    exact fun h => hs h.le hu
  rw [h1, h2]

end AddCommGroup

variable [Fintype α]

/-- The sum of `f` over the elements above `a` is `f a` plus its sum over the elements strictly
above `a`. -/
theorem sum_filter_le_eq_add_sum_filter_lt [AddCommMonoid M] (f : α → M) (a : α) :
    ∑ u ∈ ({u | a ≤ u} : Finset α), f u = f a + ∑ u ∈ ({u | a < u} : Finset α), f u := by
  classical
  have h : ({u | a ≤ u} : Finset α) = insert a ({u | a < u} : Finset α) := by
    ext u
    simp [le_iff_eq_or_lt, eq_comm]
  rw [h, sum_insert (by simp)]

/-- The elements above `a` form an upper set. -/
theorem isUpperSet_filter_le (a : α) : IsUpperSet (({u | a ≤ u} : Finset α) : Set α) :=
  fun _ _ hab ha => by simpa using (show a ≤ _ by simpa using ha).trans hab

/-- The elements strictly above `a` form an upper set. -/
theorem isUpperSet_filter_lt (a : α) : IsUpperSet (({u | a < u} : Finset α) : Set α) :=
  fun _ _ hab ha => by simpa using (show a < _ by simpa using ha).trans_le hab

end Finset

end
