/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Abel

/-!
# Telescoping sums over a finite set in a linear order

For a finite set `s` in a linear order and a function `F` on finite sets, the differences
`F {b ∈ s | a < b} - F {b ∈ s | a ≤ b}`, over `a ∈ s`, sum to `F ∅ - F s`
(`Finset.sum_filter_lt_sub_filter_le`): the set of elements of `s` above `a`, strictly or not,
grows one element at a time as `a` goes down. This is the form of Mathlib's
`Finset.sum_range_sub` for the upper sets of an arbitrary finite linear order.

As an application, nonnegative masses `f a` on a finite linear order, filled greedily from the
top by a quantity `τ ≥ 0`, take the parts `min (f a) (max 0 (τ - ∑ b with a < b, f b))`, and
these sum to `min τ (∑ a, f a)` (`Finset.sum_min_max_sub_sum_filter_lt`).
-/

public section

namespace Finset

variable {α G : Type*} [LinearOrder α] [AddCommGroup G]

/-- Over a finite set `s` in a linear order, the differences of a function `F` of finite sets
between the elements of `s` strictly above `a` and those above or at `a` telescope:
`∑ a ∈ s, (F {b ∈ s | a < b} - F {b ∈ s | a ≤ b}) = F ∅ - F s`. -/
theorem sum_filter_lt_sub_filter_le (s : Finset α) (F : Finset α → G) :
    ∑ a ∈ s, (F {b ∈ s | a < b} - F {b ∈ s | a ≤ b}) = F ∅ - F s := by
  classical
  induction s using Finset.induction_on_min with
  | empty => simp
  | insert a s ha ih =>
    -- The new least element `a` has the old set strictly above it and the new set above or at
    -- it; for the other elements, the sets above them do not change.
    have h₁ : {b ∈ insert a s | a < b} = s := by
      rw [filter_insert, ite_eq_right (lt_irrefl a), filter_true_of_mem ha]
    have h₂ : {b ∈ insert a s | a ≤ b} = insert a s := by
      rw [filter_insert, ite_eq_left le_rfl, filter_true_of_mem fun b hb => (ha b hb).le]
    have h₃ (c : α) (hc : c ∈ s) : F {b ∈ insert a s | c < b} - F {b ∈ insert a s | c ≤ b} =
        F {b ∈ s | c < b} - F {b ∈ s | c ≤ b} := by
      rw [filter_insert, filter_insert, ite_eq_right (ha c hc).not_gt,
        ite_eq_right (ha c hc).not_ge]
    rw [sum_insert fun h => lt_irrefl a (ha a h), h₁, h₂, sum_congr rfl h₃, ih]
    abel


/-- Over a finite linear order, nonnegative masses `f a` and a quantity `τ ≥ 0` to be filled
greedily from the top give the parts `min (f a) (max 0 (τ - ∑ b with a < b, f b))`, which sum
to `min τ (∑ a, f a)`. -/
theorem sum_min_max_sub_sum_filter_lt [Fintype α] {f : α → ℝ} (hf : ∀ a, 0 ≤ f a) {τ : ℝ}
    (hτ : 0 ≤ τ) : ∑ a, min (f a) (max 0 (τ - ∑ b with a < b, f b)) = min τ (∑ a, f a) := by
  classical
  set F : Finset α → ℝ := fun A => max 0 (τ - ∑ b ∈ A, f b)
  -- Each part is the drop of `F` from the elements above `a` to those above or at `a`.
  have h (a : α) : min (f a) (max 0 (τ - ∑ b with a < b, f b)) =
      F {b | a < b} - F {b | a ≤ b} := by
    have hle : univ.filter (a ≤ ·) = insert a (univ.filter (a < ·)) := by
      ext b
      simp [le_iff_eq_or_lt, eq_comm]
    simp only [F, hle, sum_insert (by simp : a ∉ univ.filter (a < ·))]
    have := hf a
    simp only [min_def, max_def]
    split_ifs <;> linarith
  rw [sum_congr rfl fun a _ => h a, sum_filter_lt_sub_filter_le]
  simp only [F, sum_empty, sub_zero, min_def, max_def]
  split_ifs <;> linarith

end Finset
