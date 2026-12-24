/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Order.Ring.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

/-!
# Telescoping products and sums over a finite set in a linear order

For a finite set `s` in a linear order and a function `F` on finite sets, the quotients
`F {b ∈ s | a < b} / F {b ∈ s | a ≤ b}`, over `a ∈ s`, multiply to `F ∅ / F s`
(`Finset.prod_filter_lt_div_filter_le`), and the differences sum to `F ∅ - F s`
(`Finset.sum_filter_lt_sub_filter_le`): the set of elements of `s` above `a`, strictly or not,
grows one element at a time as `a` goes down. This is the form of Mathlib's
`Finset.prod_range_div` and `Finset.sum_range_sub` for the upper sets of an arbitrary finite
linear order.

As an application, nonnegative masses `f a` on a finite set `s` in a linear order, filled
greedily from the top by a quantity `τ ≥ 0`, take the parts
`min (f a) (max 0 (τ - ∑ b ∈ s with a < b, f b))`. These parts sum to `min τ (∑ a ∈ s, f a)`
(`Finset.sum_min_max_sub_sum_filter_lt`), and an element of `s` above one whose part is nonzero
gets all of its mass (`Finset.min_max_sub_sum_filter_lt_eq_of_lt`).
-/

public section

namespace Finset

variable {α : Type*} [LinearOrder α]

section Telescope

variable {G : Type*} [CommGroup G]

/-- Over a finite set `s` in a linear order, the quotients of a function `F` of finite sets
between the elements of `s` strictly above `a` and those above or at `a` telescope:
`∏ a ∈ s, F {b ∈ s | a < b} / F {b ∈ s | a ≤ b} = F ∅ / F s`. -/
@[to_additive /-- Over a finite set `s` in a linear order, the
differences of a function `F` of finite sets between the elements of `s` strictly above `a` and
those above or at `a` telescope:
`∑ a ∈ s, (F {b ∈ s | a < b} - F {b ∈ s | a ≤ b}) = F ∅ - F s`. -/]
theorem prod_filter_lt_div_filter_le (s : Finset α) (F : Finset α → G) :
    ∏ a ∈ s, F {b ∈ s | a < b} / F {b ∈ s | a ≤ b} = F ∅ / F s := by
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
    have h₃ (c : α) (hc : c ∈ s) : F {b ∈ insert a s | c < b} / F {b ∈ insert a s | c ≤ b} =
        F {b ∈ s | c < b} / F {b ∈ s | c ≤ b} := by
      rw [filter_insert, filter_insert, ite_eq_right (ha c hc).not_gt,
        ite_eq_right (ha c hc).not_ge]
    rw [prod_insert fun h => lt_irrefl a (ha a h), h₁, h₂, prod_congr rfl h₃, ih,
      mul_comm, div_mul_div_cancel]

end Telescope

section GreedyFilling

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Over a finite set `s` in a linear order, nonnegative masses `f a` and a quantity `τ ≥ 0` to
be filled greedily from the top give the parts `min (f a) (max 0 (τ - ∑ b ∈ s with a < b, f b))`,
which sum to `min τ (∑ a ∈ s, f a)`. -/
theorem sum_min_max_sub_sum_filter_lt {s : Finset α} {f : α → K} (hf : ∀ a ∈ s, 0 ≤ f a)
    {τ : K} (hτ : 0 ≤ τ) :
    ∑ a ∈ s, min (f a) (max 0 (τ - ∑ b ∈ s with a < b, f b)) = min τ (∑ a ∈ s, f a) := by
  classical
  set F : Finset α → K := fun A => max 0 (τ - ∑ b ∈ A, f b)
  -- Each part is the drop of `F` from the elements above `a` to those above or at `a`.
  have h (a : α) (ha : a ∈ s) : min (f a) (max 0 (τ - ∑ b ∈ s with a < b, f b)) =
      F {b ∈ s | a < b} - F {b ∈ s | a ≤ b} := by
    have hle : {b ∈ s | a ≤ b} = insert a {b ∈ s | a < b} := by
      ext b
      simp only [mem_filter, mem_insert, le_iff_eq_or_lt]
      constructor
      · rintro ⟨hb, rfl | h⟩
        exacts [Or.inl rfl, Or.inr ⟨hb, h⟩]
      · rintro (rfl | ⟨hb, h⟩)
        exacts [⟨ha, Or.inl rfl⟩, ⟨hb, Or.inr h⟩]
    simp only [F, hle, sum_insert (by simp : a ∉ {b ∈ s | a < b})]
    have := hf a ha
    simp only [min_def, max_def]
    split_ifs <;> linarith
  rw [sum_congr rfl h, sum_filter_lt_sub_filter_le]
  simp only [F, sum_empty, sub_zero, min_def, max_def]
  split_ifs <;> linarith

/-- When nonnegative masses `f a` on a finite set `s` in a linear order are filled greedily from
the top by a quantity `τ`, an element `v` of `s` above an element `u` of `s` whose part
`min (f u) (max 0 (τ - ∑ b ∈ s with u < b, f b))` is nonzero gets all of its mass `f v`. -/
theorem min_max_sub_sum_filter_lt_eq_of_lt {s : Finset α} {f : α → K} (hf : ∀ a ∈ s, 0 ≤ f a)
    {τ : K} {u v : α} (hu : u ∈ s) (hv : v ∈ s) (huv : u < v)
    (h : min (f u) (max 0 (τ - ∑ b ∈ s with u < b, f b)) ≠ 0) :
    min (f v) (max 0 (τ - ∑ b ∈ s with v < b, f b)) = f v := by
  classical
  -- The part at `u` is nonzero only if `τ` exceeds the mass strictly above `u`.
  have hu' : 0 < τ - ∑ b ∈ s with u < b, f b := by
    by_contra! h'
    exact h (by rw [max_eq_left h', min_eq_right (hf u hu)])
  -- The mass strictly above `u` contains `f v` and the mass strictly above `v`.
  have hsub : f v + ∑ b ∈ s with v < b, f b ≤ ∑ b ∈ s with u < b, f b := by
    rw [← sum_insert (by simp : v ∉ {b ∈ s | v < b})]
    refine sum_le_sum_of_subset_of_nonneg (fun b hb => ?_) fun b hb _ => hf b (mem_filter.mp hb).1
    rcases mem_insert.mp hb with rfl | hb
    exacts [mem_filter.mpr ⟨hv, huv⟩,
      mem_filter.mpr ⟨(mem_filter.mp hb).1, huv.trans (mem_filter.mp hb).2⟩]
  exact min_eq_left (by rw [max_eq_right (by linarith [hf v hv])]; linarith)

end GreedyFilling

end Finset
