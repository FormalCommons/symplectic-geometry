/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Basic.Countable.Defs
public import Mathlib.Order.Interval.Set.Defs
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic.LinearCombination

/-!
# Injective choices in countably many open intervals

`Real.exists_injective_forall_mem_Ioo`: for countably many nonempty open intervals `(a i, b i)`
of the real line, there is a point `c i` in each of them, with `c` injective.

The points are taken in pairwise disjoint dense sets: the point of the `i`-th interval lies in
`ℚ + n • √2`, for `n` the number of `i` in an injection of the index type into `ℕ`. Two such sets
for different `n` are disjoint since `√2` is irrational (`irrational_sqrt_two`).
-/

public section

open Set Function

namespace Real

/-- For a countable family of nonempty open intervals `(a i, b i)` of `ℝ`, there is an injective
choice of a point `c i` in each interval. -/
theorem exists_injective_forall_mem_Ioo {ι : Type*} [Countable ι] {a b : ι → ℝ}
    (h : ∀ i, a i < b i) : ∃ c : ι → ℝ, Injective c ∧ ∀ i, c i ∈ Ioo (a i) (b i) := by
  obtain ⟨e, he⟩ := exists_injective_nat ι
  have hq (i : ι) : ∃ q : ℚ, (q : ℝ) + e i * √2 ∈ Ioo (a i) (b i) := by
    obtain ⟨q, hq₁, hq₂⟩ := exists_rat_btwn (sub_lt_sub_right (h i) (e i * √2))
    exact ⟨q, by constructor <;> linarith⟩
  choose q hq using hq
  refine ⟨fun i ↦ q i + e i * √2, fun i j hij ↦ ?_, hq⟩
  by_contra hne
  have hne' : (e i : ℝ) - e j ≠ 0 := sub_ne_zero.2 (Nat.cast_injective.ne (he.ne hne))
  refine irrational_sqrt_two.ne_rat ((q j - q i) / (e i - e j)) ?_
  push_cast
  rw [eq_div_iff hne']
  linear_combination hij

end Real

end
