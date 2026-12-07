/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Data.Fintype.Lattice
public import Mathlib.Order.Max

/-!
# A common lower bound for finitely many strict upper neighbours

In a linear order without a top element, if each of finitely many values `f i` is strictly
above `a`, then some `b` strictly above `a` is at most every `f i`
(`Finite.exists_gt_forall_le`). Over `ℝ` with `a = 0`, this gives finitely many positive
radii a common positive lower bound. When the index type is empty, `b` is any element above
`a`, which is why the order has no top element.
-/

public section

/-- In a linear order with no maximal element, finitely many values `f i`, each strictly above
`a`, have a common lower bound `b` that is strictly above `a`. -/
theorem Finite.exists_gt_forall_le {ι α : Type*} [Finite ι] [LinearOrder α] [NoMaxOrder α]
    {a : α} {f : ι → α} (h : ∀ i, a < f i) : ∃ b, a < b ∧ ∀ i, b ≤ f i := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · obtain ⟨b, hb⟩ := exists_gt a
    exact ⟨b, hb, isEmptyElim⟩
  · obtain ⟨i₀, hi₀⟩ := Finite.exists_min f
    exact ⟨f i₀, h i₀, hi₀⟩

end
