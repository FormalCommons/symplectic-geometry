/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# A bound on a finite sum of products in a seminormed ring

If `‖f i‖ ≤ a` and `‖g i‖ ≤ b` for all `i` in a finite type `ι`, then
`‖∑ i, f i * g i‖ ≤ card ι * (a * b)` (`norm_sum_mul_le_card_mul`), by the triangle inequality
`norm_sum_le` and the submultiplicativity of the norm.
-/

public section

/-- If `‖f i‖ ≤ a` and `‖g i‖ ≤ b` for all `i`, then `‖∑ i, f i * g i‖ ≤ card ι * (a * b)`. -/
theorem norm_sum_mul_le_card_mul {ι R : Type*} [Fintype ι] [SeminormedRing R] {f g : ι → R}
    {a b : ℝ} (ha : 0 ≤ a) (hf : ∀ i, ‖f i‖ ≤ a) (hg : ∀ i, ‖g i‖ ≤ b) :
    ‖∑ i, f i * g i‖ ≤ Fintype.card ι * (a * b) := by
  calc ‖∑ i, f i * g i‖ ≤ ∑ i, ‖f i * g i‖ := norm_sum_le _ _
    _ ≤ ∑ _i : ι, a * b := Finset.sum_le_sum fun i _ ↦
        (norm_mul_le _ _).trans (mul_le_mul (hf i) (hg i) (norm_nonneg _) ha)
    _ = _ := by simp

end
