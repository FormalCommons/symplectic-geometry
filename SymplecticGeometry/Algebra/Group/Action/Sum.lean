/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Algebra.Group.Action.Sum

/-!
# Cancellative actions on a sum

Mathlib's `Mathlib.Algebra.Group.Action.Sum` lets `M` act on `α ⊕ β` summandwise. This file shows
that the action is left cancellative, or cancellative (`IsCancelSMul`, which for a group acting
says that the action is free), when the actions on both summands are.

## Main results

* `Sum.instIsLeftCancelSMul`, `Sum.instIsCancelSMul`: the instances.
-/

public section

namespace Sum

variable {M α β : Type*} [SMul M α] [SMul M β]

/-- The action on a sum is left cancellative when the actions on both summands are. -/
@[to_additive /-- The action on a sum is left cancellative when the actions on both summands
are. -/]
instance instIsLeftCancelSMul [IsLeftCancelSMul M α] [IsLeftCancelSMul M β] :
    IsLeftCancelSMul M (α ⊕ β) where
  left_cancel' a b c h := by
    rcases b with b | b <;> rcases c with c | c <;>
      simp only [smul_inl, smul_inr, inl.injEq, inr.injEq, reduceCtorEq] at h ⊢ <;>
      exact IsLeftCancelSMul.left_cancel a b c h

/-- The action on a sum is cancellative when the actions on both summands are: for a group, it is
free when both actions are. -/
@[to_additive /-- The action on a sum is cancellative when the actions on both summands are. -/]
instance instIsCancelSMul [IsCancelSMul M α] [IsCancelSMul M β] : IsCancelSMul M (α ⊕ β) where
  right_cancel' a b c h := by
    rcases c with c | c <;> simp only [smul_inl, smul_inr, inl.injEq, inr.injEq] at h <;>
      exact IsCancelSMul.right_cancel a b c h

end Sum

end
