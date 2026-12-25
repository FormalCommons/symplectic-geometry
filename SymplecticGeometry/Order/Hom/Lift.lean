/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Order.Hom.Basic

/-!
# An equivalence as an order isomorphism for the order it carries

Given a linear order on `α` and a bijection `e : α ≃ β`, the linear order that `e` carries to
`β` is `LinearOrder.lift' e.symm e.symm.injective`: two elements of `β` compare as their
preimages. This file packages `e` as an order isomorphism `α ≃o β` for that order
(`Equiv.toOrderIsoLift`), so that users of the lifted order need not unfold `LinearOrder.lift'`
themselves, with the lemmas giving its application and its underlying bijection.

Mathlib's `Equiv.linearOrder` pulls an order back along an equivalence in the other direction,
and asks for `DecidableEq`; `Equiv.toOrderIso` builds an order isomorphism from monotonicity of
both directions, and is used here.
-/

public section

namespace Equiv

variable {α β : Type*} [LinearOrder α] (e : α ≃ β)

/-- A bijection `e : α ≃ β` out of a linear order, as an order isomorphism onto `β` with the
linear order that `e` carries to it, `LinearOrder.lift'` along `e.symm`. It is not an instance
on `β`, which may carry other orders, so the order of `β` is given explicitly. -/
def toOrderIsoLift : @OrderIso α β _ (LinearOrder.lift' e.symm e.symm.injective).toLE :=
  letI := LinearOrder.lift' e.symm e.symm.injective
  -- In the lifted order, `x ≤ y` on `β` is `e.symm x ≤ e.symm y` by definition of
  -- `LinearOrder.lift'`, which has no lemma stating it.
  e.toOrderIso
    (fun a b h ↦ show e.symm (e a) ≤ e.symm (e b) by rwa [e.symm_apply_apply, e.symm_apply_apply])
    (fun _ _ h ↦ h)

/-- `Equiv.toOrderIsoLift` sends `a` to `e a`. -/
@[simp]
theorem toOrderIsoLift_apply (a : α) : e.toOrderIsoLift a = e a :=
  (rfl)

/-- The bijection underlying `Equiv.toOrderIsoLift` is `e`. -/
@[simp]
theorem toOrderIsoLift_toEquiv : e.toOrderIsoLift.toEquiv = e :=
  (rfl)

end Equiv

end
