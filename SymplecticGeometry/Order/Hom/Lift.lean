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
preimages. This file states the `≤` and `<` of that order (`Equiv.lift'_symm_le_iff`,
`Equiv.lift'_symm_lt_iff`), and packages `e` as an order isomorphism `α ≃o β` for it
(`Equiv.toOrderIsoLift`), with the lemmas giving its coercion to a function and its application,
the same two for its inverse, and its underlying bijection, and states that `e` and `e.symm` are
strictly monotone for that order (`Equiv.strictMono_lift'_symm`, `Equiv.strictMono_symm_lift'`), so
that users of the lifted order need not unfold `LinearOrder.lift'` themselves.

The order isomorphism is Mathlib's `RelIso.preimage` for `e.symm` and `≤`, inverted: the `≤` of
`LinearOrder.lift' e.symm _` is by definition the preimage of `≤` under `e.symm`. Mathlib's
`Equiv.linearOrder` pulls an order back along an equivalence in the other direction, and asks
for `DecidableEq`.
-/

public section

namespace Equiv

variable {α β : Type*} [LinearOrder α] (e : α ≃ β)

/-- In the linear order that `e : α ≃ β` carries to `β`, `x ≤ y` holds exactly when
`e.symm x ≤ e.symm y`. -/
@[simp]
theorem lift'_symm_le_iff {x y : β} :
    @LE.le β (LinearOrder.lift' e.symm e.symm.injective).toLE x y ↔ e.symm x ≤ e.symm y :=
  Iff.rfl

/-- In the linear order that `e : α ≃ β` carries to `β`, `x < y` holds exactly when
`e.symm x < e.symm y`. -/
@[simp]
theorem lift'_symm_lt_iff {x y : β} :
    @LT.lt β (LinearOrder.lift' e.symm e.symm.injective).toLT x y ↔ e.symm x < e.symm y :=
  Iff.rfl

/-- A bijection `e : α ≃ β` out of a linear order, as an order isomorphism onto `β` with the
linear order that `e` carries to it, `LinearOrder.lift'` along `e.symm`. It is not an instance
on `β`, which may carry other orders, so the order of `β` is given explicitly. -/
def toOrderIsoLift : @OrderIso α β _ (LinearOrder.lift' e.symm e.symm.injective).toLE :=
  (RelIso.preimage e.symm (· ≤ ·)).symm

/-- As a function, `Equiv.toOrderIsoLift` is `e`. -/
@[simp]
theorem coe_toOrderIsoLift : ⇑e.toOrderIsoLift = e :=
  (rfl)

/-- `Equiv.toOrderIsoLift` sends `a` to `e a`. -/
@[simp]
theorem toOrderIsoLift_apply (a : α) : e.toOrderIsoLift a = e a :=
  (rfl)

/-- As a function, the inverse of `Equiv.toOrderIsoLift` is `e.symm`. -/
@[simp]
theorem coe_toOrderIsoLift_symm :
    ⇑(@OrderIso.symm α β _ (LinearOrder.lift' e.symm e.symm.injective).toLE e.toOrderIsoLift) =
      e.symm :=
  (rfl)

/-- The inverse of `Equiv.toOrderIsoLift` sends `b` to `e.symm b`. -/
@[simp]
theorem toOrderIsoLift_symm_apply (b : β) :
    @OrderIso.symm α β _ (LinearOrder.lift' e.symm e.symm.injective).toLE e.toOrderIsoLift b =
      e.symm b :=
  (rfl)

/-- The bijection underlying `Equiv.toOrderIsoLift` is `e`. -/
@[simp]
theorem toOrderIsoLift_toEquiv : e.toOrderIsoLift.toEquiv = e :=
  (rfl)

/-- A bijection `e : α ≃ β` out of a linear order is strictly monotone for the linear order that
it carries to `β`. -/
theorem strictMono_lift'_symm :
    @StrictMono α β _ (LinearOrder.lift' e.symm e.symm.injective).toPreorder e := by
  simpa using
    @OrderIso.strictMono α β _ (LinearOrder.lift' e.symm e.symm.injective).toPreorder
      e.toOrderIsoLift

/-- The inverse of a bijection `e : α ≃ β` out of a linear order is strictly monotone for the
linear order that `e` carries to `β`. -/
theorem strictMono_symm_lift' :
    @StrictMono β α (LinearOrder.lift' e.symm e.symm.injective).toPreorder _ e.symm :=
  fun _ _ => (e.lift'_symm_lt_iff).1

end Equiv

end
