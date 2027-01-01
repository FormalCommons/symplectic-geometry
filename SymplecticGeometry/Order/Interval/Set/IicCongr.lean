/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Order.Hom.Basic
public import Mathlib.Order.Interval.Set.Defs

/-!
# Lower intervals along an order isomorphism of preorders

An order isomorphism `e : α ≃o β` of preorders restricts to an order isomorphism
`OrderIso.IicCongr e a : Iic a ≃o Iic (e a)` of lower intervals, which acts as `e` on elements
(`OrderIso.coe_IicCongr_apply`, `OrderIso.coe_IicCongr_symm_apply`). Mathlib's `OrderIso.Iic` is
the same map for lattices; here only preorders are assumed.
-/

public section

open Set

namespace OrderIso

variable {α β : Type*} [Preorder α] [Preorder β]

/-- An order isomorphism `e : α ≃o β` of preorders restricts to an order isomorphism of the lower
intervals `Iic a ≃o Iic (e a)`. -/
def IicCongr (e : α ≃o β) (a : α) : Iic a ≃o Iic (e a) where
  toFun x := ⟨e x, e.le_iff_le.2 x.property⟩
  invFun y := ⟨e.symm y, e.symm_apply_le.2 y.property⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x)
  right_inv y := Subtype.ext (e.apply_symm_apply y)
  map_rel_iff' := e.le_iff_le

/-- `OrderIso.IicCongr e a` acts as `e`. -/
@[simp]
theorem coe_IicCongr_apply (e : α ≃o β) (a : α) (x : Iic a) : (IicCongr e a x : β) = e x :=
  (rfl)

/-- The inverse of `OrderIso.IicCongr e a` acts as `e.symm`. -/
@[simp]
theorem coe_IicCongr_symm_apply (e : α ≃o β) (a : α) (y : Iic (e a)) :
    ((IicCongr e a).symm y : α) = e.symm y :=
  (rfl)

end OrderIso

end
