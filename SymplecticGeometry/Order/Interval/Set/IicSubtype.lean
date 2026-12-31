/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Order.Hom.Basic
public import Mathlib.Order.Interval.Set.Defs

/-!
# Lower intervals of a lower interval

For `a ≤ b` in a preorder, the lower interval `Iic ⟨a, h⟩` of the subtype `Iic b` has the same
elements as `Iic a`. `OrderIso.IicIic h : Iic (⟨a, h⟩ : Iic b) ≃o Iic a` is this identification;
it does not move elements (`OrderIso.coe_IicIic_apply`, `OrderIso.coe_coe_IicIic_symm_apply`).
-/

public section

open Set

namespace OrderIso

variable {α : Type*} [Preorder α] {a b : α}

/-- For `a ≤ b`, the lower interval of `⟨a, h⟩` in the subtype `Iic b` is order isomorphic to
`Iic a`, by forgetting that its elements lie in `Iic b`. -/
def IicIic (h : a ≤ b) : Iic (⟨a, h⟩ : Iic b) ≃o Iic a where
  toFun x := ⟨x.val.val, x.property⟩
  invFun x := ⟨⟨x.val, le_trans x.property h⟩, x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

/-- `OrderIso.IicIic` does not move elements. -/
@[simp]
theorem coe_IicIic_apply (h : a ≤ b) (x : Iic (⟨a, h⟩ : Iic b)) :
    (IicIic h x : α) = x.val.val :=
  (rfl)

/-- The inverse of `OrderIso.IicIic` does not move elements. -/
@[simp]
theorem coe_coe_IicIic_symm_apply (h : a ≤ b) (x : Iic a) :
    (((IicIic h).symm x : Iic b) : α) = x.val :=
  (rfl)

end OrderIso

end
