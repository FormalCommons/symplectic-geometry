/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Order.Hom.Set

/-!
# Restricting an order isomorphism of preorders to the elements below a point

An order isomorphism `e : α ≃o β` maps the elements below `x` onto the elements below `e x`, so
it restricts to an order isomorphism `OrderIso.restrictIic e x : Set.Iic x ≃o Set.Iic (e x)`.
Mathlib's `OrderIso.Iic` is this restriction for lattices; here `α` and `β` are only preorders.
The restriction is Tau Ceti's `OrderIso.subtypeEquiv` for the predicates `· ≤ x` and `· ≤ e x`.
The file gives the evaluation rules of the restriction and of its inverse
(`OrderIso.restrictIic_apply_coe`, `OrderIso.restrictIic_symm_apply_coe`).

## Main definitions

* `OrderIso.restrictIic`: the restriction of an order isomorphism of preorders to the elements
  below a point and those below its image.
-/

public section

namespace OrderIso

variable {α β : Type*} [Preorder α] [Preorder β]

/-- An order isomorphism `e : α ≃o β` of preorders restricts to an order isomorphism from the
elements below `x` to the elements below `e x`. For lattices this is Mathlib's `OrderIso.Iic`. -/
def restrictIic (e : α ≃o β) (x : α) : Set.Iic x ≃o Set.Iic (e x) :=
  e.subtypeEquiv fun _ ↦ e.le_iff_le.symm

/-- The restriction of `e` to the elements below `x` applies `e` to the underlying element. -/
@[simp]
theorem restrictIic_apply_coe (e : α ≃o β) (x : α) (y : Set.Iic x) :
    (e.restrictIic x y : β) = e y :=
  subtypeEquiv_apply_coe _ _ y

/-- The inverse of the restriction of `e` to the elements below `x` applies `e.symm` to the
underlying element. -/
@[simp]
theorem restrictIic_symm_apply_coe (e : α ≃o β) (x : α) (y : Set.Iic (e x)) :
    ((e.restrictIic x).symm y : α) = e.symm y :=
  subtypeEquiv_symm_apply_coe _ _ y

end OrderIso

end
