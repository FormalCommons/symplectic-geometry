/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Logic.Equiv.Defs

/-!
# Deleting elements from a type

The elements of `Option α` other than `none` are the elements of `α`: `Equiv.subtypeNeNone` is
this equivalence, which sends `⟨some a, _⟩` to `a`.

For two different elements `a` and `b` of `α`, the elements other than `a` and `b` form a subtype
of `{x // x ≠ a}` and a subtype of `{x // x ≠ b}`. `Equiv.subtypeNeSubtypeNeComm` is the
equivalence between the two. It is Tau Ceti's `Equiv.subtypeSubtypeComm` for the predicates
`· ≠ a` and `· ≠ b`, written out with an exposed body, so that the underlying element of `α` of
the image of `x` is `x.val.val` by definition: a family indexed by `α` then has the same value at
`x` and at its image without a cast.

## Main definitions

* `Equiv.subtypeNeNone`: the elements of `Option α` other than `none`, as the elements of `α`.
* `Equiv.subtypeNeSubtypeNeComm`: the elements other than `a` and `b`, nested in the two orders.
-/

public section

namespace Equiv

variable {α : Type*} {a b : α}

variable (α) in
/-- The elements of `Option α` other than `none` are the elements of `α`. -/
def subtypeNeNone : {o : Option α // o ≠ none} ≃ α where
  toFun o := o.val.get (Option.ne_none_iff_isSome.1 o.property)
  invFun a := ⟨some a, Option.some_ne_none a⟩
  left_inv := fun ⟨o, h⟩ ↦ by cases o <;> first | exact absurd rfl h | rfl
  right_inv _ := rfl

/-- `Equiv.subtypeNeNone` sends `⟨some a, _⟩` to `a`. -/
@[simp]
theorem subtypeNeNone_mk (a : α) (h : some a ≠ none) : subtypeNeNone α ⟨some a, h⟩ = a :=
  (rfl)

/-- The inverse of `Equiv.subtypeNeNone` sends `a` to `⟨some a, _⟩`. -/
@[simp]
theorem subtypeNeNone_symm_apply (a : α) :
    (subtypeNeNone α).symm a = ⟨some a, Option.some_ne_none a⟩ :=
  (rfl)

/-- **Deleting two different elements in either order.** The elements of `α` other than `a` and
`b`, as a subtype of `{x // x ≠ a}` and as a subtype of `{x // x ≠ b}`. This is
`Equiv.subtypeSubtypeComm` for these predicates, with a body that keeps the underlying element of
`α` by definition. -/
@[expose]
def subtypeNeSubtypeNeComm (h : a ≠ b) :
    {x : {x // x ≠ a} // x ≠ ⟨b, h.symm⟩} ≃ {x : {x // x ≠ b} // x ≠ ⟨a, h⟩} where
  toFun x := ⟨⟨x.val.val, fun h' ↦ x.property (Subtype.ext h')⟩,
    fun h' ↦ x.val.property (congrArg Subtype.val h')⟩
  invFun x := ⟨⟨x.val.val, fun h' ↦ x.property (Subtype.ext h')⟩,
    fun h' ↦ x.val.property (congrArg Subtype.val h')⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Deleting two elements in either order keeps the underlying element. -/
@[simp]
theorem coe_coe_subtypeNeSubtypeNeComm_apply (h : a ≠ b) (x) :
    ((subtypeNeSubtypeNeComm h x : {x // x ≠ b}) : α) = x.val.val :=
  rfl

/-- The inverse of deleting `a` and then `b` is deleting `b` and then `a`. -/
@[simp]
theorem symm_subtypeNeSubtypeNeComm (h : a ≠ b) :
    (subtypeNeSubtypeNeComm h).symm = subtypeNeSubtypeNeComm h.symm :=
  rfl

end Equiv

end
