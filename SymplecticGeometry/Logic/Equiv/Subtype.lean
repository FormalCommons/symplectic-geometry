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

A predicate on the elements of a sigma type `Σ i, β i` cuts out, in each fiber `β i`, a subtype.
`Equiv.subtypeSigmaEquivSigmaSubtype` identifies the subtype of the sigma type with the sigma
type of these subtypes. It is the `Sigma` counterpart of Mathlib's `Equiv.subtypeSum` and of
`Equiv.subtypeProdEquivSigmaSubtype`.

## Main definitions

* `Equiv.subtypeNeNone`: the elements of `Option α` other than `none`, as the elements of `α`.
* `Equiv.subtypeNeSubtypeNeComm`: the elements other than `a` and `b`, nested in the two orders.
* `Equiv.subtypeSigmaEquivSigmaSubtype`: a subtype of a sigma type, as a sigma type of subtypes of
  its fibers.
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

/-- A subtype of a sigma type `Σ i, β i`, cut out by a predicate `q i b` on its elements, is the
sigma type of the subtypes `{b // q i b}` of the fibers. Its body is exposed, so that the image of
`x` has first component `x.val.1` and underlying fiber element `x.val.2` by definition. -/
@[expose]
def subtypeSigmaEquivSigmaSubtype {ι : Type*} {β : ι → Type*} (q : (i : ι) → β i → Prop) :
    {x : Σ i, β i // q x.1 x.2} ≃ Σ i, {b // q i b} where
  toFun x := ⟨x.val.1, x.val.2, x.property⟩
  invFun x := ⟨⟨x.1, x.2.val⟩, x.2.property⟩

/-- `Equiv.subtypeSigmaEquivSigmaSubtype` sends `⟨⟨i, b⟩, h⟩` to `⟨i, ⟨b, h⟩⟩`. -/
@[simp]
theorem subtypeSigmaEquivSigmaSubtype_apply {ι : Type*} {β : ι → Type*}
    (q : (i : ι) → β i → Prop) (x : {x : Σ i, β i // q x.1 x.2}) :
    subtypeSigmaEquivSigmaSubtype q x = ⟨x.val.1, x.val.2, x.property⟩ :=
  rfl

/-- The inverse of `Equiv.subtypeSigmaEquivSigmaSubtype` sends `⟨i, ⟨b, h⟩⟩` to `⟨⟨i, b⟩, h⟩`. -/
@[simp]
theorem subtypeSigmaEquivSigmaSubtype_symm_apply {ι : Type*} {β : ι → Type*}
    (q : (i : ι) → β i → Prop) (x : Σ i, {b // q i b}) :
    (subtypeSigmaEquivSigmaSubtype q).symm x = ⟨⟨x.1, x.2.val⟩, x.2.property⟩ :=
  rfl

end Equiv

end
