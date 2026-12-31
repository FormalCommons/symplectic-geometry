/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Logic.Equiv.Defs
public import Mathlib.Order.Cover
import Mathlib.Logic.Equiv.Basic

/-!
# The covers of a point of a product of partial orders

In a product `α × β` of partial orders, an element covers `p` exactly when it moves one coordinate
of `p` to a cover of it and keeps the other (`Prod.covBy_iff`). This file packages that as an
equivalence between the type of covers of `p` and the sum of the types of covers of `p.1` and of
`p.2`. In a bare preorder it fails, since a cover may move a coordinate to an equivalent but
different element.

## Main definitions and results

* `Prod.sumCovByEquiv`: the covers of `p.1` and of `p.2`, as a sum type, are equivalent to the
  covers of `p`, by `a ↦ (a, p.2)` and `b ↦ (p.1, b)`.
-/

public section

namespace Prod

variable {α β : Type*} [PartialOrder α] [PartialOrder β]

/-- The covers of a point `p` of a product of partial orders are the pairs `(a, p.2)` with
`p.1 ⋖ a` and the pairs `(p.1, b)` with `p.2 ⋖ b`, and these are all different: an equivalence
between the sum of the types of covers of `p.1` and of `p.2` and the type of covers of `p`. -/
noncomputable def sumCovByEquiv (p : α × β) :
    {a // p.1 ⋖ a} ⊕ {b // p.2 ⋖ b} ≃ {u // p ⋖ u} :=
  Equiv.ofBijective
    (Sum.elim (fun a ↦ ⟨(a.val, p.2), mk_covBy_mk_iff_left.2 a.prop⟩)
      fun b ↦ ⟨(p.1, b.val), mk_covBy_mk_iff_right.2 b.prop⟩) <| by
    refine ⟨?_, fun u ↦ ?_⟩
    · rintro (a | b) (a' | b') h <;>
        simp only [Sum.elim_inl, Sum.elim_inr, Subtype.mk.injEq, Prod.mk.injEq] at h
      · exact congrArg _ (Subtype.ext h.1)
      · exact (a.prop.ne h.1.symm).elim
      · exact (b.prop.ne h.2.symm).elim
      · exact congrArg _ (Subtype.ext h.2)
    · rcases covBy_iff.1 u.prop with ⟨h, h'⟩ | ⟨h, h'⟩
      · exact ⟨.inl ⟨u.val.1, h⟩, Subtype.ext (Prod.ext rfl h')⟩
      · exact ⟨.inr ⟨u.val.2, h⟩, Subtype.ext (Prod.ext h' rfl)⟩

@[simp]
theorem coe_sumCovByEquiv_inl (p : α × β) (a : {a // p.1 ⋖ a}) :
    (sumCovByEquiv p (.inl a) : α × β) = (a.val, p.2) :=
  (rfl)

@[simp]
theorem coe_sumCovByEquiv_inr (p : α × β) (b : {b // p.2 ⋖ b}) :
    (sumCovByEquiv p (.inr b) : α × β) = (p.1, b.val) :=
  (rfl)

end Prod

end
