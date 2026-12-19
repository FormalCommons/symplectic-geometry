/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Order.Interval.Basic

/-!
# Nonempty intervals of a product

A nonempty interval `[(a, b), (a', b')]` of a product of preorders `α × β` is the same as a pair
of nonempty intervals `[a, a']` of `α` and `[b, b']` of `β`, and inclusion of intervals of the
product is inclusion in both factors. This file records this as an order isomorphism, and that
the pushforward `NonemptyInterval.map` of a monotone map is monotone.

## Main definitions

* `NonemptyInterval.prodEquiv`: the order isomorphism
  `NonemptyInterval (α × β) ≃o NonemptyInterval α × NonemptyInterval β`.

## Main results

* `NonemptyInterval.monotone_map`: the pushforward of intervals along a monotone map is monotone
  for inclusion.
* `NonemptyInterval.prodEquiv_map_prodAssoc`: `NonemptyInterval.prodEquiv` is compatible with
  `OrderIso.prodAssoc`.
-/

public section

variable {α β γ : Type*}

namespace NonemptyInterval

section Preorder

variable [Preorder α] [Preorder β] [Preorder γ]

/-- The pushforward of nonempty intervals along a monotone map preserves inclusion. -/
theorem monotone_map (f : α →o β) : Monotone (map f) := fun _ _ h ↦
  le_def.2 ⟨f.mono (le_def.1 h).1, f.mono (le_def.1 h).2⟩

/-- A nonempty interval of a product `α × β` is a pair of nonempty intervals of `α` and `β`: the
interval `[(a, b), (a', b')]` corresponds to `([a, a'], [b, b'])`. Inclusion of intervals of the
product is inclusion in each factor, so this is an order isomorphism. -/
def prodEquiv : NonemptyInterval (α × β) ≃o NonemptyInterval α × NonemptyInterval β where
  toFun I := (I.map OrderHom.fst, I.map OrderHom.snd)
  invFun p := ⟨((p.1.fst, p.2.fst), (p.1.snd, p.2.snd)), ⟨p.1.fst_le_snd, p.2.fst_le_snd⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' {I J} := by
    simp only [le_def, Prod.le_def]
    tauto

@[simp]
theorem prodEquiv_apply_fst (I : NonemptyInterval (α × β)) :
    (prodEquiv I).1 = I.map OrderHom.fst :=
  (rfl)

@[simp]
theorem prodEquiv_apply_snd (I : NonemptyInterval (α × β)) :
    (prodEquiv I).2 = I.map OrderHom.snd :=
  (rfl)

@[simp]
theorem fst_prodEquiv_symm_apply (p : NonemptyInterval α × NonemptyInterval β) :
    (prodEquiv.symm p).fst = (p.1.fst, p.2.fst) :=
  (rfl)

@[simp]
theorem snd_prodEquiv_symm_apply (p : NonemptyInterval α × NonemptyInterval β) :
    (prodEquiv.symm p).snd = (p.1.snd, p.2.snd) :=
  (rfl)

@[simp]
theorem prodEquiv_pure (x : α × β) : prodEquiv (pure x) = (pure x.1, pure x.2) :=
  (rfl)

@[simp]
theorem prodEquiv_symm_pure (a : α) (b : β) : prodEquiv.symm (pure a, pure b) = pure (a, b) :=
  (rfl)

/-- `NonemptyInterval.prodEquiv` is compatible with the associativity of products: splitting an
interval of `(α × β) × γ` reindexed along `OrderIso.prodAssoc` gives the same three intervals as
splitting it twice. -/
theorem prodEquiv_map_prodAssoc (I : NonemptyInterval ((α × β) × γ)) :
    prodEquiv (I.map (OrderIso.prodAssoc α β γ).toOrderHom) =
      ((prodEquiv (prodEquiv I).1).1,
        prodEquiv.symm ((prodEquiv (prodEquiv I).1).2, (prodEquiv I).2)) :=
  (rfl)

end Preorder

end NonemptyInterval
