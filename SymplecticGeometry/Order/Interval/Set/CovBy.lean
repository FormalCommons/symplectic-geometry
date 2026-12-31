/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Order.Interval.Set.OrdConnected
public import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Basic.Finite.Sum
import Mathlib.Logic.Equiv.Basic
import TauCeti.Order.Interval.Set.OrdConnected

/-!
# Covers in an order-connected set

In an order-connected subset `t` of a preorder, an element `u` covers `a` exactly when it does so in
the ambient order (Tau Ceti's `Set.OrdConnected.coe_covBy_coe`). So the covers of `a : t` in `t`
are the covers of `a` in the ambient order that lie in `t`.

## Main definitions and results

* `Set.OrdConnected.covByEquiv`: the covers of `a` in `t` are equivalent to the covers of `a` in
  the ambient order that lie in `t`.
* `Set.OrdConnected.finite_covBy`: if `a` has finitely many covers in the ambient order, it has
  finitely many in `t`.
* `Set.OrdConnected.card_covBy_eq_add`: the number of covers of `a` in the ambient order is the
  number of its covers in `t` plus the number of those that do not lie in `t`.
-/

public section

namespace Set.OrdConnected

variable {α : Type*} [Preorder α] {t : Set α} [t.OrdConnected] (a : t)

/-- The covers of `a` in an order-connected set `t` are the covers of `a` in the ambient order
that lie in `t`. The equivalence forgets that an element lies in `t`. -/
def covByEquiv : {u : t // a ⋖ u} ≃ {u : α // (a : α) ⋖ u ∧ u ∈ t} where
  toFun u := ⟨u.val, coe_covBy_coe.2 u.prop, u.val.prop⟩
  invFun u := ⟨⟨u.val, u.prop.2⟩, coe_covBy_coe.1 u.prop.1⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- `Set.OrdConnected.covByEquiv` does not move elements. -/
@[simp]
theorem coe_covByEquiv_apply (u : {u : t // a ⋖ u}) : (covByEquiv a u : α) = u.val.val :=
  (rfl)

/-- The inverse of `Set.OrdConnected.covByEquiv` does not move elements. -/
@[simp]
theorem coe_coe_covByEquiv_symm_apply (u : {u : α // (a : α) ⋖ u ∧ u ∈ t}) :
    (((covByEquiv a).symm u : t) : α) = u.val :=
  (rfl)

/-- The inverse of `Set.OrdConnected.covByEquiv` sends a cover of `a` in `t`, read in the ambient
order, back to itself. -/
@[simp]
theorem covByEquiv_symm_mk_coe (u : {u : t // a ⋖ u}) (h : (a : α) ⋖ u.val ∧ (u.val : α) ∈ t) :
    (covByEquiv a).symm ⟨u.val.val, h⟩ = u :=
  (covByEquiv a).symm_apply_eq.2 (Subtype.ext (coe_covByEquiv_apply a u).symm)

/-- If `a` has finitely many covers in the ambient order, it has finitely many in `t`. -/
theorem finite_covBy [Finite {u : α // (a : α) ⋖ u}] : Finite {u : t // a ⋖ u} :=
  have : Finite {u : α // (a : α) ⋖ u ∧ u ∈ t} :=
    Finite.of_equiv _ (Equiv.subtypeSubtypeEquivSubtypeInter _ (· ∈ t))
  Finite.of_equiv _ (covByEquiv a).symm

/-- The number of covers of `a` in the ambient order is the number of its covers in `t` plus the
number of those that do not lie in `t`. -/
theorem card_covBy_eq_add [Finite {u : α // (a : α) ⋖ u}] :
    Nat.card {u : α // (a : α) ⋖ u} =
      Nat.card {u : t // a ⋖ u} + Nat.card {u : α // (a : α) ⋖ u ∧ u ∉ t} := by
  classical
  rw [← Nat.card_congr (Equiv.sumCompl fun u : {u : α // (a : α) ⋖ u} ↦ u.val ∈ t),
    Nat.card_sum, Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter _ (· ∈ t)),
    Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter _ (· ∉ t)),
    ← Nat.card_congr (covByEquiv a)]

end Set.OrdConnected

end
