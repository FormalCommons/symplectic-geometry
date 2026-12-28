/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Data.Fintype.BigOperators
import SymplecticGeometry.Logic.Equiv.Basic
import SymplecticGeometry.SetTheory.Cardinal.NatCard

/-!
# Products split along the fibres of a map

A product over a finite type `α`, with a map `q : α → X`, is the product over the elements that
are alone in their fibre times, for each point `x` whose fibre has at least two elements, the
product over that fibre (`Fintype.prod_eq_prod_mul_prod_prod_fiber`, and its additive form
`Fintype.sum_eq_sum_add_sum_sum_fiber`). This is how a quantity attached to finitely many points
is regrouped by their limits, where single points and points that collide are treated apart.
-/

public section

namespace Fintype

/-- **A product split along the fibres of a map.** For a map `q : α → X` on a finite type, the
product of `g` over `α` is the product over the elements alone in their fibre times, for each `x`
whose fibre has at least two elements, the product of `g` over the fibre of `x`. -/
@[to_additive /-- **A sum split along the fibres of a map.** For a map `q : α → X` on a finite
type, the sum of `g` over `α` is the sum over the elements alone in their fibre plus, for each `x`
whose fibre has at least two elements, the sum of `g` over the fibre of `x`. -/]
theorem prod_eq_prod_mul_prod_prod_fiber {α X M : Type*} [CommMonoid M] (q : α → X) (g : α → M)
    [Fintype α] [Fintype {a // ∀ a', q a' = q a → a' = a}]
    [Fintype {x // 1 < Nat.card {a // q a = x}}] [∀ x, Fintype {a // q a = x}] :
    ∏ a, g a = (∏ a : {a // ∀ a', q a' = q a → a' = a}, g a) *
      ∏ x : {x // 1 < Nat.card {a // q a = x}}, ∏ a : {a // q a = x.val}, g a := by
  classical
  rw [← prod_subtype_mul_prod_subtype (fun a ↦ ∀ a', q a' = q a → a' = a) g]
  congr 1
  · convert rfl
  · exact (prod_equiv (Equiv.sigmaSubtypeFiberEquivSubtype q
      fun a ↦ (Nat.one_lt_card_fiber_iff q a).symm) (fun y ↦ g y.snd.val) _
      fun _ ↦ by rw [Equiv.coe_sigmaSubtypeFiberEquivSubtype_apply]).symm.trans
      (prod_sigma fun y : (Σ x : {x // 1 < Nat.card {a // q a = x}}, {a // q a = x.val}) ↦
        g y.snd.val)

end Fintype
