/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Fintype.BigOperators

/-!
# Sums split along the fibres of a map

A sum over a finite type `α`, with a map `q : α → X`, is the sum over the elements that are
alone in their fibre plus, for each point `x` whose fibre has at least two elements, the sum
over that fibre (`Fintype.sum_eq_sum_add_sum_sum_fiber`). This is how a quantity attached to
finitely many points is regrouped by their limits, where single points and points that collide
are treated apart. An element is not alone in its fibre exactly when that fibre has at least
two elements (`Nat.one_lt_card_fiber_iff`).
-/

public section

/-- **An element shares its fibre exactly when the fibre has at least two elements.** For a map
`q` on a finite type, the fibre of `q a` has at least two elements exactly when some element
other than `a` has the same image. -/
theorem Nat.one_lt_card_fiber_iff {α X : Type*} [Finite α] (q : α → X) (a : α) :
    1 < Nat.card {a' // q a' = q a} ↔ ¬∀ a', q a' = q a → a' = a := by
  rw [Finite.one_lt_card_iff_nontrivial, nontrivial_iff]
  refine ⟨fun ⟨⟨b, hb⟩, ⟨b', hb'⟩, hne⟩ h ↦ hne (Subtype.ext ((h b hb).trans (h b' hb').symm)),
    fun h ↦ ?_⟩
  push Not at h
  obtain ⟨a', ha', hne⟩ := h
  exact ⟨⟨a', ha'⟩, ⟨a, rfl⟩, fun h ↦ hne (congrArg Subtype.val h)⟩

namespace Fintype

/-- **A sum split along the fibres of a map.** For a map `q : α → X` on a finite type, the sum of
`g` over `α` is the sum over the elements alone in their fibre plus, for each `x` whose fibre has
at least two elements, the sum of `g` over the fibre of `x`. -/
theorem sum_eq_sum_add_sum_sum_fiber {α X M : Type*} [AddCommMonoid M] (q : α → X) (g : α → M)
    [Fintype α] [Fintype {a // ∀ a', q a' = q a → a' = a}]
    [Fintype {x // 1 < Nat.card {a // q a = x}}] [∀ x, Fintype {a // q a = x}] :
    ∑ a, g a = ∑ a : {a // ∀ a', q a' = q a → a' = a}, g a +
      ∑ x : {x // 1 < Nat.card {a // q a = x}}, ∑ a : {a // q a = x.val}, g a := by
  classical
  let e : (Σ x : {x // 1 < Nat.card {a // q a = x}}, {a // q a = x.val}) ≃
      {a // ¬∀ a', q a' = q a → a' = a} :=
    { toFun y := ⟨y.snd.val, by
        rw [← Nat.one_lt_card_fiber_iff, y.snd.property]
        exact y.fst.property⟩
      invFun a := ⟨⟨q a.val, (Nat.one_lt_card_fiber_iff q a.val).2 a.property⟩, ⟨a.val, rfl⟩⟩
      left_inv := by rintro ⟨⟨x, hx⟩, ⟨a, ha⟩⟩; obtain rfl : q a = x := ha; rfl
      right_inv _ := rfl }
  rw [← sum_subtype_add_sum_subtype (fun a ↦ ∀ a', q a' = q a → a' = a) g]
  congr 1
  · convert rfl
  · exact (sum_equiv e (fun y ↦ g y.snd.val) _ fun _ ↦ rfl).symm.trans
      (sum_sigma fun y : (Σ x : {x // 1 < Nat.card {a // q a = x}}, {a // q a = x.val}) ↦
        g y.snd.val)

end Fintype
