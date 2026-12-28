/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Logic.Equiv.Option
import Mathlib.Data.Set.Finite.Range

/-!
# Supplements on `Nat.card`

Supplements to `Mathlib/SetTheory/Cardinal/NatCard.lean`.

## Main results

* `Nat.card_subtype_ne_add_one`: removing one element from a finite type lowers its cardinality
  by one.
* `Nat.subsingleton_of_isUnit_card`: if the cardinality of an infinite type is a unit of a
  semiring, the semiring is trivial, since that cardinality is `0`. So a hypothesis
  `IsUnit (Nat.card G : R)` covers infinite `G` too, over the zero ring only.
* `Nat.one_lt_card_fiber_iff`: for a map on a finite type, the fibre through `a` has at least two
  elements exactly when some other element has the same image as `a`.
* `Nat.finite_one_lt_card_fiber`: a map on a finite type has finitely many points whose fibre has
  at least two elements.
* `Equiv.sigmaOneLtCardFiberEquiv`: for a map on a finite type, the elements of the fibres with at
  least two elements are the elements that are not alone in their fibre.
-/

public section

namespace Nat

/-- Removing one element `a` from a finite type lowers its cardinality by one. -/
theorem card_subtype_ne_add_one {α : Type*} [Finite α] (a : α) :
    Nat.card {x // x ≠ a} + 1 = Nat.card α := by
  classical
  exact Finite.card_option.symm.trans (Nat.card_congr (Equiv.optionSubtypeNe a))

/-- If `α` is infinite and `Nat.card α` is a unit of the semiring `R`, then `R` is the zero
ring: `Nat.card α = 0`, and `0` is a unit only in the zero ring. -/
theorem subsingleton_of_isUnit_card {α R : Type*} [Infinite α] [Semiring R]
    (h : IsUnit (Nat.card α : R)) : Subsingleton R := by
  rw [Nat.card_eq_zero_of_infinite, Nat.cast_zero, isUnit_zero_iff] at h
  exact subsingleton_of_zero_eq_one h

/-- **An element shares its fibre exactly when the fibre has at least two elements.** For a map
`q` on a finite type, the fibre of `q a` has at least two elements exactly when some element
other than `a` has the same image. -/
theorem one_lt_card_fiber_iff {α X : Type*} [Finite α] (q : α → X) (a : α) :
    1 < Nat.card {a' // q a' = q a} ↔ ¬∀ a', q a' = q a → a' = a := by
  rw [Finite.one_lt_card_iff_nontrivial, nontrivial_iff]
  refine ⟨fun ⟨⟨b, hb⟩, ⟨b', hb'⟩, hne⟩ h ↦ hne (Subtype.ext ((h b hb).trans (h b' hb').symm)),
    fun h ↦ ?_⟩
  push Not at h
  obtain ⟨a', ha', hne⟩ := h
  exact ⟨⟨a', ha'⟩, ⟨a, rfl⟩, fun h ↦ hne (congrArg Subtype.val h)⟩

/-- A map on a finite type has finitely many points whose fibre has at least two elements: they
lie in its range. -/
instance finite_one_lt_card_fiber {α X : Type*} [Finite α] (q : α → X) :
    Finite {x // 1 < Nat.card {a // q a = x}} :=
  Set.Finite.to_subtype (s := {x | 1 < Nat.card {a // q a = x}}) <| (Set.finite_range q).subset
    fun _ hx ↦ (Nat.card_pos_iff.1 (zero_lt_one.trans hx)).1.elim fun ⟨a, ha⟩ ↦ ⟨a, ha⟩

end Nat

namespace Equiv

variable {α X : Type*} [Finite α] (q : α → X)

/-- For a map `q` on a finite type, the pairs of a point `x` whose fibre has at least two elements
and an element of that fibre are equivalent to the elements that are not alone in their fibre, by
forgetting `x`. -/
@[expose] def sigmaOneLtCardFiberEquiv :
    (Σ x : {x // 1 < Nat.card {a // q a = x}}, {a // q a = x.val}) ≃
      {a // ¬∀ a', q a' = q a → a' = a} :=
  sigmaSubtypeFiberEquivSubtype q fun a ↦ (Nat.one_lt_card_fiber_iff q a).symm

/-- `Equiv.sigmaOneLtCardFiberEquiv` sends a pair to its element of the fibre. -/
@[simp]
theorem coe_sigmaOneLtCardFiberEquiv_apply
    (y : Σ x : {x // 1 < Nat.card {a // q a = x}}, {a // q a = x.val}) :
    (sigmaOneLtCardFiberEquiv q y : α) = y.snd :=
  rfl

/-- The inverse of `Equiv.sigmaOneLtCardFiberEquiv` sends an element `a` to the image `q a` and to
`a` in its fibre. -/
@[simp]
theorem sigmaOneLtCardFiberEquiv_symm_apply (a : {a // ¬∀ a', q a' = q a → a' = a}) :
    (sigmaOneLtCardFiberEquiv q).symm a =
      ⟨⟨q a, (Nat.one_lt_card_fiber_iff q a).2 a.property⟩, ⟨a, rfl⟩⟩ :=
  rfl

end Equiv

end
