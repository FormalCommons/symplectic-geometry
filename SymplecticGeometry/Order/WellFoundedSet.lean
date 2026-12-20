/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Order.WellFoundedSet

/-!
# Strict orders with finitely many predecessors

A strict order in which every element has finitely many predecessors is well-founded
(`WellFounded.of_finite_setOf_rel`). Mathlib has the case of a finite type
(`Finite.wellFounded_of_trans_of_irrefl`) and, for a preorder, the instance from
`LocallyFiniteOrderBot`; this is the form for a relation that is not the order of a preorder.
The proof combines `Set.WellFoundedOn.acc_iff_wellFoundedOn` with `Set.Finite.wellFoundedOn`.
-/

public section

/-- A strict order in which every element has finitely many predecessors is well-founded. -/
theorem WellFounded.of_finite_setOf_rel {α : Type*} {r : α → α → Prop} [IsStrictOrder α r]
    (h : ∀ a, {b | r b a}.Finite) : WellFounded r := by
  refine ⟨fun a ↦ (Set.WellFoundedOn.acc_iff_wellFoundedOn.out 1 3).2 ?_⟩
  rw [Relation.transGen_eq_self]
  exact (h a).wellFoundedOn

end
