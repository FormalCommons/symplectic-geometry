/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Order.WellFoundedSet

/-!
# Well-foundedness from finiteness

A strict order in which every element has finitely many predecessors is well-founded
(`WellFounded.of_finite_setOf_rel`). Mathlib has the case of a finite type
(`Finite.wellFounded_of_trans_of_irrefl`) and, for a preorder, the instance from
`LocallyFiniteOrderBot`; this is the form for a relation that is not the order of a preorder.
The proof combines `Set.WellFoundedOn.acc_iff_wellFoundedOn` with `Set.Finite.wellFoundedOn`.

On a finite type, a relation is well-founded exactly when it has no cycles, so the converse of a
well-founded relation is well-founded too (`WellFounded.swap_of_finite`): the transitive closure
of the converse is a strict order, to which `Finite.wellFounded_of_trans_of_irrefl` applies.
-/

public section

/-- A strict order in which every element has finitely many predecessors is well-founded. -/
theorem WellFounded.of_finite_setOf_rel {α : Type*} {r : α → α → Prop} [IsStrictOrder α r]
    (h : ∀ a, {b | r b a}.Finite) : WellFounded r := by
  refine ⟨fun a ↦ (Set.WellFoundedOn.acc_iff_wellFoundedOn.out 1 3).2 ?_⟩
  rw [Relation.transGen_eq_self]
  exact (h a).wellFoundedOn

/-- On a finite type, the converse of a well-founded relation is well-founded. -/
theorem WellFounded.swap_of_finite {α : Type*} [Finite α] {r : α → α → Prop}
    (h : WellFounded r) : WellFounded (Function.swap r) := by
  have : IsTrans α (Relation.TransGen (Function.swap r)) := ⟨fun _ _ _ ↦ .trans⟩
  have : Std.Irrefl (Relation.TransGen (Function.swap r)) :=
    ⟨fun a ha ↦ h.transGen.irrefl.irrefl a (Relation.transGen_swap.1 ha)⟩
  exact (Finite.wellFounded_of_trans_of_irrefl (Relation.TransGen (Function.swap r))).mono
    fun _ _ h ↦ .single h

end
