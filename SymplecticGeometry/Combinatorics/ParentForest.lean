/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Data.Set.Finite.Basic
public import TauCeti.Combinatorics.DepthFirstForest.Basic
import TauCeti.Order.WellFounded.Basic

/-!
# Roots of a finite forest given by a parent map

A map `parent : V → Option V` describes a forest on `V`: `parent v = some u` says that `u` is the
parent of `v`, and `parent v = none` that `v` is a root. Tau Ceti's `TauCeti.IsAncestor parent`
is the reflexive transitive closure of the relation "is the parent of".

On a finite type, if the relation "`i` is a child of `j`" is well founded, that is if there are
no cycles of parents, then every vertex has a root among its ancestors.

The proof applies Tau Ceti's `WellFounded.exists_mem_forall_not_rel` to the finite set of
ancestors of the vertex.

## Main results

* `TauCeti.exists_isAncestor_parent_eq_none`: on a finite type, under a well-founded child
  relation, every vertex has an ancestor without a parent.
-/

public section

namespace TauCeti

variable {V : Type*}

/-- On a finite type, if the relation "`i` is a child of `j`" given by `parent` is well founded,
then every vertex `v` has an ancestor `r` without a parent. -/
theorem exists_isAncestor_parent_eq_none [Finite V] {parent : V → Option V}
    (h : WellFounded fun i j ↦ parent i = some j) (v : V) :
    ∃ r, parent r = none ∧ IsAncestor parent r v := by
  obtain ⟨r, hr, hmin⟩ := h.exists_mem_forall_not_rel (s := {j | IsAncestor parent j v})
    (Set.toFinite _) ⟨v, .rfl⟩
  refine ⟨r, ?_, hr⟩
  cases hp : parent r with
  | none => rfl
  | some j => exact absurd hp (hmin j (IsAncestor.head hp hr))

end TauCeti

end
