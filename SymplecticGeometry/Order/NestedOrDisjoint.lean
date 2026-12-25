/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Data.Finset.Card
public import TauCeti.Order.NestedOrDisjoint

/-!
# Nested or disjoint finite sets

Two facts about Tau Ceti's relation `TauCeti.NestedOrDisjoint` on finite sets, which complement
`TauCeti/Order/NestedOrDisjoint.lean`.

## Main results

* `Finset.nestedOrDisjoint_singleton_left`: a singleton is nested with, or disjoint from, every
  finite set.
* `TauCeti.NestedOrDisjoint.subset_of_card_le`: of two nested or disjoint finite sets that meet,
  the one of smaller cardinality lies in the other.
-/

public section

open TauCeti
open scoped Finset

/-- A singleton is nested with, or disjoint from, every finite set. -/
theorem Finset.nestedOrDisjoint_singleton_left {α : Type*} (a : α) (X : Finset α) :
    NestedOrDisjoint ({a} : Finset α) X := by
  by_cases h : a ∈ X
  · exact .of_le (Finset.singleton_subset_iff.2 h)
  · exact .of_disjoint (Finset.disjoint_singleton_left.2 h)

/-- Of two nested or disjoint finite sets `M` and `U` that both contain a nonempty set, the one
of smaller cardinality is contained in the other. -/
theorem TauCeti.NestedOrDisjoint.subset_of_card_le {α : Type*} {X M U : Finset α}
    (h : NestedOrDisjoint M U) (hX : X.Nonempty) (hXM : X ⊆ M) (hXU : X ⊆ U)
    (hcard : #M ≤ #U) : M ⊆ U := by
  rcases nestedOrDisjoint_def.1 h with h | h | h
  · exact h
  · exact (Finset.eq_of_subset_of_card_le h hcard).ge
  · obtain ⟨x, hx⟩ := hX
    exact absurd (hXU hx) (Finset.disjoint_left.1 h (hXM hx))

end
