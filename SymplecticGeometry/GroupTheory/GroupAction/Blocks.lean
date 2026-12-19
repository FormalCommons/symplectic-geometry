/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.GroupTheory.GroupAction.Blocks

/-!
# Invariant blocks of group actions

Two facts about Mathlib's invariant blocks `MulAction.IsInvariantBlock G B`, the sets `B` with
`g • B ⊆ B` for every `g`: each `g` maps `B` into itself
(`MulAction.IsInvariantBlock.mapsTo_smul`), and for an action of a group the complement of an
invariant block is an invariant block (`MulAction.IsInvariantBlock.compl`).
-/

public section

namespace MulAction

variable {G X : Type*} {B : Set X}

/-- Each element of `G` maps an invariant block into itself. -/
@[to_additive /-- Each element of `G` maps an invariant block into itself. -/]
lemma IsInvariantBlock.mapsTo_smul [SMul G X] (hB : IsInvariantBlock G B) (g : G) :
    Set.MapsTo (g • ·) B B :=
  fun _ hx ↦ hB g (Set.smul_mem_smul_set hx)

/-- For an action of a group, the complement of an invariant block is an invariant block. -/
@[to_additive
/-- For an action of an additive group, the complement of an invariant block is an invariant
block. -/]
lemma IsInvariantBlock.compl [Group G] [MulAction G X] (hB : IsInvariantBlock G B) :
    IsInvariantBlock G Bᶜ := fun g ↦ by
  rw [Set.smul_set_compl, hB.isFixedBlock g]

end MulAction

end
