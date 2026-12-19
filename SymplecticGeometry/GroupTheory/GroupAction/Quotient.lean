/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Algebra.Group.Action.Pointwise.Set.Basic
public import Mathlib.GroupTheory.GroupAction.Defs

/-!
# Preimages of sets of orbits

For an action of a group `G` on `α`, the preimage under the quotient map `α → α ⧸ G` of any set
of orbits is invariant under `G` (`MulAction.smul_preimage_orbitRel_mk`).
-/

public section

open Pointwise

namespace MulAction

/-- The preimage under the quotient map `α → α ⧸ G` of a set of orbits is invariant under `G`. -/
@[to_additive /-- The preimage under the quotient map `α → α ⧸ G` of a set of orbits is invariant
under `G`. -/]
theorem smul_preimage_orbitRel_mk {G α : Type*} [Group G] [MulAction G α]
    (K : Set (orbitRel.Quotient G α)) (g : G) :
    g • (Quotient.mk (orbitRel G α) ⁻¹' K) = Quotient.mk (orbitRel G α) ⁻¹' K := by
  ext x
  rw [Set.mem_smul_set_iff_inv_smul_mem, Set.mem_preimage, Set.mem_preimage,
    orbitRel.Quotient.quotient_smul_eq]

end MulAction

end
