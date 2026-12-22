/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Topology.Sets.Compacts

/-!
# Compact sets as sets

Tau Ceti's `TopologicalSpace.Compacts.coeOrderHom α` is the coercion of the compact subsets of `α`
to its subsets, as a monotone map. This file records its value on a singleton
(`TopologicalSpace.Compacts.coeOrderHom_singleton`), the set `{x}`, so that the compact set `{x}`
read through `coeOrderHom` can be rewritten to the set `{x}` in one step.
-/

public section

namespace TopologicalSpace.Compacts

variable {α : Type*} [TopologicalSpace α]

/-- The coercion `Compacts.coeOrderHom` sends the compact set `{x}` to the set `{x}`. -/
theorem coeOrderHom_singleton (x : α) : coeOrderHom α {x} = {x} := by
  rw [coeOrderHom_apply, coe_singleton]

end TopologicalSpace.Compacts

end
