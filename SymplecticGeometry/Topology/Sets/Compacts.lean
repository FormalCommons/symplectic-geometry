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

It also records that the preimage of a compact set under a homeomorphism `e`, taken with
Mathlib's `TopologicalSpace.Compacts.properPreimage`, is its image under `e.symm`, taken with
`TopologicalSpace.Compacts.map` (`TopologicalSpace.Compacts.properPreimage_eq_map_symm`).
-/

public section

universe u

namespace TopologicalSpace.Compacts

section Singleton

variable {α : Type*} [TopologicalSpace α]

/-- The coercion `Compacts.coeOrderHom` sends the compact set `{x}` to the set `{x}`. -/
theorem coeOrderHom_singleton (x : α) : coeOrderHom α {x} = {x} := by
  rw [coeOrderHom_apply, coe_singleton]

end Singleton

/-- The preimage `e⁻¹(K)` of a compact set `K` under a homeomorphism `e` is its image
`e.symm(K)`. -/
theorem properPreimage_eq_map_symm {α β : Type u} [TopologicalSpace α] [TopologicalSpace β]
    (e : α ≃ₜ β) (K : Compacts β) :
    properPreimage e.isProperMap K = K.map e.symm e.symm.continuous :=
  Compacts.ext <| by rw [coe_properPreimage, carrier_eq_coe, coe_map, e.image_symm]

end TopologicalSpace.Compacts

end
