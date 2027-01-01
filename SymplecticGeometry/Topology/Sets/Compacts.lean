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

It bundles the preimage of compact sets under a proper map, Mathlib's
`TopologicalSpace.Compacts.properPreimage`, as a monotone map
(`TopologicalSpace.Compacts.properPreimageOrderHom`).

It also records that the preimage of a compact set under a homeomorphism `e`, taken with
Mathlib's `TopologicalSpace.Compacts.properPreimage`, is its image under `e.symm`, taken with
`TopologicalSpace.Compacts.map` (`TopologicalSpace.Compacts.properPreimage_eq_map_symm`), and
gives the resulting isomorphism of the two functors on the opposite category of compact sets
(`TopologicalSpace.Compacts.properPreimageOpIsoMapSymm`), through which pushforward of
K-presheaves along `e` is pullback along `e.symm`.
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

section ProperPreimage

variable {α β : Type u} [TopologicalSpace α] [TopologicalSpace β] {f : α → β}

/-- The preimage `f⁻¹(K)` of compact sets `K` under a proper map `f`
(`TopologicalSpace.Compacts.properPreimage`), as a monotone map from the compact sets of the
target to those of the source. -/
@[expose]
def properPreimageOrderHom (hf : IsProperMap f) : Compacts β →o Compacts α :=
  ⟨properPreimage hf, properPreimage_mono hf⟩

@[simp]
theorem properPreimageOrderHom_apply (hf : IsProperMap f) (K : Compacts β) :
    properPreimageOrderHom hf K = properPreimage hf K :=
  (rfl)

end ProperPreimage

/-- The preimage `e⁻¹(K)` of a compact set `K` under a homeomorphism `e` is its image
`e.symm(K)`. -/
theorem properPreimage_eq_map_symm {α β : Type u} [TopologicalSpace α] [TopologicalSpace β]
    (e : α ≃ₜ β) (K : Compacts β) :
    properPreimage e.isProperMap K = K.map e.symm e.symm.continuous :=
  Compacts.ext <| by rw [coe_properPreimage, carrier_eq_coe, coe_map, e.image_symm]

open CategoryTheory Opposite in
/-- For a homeomorphism `e`, the functors on compact sets, in the opposite order, that take `K` to
its preimage `e⁻¹(K)` and to its image `e.symm(K)` are isomorphic, through the equalities
`properPreimage_eq_map_symm`. -/
def properPreimageOpIsoMapSymm {α β : Type u} [TopologicalSpace α] [TopologicalSpace β]
    (e : α ≃ₜ β) :
    (properPreimage_mono e.isProperMap).functor.op ≅
      (map_mono e.symm e.symm.continuous).functor.op :=
  NatIso.ofComponents (fun K ↦ eqToIso (congrArg op (properPreimage_eq_map_symm e K.unop)))
    fun _ ↦ Subsingleton.elim _ _

open CategoryTheory Opposite in
/-- The components of `properPreimageOpIsoMapSymm e` are the equalities
`properPreimage_eq_map_symm`. -/
@[simp]
theorem properPreimageOpIsoMapSymm_hom_app {α β : Type u} [TopologicalSpace α]
    [TopologicalSpace β] (e : α ≃ₜ β) (K : (Compacts β)ᵒᵖ) :
    (properPreimageOpIsoMapSymm e).hom.app K =
      eqToHom (congrArg op (properPreimage_eq_map_symm e K.unop)) :=
  (rfl)

open CategoryTheory Opposite in
/-- The components of the inverse of `properPreimageOpIsoMapSymm e` are the equalities
`properPreimage_eq_map_symm`, read from right to left. -/
@[simp]
theorem properPreimageOpIsoMapSymm_inv_app {α β : Type u} [TopologicalSpace α]
    [TopologicalSpace β] (e : α ≃ₜ β) (K : (Compacts β)ᵒᵖ) :
    (properPreimageOpIsoMapSymm e).inv.app K =
      eqToHom (congrArg op (properPreimage_eq_map_symm e K.unop)).symm :=
  (rfl)

end TopologicalSpace.Compacts

end
