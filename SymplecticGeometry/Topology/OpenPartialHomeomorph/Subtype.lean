/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Topology.OpenPartialHomeomorph.Continuity

/-!
# Open partial homeomorphisms of a subspace

A partial homeomorphism `e` from a subspace `A` of `M` to `F` makes every map `g : M → F` that
agrees with it on its source open within `A` at the points of that source: `g` sends each
neighbourhood within `A` of such a point onto a neighbourhood of its image
(`OpenPartialHomeomorph.image_mem_nhds_of_mem_nhdsWithin_of_eq`). This is Mathlib's
`OpenPartialHomeomorph.image_mem_nhds`, read through the inclusion of `A`.
-/

public section

open scoped Topology

namespace OpenPartialHomeomorph

variable {M F : Type*} [TopologicalSpace M] [TopologicalSpace F]

/-- **A local homeomorphism of a subspace is open within it.** Let `e` be a partial homeomorphism
from a subspace `A` of `M` to `F` that agrees on its source with a map `g : M → F`. If `z ∈ A` is
in the source of `e`, then `g` sends every neighbourhood of `z` within `A` onto a neighbourhood
of `g z`. -/
theorem image_mem_nhds_of_mem_nhdsWithin_of_eq {A : Set M} {z : M} (hzA : z ∈ A)
    (e : OpenPartialHomeomorph A F) {g : M → F} (hze : ⟨z, hzA⟩ ∈ e.source)
    (he : ∀ w ∈ e.source, e w = g w) {V : Set M} (hV : V ∈ 𝓝[A] z) : g '' V ∈ 𝓝 (g z) := by
  have hV' : Subtype.val ⁻¹' V ∩ e.source ∈ 𝓝 (⟨z, hzA⟩ : A) :=
    Filter.inter_mem (preimage_coe_mem_nhds_subtype.2 hV) (e.open_source.mem_nhds hze)
  have himg := e.image_mem_nhds hze hV'
  rw [he _ hze] at himg
  refine Filter.mem_of_superset himg ?_
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨x, hx.1, (he x hx.2).symm⟩

end OpenPartialHomeomorph

end
