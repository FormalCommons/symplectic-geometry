/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Topology.Homotopy.LocallyContractible
import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Local contractibility along open embeddings and homeomorphisms

Mathlib's `LocallyContractibleSpace X` is the classical notion: every neighbourhood `U` of a point
contains a smaller neighbourhood `V` whose inclusion into `U` is null-homotopic. This file shows
that it pulls back along open embeddings (`Topology.IsOpenEmbedding.locallyContractibleSpace`), so
that it holds on one side of a homeomorphism if and only if it holds on the other
(`Homeomorph.locallyContractibleSpace_iff`).

The proof follows the one of Mathlib's `Topology.IsOpenEmbedding.stronglyLocallyContractibleSpace`
for the strong notion: a neighbourhood of `y` is carried by the open embedding `e` to a
neighbourhood of `e y`, and the null-homotopy found there is carried back along the inverse of `e`
on its range.
-/

public section

open Set Topology

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Open embeddings pull back local contractibility: if `X` is locally contractible and
`e : Y → X` is an open embedding, then `Y` is locally contractible. -/
theorem Topology.IsOpenEmbedding.locallyContractibleSpace {e : Y → X} (he : IsOpenEmbedding e)
    (hX : LocallyContractibleSpace X) : LocallyContractibleSpace Y := by
  intro y U hU
  obtain ⟨V, hVU, hV, hnull⟩ := hX (e y) (e '' U) (he.isOpenMap.image_mem_nhds hU)
  have hsub : e ⁻¹' V ⊆ U := fun z hz ↦ by
    obtain ⟨w, hw, hwz⟩ := hVU hz
    rwa [← he.injective hwz]
  have hpre : e ⁻¹' (e '' U) ⊆ U := (he.injective.preimage_image U).subset
  -- the inverse of `e` on `e '' U`, followed by the inclusion of `e ⁻¹' (e '' U)` into `U`
  let g : C(e '' U, U) := (ContinuousMap.inclusion hpre).comp
    (he.isEmbedding.homeomorphOfSubsetRange (image_subset_range e U)).symm.toContinuousMap
  let h : C(e ⁻¹' V, V) := ⟨fun z ↦ ⟨e z, z.property⟩, by fun_prop⟩
  refine ⟨e ⁻¹' V, hsub, he.continuous.continuousAt.preimage_mem_nhds hV, ?_⟩
  convert (hnull.comp_right g).comp_left h
  ext z
  apply he.injective
  simp [g, h, ← he.isEmbedding.homeomorphOfSubsetRange_apply_coe (image_subset_range e U)]

/-- Local contractibility is invariant under homeomorphisms. -/
theorem Homeomorph.locallyContractibleSpace_iff (e : X ≃ₜ Y) :
    LocallyContractibleSpace X ↔ LocallyContractibleSpace Y :=
  ⟨e.symm.isOpenEmbedding.locallyContractibleSpace, e.isOpenEmbedding.locallyContractibleSpace⟩

end
