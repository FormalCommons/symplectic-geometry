/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Topology.Maps.Strict.Basic

/-!
# A criterion for strict maps

A continuous map `f : X → Y` such that every subset of its range whose preimage is open is itself
open in `Y` is a strict map in the sense of Bourbaki
(`Topology.isStrictMap_of_isOpen_of_subset_range`): a subset `U` of the range, open for the
subspace topology after pulling back, is the trace of the set `U` itself, read in `Y`. This
generalizes Mathlib's `IsOpenMap.isStrictMap`, where every image of an open set is open.

It is how the homeomorphism axiom of the footprint maps onto the thickened space of no data is
shown, where the footprint map is not known to be open but the sets in its image are tested by
their preimages.
-/

public section

open Set

namespace Topology

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {f : X → Y}

/-- A continuous map `f` such that every subset `V` of its range with `f ⁻¹' V` open is open is a
strict map: its corestriction to its range is a quotient map. -/
theorem isStrictMap_of_isOpen_of_subset_range (hf : Continuous f)
    (H : ∀ V ⊆ range f, IsOpen (f ⁻¹' V) → IsOpen V) : IsStrictMap f := by
  rw [isStrictMap_iff_isQuotientMap_rangeFactorization]
  refine ⟨isCoinducing_iff.mpr fun U ↦
    ⟨fun hU ↦ ?_, fun hU ↦ hU.preimage hf.rangeFactorization⟩, rangeFactorization_surjective⟩
  rw [← Subtype.val_injective.preimage_image U]
  refine isOpen_induced (H _ (Subtype.coe_image_subset _ U) ?_)
  convert hU using 1
  ext c
  rw [mem_preimage, mem_preimage, ← subtypeVal_rangeFactorization f c]
  exact Subtype.val_injective.mem_set_image

end Topology
