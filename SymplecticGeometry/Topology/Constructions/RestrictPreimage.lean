/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Topology.Constructions

/-!
# Continuous maps out of a closed set of a space with a final topology

Let `Y` carry the final topology of a family of continuous maps `f i : X i → Y`: a set of `Y`
is closed as soon as all its preimages are. On a closed set `s` of `Y`, with the subspace
topology, a map is then continuous exactly when its composite with every restriction
`s.restrictPreimage (f i)` is. A closed set of `s` is the trace of a closed set of `Y`, and its
image in `Y` has as preimage under `f i` the image of a closed set of the closed set
`f i ⁻¹' s`.

This is the closed-set counterpart of Mathlib's
`Topology.IsCoinducing.restrictPreimage_of_isOpen`, whose proof it follows.

## Main results

* `IsClosed.continuous_iff_forall_comp_restrictPreimage`: continuity of a map out of a closed
  set, read on the preimages of the set.
-/

public section

open Set Topology

/-- **Continuous maps out of a closed set of a space with a final topology.** Let `f i : X i → Y`
be continuous maps such that a set of `Y` is closed when all its preimages under the `f i` are.
On a closed set `s` of `Y`, with the subspace topology, a map `g` is continuous exactly when, for
every `i`, its composite with `s.restrictPreimage (f i) : f i ⁻¹' s → s` is continuous. -/
theorem IsClosed.continuous_iff_forall_comp_restrictPreimage {ι : Sort*} {X : ι → Type*}
    [∀ i, TopologicalSpace (X i)] {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    {f : ∀ i, X i → Y} (hf : ∀ i, Continuous (f i))
    (hY : ∀ t : Set Y, (∀ i, IsClosed (f i ⁻¹' t)) → IsClosed t) {s : Set Y} (hs : IsClosed s)
    {g : s → Z} : Continuous g ↔ ∀ i, Continuous (g ∘ s.restrictPreimage (f i)) := by
  refine ⟨fun hg i ↦ hg.comp (hf i).restrictPreimage,
    fun hg ↦ continuous_iff_isClosed.2 fun t ht ↦ ?_⟩
  refine hs.isClosedEmbedding_subtypeVal.isClosed_iff_image_isClosed.2 (hY _ fun i ↦ ?_)
  rw [← image_val_preimage_restrictPreimage]
  exact (hs.preimage (hf i)).isClosedEmbedding_subtypeVal.isClosedMap _ (ht.preimage (hg i))

end
