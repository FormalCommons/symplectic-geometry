/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Data.Finset.Preimage

/-!
# Preimages of subsets of the range

For a finset `s` contained in the range of an injective map `f`, the preimage
`s.preimage f _` lists the points that `f` sends into `s`, one for each element of `s`. Mathlib
states this for `Finset.image` (`Finset.image_preimage`, `Finset.image_preimage_of_bij`); this
file states it for `Finset.map` along an embedding, which needs no decidable equality, and
counts the preimage.

## Main results

* `Finset.map_preimage_of_subset_range`: a finset contained in the range of an embedding `f` is
  the image, under `f`, of its preimage.
* `Finset.card_preimage_of_subset_range`: the preimage of a finset contained in the range of an
  injective map has as many elements as the finset.
-/

public section

namespace Finset

variable {α β : Type*}

/-- A finset `s` contained in the range of an embedding `f` is the image under `f` of its
preimage along `f`. -/
theorem map_preimage_of_subset_range {f : α ↪ β} {s : Finset β} (hs : (s : Set β) ⊆ Set.range f) :
    (s.preimage f f.injective.injOn).map f = s := by
  ext b
  simp only [mem_map, mem_preimage]
  refine ⟨fun ⟨_, ha, hab⟩ ↦ hab ▸ ha, fun hb ↦ ?_⟩
  obtain ⟨a, rfl⟩ := hs hb
  exact ⟨a, hb, rfl⟩

/-- The preimage of a finset `s` contained in the range of a map `f` that is injective on the
preimage has as many elements as `s`. -/
theorem card_preimage_of_subset_range {f : α → β} {s : Finset β} (hf : Set.InjOn f (f ⁻¹' s))
    (hs : (s : Set β) ⊆ Set.range f) : #(s.preimage f hf) = #s := by
  classical
  rw [card_preimage, filter_true_of_mem fun b hb ↦ hs hb]

end Finset

end
