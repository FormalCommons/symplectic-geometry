/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Topology.IsLocalHomeomorph
public import Mathlib.Topology.Sets.OpenCover
import TauCeti.Topology.IsLocalHomeomorph.Basic

/-!
# Open sets on which a local homeomorphism is an open embedding

For a local homeomorphism `f : X → Y`, the open sets `U ⊆ X` on which `f` is an open embedding
cover `X` (`IsLocalHomeomorph.isOpenCover_isOpenEmbedding_comp_val`): every point lies in the
source of an open partial homeomorphism that agrees with `f`, and `f` is an open embedding on that
source (Mathlib's `OpenPartialHomeomorph.isOpenEmbedding_restrict`). Indexing the cover by these
open sets lets a construction that is made over each open set on which `f` is an open embedding
be glued along it.

The restriction `s.restrictPreimage f : f ⁻¹' s → s` of a local homeomorphism to the preimage of
any set `s ⊆ Y` is a local homeomorphism (`IsLocalHomeomorph.restrictPreimage`), by Tau Ceti's
`IsLocalHomeomorph.of_isEmbedding_of_range_eq`; `s` need not be open. More generally, the
restriction `s → t` of a local homeomorphism that maps `s` into `t` is one when `s` contains the
whole preimage of `t` (`IsLocalHomeomorph.mapsToRestrict`).
-/

public section

open TopologicalSpace Topology

namespace IsLocalHomeomorph

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {f : X → Y}

/-- The open sets on which a local homeomorphism `f` is an open embedding cover its domain. -/
theorem isOpenCover_isOpenEmbedding_comp_val (hf : IsLocalHomeomorph f) :
    IsOpenCover fun U : {U : Opens X // IsOpenEmbedding (f ∘ ((↑) : U → X))} ↦ U.val := by
  refine IsOpenCover.mk (eq_top_iff.2 fun x _ ↦ ?_)
  obtain ⟨e, hx, rfl⟩ := hf x
  exact Opens.mem_iSup.2 ⟨⟨⟨e.source, e.open_source⟩, e.isOpenEmbedding_restrict⟩, hx⟩

/-- The restriction `f ⁻¹' s → s` of a local homeomorphism `f : X → Y` to the preimage of a set
`s ⊆ Y` is a local homeomorphism. -/
protected theorem restrictPreimage (hf : IsLocalHomeomorph f) (s : Set Y) :
    IsLocalHomeomorph (s.restrictPreimage f) :=
  hf.of_isEmbedding_of_range_eq IsEmbedding.subtypeVal IsEmbedding.subtypeVal rfl <| by
    rw [Subtype.range_val, Subtype.range_val]

/-- The restriction `s → t` of a local homeomorphism `f : X → Y` that maps `s` into `t` is a
local homeomorphism when `s` contains the whole preimage of `t`. -/
theorem mapsToRestrict (hf : IsLocalHomeomorph f) {s : Set X} {t : Set Y} (h : Set.MapsTo f s t)
    (hs : f ⁻¹' t ⊆ s) : IsLocalHomeomorph (h.restrict f s t) :=
  hf.of_isEmbedding_of_range_eq IsEmbedding.subtypeVal IsEmbedding.subtypeVal rfl <| by
    rw [Subtype.range_val, Subtype.range_val]
    exact h.subset_preimage.antisymm hs

end IsLocalHomeomorph

end
