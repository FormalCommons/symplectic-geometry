/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Topology.IsLocalHomeomorph
public import Mathlib.Topology.Sets.OpenCover
import TauCeti.Topology.Compactness.Compact
import TauCeti.Topology.IsLocalHomeomorph.Basic

/-!
# Open sets on which a local homeomorphism is an open embedding

For a local homeomorphism `f : X → Y`, the open sets `U ⊆ X` on which `f` is an open embedding
cover `X` (`IsLocalHomeomorph.isOpenCover_isOpenEmbedding_comp_val`): every point lies in the
source of an open partial homeomorphism that agrees with `f`, and `f` is an open embedding on that
source (Mathlib's `OpenPartialHomeomorph.isOpenEmbedding_restrict`). Indexing the cover by these
open sets lets a construction that is made over each open set on which `f` is an open embedding
be glued along it.

The restriction `s → t` of a local homeomorphism that maps `s` into `t` is a local homeomorphism
when `s` contains the whole preimage of `t` (`IsLocalHomeomorph.mapsToRestrict`), by Tau Ceti's
`IsLocalHomeomorph.of_isEmbedding_of_range_eq`; neither set need be open. As a corollary, the
restriction `s.restrictPreimage f : f ⁻¹' s → s` to the preimage of any set `s ⊆ Y` is a local
homeomorphism (`IsLocalHomeomorph.restrictPreimage`). The restriction `s → t` is also a local
homeomorphism when `s` is open, whatever `t` is (`IsLocalHomeomorph.restrict`), as Mathlib's
`Topology.IsOpenEmbedding.restrict` is for open embeddings.

A continuous map `f` takes a value `y` at only finitely many points of a set `U` with compact
closure when it is a local homeomorphism on `U` and does not take the value `y` on the frontier of
`U` (`IsLocalHomeomorphOn.finite_preimage_singleton_inter`): those points form a compact set, by
Tau Ceti's `TauCeti.isCompact_setOf_apply_eq_of_frontier`, and a discrete one, since `f` is
injective near each of them.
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

/-- The restriction `s → t` of a local homeomorphism `f : X → Y` that maps `s` into `t` is a
local homeomorphism when `s` contains the whole preimage of `t`. -/
theorem mapsToRestrict (hf : IsLocalHomeomorph f) {s : Set X} {t : Set Y} (h : Set.MapsTo f s t)
    (hs : f ⁻¹' t ⊆ s) : IsLocalHomeomorph (h.restrict f s t) :=
  hf.of_isEmbedding_of_range_eq IsEmbedding.subtypeVal IsEmbedding.subtypeVal rfl <| by
    rw [Subtype.range_val, Subtype.range_val]
    exact h.subset_preimage.antisymm hs

/-- The restriction `f ⁻¹' s → s` of a local homeomorphism `f : X → Y` to the preimage of a set
`s ⊆ Y` is a local homeomorphism. -/
protected theorem restrictPreimage (hf : IsLocalHomeomorph f) (s : Set Y) :
    IsLocalHomeomorph (s.restrictPreimage f) :=
  hf.mapsToRestrict (Set.mapsTo_preimage f s) subset_rfl

/-- The restriction `s → t` of a local homeomorphism `f : X → Y` that maps an open set `s` into a
set `t` is a local homeomorphism. -/
protected theorem restrict (hf : IsLocalHomeomorph f) {s : Set X} {t : Set Y}
    (H : Set.MapsTo f s t) (hs : IsOpen s) : IsLocalHomeomorph H.restrict :=
  (hf.restrictPreimage t).comp
    (IsOpenEmbedding.inclusion H (hs.preimage continuous_subtypeVal)).isLocalHomeomorph

end IsLocalHomeomorph

namespace IsLocalHomeomorphOn

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {f : X → Y}

/-- Let `f` be continuous, and a local homeomorphism at the points of `s`. If `U ⊆ s` has compact
closure and `f` does not take the value `y` on the frontier of `U`, then `f` takes the value `y` at
only finitely many points of `U`. -/
theorem finite_preimage_singleton_inter [T1Space Y] {s U : Set X} (hf : IsLocalHomeomorphOn f s)
    (hfc : Continuous f) (hUs : U ⊆ s) (hU : IsCompact (closure U)) {y : Y}
    (hy : ∀ x ∈ frontier U, f x ≠ y) : (f ⁻¹' {y} ∩ U).Finite := by
  have hK : IsCompact (f ⁻¹' {y} ∩ U) := by
    convert (TauCeti.isCompact_setOf_apply_eq_of_frontier (P := Unit) hU
      (hfc.comp continuous_snd) fun _ ↦ hy).image (continuous_subtypeVal.comp continuous_snd)
    ext x; simp
  refine hK.finite ((hf.mono (Set.inter_subset_right.trans hUs)).isDiscrete_of_image ?_)
  exact (Set.subsingleton_singleton.anti (Set.image_subset_iff.2 Set.inter_subset_left)).isDiscrete

end IsLocalHomeomorphOn

end
