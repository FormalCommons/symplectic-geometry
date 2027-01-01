/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Topology.Compactification.OnePoint.Basic

/-!
# The inclusion in the one-point compactification

The inclusion of `X` in `OnePoint X`, as a continuous map, is `OnePoint.coeContinuousMap X`;
Mathlib bundles only maps out of `OnePoint X`, such as `OnePoint.continuousMapMk`.

The image of `X` in `OnePoint X` is closed exactly when `X` is compact
(`OnePoint.isClosed_range_coe_iff`). So for compact `X` the point `∞` is isolated
(`OnePoint.isOpen_singleton_infty`) and the inclusion of `X` is a closed embedding
(`OnePoint.isClosedEmbedding_coe`), in addition to the open embedding of Mathlib's
`OnePoint.isOpenEmbedding_coe`. For any `X`, the frontier of the image of a set with compact
closure is the image of its frontier (`OnePoint.frontier_image_coe`). Maps that agree outside a
closed compact set have extensions `OnePoint.map` that agree near `∞`
(`OnePoint.map_eventuallyEq_map_nhds_infty`). A limit of points that eventually lie in the image of
a set with compact closure is not `∞` (`OnePoint.ne_infty_of_tendsto_of_eventually_mem_image`).

## Main results

* `OnePoint.coeContinuousMap`: the inclusion `X → OnePoint X` as a continuous map.
* `OnePoint.isClosed_range_coe_iff`: `range (↑)` is closed if and only if `X` is compact.
* `OnePoint.isOpen_singleton_infty`: for compact `X`, `{∞}` is open.
* `OnePoint.isClosedEmbedding_coe`: for compact `X`, `(↑) : X → OnePoint X` is a closed
  embedding.
* `OnePoint.frontier_image_coe`: for a set `s` with compact closure, the frontier of its image
  in `OnePoint X` is the image of the frontier of `s`.
* `OnePoint.map_eventuallyEq_map_nhds_infty`: maps that agree outside a closed compact set have
  extensions to the one-point compactifications that agree near `∞`.
* `OnePoint.ne_infty_of_tendsto_of_eventually_mem_image`: a limit of points that eventually lie
  in the image of a set with compact closure is not `∞`.
-/

public section

open Set Topology Filter
open scoped OnePoint

namespace OnePoint

variable {X : Type*} [TopologicalSpace X]

variable (X) in
/-- The inclusion `x ↦ (x : OnePoint X)` of a topological space in its one-point compactification,
as a continuous map. -/
def coeContinuousMap : C(X, OnePoint X) :=
  ⟨(↑), continuous_coe⟩

variable (X) in
theorem coeContinuousMap_def : coeContinuousMap X = ⟨(↑), continuous_coe⟩ :=
  (rfl)

/-- As a function, `OnePoint.coeContinuousMap X` is the coercion `X → OnePoint X`. -/
@[simp]
theorem coe_coeContinuousMap : ⇑(coeContinuousMap X) = ((↑) : X → OnePoint X) := by
  rw [coeContinuousMap_def, ContinuousMap.coe_mk]

theorem coeContinuousMap_apply (x : X) : coeContinuousMap X x = (x : OnePoint X) := by
  simp

/-- The image of `X` in its one-point compactification is closed if and only if `X` is
compact. -/
theorem isClosed_range_coe_iff : IsClosed (range ((↑) : X → OnePoint X)) ↔ CompactSpace X := by
  rw [isClosed_iff_of_notMem infty_notMem_range_coe]
  simp [isCompact_univ_iff]

/-- For a compact space `X`, the image of `X` in its one-point compactification is closed. -/
theorem isClosed_range_coe [CompactSpace X] : IsClosed (range ((↑) : X → OnePoint X)) :=
  isClosed_range_coe_iff.2 ‹_›

/-- For a compact space `X`, the point `∞` of its one-point compactification is isolated. -/
theorem isOpen_singleton_infty [CompactSpace X] : IsOpen ({∞} : Set (OnePoint X)) :=
  isClosed_compl_iff.1 (compl_infty (X := X) ▸ isClosed_range_coe)

/-- For a compact space `X`, the inclusion of `X` in its one-point compactification is a closed
embedding. -/
theorem isClosedEmbedding_coe [CompactSpace X] : IsClosedEmbedding ((↑) : X → OnePoint X) :=
  ⟨isOpenEmbedding_coe.toIsEmbedding, isClosed_range_coe⟩

/-- If a set `s` of `X` has compact closure, the frontier of its image in the one-point
compactification is the image of the frontier of `s`; in particular it does not contain `∞`. -/
theorem frontier_image_coe {s : Set X} (hs : IsCompact (closure s)) :
    frontier (((↑) : X → OnePoint X) '' s) = (↑) '' frontier s := by
  refine Subset.antisymm ?_ ?_
  · rintro p ⟨hcl, hint⟩
    obtain ⟨y, hy, rfl⟩ := closure_minimal (image_mono subset_closure)
      (isClosed_image_coe.2 ⟨isClosed_closure, hs⟩) hcl
    refine ⟨y, ⟨hy, fun h => hint ?_⟩, rfl⟩
    exact interior_maximal (image_mono interior_subset) (isOpenMap_coe _ isOpen_interior)
      (mem_image_of_mem _ h)
  · rintro _ ⟨y, ⟨hc, hi⟩, rfl⟩
    refine ⟨map_mem_closure continuous_coe hc fun x hx => mem_image_of_mem _ hx, fun h => hi ?_⟩
    rw [← preimage_image_eq s coe_injective,
      ← isOpenMap_coe.preimage_interior_eq_interior_preimage continuous_coe]
    exact mem_preimage.2 h

/-- A limit of points that eventually lie in the image of a set `s` of `X` with compact closure is
not `∞`. -/
theorem ne_infty_of_tendsto_of_eventually_mem_image {α : Type*} {l : Filter α} [l.NeBot]
    {s : Set X} (hs : IsCompact (closure s)) {y : α → OnePoint X} {w : OnePoint X}
    (hy : Tendsto y l (𝓝 w)) (h : ∀ᶠ a in l, y a ∈ ((↑) : X → OnePoint X) '' s) : w ≠ ∞ := by
  rintro rfl
  exact infty_notMem_image_coe ((isClosed_image_coe.2 ⟨isClosed_closure, hs⟩).mem_of_tendsto hy
    (h.mono fun _ ⟨x, hx, e⟩ ↦ ⟨x, subset_closure hx, e⟩))

/-- If two maps `f g : X → Y` agree outside a closed compact set, that is along
`coclosedCompact X`, their extensions `OnePoint.map f` and `OnePoint.map g` agree on a
neighbourhood of `∞`. -/
theorem map_eventuallyEq_map_nhds_infty {Y : Type*} {f g : X → Y}
    (h : f =ᶠ[coclosedCompact X] g) : OnePoint.map f =ᶠ[𝓝 ∞] OnePoint.map g := by
  rw [EventuallyEq, nhds_infty_eq, eventually_sup, eventually_map]
  exact ⟨h.mono fun x hx => by rw [map_some, map_some, hx], by simp⟩

end OnePoint

end
