/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Topology.Compactification.OnePoint.Basic

/-!
# The one-point compactification of a compact space

The image of `X` in `OnePoint X` is closed exactly when `X` is compact
(`OnePoint.isClosed_range_coe_iff`). So for compact `X` the point `∞` is isolated
(`OnePoint.isOpen_singleton_infty`) and the inclusion of `X` is a closed embedding
(`OnePoint.isClosedEmbedding_coe`), in addition to the open embedding of Mathlib's
`OnePoint.isOpenEmbedding_coe`.

## Main results

* `OnePoint.isClosed_range_coe_iff`: `range (↑)` is closed if and only if `X` is compact.
* `OnePoint.isOpen_singleton_infty`: for compact `X`, `{∞}` is open.
* `OnePoint.isClosedEmbedding_coe`: for compact `X`, `(↑) : X → OnePoint X` is a closed
  embedding.
-/

public section

open Set Topology
open scoped OnePoint

namespace OnePoint

variable {X : Type*} [TopologicalSpace X]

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

end OnePoint

end
