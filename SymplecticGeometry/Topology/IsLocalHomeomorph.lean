/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Topology.IsLocalHomeomorph
public import Mathlib.Topology.Sets.OpenCover

/-!
# Open sets on which a local homeomorphism is an open embedding

For a local homeomorphism `f : X → Y`, the open sets `U ⊆ X` on which `f` is an open embedding
cover `X` (`IsLocalHomeomorph.isOpenCover_isOpenEmbedding_comp_val`): every point lies in the
source of an open partial homeomorphism that agrees with `f`, and `f` is an open embedding on that
source (Mathlib's `OpenPartialHomeomorph.isOpenEmbedding_restrict`). Indexing the cover by these
open sets lets a construction that is made over each open set on which `f` is an open embedding
be glued along it.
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

end IsLocalHomeomorph

end
