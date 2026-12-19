/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Convex.Topology
import TauCeti.Analysis.Convex.Topology

/-!
# Segments in a convex subset

In a real topological vector space, a segment between two points of a convex set `H` lies in
`H`, so, read in the subtype `H`, it is still compact
(`Convex.isCompact_preimage_subtypeVal_segment`). This complements Tau Ceti's
`TauCeti.isCompact_segment`, from which it follows.
-/

public section

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [ContinuousAdd E]
  [ContinuousSMul ℝ E] {H : Set E}

/-- In a real topological vector space, the points of a convex set `H` on the segment between
two points `a b ∈ H` form a compact subset of the subtype `H`. -/
theorem Convex.isCompact_preimage_subtypeVal_segment (hH : Convex ℝ H) (a b : H) :
    IsCompact (Subtype.val ⁻¹' segment ℝ (a : E) b : Set H) :=
  Topology.IsInducing.subtypeVal.isCompact_preimage' (TauCeti.isCompact_segment ℝ _ _)
    (by rw [Subtype.range_coe]; exact hH.segment_subset a.property b.property)

end
