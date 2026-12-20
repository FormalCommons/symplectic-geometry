/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Topology.Compactification.OnePoint.Basic
public import TauCeti.Topology.Dimension.Covering
import SymplecticGeometry.Topology.Compactification.OnePoint.Basic

/-!
# The covering dimension of the one-point compactification of a compact space

For a compact space `X`, the one-point compactification `OnePoint X` has covering dimension at
most `d` if and only if `X` has.

`X` is a closed subspace of `OnePoint X` (`OnePoint.isClosedEmbedding_coe`), which gives one
direction by Tau Ceti's `Topology.IsClosedEmbedding.hasCoveringDimensionLE`. For the other,
`OnePoint X` is the union of the two closed sets `range (↑)`, homeomorphic to `X`, and `{∞}`, a
point, and Tau Ceti's sum theorem `TauCeti.hasCoveringDimensionLE_of_iUnion_eq_univ` combines
them.

## Main declarations

* `OnePoint.hasCoveringDimensionLE_iff`: for compact `X`, `OnePoint X` and `X` have the same
  bounds on their covering dimension.

## References

* R. Engelking, *Dimension Theory*, North-Holland, 1978, §3.1 (the sum theorem)
-/

public section

open Set TauCeti
open scoped OnePoint

namespace OnePoint

variable {X : Type*} [TopologicalSpace X]

/-- For a compact space `X`, its one-point compactification has covering dimension at most `d`
if and only if `X` has. -/
theorem hasCoveringDimensionLE_iff [CompactSpace X] {d : ℕ} :
    HasCoveringDimensionLE (OnePoint X) d ↔ HasCoveringDimensionLE X d := by
  refine ⟨fun h => isClosedEmbedding_coe.hasCoveringDimensionLE h, fun h => ?_⟩
  refine hasCoveringDimensionLE_of_iUnion_eq_univ
    (F := fun b : Bool => cond b (range ((↑) : X → OnePoint X)) {∞})
    (fun b => by cases b <;> simp [isClosed_range_coe, isClosed_infty])
    (by rw [← union_eq_iUnion, range_coe_union_infty]) ?_
  rintro (_ | _)
  · exact (hasCoveringDimensionLE_zero_of_discreteTopology (X := ({∞} : Set (OnePoint X)))).mono
      (Nat.zero_le d)
  · exact isOpenEmbedding_coe.toIsEmbedding.toHomeomorph.isHomeomorph.hasCoveringDimensionLE_iff.1
      h

end OnePoint

end
