/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Topology.Compactification.OnePoint.Basic
public import TauCeti.Topology.Dimension.Covering

/-!
# The covering dimension of the one-point compactification of a compact space

For a compact space `X`, the point `∞` of `OnePoint X` is isolated, so `OnePoint X` is the union
of the two closed sets `range (↑)`, homeomorphic to `X`, and `{∞}`, a point. By Tau Ceti's sum
theorem `TauCeti.hasCoveringDimensionLE_of_iUnion_eq_univ`, `OnePoint X` then has covering
dimension at most `d` whenever `X` has.

## Main declarations

* `OnePoint.isClosed_range_coe`: for compact `X`, the image of `X` in `OnePoint X` is closed.
* `OnePoint.hasCoveringDimensionLE`: for compact `X`, a bound on the covering dimension of `X`
  holds for `OnePoint X`.

## References

* R. Engelking, *Dimension Theory*, North-Holland, 1978, §3.1 (the sum theorem)
-/

public section

open Set TauCeti
open scoped OnePoint

namespace OnePoint

variable {X : Type*} [TopologicalSpace X]

/-- For a compact space `X`, the image of `X` in its one-point compactification is closed; that
is, the point `∞` is isolated. -/
theorem isClosed_range_coe [CompactSpace X] : IsClosed (range ((↑) : X → OnePoint X)) := by
  rw [isClosed_iff_of_notMem infty_notMem_range_coe]
  simp [isCompact_univ]

/-- If a compact space `X` has covering dimension at most `d`, then so does its one-point
compactification. -/
theorem hasCoveringDimensionLE [CompactSpace X] {d : ℕ} (h : HasCoveringDimensionLE X d) :
    HasCoveringDimensionLE (OnePoint X) d := by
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
