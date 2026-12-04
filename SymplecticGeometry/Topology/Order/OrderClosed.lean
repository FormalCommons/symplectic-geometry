/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Topology.Order.OrderClosed

/-!
# Suprema at cluster points of eventually monotone families

Let `f : ι → β` be a family indexed by a preorder, with values in an ordered space whose
intervals `Ici` and `Iic` are closed. If `f` is monotone from some index `a` on, then each
cluster point of `f` at `atTop` is the least upper bound of the values of `f` on `Ici a`
(`MapClusterPt.isLUB_image_Ici_of_monotoneOn`). Composed with Mathlib's
`MapClusterPt.continuousAt_comp`, this applies to a function that is monotone along a curve and
continuous at a cluster point of the curve.

The proof adapts that of Tau Ceti's `Flow.isGLB_of_mapClusterPt_of_antitone`
(`TauCeti/Dynamics/Flow/Lyapunov.lean`) from a function antitone along the whole orbit of a flow
to a family monotone only on `Ici a`. Its upper-bound step is that of Tau Ceti's
`MapClusterPt.ge_of_monotone_atTop` (`TauCeti/Topology/Order/OrderClosed.lean`), which needs `f`
monotone everywhere and so does not apply directly.

## Main results

* `MapClusterPt.isLUB_image_Ici_of_monotoneOn`: a cluster point at `atTop` of a family that is
  monotone from some index on is the supremum of its values from that index on.
-/

public section

open Filter Set

variable {ι β : Type*} [Preorder ι] [TopologicalSpace β] [Preorder β]
  [ClosedIciTopology β] [ClosedIicTopology β]

/-- **An eventually monotone family has its cluster points as suprema.** If `f` is monotone on
`Ici a` and `b` is a cluster point of `f` at `atTop`, then `b` is the least upper bound of the
values of `f` on `Ici a`. -/
theorem MapClusterPt.isLUB_image_Ici_of_monotoneOn {f : ι → β} {b : β} {a : ι}
    (hb : MapClusterPt b atTop f) (hf : MonotoneOn f (Ici a)) : IsLUB (f '' Ici a) b := by
  refine ⟨?_, fun c hc ↦ ?_⟩
  · rintro _ ⟨t, ht, rfl⟩
    exact isClosed_Ici.mem_of_mapClusterPt hb
      ((eventually_ge_atTop t).mono fun s hs ↦ hf ht (ht.trans hs) hs)
  · exact isClosed_Iic.mem_of_mapClusterPt hb
      ((eventually_ge_atTop a).mono fun s hs ↦ hc ⟨s, hs, rfl⟩)

end
