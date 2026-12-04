/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Topology.Order.OrderClosed

/-!
# Suprema at cluster points of eventually monotone functions along a curve

Let `γ : ι → α` be a curve and `g : α → β` a function into an ordered space with closed
intervals `Ici` and `Iic`. If `g ∘ γ` is monotone from some time `a` on, then at a cluster point
`x` of `γ` at `atTop` at which `g` is continuous, `g x` is the least upper bound of the values of
`g ∘ γ` on `[a, ∞)` (`MapClusterPt.isLUB_image_Ici_of_monotoneOn`).

The proof adapts that of Tau Ceti's `Flow.isGLB_of_mapClusterPt_of_antitone`
(`TauCeti/Dynamics/Flow/Lyapunov.lean`) from an orbit of a flow to any curve, and from a function
antitone along the whole orbit to one monotone only on `Ici a`. Its upper-bound step is that of
Tau Ceti's `MapClusterPt.ge_of_monotone_atTop` (`TauCeti/Topology/Order/OrderClosed.lean`),
which needs `g ∘ γ` monotone everywhere and so does not apply directly. The lemma serves orbits
of flows and integral curves alike.

## Main results

* `MapClusterPt.isLUB_image_Ici_of_monotoneOn`: at a cluster point at `atTop` of a curve, a
  function monotone along the curve from some time on, and continuous there, takes the supremum
  of its values along the curve from that time on.
-/

public section

open Filter Set

variable {ι α β : Type*} [Preorder ι] [TopologicalSpace α] [TopologicalSpace β] [Preorder β]
  [ClosedIciTopology β] [ClosedIicTopology β]

/-- **A function monotone along a curve from some time on attains its supremum at the cluster
points.** If `g` is monotone along `γ` on `[a, ∞)` and continuous at a cluster point `x` of `γ`
at `atTop`, then `g x` is the least upper bound of the values of `g` along `γ` on `[a, ∞)`. -/
theorem MapClusterPt.isLUB_image_Ici_of_monotoneOn {γ : ι → α} {g : α → β} {x : α} {a : ι}
    (hx : MapClusterPt x atTop γ) (hmono : MonotoneOn (fun t ↦ g (γ t)) (Ici a))
    (hg : ContinuousAt g x) : IsLUB ((fun t ↦ g (γ t)) '' Ici a) (g x) := by
  have hcl : MapClusterPt (g x) atTop fun t ↦ g (γ t) := hx.continuousAt_comp hg
  refine ⟨?_, fun b hb ↦ ?_⟩
  · rintro _ ⟨t, ht, rfl⟩
    exact isClosed_Ici.mem_of_mapClusterPt hcl
      ((eventually_ge_atTop t).mono fun s hs ↦ hmono ht (ht.trans hs) hs)
  · exact isClosed_Iic.mem_of_mapClusterPt hcl
      ((eventually_ge_atTop a).mono fun s hs ↦ hb ⟨s, hs, rfl⟩)

end
