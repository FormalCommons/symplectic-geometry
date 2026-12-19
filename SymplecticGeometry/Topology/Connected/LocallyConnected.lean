/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Topology.Connected.LocallyConnected
public import Mathlib.Topology.Hom.ContinuousEval
import TauCeti.Topology.Compactness.Compact

/-!
# Nearby maps into a locally connected space keep connected components

Let `𝓕` be a space of maps `X → Y` on which evaluation is jointly continuous, with `X` compact
and `Y` locally connected. Then every `g` close enough to `f` sends each point `x` into the
connected component of `f x`.

## Main results

* `ContinuousEval.eventually_forall_mem_connectedComponent`: for `g` near `f`,
  `g x ∈ connectedComponent (f x)` for all `x`.

Since the connected components of `Y` are open, `ConnectedComponents Y` is discrete, so the pairs
`(g, x)` with `g x` and `f x` in one component form an open set. The tube lemma over the compact
space `X`, in Tau Ceti's form `TauCeti.isOpen_forall_prodMk_mem`, then gives the result.
-/

public section

open Set Filter Topology

/-- Let evaluation `𝓕 × X → Y` be jointly continuous, `X` compact and `Y` locally connected.
Every `g` close enough to `f` maps each `x` into the connected component of `f x`. -/
theorem ContinuousEval.eventually_forall_mem_connectedComponent {𝓕 X Y : Type*}
    [FunLike 𝓕 X Y] [TopologicalSpace 𝓕] [TopologicalSpace X] [TopologicalSpace Y]
    [ContinuousEval 𝓕 X Y] [CompactSpace X] [LocallyConnectedSpace Y] (f : 𝓕) :
    ∀ᶠ g in 𝓝 f, ∀ x, g x ∈ connectedComponent (f x) := by
  have := ConnectedComponents.discreteTopology_iff.2 fun y : Y ↦ isOpen_connectedComponent
  have hc : Continuous fun p : 𝓕 × X ↦
      ((p.1 p.2 : ConnectedComponents Y), (f p.2 : ConnectedComponents Y)) :=
    (ConnectedComponents.continuous_coe.comp continuous_eval).prodMk
      (ConnectedComponents.continuous_coe.comp ((map_continuous f).comp continuous_snd))
  filter_upwards [(TauCeti.isOpen_forall_prodMk_mem continuous_id
    ((isOpen_discrete (diagonal _)).preimage hc)).mem_nhds fun x ↦ mem_diagonal _] with g hg x
  exact ConnectedComponents.coe_eq_coe'.1 (hg x)

end
