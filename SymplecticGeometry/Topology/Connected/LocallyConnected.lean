/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Topology.Connected.LocallyConnected
public import Mathlib.Topology.Hom.ContinuousEval
import Mathlib.Topology.Compactness.Compact

/-!
# Nearby maps into a locally connected space keep connected components

Let `𝓕` be a space of maps `X → Y` on which evaluation is jointly continuous, with `X` compact
and `Y` locally connected. Then every `g` close enough to `f` sends each point `x` into the
connected component of `f x`.

## Main results

* `ContinuousEval.eventually_forall_mem_connectedComponent`: for `g` near `f`,
  `g x ∈ connectedComponent (f x)` for all `x`.

The proof is the tube lemma over the compact space `X`
(`IsCompact.eventually_forall_of_forall_eventually`), applied to the open connected components
of `Y`.
-/

public section

open Set Filter Topology

/-- Let evaluation `𝓕 × X → Y` be jointly continuous, `X` compact and `Y` locally connected.
Every `g` close enough to `f` maps each `x` into the connected component of `f x`. -/
theorem ContinuousEval.eventually_forall_mem_connectedComponent {𝓕 X Y : Type*}
    [FunLike 𝓕 X Y] [TopologicalSpace 𝓕] [TopologicalSpace X] [TopologicalSpace Y]
    [ContinuousEval 𝓕 X Y] [CompactSpace X] [LocallyConnectedSpace Y] (f : 𝓕) :
    ∀ᶠ g in 𝓝 f, ∀ x, g x ∈ connectedComponent (f x) := by
  have h := isCompact_univ.eventually_forall_of_forall_eventually (x₀ := f)
    (P := fun (g : 𝓕) x ↦ g x ∈ connectedComponent (f x)) fun x _ ↦ by
      have hC : connectedComponent (f x) ∈ 𝓝 (f x) :=
        isOpen_connectedComponent.mem_nhds mem_connectedComponent
      have hev : ∀ᶠ p : 𝓕 × X in 𝓝 (f, x), p.1 p.2 ∈ connectedComponent (f x) :=
        continuous_eval.continuousAt.eventually_mem hC
      have hf : ∀ᶠ p : 𝓕 × X in 𝓝 (f, x), f p.2 ∈ connectedComponent (f x) :=
        ((map_continuous f).comp continuous_snd).continuousAt.eventually_mem hC
      filter_upwards [hev, hf] with p hp hfp
      rwa [connectedComponent_eq hfp] at hp
  filter_upwards [h] with g hg x using hg x (mem_univ x)

end
