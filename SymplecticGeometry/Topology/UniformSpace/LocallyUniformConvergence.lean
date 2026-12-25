/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence

/-!
# Uniform convergence on a compact set from joint limits

If a family `F i` of functions tends to a function `f`, continuous on a compact set `K`, jointly
in the index and the point, at every point of `K`, then it tends to `f` uniformly on `K`.

## Main results

* `IsCompact.tendstoUniformlyOn_of_forall_tendsto`: joint limits at each point of a compact set
  give uniform convergence on it.
-/

public section

open Filter Topology

/-- **Joint limits give uniform convergence on a compact set.** Let `K` be compact and `f`
continuous on `K`. If for every `x ∈ K` the values `F i y` tend to `f x` as `i` runs along `p` and
`y → x` within `K`, then `F` tends to `f` uniformly on `K`. -/
theorem IsCompact.tendstoUniformlyOn_of_forall_tendsto {α β ι : Type*} [TopologicalSpace α]
    [UniformSpace β] {F : ι → α → β} {f : α → β} {p : Filter ι} {K : Set α} (hK : IsCompact K)
    (hf : ContinuousOn f K)
    (h : ∀ x ∈ K, Tendsto (fun y : ι × α ↦ F y.1 y.2) (p ×ˢ 𝓝[K] x) (𝓝 (f x))) :
    TendstoUniformlyOn F f p K := by
  refine (tendstoLocallyUniformlyOn_iff_forall_tendsto.2 fun x hx ↦ ?_).tendstoUniformlyOn hK
  have hfx : Tendsto (fun y : ι × α ↦ f y.2) (p ×ˢ 𝓝[K] x) (𝓝 (f x)) :=
    (hf x hx).tendsto.comp tendsto_snd
  exact (hfx.prodMk_nhds (h x hx)).mono_right (nhds_le_uniformity (f x))

end
