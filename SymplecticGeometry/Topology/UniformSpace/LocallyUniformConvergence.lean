/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
import Mathlib.Topology.UniformSpace.Separation
import TauCeti.Topology.ContinuousOn.JointLimit

/-!
# Uniform convergence on a compact set from joint limits

If a family `F i` of functions tends to `f x` jointly in the index and the point, at every point
`x` of a compact set `K`, then it tends to `f` uniformly on `K`. The continuity of `f` on `K`
follows from these limits (Tau Ceti's `TauCeti.continuousOn_of_tendsto_prod`), so it is not
assumed. The proof takes the steps that Tau Ceti's
`TauCeti.tendsto_intervalIntegral_of_tendsto_prod` takes inline for an interval.

## Main results

* `IsCompact.tendstoUniformlyOn_of_forall_tendsto`: joint limits at each point of a compact set
  give uniform convergence on it.
-/

public section

open Filter Topology

/-- **Joint limits give uniform convergence on a compact set.** Let `K` be compact. If for every
`x ∈ K` the values `F i y` tend to `f x` as `i` runs along `p` and `y → x` within `K`, then `F`
tends to `f` uniformly on `K`. -/
theorem IsCompact.tendstoUniformlyOn_of_forall_tendsto {α β ι : Type*} [TopologicalSpace α]
    [UniformSpace β] {F : ι → α → β} {f : α → β} {p : Filter ι} {K : Set α} (hK : IsCompact K)
    (h : ∀ x ∈ K, Tendsto (fun y : ι × α ↦ F y.1 y.2) (p ×ˢ 𝓝[K] x) (𝓝 (f x))) :
    TendstoUniformlyOn F f p K := by
  rcases p.eq_or_neBot with rfl | hp
  · exact fun _ _ ↦ eventually_bot
  have hf : ContinuousOn f K := TauCeti.continuousOn_of_tendsto_prod h
  refine (tendstoLocallyUniformlyOn_iff_forall_tendsto.2 fun x hx ↦ ?_).tendstoUniformlyOn hK
  have hfx : Tendsto (fun y : ι × α ↦ f y.2) (p ×ˢ 𝓝[K] x) (𝓝 (f x)) :=
    (hf x hx).tendsto.comp tendsto_snd
  exact (hfx.prodMk_nhds (h x hx)).mono_right (nhds_le_uniformity (f x))

end
