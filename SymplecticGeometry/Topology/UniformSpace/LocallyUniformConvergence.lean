/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
import Mathlib.Topology.UniformSpace.Separation
import Mathlib.Topology.UniformSpace.UniformApproximation
import TauCeti.Topology.ContinuousOn.JointLimit

/-!
# Locally uniform convergence: joint limits and moving points

If a family `F i` of functions tends to `f x` jointly in the index and the point, at every point
`x` of a compact set `K`, then it tends to `f` uniformly on `K`. The continuity of `f` on `K`
follows from these limits (Tau Ceti's `TauCeti.continuousOn_of_tendsto_prod`), so it is not
assumed. The proof takes the steps that Tau Ceti's
`TauCeti.tendsto_intervalIntegral_of_tendsto_prod` takes inline for an interval.

Conversely, if `F i → f` locally uniformly on an open set `s`, then the values `F i (y i)` at
points `y i → x ∈ s` tend to `f x` where `f` is continuous at `x`, as it is when the `F i` are
continuous on `s`. On an open set, a limit within `s` at `x` is a limit at `x`, so this is
Mathlib's `TendstoLocallyUniformlyOn.tendsto_comp` with `𝓝[s] x` replaced by `𝓝 x`.

## Main results

* `IsCompact.tendstoUniformlyOn_of_forall_tendsto`: joint limits at each point of a compact set
  give uniform convergence on it.
* `TendstoLocallyUniformlyOn.tendsto_comp_of_isOpen`: on an open set, the values at points that
  converge in the set tend to the value of the limit, where the limit is continuous.
* `TendstoLocallyUniformlyOn.tendsto_comp_of_isOpen_of_frequently_continuousOn`: the same where
  the maps, rather than the limit, are continuous on the set.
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

/-- **Locally uniform convergence along moving points, on an open set.** Let `F i → f` locally
uniformly on an open set `s`, along `l`. If `y i → x` along `l`, with `x ∈ s` and `f` continuous
within `s` at `x`, then `F i (y i) → f x`. -/
theorem TendstoLocallyUniformlyOn.tendsto_comp_of_isOpen {ι α β : Type*} [TopologicalSpace α]
    [UniformSpace β] {F : ι → α → β} {f : α → β} {l : Filter ι} {s : Set α}
    (h : TendstoLocallyUniformlyOn F f l s) (hs : IsOpen s) {x : α} (hx : x ∈ s)
    (hf : ContinuousWithinAt f s x) {y : ι → α} (hy : Tendsto y l (𝓝 x)) :
    Tendsto (fun i ↦ F i (y i)) l (𝓝 (f x)) :=
  h.tendsto_comp hf hx (by rwa [hs.nhdsWithin_eq hx])

/-- **Locally uniform limits of continuous maps along moving points, on an open set.** Let
`F i → f` locally uniformly on an open set `s`, along `l`, with `F i` continuous on `s` for
frequently many `i`. If `y i → x` along `l`, with `x ∈ s`, then `F i (y i) → f x`. -/
theorem TendstoLocallyUniformlyOn.tendsto_comp_of_isOpen_of_frequently_continuousOn
    {ι α β : Type*} [TopologicalSpace α] [UniformSpace β] {F : ι → α → β} {f : α → β}
    {l : Filter ι} {s : Set α} (h : TendstoLocallyUniformlyOn F f l s) (hs : IsOpen s)
    (hc : ∃ᶠ i in l, ContinuousOn (F i) s) {x : α} (hx : x ∈ s) {y : ι → α}
    (hy : Tendsto y l (𝓝 x)) : Tendsto (fun i ↦ F i (y i)) l (𝓝 (f x)) :=
  h.tendsto_comp_of_isOpen hs hx (h.continuousOn hc x hx) hy

end
