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

Conversely, if `F i → f` locally uniformly on a neighbourhood `s` of `x`, then the values
`F i (y i)` at points `y i → x` tend to `f x` where `f` is continuous at `x`, as it is when the
`F i` are continuous on `s`. On a neighbourhood of `x`, a limit within `s` at `x` is a limit at
`x`, so this is Mathlib's `TendstoLocallyUniformlyOn.tendsto_comp` with `𝓝[s] x` replaced by
`𝓝 x`.

Locally uniform convergence of the maps `F i ∘ g` on `s`, for an inducing map `g`, is locally
uniform convergence of the `F i` on `g '' s`. The proof is adapted from that of Tau Ceti's
`TendstoLocallyUniformlyOn.image_of_isOpenMap`, for an open map injective on an open set, with
the neighbourhoods of `g x` within `g '' s` given by Mathlib's
`Topology.IsInducing.map_nhdsWithin_eq`.

## Main results

* `IsCompact.tendstoUniformlyOn_of_forall_tendsto`: joint limits at each point of a compact set
  give uniform convergence on it.
* `TendstoLocallyUniformlyOn.tendsto_comp_of_mem_nhds`: on a neighbourhood of `x`, the values at
  points that tend to `x` tend to the value of the limit at `x`, where the limit is continuous.
* `TendstoLocallyUniformlyOn.tendsto_comp_of_mem_nhds_of_frequently_continuousOn`: the same where
  the maps, rather than the limit, are continuous on the neighbourhood.
* `TendstoLocallyUniformlyOn.image_of_isInducing`: locally uniform convergence read through an
  inducing map, such as the inverse of a chart, is locally uniform convergence on its image.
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

/-- **Locally uniform convergence along moving points, on a neighbourhood.** Let `F i → f`
locally uniformly on a neighbourhood `s` of `x`, along `l`. If `y i → x` along `l` and `f` is
continuous within `s` at `x`, then `F i (y i) → f x`. -/
theorem TendstoLocallyUniformlyOn.tendsto_comp_of_mem_nhds {ι α β : Type*}
    [TopologicalSpace α] [UniformSpace β] {F : ι → α → β} {f : α → β} {l : Filter ι} {s : Set α}
    (h : TendstoLocallyUniformlyOn F f l s) {x : α} (hs : s ∈ 𝓝 x)
    (hf : ContinuousWithinAt f s x) {y : ι → α} (hy : Tendsto y l (𝓝 x)) :
    Tendsto (fun i ↦ F i (y i)) l (𝓝 (f x)) :=
  h.tendsto_comp hf (mem_of_mem_nhds hs) (by rwa [nhdsWithin_eq_nhds.2 hs])

/-- **Locally uniform limits of continuous maps along moving points, on a neighbourhood.** Let
`F i → f` locally uniformly on a neighbourhood `s` of `x`, along `l`, with `F i` continuous on
`s` for frequently many `i`. If `y i → x` along `l`, then `F i (y i) → f x`. -/
theorem TendstoLocallyUniformlyOn.tendsto_comp_of_mem_nhds_of_frequently_continuousOn
    {ι α β : Type*} [TopologicalSpace α] [UniformSpace β] {F : ι → α → β} {f : α → β}
    {l : Filter ι} {s : Set α} (h : TendstoLocallyUniformlyOn F f l s)
    (hc : ∃ᶠ i in l, ContinuousOn (F i) s) {x : α} (hs : s ∈ 𝓝 x) {y : ι → α}
    (hy : Tendsto y l (𝓝 x)) : Tendsto (fun i ↦ F i (y i)) l (𝓝 (f x)) :=
  h.tendsto_comp_of_mem_nhds hs (h.continuousOn hc x (mem_of_mem_nhds hs)) hy

/-- **Locally uniform convergence through an inducing map.** If the maps `F i ∘ g` converge to
`f ∘ g` locally uniformly on `s`, for an inducing map `g`, such as the inverse of a chart of a
manifold, then the maps `F i` converge to `f` locally uniformly on `g '' s`. Tau Ceti's
`TendstoLocallyUniformlyOn.image_of_isOpenMap` is the version for an open map, injective on an
open set `s`, with the limit read through an inverse of `g` on `s`. -/
theorem TendstoLocallyUniformlyOn.image_of_isInducing {ι α β γ : Type*} [TopologicalSpace α]
    [TopologicalSpace γ] [UniformSpace β] {F : ι → α → β} {f : α → β} {p : Filter ι} {g : γ → α}
    {s : Set γ} (h : TendstoLocallyUniformlyOn (fun i ↦ F i ∘ g) (f ∘ g) p s)
    (hg : Topology.IsInducing g) : TendstoLocallyUniformlyOn F f p (g '' s) := by
  rintro u hu _ ⟨x, hx, rfl⟩
  obtain ⟨t, ht, hev⟩ := h u hu x hx
  refine ⟨g '' t, ?_, hev.mono fun i hi ↦ ?_⟩
  · rw [← hg.map_nhdsWithin_eq]
    exact image_mem_map ht
  · rintro _ ⟨y, hy, rfl⟩
    exact hi y hy

end
