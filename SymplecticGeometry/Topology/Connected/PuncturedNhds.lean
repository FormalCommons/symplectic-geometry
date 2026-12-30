/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Topology.Connected.Basic

/-!
# Small neighbourhoods with connected punctures

A point `x` of a topological space may have arbitrarily small neighbourhoods `V` with `V \ {x}`
connected, as every point of a manifold of real dimension at least two does
(`TauCeti.exists_mem_nhds_subset_isConnected_sdiff_singleton`). This file shows that the property
passes along a map `f` that is continuous and injective near `x` and sends the neighbourhoods of
`x` onto those of `f x`, such as a homeomorphism or an open embedding.

## Main results

* `exists_mem_nhds_subset_isConnected_sdiff_singleton_of_map_nhds_eq`: the transfer along such
  a map.
* `Homeomorph.exists_mem_nhds_subset_isConnected_sdiff_singleton_iff`: a homeomorphism keeps the
  property in both directions.
* `nhdsNE_neBot_of_exists_isConnected_sdiff_singleton`: a point with the property is not
  isolated.
-/

public section

open Set Filter Topology

variable {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]

/-- A point `x` with arbitrarily small neighbourhoods `V` such that `V \ {x}` is connected is not
isolated: its punctured neighbourhood filter is nontrivial. -/
theorem nhdsNE_neBot_of_exists_isConnected_sdiff_singleton {x : α}
    (hx : ∀ U ∈ 𝓝 x, ∃ V ∈ 𝓝 x, V ⊆ U ∧ IsConnected (V \ {x})) : (𝓝[≠] x).NeBot := by
  refine mem_closure_iff_nhdsWithin_neBot.1 (mem_closure_iff_nhds.2 fun U hU ↦ ?_)
  obtain ⟨V, -, hVU, hVc⟩ := hx U hU
  obtain ⟨y, hyV, hyx⟩ := hVc.nonempty
  exact ⟨y, hVU hyV, hyx⟩

/-- Let `f` be continuous and injective on a neighbourhood `s` of `x`, with `map f (𝓝 x) = 𝓝 (f x)`.
If `x` has arbitrarily small neighbourhoods `V` with `V \ {x}` connected, then so has `f x`. -/
theorem exists_mem_nhds_subset_isConnected_sdiff_singleton_of_map_nhds_eq {f : α → β} {x : α}
    {s : Set α} (hs : s ∈ 𝓝 x) (hfc : ContinuousOn f s) (hfi : InjOn f s)
    (hf : map f (𝓝 x) = 𝓝 (f x))
    (hx : ∀ U ∈ 𝓝 x, ∃ V ∈ 𝓝 x, V ⊆ U ∧ IsConnected (V \ {x})) :
    ∀ W ∈ 𝓝 (f x), ∃ V ∈ 𝓝 (f x), V ⊆ W ∧ IsConnected (V \ {f x}) := by
  intro W hW
  rw [← hf] at hW
  obtain ⟨V, hV, hVU, hVc⟩ := hx _ (inter_mem hW hs)
  have hVs : V ⊆ s := fun y hy ↦ (hVU hy).2
  refine ⟨f '' V, hf ▸ image_mem_map hV, (image_subset_iff.2 fun y hy ↦ (hVU hy).1), ?_⟩
  rw [← image_singleton, ← (hfi.mono hVs).image_sdiff_subset
    (singleton_subset_iff.2 (mem_of_mem_nhds hV))]
  exact hVc.image f (hfc.mono (sdiff_subset.trans hVs))

/-- A homeomorphism keeps the property of having arbitrarily small neighbourhoods with connected
punctures, in both directions. -/
theorem Homeomorph.exists_mem_nhds_subset_isConnected_sdiff_singleton_iff (h : α ≃ₜ β) (x : α) :
    (∀ W ∈ 𝓝 (h x), ∃ V ∈ 𝓝 (h x), V ⊆ W ∧ IsConnected (V \ {h x})) ↔
      ∀ U ∈ 𝓝 x, ∃ V ∈ 𝓝 x, V ⊆ U ∧ IsConnected (V \ {x}) := by
  refine ⟨fun hx ↦ ?_, exists_mem_nhds_subset_isConnected_sdiff_singleton_of_map_nhds_eq
    univ_mem h.continuous.continuousOn h.injective.injOn (h.map_nhds_eq x)⟩
  simpa using exists_mem_nhds_subset_isConnected_sdiff_singleton_of_map_nhds_eq
    univ_mem h.symm.continuous.continuousOn h.symm.injective.injOn (h.symm.map_nhds_eq (h x)) hx
