/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Topology.ClusterPt
public import Mathlib.Topology.Separation.Hausdorff
import TauCeti.Topology.Compactness.Compact

/-!
# Cluster points along a product with a compact set

Let `K` be a compact set and `f : α × β → X` a map to a Hausdorff space that converges to `g t`
along `l ×ˢ 𝓝 t` for every `t ∈ K`. Then the cluster points of `f` along `l ×ˢ 𝓟 K` are exactly
the points of `g '' K`.

## Main results

* `mapClusterPt_prod_principal_iff`: the cluster points of `f` along `l ×ˢ 𝓟 K` are the points
  of `g '' K`.
-/

public section

open Filter Set Topology

/-- Let `K` be compact and `X` Hausdorff, and let `f : α × β → X` converge to `g t` along
`l ×ˢ 𝓝 t` for every `t ∈ K`, where `l` is nontrivial. Then the cluster points of `f` along
`l ×ˢ 𝓟 K` are exactly the points of `g '' K`. -/
theorem mapClusterPt_prod_principal_iff {α β X : Type*} [TopologicalSpace β]
    [TopologicalSpace X] [T2Space X] {l : Filter α} [l.NeBot] {K : Set β} (hK : IsCompact K)
    {f : α × β → X} {g : β → X} (h : ∀ t ∈ K, Tendsto f (l ×ˢ 𝓝 t) (𝓝 (g t))) (y : X) :
    MapClusterPt y (l ×ˢ 𝓟 K) f ↔ y ∈ g '' K := by
  refine ⟨fun hy ↦ ?_, ?_⟩
  · -- along an ultrafilter that clusters at `y`, the coordinate in `K` has a limit by compactness
    obtain ⟨U, hU, hUy⟩ := mapClusterPt_iff_ultrafilter.1 hy
    obtain ⟨t, ht, hUt⟩ := hK.exists_tendsto_of_eventually_mem (u := Prod.snd)
      (tendsto_principal.1 (le_prod.1 hU).2)
    exact ⟨t, ht, tendsto_nhds_unique
      ((h t ht).mono_left (le_prod.2 ⟨(le_prod.1 hU).1, hUt⟩)) hUy⟩
  · rintro ⟨t, ht, rfl⟩
    exact (((h t ht).comp (tendsto_id.prodMk tendsto_const_nhds)).mapClusterPt).of_comp
      (tendsto_id.prodMk (tendsto_principal.2 (Eventually.of_forall fun _ ↦ ht)))

end
