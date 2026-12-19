/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Topology.MetricSpace.Closeds
import Mathlib.Topology.UniformSpace.HeineCantor
import TauCeti.Topology.MetricSpace.Closeds
import SymplecticGeometry.Topology.MetricSpace.HausdorffDistance

/-!
# Continuity of images of a compact set into `NonemptyCompacts`

Let `F : X → α → β` be continuous on `S ×ˢ K`, with `K` compact and `β` an emetric space. Then
the image `F x '' K` depends continuously on `x ∈ S` for the Hausdorff extended distance on
`TopologicalSpace.NonemptyCompacts β`
(`TopologicalSpace.NonemptyCompacts.continuousOn_of_coe_eq_image`): for `x` near `x₀` in `S`,
the maps `F x` and `F x₀` are uniformly close on `K` (`IsCompact.mem_uniformity_of_prod`), so
their images are close (`Metric.hausdorffEDist_image_le_of_forall_edist_le`).
-/

public section

open Set Filter Topology Metric

namespace TopologicalSpace.NonemptyCompacts

variable {X α β : Type*} [TopologicalSpace X] [TopologicalSpace α] [EMetricSpace β]

/-- Let `F : X → α → β` be continuous on `S ×ˢ K`, with `K` compact. A family `G` of nonempty
compact sets with `G x = F x '' K` for `x ∈ S` is continuous on `S` for the Hausdorff extended
distance. -/
theorem continuousOn_of_coe_eq_image {F : X → α → β} {K : Set α} {S : Set X}
    {G : X → NonemptyCompacts β} (hK : IsCompact K)
    (hF : ContinuousOn (Function.uncurry F) (S ×ˢ K))
    (hG : ∀ x ∈ S, (G x : Set β) = F x '' K) : ContinuousOn G S := by
  intro x₀ hx₀
  refine EMetric.tendsto_nhds.2 fun ε hε ↦ ?_
  obtain ⟨δ, hδ, hδε⟩ := exists_between hε
  obtain ⟨v, hv, hvK⟩ := hK.mem_uniformity_of_prod hF hx₀
    (edist_mem_uniformity hδ)
  filter_upwards [hv, self_mem_nhdsWithin] with x hxv hxS
  refine lt_of_le_of_lt ?_ hδε
  rw [TopologicalSpace.NonemptyCompacts.edist_eq]
  rw [hG x hxS, hG x₀ hx₀]
  exact hausdorffEDist_image_le_of_forall_edist_le fun a ha ↦ (hvK x hxv a ha).le

end TopologicalSpace.NonemptyCompacts

end
