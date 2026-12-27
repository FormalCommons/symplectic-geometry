/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Topology.MetricSpace.Defs
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.UniformSpace.Compact

/-!
# Neighbourhoods of the diagonal of a compact space

On a compact space `X`, Mathlib's `nhdsSet_diagonal_eq_uniformity` says that the neighbourhoods
of the diagonal of `X × X` are the entourages of the unique uniform structure. This file gives
the form of that fact used when distances in `X` are read through a continuous injective map
`e : X → F` into a metric space: every neighbourhood of the diagonal contains the pairs `(a, b)`
with `dist (e a) (e b) < ε`, for some `ε > 0`. It is `nhdsSet_diagonal_eq_uniformity` for the
metric on `X` pulled back along `e` by `Topology.IsEmbedding.comapMetricSpace`, which induces the
topology of `X` because `e` is a closed embedding.

## Main results

* `exists_pos_forall_dist_lt_imp_mem_of_mem_nhdsSet`: every neighbourhood of the diagonal of a
  compact space contains the pairs whose images under a continuous injective map into a metric
  space are `ε`-close, for some `ε > 0`.
-/

public section

open Set Function Topology

variable {X F : Type*} [TopologicalSpace X]

/-- On a compact space `X`, every neighbourhood `W` of the diagonal of `X × X` contains, for some
`ε > 0`, every pair `(a, b)` whose images under a continuous injective map `e` into a metric
space are at distance less than `ε`. -/
theorem exists_pos_forall_dist_lt_imp_mem_of_mem_nhdsSet [CompactSpace X] [MetricSpace F]
    {W : Set (X × X)} (hW : W ∈ 𝓝ˢ (diagonal X)) {e : X → F} (he : Continuous e)
    (he' : Injective e) : ∃ ε > 0, ∀ a b, dist (e a) (e b) < ε → (a, b) ∈ W := by
  let _ := (he.isClosedEmbedding he').isEmbedding.comapMetricSpace e
  rw [nhdsSet_diagonal_eq_uniformity, Metric.mem_uniformity_dist] at hW
  exact hW.imp fun _ ⟨hε, h⟩ ↦ ⟨hε, fun _ _ hab ↦ h hab⟩

end
