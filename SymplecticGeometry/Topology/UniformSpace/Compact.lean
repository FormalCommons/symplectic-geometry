/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Topology.MetricSpace.Defs
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.Order.Compact

/-!
# Neighbourhoods of the diagonal of a compact space

On a compact space `X`, Mathlib's `nhdsSet_diagonal_eq_uniformity` says that the neighbourhoods
of the diagonal of `X × X` are the entourages of the unique uniform structure. This file gives
the form of that fact used when distances in `X` are read through a continuous injective map
`e : X → F` into a metric space: every neighbourhood of the diagonal contains the pairs `(a, b)`
with `dist (e a) (e b) < ε`, for some `ε > 0`. The proof takes the positive minimum of this
distance on the compact set of pairs outside the interior of the neighbourhood.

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
  have hdiag : diagonal X ⊆ interior W := subset_interior_iff_mem_nhdsSet.2 hW
  suffices ∃ ε > 0, ∀ a b, dist (e a) (e b) < ε → (a, b) ∈ interior W from
    this.imp fun _ ⟨hε, h⟩ ↦ ⟨hε, fun a b hab ↦ interior_subset (h a b hab)⟩
  rcases (interior W)ᶜ.eq_empty_or_nonempty with hK | hK
  · exact ⟨1, one_pos, fun a b _ ↦ by simpa using congrArg ((a, b) ∈ ·) hK⟩
  have hd : Continuous fun p : X × X ↦ dist (e p.1) (e p.2) := by fun_prop
  obtain ⟨p, hpK, hp⟩ :=
    isOpen_interior.isClosed_compl.isCompact.exists_isMinOn hK hd.continuousOn
  have hpos : 0 < dist (e p.1) (e p.2) :=
    dist_pos.2 fun h ↦ hpK (hdiag (he' h))
  refine ⟨_, hpos, fun a b hab ↦ ?_⟩
  by_contra hmem
  exact (hp hmem).not_gt hab

end
