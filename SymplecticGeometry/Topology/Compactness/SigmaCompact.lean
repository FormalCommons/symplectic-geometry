/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Topology.Compactness.SigmaCompact
import TauCeti.Topology.Compactness.SigmaCompact

/-!
# σ-compact open neighbourhoods of compact sets

In a locally compact space, a compact set `K` contained in an open set `U` has an open
neighbourhood inside `U` that is σ-compact
(`IsCompact.exists_isOpen_isSigmaCompact_subset`). This adds `V ⊆ U` to Tau Ceti's
`IsCompact.exists_isOpen_isSigmaCompact_superset`, and is proved by applying that lemma in the
subspace `U`, which is locally compact since it is open. No separation axiom is needed.

## Main results

* `IsCompact.exists_isOpen_isSigmaCompact_subset`: in a locally compact space, a compact set has
  σ-compact open neighbourhoods inside any open set that contains it.
-/

public section

open Set

variable {X : Type*} [TopologicalSpace X]

/-- In a locally compact space, a compact set `K` inside an open set `U` has an open
neighbourhood `V ⊆ U` that is σ-compact. -/
theorem IsCompact.exists_isOpen_isSigmaCompact_subset [LocallyCompactSpace X] {K U : Set X}
    (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ V, IsOpen V ∧ K ⊆ V ∧ V ⊆ U ∧ IsSigmaCompact V := by
  have : LocallyCompactSpace U := hU.locallyCompactSpace
  obtain ⟨V, hV, hσ, hKV⟩ := (hU.isOpenEmbedding_subtypeVal.isInducing.isCompact_preimage'
    hK (by simpa using hKU)).exists_isOpen_isSigmaCompact_superset
  exact ⟨(↑) '' V, hU.isOpenMap_subtypeVal V hV, fun x hx ↦ ⟨⟨x, hKU hx⟩, hKV hx, rfl⟩,
    fun _ ⟨x, _, hx⟩ ↦ hx ▸ x.property, hσ.image continuous_subtypeVal⟩
