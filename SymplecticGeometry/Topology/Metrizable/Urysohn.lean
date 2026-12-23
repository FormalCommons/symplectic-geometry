/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Topology.Metrizable.Basic
import Mathlib.Topology.Metrizable.Urysohn
import SymplecticGeometry.Topology.Bases

/-!
# Pseudo-metrizable neighbourhoods of compact sets

In a regular space where every point of a compact set `K` has a second countable open
neighbourhood, `K` lies in an open set that is pseudo-metrizable
(`IsCompact.exists_isOpen_superset_pseudoMetrizableSpace`). Such neighbourhoods give a second
countable open set `U ⊇ K` (`IsLindelof.exists_opens_secondCountableTopology`); as a subspace,
`U` is regular, so Urysohn's metrization theorem (Mathlib's
`TopologicalSpace.PseudoMetrizableSpace.of_regularSpace_secondCountableTopology`) makes it
pseudo-metrizable.

This holds in particular in a locally compact Hausdorff space, which is regular.
-/

public section

open Set TopologicalSpace

/-- In a regular space, a compact set `K` each of whose points has a second countable open
neighbourhood lies in a pseudo-metrizable open set. -/
theorem IsCompact.exists_isOpen_superset_pseudoMetrizableSpace {X : Type*} [TopologicalSpace X]
    [RegularSpace X] {K : Set X} (hK : IsCompact K)
    (h : ∀ x ∈ K, ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ SecondCountableTopology V) :
    ∃ U : Set X, IsOpen U ∧ K ⊆ U ∧ PseudoMetrizableSpace U := by
  obtain ⟨U, hKU, -, _⟩ :=
    hK.isLindelof.exists_opens_secondCountableTopology isOpen_univ (subset_univ K) h
  exact ⟨U, U.isOpen, hKU, inferInstance⟩

end
