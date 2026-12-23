/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Topology.Constructions
import SymplecticGeometry.Topology.Constructions.RestrictPreimage

/-!
# Topologies that are a supremum of coinduced topologies

Let `f i : X i → Y` be a family of maps out of topological spaces. The finest topology on `Y`
for which every `f i` is continuous is `⨆ i, coinduced (f i) _`, the final topology of the
family. This file gives, for a space `Y` whose topology is equal to it, the open sets, the closed
sets and the continuous maps out of `Y` and out of a closed set of `Y`, read on the `X i`.
The hypothesis is an equation of topologies, so that a space whose topology is defined as such a
supremum gets these lemmas from the lemma that unfolds its definition.

When the index is a type, this topology is the one coinduced by the map `fun p ↦ f p.1 p.2` out
of the disjoint union `Σ i, X i` (`Topology.isCoinducing_sigma_iff_eq_iSup_coinduced`).

## Main results

* `isOpen_iff_of_eq_iSup_coinduced`, `isClosed_iff_of_eq_iSup_coinduced`: a set of `Y` is open,
  or closed, exactly when each of its preimages is.
* `continuous_iff_of_eq_iSup_coinduced`: a map out of `Y` is continuous exactly when each of its
  composites with the `f i` is.
* `IsClosed.continuous_iff_of_eq_iSup_coinduced`: the same for a map out of a closed set `s` of
  `Y`, composed with the restrictions `s.restrictPreimage (f i)`.
* `Topology.isCoinducing_sigma_iff_eq_iSup_coinduced`: the topology is coinduced from the
  disjoint union.
-/

public section

open Set Topology TopologicalSpace

variable {ι : Sort*} {X : ι → Type*} [∀ i, TopologicalSpace (X i)] {Y : Type*}
  [tY : TopologicalSpace Y] {f : ∀ i, X i → Y}

/-- In a space whose topology is the supremum of the topologies coinduced by maps `f i`, a set is
open exactly when its preimage under every `f i` is open. -/
theorem isOpen_iff_of_eq_iSup_coinduced (h : tY = ⨆ i, coinduced (f i) inferInstance)
    {s : Set Y} : IsOpen s ↔ ∀ i, IsOpen (f i ⁻¹' s) := by
  rw [h, isOpen_iSup_iff]
  exact forall_congr' fun _ ↦ isOpen_coinduced

/-- In a space whose topology is the supremum of the topologies coinduced by maps `f i`, a set is
closed exactly when its preimage under every `f i` is closed. -/
theorem isClosed_iff_of_eq_iSup_coinduced (h : tY = ⨆ i, coinduced (f i) inferInstance)
    {s : Set Y} : IsClosed s ↔ ∀ i, IsClosed (f i ⁻¹' s) := by
  simp only [← isOpen_compl_iff, isOpen_iff_of_eq_iSup_coinduced h, preimage_compl]

/-- On a space whose topology is the supremum of the topologies coinduced by maps `f i`, a map is
continuous exactly when its composite with every `f i` is continuous. -/
theorem continuous_iff_of_eq_iSup_coinduced (h : tY = ⨆ i, coinduced (f i) inferInstance)
    {Z : Type*} [TopologicalSpace Z] {g : Y → Z} : Continuous g ↔ ∀ i, Continuous (g ∘ f i) := by
  rw [h, continuous_iSup_dom]
  exact forall_congr' fun _ ↦ continuous_coinduced_dom

/-- Each map `f i` is continuous for a topology that is the supremum of the topologies coinduced
by the maps `f i`. -/
theorem continuous_of_eq_iSup_coinduced (h : tY = ⨆ i, coinduced (f i) inferInstance) (i : ι) :
    Continuous (f i) :=
  (continuous_iff_of_eq_iSup_coinduced h).1 continuous_id i

/-- On a closed set `s` of a space whose topology is the supremum of the topologies coinduced by
maps `f i`, with the subspace topology, a map `g` is continuous exactly when, for every `i`, its
composite with `s.restrictPreimage (f i) : f i ⁻¹' s → s` is continuous. -/
theorem IsClosed.continuous_iff_of_eq_iSup_coinduced
    (h : tY = ⨆ i, coinduced (f i) inferInstance) {s : Set Y} (hs : IsClosed s) {Z : Type*}
    [TopologicalSpace Z] {g : s → Z} :
    Continuous g ↔ ∀ i, Continuous (g ∘ s.restrictPreimage (f i)) :=
  hs.continuous_iff_forall_comp_restrictPreimage (continuous_of_eq_iSup_coinduced h)
    fun _ ↦ (isClosed_iff_of_eq_iSup_coinduced h).2

/-- The map `fun p ↦ f p.1 p.2` out of the disjoint union `Σ i, X i` is coinducing exactly when
the topology of `Y` is the supremum of the topologies coinduced by the maps `f i`. -/
theorem Topology.isCoinducing_sigma_iff_eq_iSup_coinduced {ι : Type*} {X : ι → Type*}
    [∀ i, TopologicalSpace (X i)] {f : ∀ i, X i → Y} :
    IsCoinducing (fun p : Σ i, X i ↦ f p.1 p.2) ↔ tY = ⨆ i, coinduced (f i) inferInstance := by
  have : coinduced (fun p : Σ i, X i ↦ f p.1 p.2) inferInstance =
      ⨆ i, coinduced (f i) inferInstance := by
    rw [instTopologicalSpaceSigma, coinduced_iSup]
    simp only [coinduced_compose, Function.comp_def]
  rw [← this]
  exact ⟨IsCoinducing.eq_coinduced, IsCoinducing.mk⟩

end
