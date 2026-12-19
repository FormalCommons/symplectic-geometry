/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Combinatorics.Graph.Serre.Tree
import TauCeti.Combinatorics.Graph.Serre.Cycle.FiniteBasis

/-!
# Finite trees by counting edges

A connected Serre graph with finitely many darts is a tree exactly when it has one geometric edge
fewer than vertices (`TauCeti.SerreGraph.Connected.isTree_iff_card_geomEdge_add_one`). One
direction is Tau Ceti's `TauCeti.SerreGraph.IsTree.card_geomEdge_add_one`. For the other, the
Euler formula `TauCeti.SerreGraph.IsOrientation.finrank_cycleSpace_add_card` shows that the binary
cycle space vanishes, so that a spanning tree has no chord: it contains every dart, and the graph
is acyclic since the spanning tree is.

## Main results

* `TauCeti.SerreGraph.Connected.isTree_of_card_geomEdge_add_one`,
  `TauCeti.SerreGraph.Connected.isTree_iff_card_geomEdge_add_one`: a connected graph with finitely
  many darts is a tree exactly when it has one geometric edge fewer than vertices.

## References

* R. Diestel, *Graph Theory*, §1.5, Corollary 1.5.3.
-/

public section

namespace TauCeti.SerreGraph

variable {Γ : SerreGraph}

/-- **A connected graph with one geometric edge fewer than vertices is a tree**, when it has
finitely many darts. -/
theorem Connected.isTree_of_card_geomEdge_add_one [Finite Γ.E] (h : Γ.Connected)
    (hcard : Nat.card Γ.GeomEdge + 1 = Nat.card Γ.V) : Γ.IsTree := by
  have : Finite Γ.GeomEdge := Finite.of_surjective _ Γ.toGeomEdge_surjective
  have : Finite Γ.V := Nat.finite_of_card_ne_zero (by omega)
  obtain ⟨O, hO⟩ := Γ.exists_isOrientation
  obtain ⟨T⟩ := Γ.exists_spanningTree h
  have hfr := (T.isSpanningForest hO).finrank_cycleSpace
  have hE := hO.finrank_cycleSpace_add_card h
  rw [← Nat.card_congr (Equiv.ofBijective _ hO.bijective_toGeomEdge)] at hcard
  -- The spanning tree has no chord, so it contains every dart.
  have hchord : O \ (T.darts ∩ O) = ∅ := by
    have : Nat.card ↥(O \ (T.darts ∩ O)) = 0 := by omega
    exact Set.isEmpty_coe_sort.1 ((Nat.card_eq_zero.1 this).resolve_right
      (not_infinite_iff_finite.2 (Set.toFinite _)))
  have hO_sub : ∀ e ∈ O, e ∈ T.darts := fun e he ↦ by
    by_contra hT
    exact (Set.eq_empty_iff_forall_notMem.1 hchord) e ⟨he, fun h ↦ hT h.1⟩
  have hall : ∀ e, e ∈ T.darts := fun e ↦ by
    rcases hO.mem_or_rev_mem e with he | he
    · exact hO_sub e he
    · simpa using T.rev_mem _ (hO_sub _ he)
  refine (isTree_iff Γ).2 ⟨h, (isAcyclic_iff Γ).2 fun u p hp ↦ ?_⟩
  exact (Γ.isAcyclic_restrict_iff T.darts T.rev_mem).1 T.isTree.isAcyclic u p hp
    fun e _ ↦ hall e

/-- **A connected graph is a tree exactly when it has one geometric edge fewer than vertices**,
when it has finitely many vertices and darts. -/
theorem Connected.isTree_iff_card_geomEdge_add_one [Finite Γ.V] [Finite Γ.E] (h : Γ.Connected) :
    Γ.IsTree ↔ Nat.card Γ.GeomEdge + 1 = Nat.card Γ.V :=
  ⟨IsTree.card_geomEdge_add_one, h.isTree_of_card_geomEdge_add_one⟩

end TauCeti.SerreGraph

end
