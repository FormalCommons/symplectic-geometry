/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Combinatorics.Graph.Serre.Tree
public import TauCeti.Combinatorics.Graph.Serre.Subdivide
import Mathlib.Basic.Finite.Sum
import TauCeti.Combinatorics.Graph.Serre.Cycle.FiniteBasis

/-!
# Finite trees by counting edges

A connected Serre graph with finitely many darts is a tree exactly when it has one geometric edge
fewer than vertices (`TauCeti.SerreGraph.Connected.isTree_iff_card_geomEdge_add_one`). One
direction is Tau Ceti's `TauCeti.SerreGraph.IsTree.card_geomEdge_add_one`. For the other, Tau
Ceti's count of the darts of an orientation outside a spanning tree,
`TauCeti.SerreGraph.SpanningTree.card_diff_add_card`, shows that a spanning tree has no chord: it
contains every dart, and the graph is acyclic since the spanning tree is.

Subdividing an edge of a finite tree gives a tree (`TauCeti.SerreGraph.IsTree.subdivide`): the
subdivision is connected (Tau Ceti's `TauCeti.SerreGraph.Connected.subdivide`) and has one more
vertex and one more geometric edge.

## Main results

* `TauCeti.SerreGraph.Connected.isTree_of_card_geomEdge_add_one`,
  `TauCeti.SerreGraph.Connected.isTree_iff_card_geomEdge_add_one`: a connected graph with finitely
  many darts is a tree exactly when it has one geometric edge fewer than vertices.
* `TauCeti.SerreGraph.IsTree.subdivide`: subdividing an edge of a finite tree gives a tree.

## References

* [R. Diestel, *Graph Theory*, 5th ed., Graduate Texts in Mathematics 173, Springer
  (2017)][Diestel2017], §1.5, Corollary 1.5.3.
-/

public section

namespace TauCeti.SerreGraph

variable {Γ : SerreGraph}

/-- **A connected graph with one geometric edge fewer than vertices is a tree**, when it has
finitely many darts. -/
theorem Connected.isTree_of_card_geomEdge_add_one [Finite Γ.E] (h : Γ.Connected)
    (hcard : Nat.card Γ.GeomEdge + 1 = Nat.card Γ.V) : Γ.IsTree := by
  obtain ⟨O, hO⟩ := Γ.exists_isOrientation
  obtain ⟨T⟩ := Γ.exists_spanningTree h
  have hc := T.card_diff_add_card hO
  rw [← Nat.card_congr (Equiv.ofBijective _ hO.bijective_toGeomEdge)] at hcard
  -- The spanning tree has no chord, so it contains every dart.
  have hchord : IsEmpty ↥(O \ T.darts) :=
    (Nat.card_eq_zero.1 (by omega)).resolve_right (not_infinite_iff_finite.2 (Set.toFinite _))
  have hall : ∀ e, e ∈ T.darts := fun e ↦ by
    have hO_sub : ∀ e ∈ O, e ∈ T.darts := fun e he ↦ by
      by_contra hT
      exact hchord.false ⟨e, he, hT⟩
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

/-- **Subdividing an edge of a finite tree gives a tree.** -/
theorem IsTree.subdivide [Finite Γ.V] [DecidableEq Γ.E] (h : Γ.IsTree) (a : Γ.E) :
    (Γ.subdivide a).IsTree := by
  have := h.isAcyclic.finite_E
  have hcard := h.card_geomEdge_add_one
  have : Finite (Γ.subdivide a).E := inferInstanceAs (Finite (Γ.E ⊕ Bool))
  refine (h.connected.subdivide a).isTree_of_card_geomEdge_add_one ?_
  rw [card_subdivide_V, Nat.card_congr (Γ.subdivideGeomEdgeEquiv a), Finite.card_option, hcard]

end TauCeti.SerreGraph

end
