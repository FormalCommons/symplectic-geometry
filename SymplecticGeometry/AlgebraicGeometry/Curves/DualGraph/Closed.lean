/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.AlgebraicGeometry.Curves.DualGraph.Basic
import TauCeti.Logic.Relation

/-!
# Sets of vertices of a dual graph closed under adjacency

A set of vertices of a dual graph that contains the other endpoint of every edge with an endpoint
in it is, unless it is empty, the set of all vertices, since the graph is connected. For two
vertices `v₁ ≠ v₂`, this says that if every node meeting `v₁` or `v₂` has both branches there,
then the graph has no other vertex, and the log-canonical degrees of `v₁` and `v₂` add up to
`2pₐ - 2 + n`. In the stable range `2pₐ - 2 + n > 0`, two such vertices therefore cannot both have
nonpositive log-canonical degree: two rational tails attached to each other, or two unmarked
rational bridges joined by two nodes, are never the whole graph.

## Main results

* `TauCeti.DualGraph.eq_univ_of_forall_endpoint_rev_mem`: a nonempty set of vertices that contains
  the other endpoint of each edge with an endpoint in it is the set of all vertices.
* `TauCeti.DualGraph.logCanonicalDegree_add_logCanonicalDegree_of_forall_endpoint_rev`: if every
  edge with an endpoint at `v₁` or `v₂` has its other endpoint at `v₁` or `v₂`, then the
  log-canonical degrees of `v₁ ≠ v₂` add up to `2pₐ - 2 + n`.

The second result adapts the argument of the private lemma `false_of_forall_endpoint_mem_pair` of
Tau Ceti's `DualGraph/Stabilization.lean`, stated here as an equality rather than as a
contradiction with the stable range, and through `Relation.forall_reflTransGen_iff` in place of an
induction along chains of adjacent vertices.

## References

* [F. F. Knudsen, *The projectivity of the moduli space of stable curves, II: The stacks
  `M_{g,n}`*, Math. Scand. 52 (1983), 161–199][Knudsen1983], §2, for the stable range of pointed
  curves, as cited in Tau Ceti's `DualGraph/Stabilization.lean`.
-/

public section

namespace TauCeti.DualGraph

open Finset

variable {ι : Type*} {G : DualGraph ι}

/-- **A set of vertices closed under adjacency is everything.** If a nonempty set of vertices
contains the other endpoint of every edge with an endpoint in it, it is the set of all vertices:
the graph is connected. -/
theorem eq_univ_of_forall_endpoint_rev_mem {S : Set G.Vertex} (hS : S.Nonempty)
    (h : ∀ e i, G.endpoint e i ∈ S → G.endpoint e i.rev ∈ S) : S = Set.univ := by
  by_contra hne
  obtain ⟨a, ha, b, hb, hab⟩ :=
    (Relation.forall_reflTransGen_iff G.Adj).mp G.reflTransGen_adj S hS hne
  obtain ⟨e, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := adj_iff.mp hab
  exacts [hb (h e 0 ha), hb (h e 1 ha)]

/-- **Two vertices closed under adjacency make up the whole graph.** If every edge with an
endpoint at `v₁` or `v₂` has its other endpoint at `v₁` or `v₂`, then, for `v₁ ≠ v₂`, the
log-canonical degrees of `v₁` and `v₂` add up to `2pₐ - 2 + n`. -/
theorem logCanonicalDegree_add_logCanonicalDegree_of_forall_endpoint_rev [Fintype ι]
    {v₁ v₂ : G.Vertex} (hne : v₁ ≠ v₂)
    (h : ∀ e i, G.endpoint e i = v₁ ∨ G.endpoint e i = v₂ →
      G.endpoint e i.rev = v₁ ∨ G.endpoint e i.rev = v₂) :
    G.logCanonicalDegree v₁ + G.logCanonicalDegree v₂ =
      2 * G.arithmeticGenus - 2 + Fintype.card ι := by
  have hS := eq_univ_of_forall_endpoint_rev_mem (S := {v₁, v₂}) (Set.insert_nonempty _ _) h
  have huniv : (univ : Finset G.Vertex) = {v₁, v₂} := by
    ext w
    simpa using Set.ext_iff.mp hS w
  rw [← G.sum_logCanonicalDegree, huniv, sum_pair hne]

end TauCeti.DualGraph

end
