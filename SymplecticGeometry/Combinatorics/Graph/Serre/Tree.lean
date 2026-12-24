/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Combinatorics.Graph.Serre.Between
public import TauCeti.Combinatorics.Graph.Serre.Tree
import SymplecticGeometry.Combinatorics.Graph.Serre.Between
import TauCeti.Combinatorics.Graph.Serre.Card
import TauCeti.Combinatorics.Graph.Serre.Cycle.FiniteBasis

/-!
# Finite trees by counting edges

A connected Serre graph with finitely many darts is a tree exactly when it has one geometric edge
fewer than vertices (`TauCeti.SerreGraph.Connected.isTree_iff_card_geomEdge_add_one`). One
direction is Tau Ceti's `TauCeti.SerreGraph.IsTree.card_geomEdge_add_one`. For the other, Tau
Ceti's count of the darts of an orientation outside a spanning tree,
`TauCeti.SerreGraph.SpanningTree.card_diff_add_card`, shows that a spanning tree has no chord: it
contains every dart, and the graph is acyclic since the spanning tree is.

In a finite tree, the darts that issue from the vertices outside a convex set `C` number at most
twice those vertices (`TauCeti.SerreGraph.IsTree.card_src_notMem_le`). For `C` empty this is the
count of edges of a finite tree. Otherwise fix a vertex `c` of `C`. By Tau Ceti's
`TauCeti.SerreGraph.IsAcyclic.crosses_or_crosses`, a dart issuing outside `C` is either crossed
from its source to `c`, or its reverse is crossed from its target to `c`, and then its target lies
outside `C` too, since `C` is convex. In a tree, a dart crossed to `c` is determined by its source
(`TauCeti.SerreGraph.IsAcyclic.eq_of_crosses_of_src_eq`).

## Main results

* `TauCeti.SerreGraph.Connected.isTree_of_card_geomEdge_add_one`,
  `TauCeti.SerreGraph.Connected.isTree_iff_card_geomEdge_add_one`: a connected graph with finitely
  many darts is a tree exactly when it has one geometric edge fewer than vertices.
* `TauCeti.SerreGraph.IsTree.card_src_notMem_le`: in a finite tree, the darts that issue from the
  vertices outside a convex set number at most twice those vertices.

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

/-- **Darts issuing outside a convex set of a finite tree.** In a tree with finitely many
vertices, the darts that issue from the vertices outside a convex set `C` number at most twice
those vertices. -/
theorem IsTree.card_src_notMem_le [Finite Γ.V] (h : Γ.IsTree) {C : Set Γ.V} (hC : Γ.IsConvex C) :
    Nat.card {e // Γ.src e ∉ C} ≤ 2 * Nat.card {v // v ∉ C} := by
  rcases C.eq_empty_or_nonempty with rfl | ⟨c, hc⟩
  · -- Without `C`, every dart counts, and a finite tree has fewer geometric edges than vertices.
    have h1 := h.card_geomEdge_add_one
    have h2 := Γ.card_E_eq_two_mul_card_geomEdge
    rw [Nat.card_congr (Equiv.subtypeUnivEquiv fun e ↦ Set.notMem_empty (Γ.src e)),
      Nat.card_congr (Equiv.subtypeUnivEquiv fun v ↦ Set.notMem_empty v)]
    omega
  -- A dart issuing outside `C` that is not crossed from its source to `c` has its reverse crossed
  -- from its target to `c`, and its target lies outside `C`.
  have hrev {e : Γ.E} (he : Γ.src e ∉ C) (hd : ¬Γ.Crosses (Γ.src e) c e) :
      Γ.Crosses (Γ.tgt e) c (Γ.rev e) ∧ Γ.tgt e ∉ C := by
    have hcr := (h.isAcyclic.crosses_or_crosses (crosses_src_tgt (h.isAcyclic.src_ne_tgt e))
      (h.nonempty_path _ c)).resolve_left hd
    exact ⟨crosses_rev.2 hcr, fun ht ↦ he (hC.mem_of_isBetween hc ht hcr.isBetween_src)⟩
  classical
  let F : {e // Γ.src e ∉ C} → {v // v ∉ C} × Bool := fun e ↦
    if hd : Γ.Crosses (Γ.src e.val) c e.val then (⟨_, e.property⟩, true)
    else (⟨_, (hrev e.property hd).2⟩, false)
  have hF : Function.Injective F := by
    rintro ⟨e, he⟩ ⟨e', he'⟩ hee
    simp only [F] at hee
    split_ifs at hee with hd hd' hd' <;>
      simp only [Prod.mk.injEq, Subtype.mk.injEq, reduceCtorEq, and_false, and_true] at hee
    · exact Subtype.ext (h.isAcyclic.eq_of_crosses_of_src_eq hd hd' hee)
    · -- The reversed darts issue from the common target and are both crossed to `c`.
      exact Subtype.ext (Γ.rev_injective (h.isAcyclic.eq_of_crosses_of_src_eq (hrev he hd).1
        (hrev he' hd').1 (by rw [src_rev, src_rev, hee])))
  have := Nat.card_le_card_of_injective F hF
  rwa [Nat.card_prod, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool, mul_comm] at this

end TauCeti.SerreGraph

end
