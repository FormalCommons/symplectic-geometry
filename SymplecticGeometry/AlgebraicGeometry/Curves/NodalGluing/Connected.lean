/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.AlgebraicGeometry.Curves.NodalGluing.Connected
public import TauCeti.AlgebraicGeometry.Curves.NodalGluing.SerreGraph
import SymplecticGeometry.AlgebraicGeometry.Curves.NodalGluing.SerreGraph
import SymplecticGeometry.Combinatorics.Graph.Serre.Tree
import TauCeti.Combinatorics.Graph.Serre.Card

/-!
# Connectedness of a glued curve and of its Serre graph

A path in the Serre graph `serreGraph d` of a nodal curve is a chain of nodes, each crossed in
one of its two directions. So when the Serre graph is connected and every normalization
component is nonempty and preconnected, the glued curve is connected
(`TauCeti.NodalGluing.connectedSpace_gluedCurve_of_connected`), by Tau Ceti's
`TauCeti.NodalGluing.connectedSpace_gluedCurve_iff`. In particular the glued curve of a tree of
components is connected.

Conversely, when the glued curve is connected and its components are nonempty and preconnected,
the Serre graph is connected (`TauCeti.NodalGluing.connected_serreGraph_of_connectedSpace`), by
Tau Ceti's `TauCeti.NodalGluing.reflTransGen_of_connectedSpace`, so that the two are equivalent
(`TauCeti.NodalGluing.connected_serreGraph_iff_connectedSpace`). The chain of nodes becomes a
path through Mathlib's `Relation.reflTransGen_le_of_le` and `Quiver.Reachable`, as in Tau Ceti's
`TauCeti.IsAncestor.nonempty_path`.

A connected Serre graph is a tree as soon as there is one flag pair fewer than components
(`TauCeti.NodalGluing.isTree_serreGraph_of_connected_of_natCard_add_one`, the converse of Tau
Ceti's `TauCeti.NodalGluing.natCard_add_one_of_isTree`), by the count of edges
`TauCeti.SerreGraph.Connected.isTree_of_card_geomEdge_add_one`. In particular this holds for the
Serre graph of a connected glued curve
(`TauCeti.NodalGluing.isTree_serreGraph_of_natCard_add_one`).
-/

public section

namespace TauCeti.NodalGluing

variable {ι Flag : Type*} {X : ι → Type*} {d : FlagPairData ι Flag X}

/-- A path in the Serre graph from `i` to `j` joins `i` to `j` by a chain of nodes, each crossed
from its first to its second component or back. -/
theorem eqvGen_of_path_serreGraph {i j : ι} (p : (serreGraph d).Path i j) :
    Relation.EqvGen (fun i j ↦ ∃ f, d.fst f = i ∧ d.snd f = j) i j := by
  induction p with
  | nil => exact .refl _
  | cons _ e ih =>
    obtain ⟨⟨f, b⟩, rfl, rfl⟩ := e
    refine ih.trans _ _ _ ?_
    cases b with
    | false => exact .rel _ _ ⟨f, (serreGraph_src_false f).symm, (serreGraph_tgt_false f).symm⟩
    | true =>
      exact .symm _ _ (.rel _ _ ⟨f, (serreGraph_tgt_true f).symm, (serreGraph_src_true f).symm⟩)

/-- **A connected Serre graph gives a connected glued curve**, when every normalization component
is nonempty and preconnected. -/
theorem connectedSpace_gluedCurve_of_connected [∀ i, TopologicalSpace (X i)]
    [∀ i, PreconnectedSpace (X i)] [∀ i, Nonempty (X i)] (h : (serreGraph d).Connected) :
    ConnectedSpace (GluedCurve d) :=
  have h := (serreGraph d).connected_iff.1 h
  (connectedSpace_gluedCurve_iff d).2 ⟨h.1, fun i j ↦
    eqvGen_of_path_serreGraph ((serreGraph d).preconnected_iff.1 h.2 i j).some⟩

/-- **A connected glued curve has a connected Serre graph**, when every normalization component is
nonempty and preconnected. -/
theorem connected_serreGraph_of_connectedSpace [∀ i, TopologicalSpace (X i)]
    [∀ i, PreconnectedSpace (X i)] [∀ i, Nonempty (X i)] [ConnectedSpace (GluedCurve d)] :
    (serreGraph d).Connected := by
  obtain ⟨⟨i₀⟩, -⟩ := (connectedSpace_gluedCurve_iff d).1 ‹_›
  refine (serreGraph d).connected_iff.2
    ⟨⟨i₀⟩, (serreGraph d).preconnected_of_forall_nonempty_path i₀ fun j ↦ ?_⟩
  -- Each node step of the chain is crossed by one of the two darts of its flag pair.
  refine Relation.reflTransGen_le_of_le (r := @Quiver.Reachable (serreGraph d).V _)
    (fun _ _ ⟨f, h⟩ ↦ ?_) i₀ j (reflTransGen_of_connectedSpace d i₀ j)
  obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := h
  · simpa only [serreGraph_src_false, serreGraph_tgt_false] using
      ((serreGraph d).dart (f, false)).reachable
  · simpa only [serreGraph_src_true, serreGraph_tgt_true] using
      ((serreGraph d).dart (f, true)).reachable

/-- **The Serre graph is connected exactly when the glued curve is**, when every normalization
component is nonempty and preconnected. -/
theorem connected_serreGraph_iff_connectedSpace [∀ i, TopologicalSpace (X i)]
    [∀ i, PreconnectedSpace (X i)] [∀ i, Nonempty (X i)] :
    (serreGraph d).Connected ↔ ConnectedSpace (GluedCurve d) :=
  ⟨connectedSpace_gluedCurve_of_connected, fun _ ↦ connected_serreGraph_of_connectedSpace⟩

/-- **A connected Serre graph with one flag pair fewer than components is a tree**, when there are
finitely many flag pairs. This is the converse of Tau Ceti's
`TauCeti.NodalGluing.natCard_add_one_of_isTree`. -/
theorem isTree_serreGraph_of_connected_of_natCard_add_one (hconn : (serreGraph d).Connected)
    [Finite Flag] (h : Nat.card Flag + 1 = Nat.card ι) : (serreGraph d).IsTree := by
  have : Finite (serreGraph d).E := inferInstanceAs (Finite (Flag × Bool))
  -- The darts of the Serre graph are the pairs of a flag pair and a branch.
  have hE : Nat.card (Flag × Bool) = 2 * Nat.card (serreGraph d).GeomEdge :=
    (serreGraph d).card_E_eq_two_mul_card_geomEdge
  have hV : Nat.card (serreGraph d).V = Nat.card ι := rfl
  rw [Nat.card_prod, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool] at hE
  exact hconn.isTree_of_card_geomEdge_add_one (by omega)

/-- **A connected curve with one flag pair fewer than components is a tree of components**: its
Serre graph is a tree, when its glued curve is connected, its normalization components are
nonempty and preconnected, and it has finitely many flag pairs. -/
theorem isTree_serreGraph_of_natCard_add_one [∀ i, TopologicalSpace (X i)]
    [∀ i, PreconnectedSpace (X i)] [∀ i, Nonempty (X i)] [ConnectedSpace (GluedCurve d)]
    [Finite Flag] (h : Nat.card Flag + 1 = Nat.card ι) : (serreGraph d).IsTree :=
  isTree_serreGraph_of_connected_of_natCard_add_one connected_serreGraph_of_connectedSpace h

end TauCeti.NodalGluing

end
