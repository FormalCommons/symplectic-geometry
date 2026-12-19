/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.AlgebraicGeometry.Curves.NodalGluing.Connected
public import TauCeti.AlgebraicGeometry.Curves.NodalGluing.SerreGraph

/-!
# Connected Serre graphs and connected glued curves

A path in the Serre graph `serreGraph d` of a nodal curve is a chain of nodes, each crossed in
one of its two directions. So when the Serre graph is connected and every normalization
component is nonempty and preconnected, the glued curve is connected
(`TauCeti.NodalGluing.connectedSpace_gluedCurve_of_connected`), by Tau Ceti's
`TauCeti.NodalGluing.connectedSpace_gluedCurve_iff`. In particular the glued curve of a tree of
components is connected.

Conversely, a chain of nodes joining two components, which Tau Ceti's
`TauCeti.NodalGluing.reflTransGen_of_connectedSpace` gives on a connected glued curve, is a path in
the Serre graph, so the Serre graph of a connected glued curve is connected
(`TauCeti.NodalGluing.connected_serreGraph_of_connectedSpace`,
`TauCeti.NodalGluing.connected_serreGraph_iff_connectedSpace`).
-/

public section

namespace TauCeti.NodalGluing

variable {ι Flag : Type*} {X : ι → Type*} {d : FlagPairData ι Flag X}

/-- The half-edge `p` of the Serre graph ends at the component that carries the other side of its
node. -/
@[simp]
theorem serreGraph_tgt (p : Flag × Bool) : (serreGraph d).tgt p = (flagPoint d (p.1, !p.2)).1 :=
  (rfl)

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
    | false => exact .rel _ _ ⟨f, by simp [fstPoint_def, sndPoint_def]⟩
    | true => exact .symm _ _ (.rel _ _ ⟨f, by simp [fstPoint_def, sndPoint_def]⟩)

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
  refine (serreGraph d).connected_iff.2 ⟨((connectedSpace_gluedCurve_iff d).1 ‹_›).1,
    (serreGraph d).preconnected_iff.2 fun i j ↦ ?_⟩
  induction reflTransGen_of_connectedSpace (d := d) i j with
  | refl => exact ⟨.nil⟩
  | tail _ hbc ih =>
    obtain ⟨p⟩ := ih
    obtain ⟨f, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := hbc
    · exact ⟨p.cons ⟨(f, false), by rw [serreGraph_src, flagPoint_false, fstPoint_def],
        by rw [serreGraph_tgt, Bool.not_false, flagPoint_true, sndPoint_def]⟩⟩
    · exact ⟨p.cons ⟨(f, true), by rw [serreGraph_src, flagPoint_true, sndPoint_def],
        by rw [serreGraph_tgt, Bool.not_true, flagPoint_false, fstPoint_def]⟩⟩

/-- **The Serre graph is connected exactly when the glued curve is**, when every normalization
component is nonempty and preconnected. -/
theorem connected_serreGraph_iff_connectedSpace [∀ i, TopologicalSpace (X i)]
    [∀ i, PreconnectedSpace (X i)] [∀ i, Nonempty (X i)] :
    (serreGraph d).Connected ↔ ConnectedSpace (GluedCurve d) :=
  ⟨connectedSpace_gluedCurve_of_connected, fun _ ↦ connected_serreGraph_of_connectedSpace⟩

end TauCeti.NodalGluing

end
