/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.AlgebraicGeometry.Curves.NodalGluing.Connected
public import TauCeti.AlgebraicGeometry.Curves.NodalGluing.SerreGraph

/-!
# Connected Serre graphs give connected glued curves

A path in the Serre graph `serreGraph d` of a nodal curve is a chain of nodes, each crossed in
one of its two directions. So when the Serre graph is connected and every normalization
component is nonempty and preconnected, the glued curve is connected
(`TauCeti.NodalGluing.connectedSpace_gluedCurve_of_connected`), by Tau Ceti's
`TauCeti.NodalGluing.connectedSpace_gluedCurve_iff`. In particular the glued curve of a tree of
components is connected.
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
    obtain ⟨e, hs, ht⟩ := e
    have hs := (serreGraph_src (d := d) e).symm.trans hs
    have ht := ((serreGraph_src (d := d) (e.1, !e.2)).symm.trans
      (congrArg _ (serreGraph_rev (d := d) e).symm)).trans ((SerreGraph.tgt_def _ e).symm.trans ht)
    obtain ⟨f, b⟩ := e
    refine ih.trans _ _ _ ?_
    cases b with
    | false =>
      simp only [flagPoint_false, Bool.not_false, flagPoint_true, fstPoint_def,
        sndPoint_def] at hs ht
      exact .rel _ _ ⟨f, hs, ht⟩
    | true =>
      simp only [flagPoint_true, Bool.not_true, flagPoint_false, fstPoint_def,
        sndPoint_def] at hs ht
      exact .symm _ _ (.rel _ _ ⟨f, ht, hs⟩)

/-- **A connected Serre graph gives a connected glued curve**, when every normalization component
is nonempty and preconnected. -/
theorem connectedSpace_gluedCurve_of_connected [∀ i, TopologicalSpace (X i)]
    [∀ i, PreconnectedSpace (X i)] [∀ i, Nonempty (X i)] (h : (serreGraph d).Connected) :
    ConnectedSpace (GluedCurve d) :=
  have h := (serreGraph d).connected_iff.1 h
  (connectedSpace_gluedCurve_iff d).2 ⟨h.1, fun i j ↦
    eqvGen_of_path_serreGraph ((serreGraph d).preconnected_iff.1 h.2 i j).some⟩

end TauCeti.NodalGluing

end
