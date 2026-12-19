/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Combinatorics.Graph.Serre.Between
public import TauCeti.Combinatorics.Graph.Serre.Degree
import TauCeti.Combinatorics.Graph.Serre.Leaf

/-!
# Leaves beyond a dart of a finite tree

In a tree with finitely many vertices, every dart `e` has a leaf beyond it: a vertex `w` of
degree one such that the path from the source of `e` to `w` crosses `e`
(`TauCeti.SerreGraph.IsTree.exists_crosses_and_degree_eq_one`). One takes for `w` a vertex beyond
`e` farthest from the source of `e`, from Tau Ceti's
`TauCeti.SerreGraph.IsTree.exists_mem_forall_tgt_notMem`; a second dart out of `w` would lead
neither back towards the source of `e` nor farther beyond `e`.

The proof adapts the leaf step of Tau Ceti's
`TauCeti.NodalGluing.Marking.exists_ne_apply_eq_of_isTree`, with the farthest vertex taken among
the vertices beyond `e`.

## Main results

* `TauCeti.SerreGraph.IsTree.exists_crosses_and_degree_eq_one`: beyond each dart of a finite tree
  lies a leaf.

## References

* J.-P. Serre, *Trees*, Chapter I, §2.2.
-/

public section

namespace TauCeti.SerreGraph

variable {Γ : SerreGraph}

/-- **A leaf beyond a dart of a finite tree.** In a tree with finitely many vertices, for every
dart `e` there is a vertex `w` of degree one such that the path from the source of `e` to `w`
crosses `e`. -/
theorem IsTree.exists_crosses_and_degree_eq_one [Finite Γ.V] (h : Γ.IsTree) (e : Γ.E) :
    ∃ w, Γ.Crosses (Γ.src e) w e ∧ Γ.degree w = 1 := by
  have hpath := h.nonempty_path
  obtain ⟨w, hw, g, hgw, hg⟩ := h.exists_mem_forall_tgt_notMem
    (S := {w | Γ.Crosses (Γ.src e) w e}) (not_crosses_self _ e)
    ⟨_, (h.isAcyclic.crosses_iff_mem_darts (Path.isReduced_toPath Γ (Γ.dart e))).2 (by simp)⟩
  refine ⟨w, hw, degree_eq_one_iff.2 ⟨g, hgw, fun d hd ↦ ?_⟩⟩
  -- Only the dart `g` leaves `w`: another one would lead back towards the source of `e`.
  by_contra hdg
  obtain ⟨hdv, hdS⟩ := hg d hd hdg
  refine (h.isAcyclic.crosses_or_crosses hw (hpath _ (Γ.tgt d))).elim hdS fun hc ↦ ?_
  have h1 : Γ.dist (Γ.tgt d) w ≤ 1 := by
    simpa [hd] using Γ.dist_src_tgt_le_one (Γ.rev d)
  refine (hc.isBetween_src.eq_or_eq_of_dist_le_one h1).elim (fun h ↦ hdv h.symm) fun h ↦ ?_
  exact not_crosses_self _ e (h ▸ hw)

end TauCeti.SerreGraph

end
