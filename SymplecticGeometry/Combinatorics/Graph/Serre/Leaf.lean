/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Combinatorics.Graph.Serre.Between
public import TauCeti.Combinatorics.Graph.Serre.Degree
import SymplecticGeometry.Combinatorics.Graph.Serre.Between
import TauCeti.Combinatorics.Graph.Serre.Leaf

/-!
# Leaves of trees

In a tree with finitely many vertices, every dart `e` has a leaf beyond it: a vertex `w` of
degree one such that the path from the source of `e` to `w` crosses `e`
(`TauCeti.SerreGraph.IsTree.exists_crosses_and_degree_eq_one`). One takes for `w` a vertex beyond
`e` farthest from the source of `e`, from Tau Ceti's
`TauCeti.SerreGraph.IsTree.exists_mem_forall_tgt_notMem`; a second dart out of `w` would lead
neither back towards the source of `e` nor farther beyond `e`.

The proof adapts the leaf step of Tau Ceti's
`TauCeti.NodalGluing.Marking.exists_ne_apply_eq_of_isTree`, with the farthest vertex taken among
the vertices beyond `e`.

In any Serre graph, the vertices other than one from which at most one dart issues form a convex
set (`TauCeti.SerreGraph.isConvex_compl_singleton_of_subsingleton`), so that removing a leaf from
a tree leaves a tree, by Tau Ceti's `TauCeti.SerreGraph.IsTree.induce`.

## Main results

* `TauCeti.SerreGraph.IsTree.exists_crosses_and_degree_eq_one`: beyond each dart of a finite tree
  lies a leaf.
* `TauCeti.SerreGraph.isConvex_compl_singleton_of_subsingleton`: the vertices other than a leaf
  form a convex set.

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
    ⟨_, (h.isAcyclic.crosses_src_tgt_iff e).2 rfl⟩
  refine ⟨w, hw, degree_eq_one_iff.2 ⟨g, hgw, fun d hd ↦ ?_⟩⟩
  -- Only the dart `g` leaves `w`: another one would lead back towards the source of `e`.
  by_contra hdg
  obtain ⟨hdv, hdS⟩ := hg d hd hdg
  refine (h.isAcyclic.crosses_or_crosses hw (hpath _ (Γ.tgt d))).elim hdS fun hc ↦ ?_
  have h1 : Γ.dist (Γ.tgt d) w ≤ 1 := by
    simpa [hd] using Γ.dist_src_tgt_le_one (Γ.rev d)
  refine (hc.isBetween_src.eq_or_eq_of_dist_le_one h1).elim (fun h ↦ hdv h.symm) fun h ↦ ?_
  exact not_crosses_self _ e (h ▸ hw)

/-- **Removing a leaf leaves a convex set.** If at most one dart issues from the vertex `v`, the
other vertices form a convex set: a reduced path between two of them that entered `v` would have
to leave it along the reverse of the dart it came in by. -/
theorem isConvex_compl_singleton_of_subsingleton {v : Γ.V}
    (h : {e | Γ.src e = v}.Subsingleton) : Γ.IsConvex {v}ᶜ := by
  refine isConvex_iff.2 fun a ha b _ p hp e he hev ↦ ?_
  obtain ⟨q, r, rfl⟩ := Path.exists_eq_cons_comp_of_mem_darts Γ p he
  have hav : a ≠ Γ.src e := fun h ↦ ha (h.trans hev)
  -- The dart `f` before `e` on the path enters `v`, so its reverse leaves `v` and is `e`.
  obtain ⟨f, hf⟩ : ∃ f, (Path.darts Γ q).getLast? = some f := by
    cases hq : Path.darts Γ q with
    | nil => exact absurd (Path.eq_of_darts_eq_nil Γ q hq) hav
    | cons f l => exact ⟨_, List.getLast?_eq_some_getLast (List.cons_ne_nil f l)⟩
  have hft : Γ.tgt f = Γ.src e := Path.tgt_eq_of_mem_getLast?_darts Γ q hf
  have hred := (Path.isReduced_iff_isChain Γ _).1 (hp.of_comp_left Γ)
  rw [Path.darts_cons, List.isChain_append] at hred
  exact hred.2.2 f hf e (by simp) (h hev ((src_rev Γ f).trans (hft.trans hev)))

end TauCeti.SerreGraph

end
