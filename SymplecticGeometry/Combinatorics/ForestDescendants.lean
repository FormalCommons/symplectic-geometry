/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import TauCeti.Combinatorics.DepthFirstForest.Basic
import SymplecticGeometry.Combinatorics.ParentForest

/-!
# Sums over the descendants of a vertex of a forest

A map `parent : V → Option V` describes a forest on `V`, and `TauCeti.IsAncestor parent a d` says
that `d` is a descendant of `a`. If the relation "`i` is a child of `j`" is well founded, the
descendants of `a` are `a` itself and the descendants of its children, and those of two distinct
children are disjoint (`SymplecticGeometry.eq_of_isAncestor_of_parent_eq_some`), while `a` is a
descendant of none of its children, as that would be a cycle of parents. So, on a finite type, a
sum over the descendants of `a` splits child by child. This is what an induction from the leaves
of a forest needs, to add up the quantities of a vertex and of all the vertices below it.

## Main results

* `SymplecticGeometry.sum_isAncestor_eq_add_sum_sum`: a sum over the descendants of a vertex is
  its term at the vertex plus the sums over the descendants of its children.
-/

public section

namespace SymplecticGeometry

open TauCeti

variable {V : Type*}

/-- **A sum over the descendants of a vertex, child by child.** On a finite type, if the relation
"`i` is a child of `j`" given by `parent` is well founded, the sum of `F` over the descendants of
`a` is `F a` plus, over the children `b` of `a`, the sums of `F` over the descendants of `b`. -/
theorem sum_isAncestor_eq_add_sum_sum {M : Type*} [AddCommMonoid M] [Fintype V] [DecidableEq V]
    {parent : V → Option V} [DecidableRel (IsAncestor parent)]
    (h : WellFounded fun i j ↦ parent i = some j) (a : V) (F : V → M) :
    ∑ d with IsAncestor parent a d, F d =
      F a + ∑ b with parent b = some a, ∑ d with IsAncestor parent b d, F d := by
  -- The descendants of `a` are `a` and the descendants of its children.
  have hset : ({d | IsAncestor parent a d} : Finset V) =
      insert a (({b | parent b = some a} : Finset V).biUnion
        fun b ↦ ({d | IsAncestor parent b d} : Finset V)) := by
    ext d
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_biUnion]
    rw [isAncestor_def, Relation.ReflTransGen.cases_head_iff, eq_comm]
    simp only [isAncestor_def]
  rw [hset, Finset.sum_insert, Finset.sum_biUnion]
  · -- The descendants of two distinct children are disjoint.
    intro b hb b' hb' hne
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hb hb'
    refine Finset.disjoint_left.2 fun d hd hd' ↦ hne ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd hd'
    exact eq_of_isAncestor_of_parent_eq_some h hb hb' hd hd'
  · -- `a` is no descendant of its child `b`, since that would be a cycle.
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, not_exists,
      not_and]
    intro b hb hba
    exact h.transGen.irrefl.irrefl b
      (.head' hb (Relation.reflTransGen_swap.1 (isAncestor_def.1 hba)))

end SymplecticGeometry

end
