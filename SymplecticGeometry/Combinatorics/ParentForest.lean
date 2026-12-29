/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

import Mathlib.Data.Set.Finite.Basic
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.SetTheory.Cardinal.NatCard
public import TauCeti.Combinatorics.DepthFirstForest.Basic
import TauCeti.Order.WellFounded.Basic

/-!
# Roots of a finite forest given by a parent map

A map `parent : V → Option V` describes a forest on `V`: `parent v = some u` says that `u` is the
parent of `v`, and `parent v = none` that `v` is a root. Tau Ceti's `TauCeti.IsAncestor parent`
is the reflexive transitive closure of the relation "is the parent of".

On a finite type, if the relation "`i` is a child of `j`" is well founded, that is if there are
no cycles of parents, then every vertex has a root among its ancestors.

The proof applies Tau Ceti's `WellFounded.exists_mem_forall_not_rel` to the finite set of
ancestors of the vertex. Dually, under the same well-foundedness, on any type, every vertex has
among its descendants a leaf, a vertex that is no vertex's parent: a minimal element of the set of
its descendants for the child relation (Mathlib's `WellFounded.has_min`).

Under the same hypotheses, following the parent map from a vertex, as the iterates of
`fun o ↦ o.bind parent` on `some v`, reaches `none` within `Nat.card V` steps: the vertices met on
the way are pairwise distinct, since a repetition would be a cycle of parents.

The file also compares numbers of children, `Nat.card {b // parent b = some j}`. Along one
injective map from the children of `i` to those of `i'`, this is Mathlib's
`Nat.card_le_card_of_injective` applied to `Subtype.coind`; the case of a map given by cases on a
predicate is stated here.

Two children of one vertex are never both ancestors of a third vertex: of two ancestors of a
vertex one is an ancestor of the other, and a child that is an ancestor of its sibling would be
an ancestor of its own parent, a cycle.

So, on a finite type, a sum over the descendants of a vertex splits child by child: the
descendants of `a` are `a` itself and the descendants of its children, those of two distinct
children are disjoint, and `a` is a descendant of none of its children. This is what an induction
from the leaves of a forest needs, to add up the quantities of a vertex and of all the vertices
below it.

## Main results

* `TauCeti.IsAncestor.map`: a map that respects the parents respects ancestors.
* `TauCeti.IsAncestor.total`: the ancestors of a vertex form a chain, since each vertex has at
  most one parent (Mathlib's `Relation.ReflTransGen.total_of_right_unique`).
* `TauCeti.IsAncestor.eq_of_parent_eq_none`: a vertex without a parent is its only ancestor.
* `TauCeti.isAncestor_iff_eq_or_exists_parent_eq_some`: the descendants of a vertex are the
  vertex itself and the descendants of its children.
* `SymplecticGeometry.exists_isAncestor_parent_eq_none`: on a finite type, under a well-founded
  child relation, every vertex has an ancestor without a parent.
* `SymplecticGeometry.isAncestor_of_forall_parent_eq_none_imp_eq`: on a finite type, under a
  well-founded child relation, a vertex that is the only one without a parent is an ancestor of
  every vertex.
* `SymplecticGeometry.exists_isAncestor_forall_parent_ne`: under a well-founded child relation,
  every vertex has a descendant that is no vertex's parent.
* `SymplecticGeometry.wellFounded_parent_of_parent_eq_some_imp`: if a map sends each child of a
  vertex for a parent map on `V` to a child of its image for a parent map on `W` whose child
  relation is well founded, the child relation on `V` is well founded.
* `SymplecticGeometry.transGen_of_iterate_bind_eq_some`: a vertex reached from `w` by following
  the parent map for at least one step is related to `w` by the transitive closure of the child
  relation.
* `SymplecticGeometry.iterate_bind_parent_eq_none`: on a finite type, under a well-founded child
  relation, following the parent map from any vertex reaches `none` within `Nat.card V` steps.
* `SymplecticGeometry.two_le_natCard_of_parent_eq_some`: on a finite type, a vertex with two
  distinct children has at least two children.
* `SymplecticGeometry.natCard_parent_eq_some_le_of_injective_of_ne`: a vertex `i'` of a forest on
  a finite type has at least as many children as a vertex `i` of another forest when two
  injective maps with disjoint ranges, defined on complementary sets of vertices, send the
  children of `i` to children of `i'`.
* `SymplecticGeometry.eq_of_isAncestor_of_parent_eq_some`: under a well-founded child relation,
  two children of one vertex with a common descendant are equal.
* `SymplecticGeometry.not_isAncestor_of_parent_eq_some`: under a well-founded child relation, a
  vertex is not a descendant of any of its children.
* `SymplecticGeometry.prod_isAncestor_eq_mul_prod_prod`,
  `SymplecticGeometry.sum_isAncestor_eq_add_sum_sum`: on a finite type, under a well-founded child
  relation, a product (a sum) over the descendants of a vertex is its term at the vertex times
  (plus) the products (the sums) over the descendants of its children.
* `SymplecticGeometry.prod_eq_prod_parent_eq_none_prod_isAncestor`,
  `SymplecticGeometry.sum_eq_sum_parent_eq_none_sum_isAncestor`: on a finite type, under a
  well-founded child relation, a product (a sum) over all vertices is the product (the sum), over
  the roots, of the products (the sums) over their descendants.
-/

public section

namespace TauCeti

variable {V W : Type*} {parent : V → Option V} {u u' v : V}

/-- A map that sends the parent of each vertex to the parent of its image sends ancestors to
ancestors. -/
theorem IsAncestor.map {parent' : W → Option W} (f : V → W)
    (hf : ∀ a b, parent b = some a → parent' (f b) = some (f a)) (h : IsAncestor parent u v) :
    IsAncestor parent' (f u) (f v) :=
  isAncestor_def.2 (Relation.ReflTransGen.lift f (fun a b ↦ hf a b) _ _ (isAncestor_def.1 h))

/-- **The ancestors of a vertex form a chain**: of two ancestors of one vertex, one is an
ancestor of the other. -/
theorem IsAncestor.total (hu : IsAncestor parent u v) (hu' : IsAncestor parent u' v) :
    IsAncestor parent u u' ∨ IsAncestor parent u' u := by
  have hr : Relator.RightUnique fun b a ↦ parent b = some a :=
    fun _ _ _ h h' ↦ Option.some_injective _ (h.symm.trans h')
  exact (Relation.ReflTransGen.total_of_right_unique hr
    (Relation.reflTransGen_swap.2 (isAncestor_def.1 hu))
    (Relation.reflTransGen_swap.2 (isAncestor_def.1 hu'))).symm.imp
    (fun h ↦ isAncestor_def.2 (Relation.reflTransGen_swap.1 h))
    fun h ↦ isAncestor_def.2 (Relation.reflTransGen_swap.1 h)

/-- A vertex without a parent is its only ancestor. -/
theorem IsAncestor.eq_of_parent_eq_none (h : IsAncestor parent u v) (hv : parent v = none) :
    u = v := by
  rcases isAncestor_iff_eq_or_exists.1 h with h | ⟨p, hp, -⟩
  exacts [h, by simp [hv] at hp]

/-- `u` is an ancestor of `v` exactly when `u = v` or some child of `u` is an ancestor of `v`. -/
theorem isAncestor_iff_eq_or_exists_parent_eq_some :
    IsAncestor parent u v ↔ u = v ∨ ∃ c, parent c = some u ∧ IsAncestor parent c v := by
  rw [isAncestor_def, Relation.ReflTransGen.cases_head_iff, eq_comm]
  simp only [isAncestor_def]

end TauCeti

namespace SymplecticGeometry

open TauCeti

variable {V : Type*}

/-- On a finite type, if the relation "`i` is a child of `j`" given by `parent` is well founded,
then every vertex `v` has an ancestor `r` without a parent. -/
theorem exists_isAncestor_parent_eq_none [Finite V] {parent : V → Option V}
    (h : WellFounded fun i j ↦ parent i = some j) (v : V) :
    ∃ r, parent r = none ∧ IsAncestor parent r v := by
  obtain ⟨r, hr, hmin⟩ := h.exists_mem_forall_not_rel (s := {j | IsAncestor parent j v})
    (Set.toFinite _) ⟨v, .rfl⟩
  refine ⟨r, ?_, hr⟩
  cases hp : parent r with
  | none => rfl
  | some j => exact absurd hp (hmin j (IsAncestor.head hp hr))

/-- On a finite type, if the relation "`i` is a child of `j`" given by `parent` is well founded
and `r` is the only vertex without a parent, then `r` is an ancestor of every vertex. -/
theorem isAncestor_of_forall_parent_eq_none_imp_eq [Finite V] {parent : V → Option V}
    (h : WellFounded fun i j ↦ parent i = some j) {r : V}
    (hr : ∀ i, parent i = none → i = r) (v : V) : IsAncestor parent r v := by
  obtain ⟨r', hr', hr'v⟩ := exists_isAncestor_parent_eq_none h v
  rwa [← hr r' hr']

/-- **Every vertex has a leaf below it.** If the relation "`i` is a child of `j`" given by `parent`
is well founded, then every vertex `v` is an ancestor of some `w` that is the parent of no
vertex. -/
theorem exists_isAncestor_forall_parent_ne {parent : V → Option V}
    (h : WellFounded fun i j ↦ parent i = some j) (v : V) :
    ∃ w, IsAncestor parent v w ∧ ∀ u, parent u ≠ some w := by
  obtain ⟨w, hw, hmin⟩ := h.has_min {w | IsAncestor parent v w} ⟨v, .rfl⟩
  exact ⟨w, hw, fun u hu ↦ hmin u (IsAncestor.tail hw hu) hu⟩

/-- **A forest carried into a forest without cycles has no cycles.** If a map `f : V → W` sends
each vertex `b` with parent `a` for `parent` to a vertex `f b` with parent `f a` for `parent'`,
and the relation "`i` is a child of `j`" given by `parent'` is well founded, then so is the one
given by `parent`. -/
theorem wellFounded_parent_of_parent_eq_some_imp {W : Type*} {parent : V → Option V}
    {parent' : W → Option W} (f : V → W)
    (hf : ∀ a b, parent b = some a → parent' (f b) = some (f a))
    (h : WellFounded fun i j ↦ parent' i = some j) : WellFounded fun i j ↦ parent i = some j :=
  RelHomClass.wellFounded (⟨f, fun {b a} ↦ hf a b⟩ :
    (fun i j ↦ parent i = some j) →r fun i j ↦ parent' i = some j) h

/-- If following `parent` for `m + 1` steps from `w` leads to `w'`, then `w` is related to `w'` by
the transitive closure of the relation "`i` is a child of `j`". -/
theorem transGen_of_iterate_bind_eq_some {parent : V → Option V} {w w' : V} (m : ℕ)
    (h : (fun o : Option V ↦ o.bind parent)^[m + 1] (some w) = some w') :
    Relation.TransGen (fun i j ↦ parent i = some j) w w' := by
  induction m generalizing w with
  | zero => exact .single h
  | succ m ih =>
    rw [Function.iterate_succ_apply] at h
    cases hp : parent w with
    | none =>
      rw [Option.bind_some, hp, Function.iterate_fixed rfl] at h
      exact absurd h nofun
    | some u =>
      rw [Option.bind_some, hp] at h
      exact .head hp (ih h)

/-- **Following the parent map reaches a root in finitely many steps.** On a finite type, if the
relation "`i` is a child of `j`" given by `parent` is well founded, then following `parent` from
any vertex `v` for `n ≥ Nat.card V` steps gives `none`. -/
theorem iterate_bind_parent_eq_none [Finite V] {parent : V → Option V}
    (h : WellFounded fun i j ↦ parent i = some j) (v : V) {n : ℕ} (hn : Nat.card V ≤ n) :
    (fun o : Option V ↦ o.bind parent)^[n] (some v) = none := by
  set f := fun o : Option V ↦ o.bind parent
  by_contra hne
  -- The first `Nat.card V + 1` iterates are all vertices.
  have hsome (k : Fin (Nat.card V + 1)) : (f^[k] (some v)).isSome := by
    refine Option.isSome_iff_ne_none.2 fun hk ↦ hne ?_
    rw [← Nat.sub_add_cancel ((Nat.lt_succ_iff.1 k.is_lt).trans hn), Function.iterate_add_apply,
      hk, Function.iterate_fixed rfl]
  -- They are pairwise distinct, since a repetition would be a cycle of parents.
  have hinj :
      Function.Injective fun k : Fin (Nat.card V + 1) ↦ (f^[k] (some v)).get (hsome k) := by
    refine Function.Injective.of_lt_imp_ne fun i j hij heq ↦ ?_
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_lt (Fin.lt_def.1 hij)
    have hj : f^[m + 1] (some ((f^[i] (some v)).get (hsome i))) =
        some ((f^[i] (some v)).get (hsome i)) := by
      rw [Option.some_get, ← Function.iterate_add_apply, add_comm, ← add_assoc, ← hm,
        ← Option.some_get (hsome j), ← Option.some_get (hsome i)]
      exact congrArg some heq.symm
    exact h.transGen.irrefl.irrefl _ (transGen_of_iterate_bind_eq_some m hj)
  have := Nat.card_le_card_of_injective _ hinj
  simp at this

/-- On a finite type, a vertex with two distinct children `i₁` and `i₂` has at least two
children. -/
theorem two_le_natCard_of_parent_eq_some [Finite V] {parent : V → Option V} {i₁ i₂ j : V}
    (hne : i₁ ≠ i₂) (h₁ : parent i₁ = some j) (h₂ : parent i₂ = some j) :
    2 ≤ Nat.card {b // parent b = some j} :=
  Finite.one_lt_card_iff_nontrivial.2 <|
    nontrivial_of_ne ⟨i₁, h₁⟩ ⟨i₂, h₂⟩ (Subtype.coe_ne_coe.1 hne)

/-- **Children counted along a map given by cases.** Let `parent` and `parent'` describe forests
on `V` and on a finite type `V'`, and let `f` and `g` be injective maps with disjoint ranges to
`V'`, from the vertices of `V` that satisfy `p` and from those that do not, each sending the
children of `i` to children of `i'`. Then `i'` has at least as many children as `i`. -/
theorem natCard_parent_eq_some_le_of_injective_of_ne {V' : Type*} [Finite V']
    {parent : V → Option V} {parent' : V' → Option V'} {i : V} {i' : V'} (p : V → Prop)
    (f : {b // p b} → V') (g : {b // ¬p b} → V') (hf : Function.Injective f)
    (hg : Function.Injective g) (hfg : ∀ b b', f b ≠ g b')
    (hpf : ∀ b, parent b.val = some i → parent' (f b) = some i')
    (hpg : ∀ b, parent b.val = some i → parent' (g b) = some i') :
    Nat.card {b // parent b = some i} ≤ Nat.card {x // parent' x = some i'} := by
  classical
  refine Nat.card_le_card_of_injective
    (fun b ↦ ⟨if h : p b.val then f ⟨b.val, h⟩ else g ⟨b.val, h⟩, ?_⟩) fun _ _ e ↦
      Subtype.ext (hf.dite p hg (hfg _ _) (congrArg Subtype.val e))
  split_ifs
  exacts [hpf _ b.property, hpg _ b.property]

/-- **A vertex is not a descendant of its child.** If the relation "`i` is a child of `j`" given
by `parent` is well founded and `b` is a child of `a`, then `b` is not an ancestor of `a`: that
would be a cycle of parents. -/
theorem not_isAncestor_of_parent_eq_some {parent : V → Option V}
    (h : WellFounded fun i j ↦ parent i = some j) {a b : V} (hb : parent b = some a) :
    ¬ IsAncestor parent b a := fun hba ↦
  h.transGen.irrefl.irrefl b (.head' hb (Relation.reflTransGen_swap.1 (isAncestor_def.1 hba)))

/-- **Siblings have no common descendant.** If the relation "`i` is a child of `j`" given by
`parent` is well founded, two children `c` and `c'` of one vertex `r` that are both ancestors of a
vertex `a` are equal. -/
theorem eq_of_isAncestor_of_parent_eq_some {parent : V → Option V}
    (h : WellFounded fun i j ↦ parent i = some j) {c c' r a : V} (hc : parent c = some r)
    (hc' : parent c' = some r) (ha : IsAncestor parent c a) (ha' : IsAncestor parent c' a) :
    c = c' := by
  -- A child `b` of `r` that is an ancestor of another child `b'` of `r` is `b'`: otherwise it
  -- would be an ancestor of its own parent `r`.
  have key {b b' : V} (hb : parent b = some r) (hb' : parent b' = some r)
      (hbb' : IsAncestor parent b b') : b = b' := by
    rcases isAncestor_iff_eq_or_exists.1 hbb' with e | ⟨p, hp, hbp⟩
    · exact e
    · obtain rfl : p = r := Option.some_injective _ (hp.symm.trans hb')
      exact (not_isAncestor_of_parent_eq_some h hb hbp).elim
  exact (ha.total ha').elim (key hc hc') fun e ↦ (key hc' hc e).symm

/-- **A product over the descendants of a vertex, child by child.** On a finite type, if the
relation "`i` is a child of `j`" given by `parent` is well founded, the product of `F` over the
descendants of `a` is `F a` times, over the children `b` of `a`, the products of `F` over the
descendants of `b`. -/
@[to_additive /-- **A sum over the descendants of a vertex, child by child.** On a finite type, if
the relation "`i` is a child of `j`" given by `parent` is well founded, the sum of `F` over the
descendants of `a` is `F a` plus, over the children `b` of `a`, the sums of `F` over the
descendants of `b`. -/]
theorem prod_isAncestor_eq_mul_prod_prod {M : Type*} [CommMonoid M] [Fintype V] [DecidableEq V]
    {parent : V → Option V} [DecidableRel (IsAncestor parent)]
    (h : WellFounded fun i j ↦ parent i = some j) (a : V) (F : V → M) :
    ∏ d with IsAncestor parent a d, F d =
      F a * ∏ b with parent b = some a, ∏ d with IsAncestor parent b d, F d := by
  -- The descendants of `a` are `a` and the descendants of its children.
  have hset : ({d | IsAncestor parent a d} : Finset V) =
      insert a (({b | parent b = some a} : Finset V).biUnion
        fun b ↦ ({d | IsAncestor parent b d} : Finset V)) := by
    ext d
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_biUnion]
    rw [isAncestor_iff_eq_or_exists_parent_eq_some, eq_comm]
  rw [hset, Finset.prod_insert, Finset.prod_biUnion]
  · -- The descendants of two distinct children are disjoint.
    intro b hb b' hb' hne
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hb hb'
    refine Finset.disjoint_left.2 fun d hd hd' ↦ hne ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd hd'
    exact eq_of_isAncestor_of_parent_eq_some h hb hb' hd hd'
  · -- `a` is no descendant of its child `b`.
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, not_exists,
      not_and]
    exact fun b hb ↦ not_isAncestor_of_parent_eq_some h hb

/-- **A product over a forest, root by root.** On a finite type, if the relation "`i` is a child
of `j`" given by `parent` is well founded, the product of `F` over all vertices is the product,
over the roots `r`, of the products of `F` over the descendants of `r`: every vertex has exactly
one root among its ancestors. -/
@[to_additive /-- **A sum over a forest, root by root.** On a finite type, if the relation "`i` is
a child of `j`" given by `parent` is well founded, the sum of `F` over all vertices is the sum,
over the roots `r`, of the sums of `F` over the descendants of `r`: every vertex has exactly one
root among its ancestors. -/]
theorem prod_eq_prod_parent_eq_none_prod_isAncestor {M : Type*} [CommMonoid M] [Fintype V]
    {parent : V → Option V} [DecidableRel (IsAncestor parent)]
    (h : WellFounded fun i j ↦ parent i = some j) (F : V → M) :
    ∏ v, F v = ∏ r with parent r = none, ∏ d with IsAncestor parent r d, F d := by
  classical
  rw [← Finset.prod_biUnion]
  · congr 1
    ext d
    simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_filter, true_and, true_iff]
    exact exists_isAncestor_parent_eq_none h d
  · -- The descendants of two distinct roots are disjoint.
    intro r hr r' hr' hne
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hr hr'
    refine Finset.disjoint_left.2 fun d hd hd' ↦ hne ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd hd'
    exact (hd.total hd').elim (fun e ↦ e.eq_of_parent_eq_none hr') fun e ↦
      (e.eq_of_parent_eq_none hr).symm

end SymplecticGeometry

end
