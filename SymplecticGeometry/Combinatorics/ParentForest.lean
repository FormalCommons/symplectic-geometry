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

## Main results

* `SymplecticGeometry.exists_isAncestor_parent_eq_none`: on a finite type, under a well-founded
  child relation, every vertex has an ancestor without a parent.
* `SymplecticGeometry.exists_isAncestor_forall_parent_ne`: under a well-founded child relation,
  every vertex has a descendant that is no vertex's parent.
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
-/

public section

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

/-- **Every vertex has a leaf below it.** If the relation "`i` is a child of `j`" given by `parent`
is well founded, then every vertex `v` is an ancestor of some `w` that is the parent of no
vertex. -/
theorem exists_isAncestor_forall_parent_ne {parent : V → Option V}
    (h : WellFounded fun i j ↦ parent i = some j) (v : V) :
    ∃ w, IsAncestor parent v w ∧ ∀ u, parent u ≠ some w := by
  obtain ⟨w, hw, hmin⟩ := h.has_min {w | IsAncestor parent v w} ⟨v, .rfl⟩
  exact ⟨w, hw, fun u hu ↦ hmin u (IsAncestor.tail hw hu) hu⟩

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

end SymplecticGeometry

end
