/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.BubbleTreeCurve

/-!
# Contracting the unstable constant levels of a rooted tree of bubble levels

In a limit of pseudoholomorphic curves, a level of a bubble tree whose sphere is constant is a
stable component of the limit domain only when it carries at least two children: with the node at
`∞` to its parent, its sphere then has three special points. This is the condition of the field
`two_le_natCard_of_sphere_eq` of `SymplecticGeometry.Floer.BubblingLimit`. A tree of levels
built from limits of sphere components need not satisfy it, and this file removes the levels
that break it.

The basic step is `SymplecticGeometry.Floer.BubbleLevelTree.erase`: a level `a` with at most one
child is taken out of the tree, and its child, if it has one, takes its place, with its parent
and its bubbling point. This covers the three cases of a constant level with fewer than two
children: a leaf other than the root is dropped, a level with one child is replaced by that child,
and a root with one child gives its place to it. When the sphere of `a` is constant, the spheres
of the remaining levels are still attached (`IsAttached.erase`): the child's sphere takes at `∞`
the value of the constant, which is the value of the sphere of the parent of `a` at `w a`.

Erasing such levels one at a time, by induction on the number of levels, gives
`SymplecticGeometry.Floer.BubbleLevelTree.exists_contraction`: for attached spheres that are not
all constant, there is a tree whose levels are levels of the original tree, holding all its
nonconstant levels, with the same value at `∞` of the root's sphere, on which every constant level
has at least two children. This is the contraction of the unstable components of a stable map in
McDuff and Salamon's Section 5.1, done here directly on the tree of levels.

## Main definitions

* `SymplecticGeometry.Floer.BubbleLevelTree.erase`: the tree with a level of at most one child
  taken out, and its child put in its place.

## Main results

* `SymplecticGeometry.Floer.BubbleLevelTree.erase_parent_eq_some_iff`,
  `SymplecticGeometry.Floer.BubbleLevelTree.erase_w`: the parents and bubbling points of the
  levels of that tree.
* `SymplecticGeometry.Floer.BubbleLevelTree.IsAttached.erase`: when the erased level's sphere is
  constant, the other spheres stay attached.
* `SymplecticGeometry.Floer.BubbleLevelTree.exists_contraction`: the contraction of all constant
  levels with fewer than two children.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  Section 5.1 (stable maps) and the proof of Theorem 5.3.1.
-/

public noncomputable section

open Complex (equivRealProdCLM)
open scoped OnePoint

namespace SymplecticGeometry.Floer

namespace BubbleLevelTree

variable {w₀ : ℝ × ℝ} (T : BubbleLevelTree w₀)

/-- No level is its own parent. -/
theorem parent_ne_some_self (i : T.ι) : T.parent i ≠ some i :=
  fun h ↦ T.wellFounded_parent.irrefl.irrefl i h

open Classical in
/-- The parent of a level after the level `a` is removed, read in `T`: the parent of `a` for a
child of `a`, and the parent in `T` for the other levels. -/
def bypass (a i : T.ι) : Option T.ι :=
  if T.parent i = some a then T.parent a else T.parent i

open Classical in
theorem bypass_def (a i : T.ι) :
    T.bypass a i = if T.parent i = some a then T.parent a else T.parent i :=
  (rfl)

/-- After the level `a` is removed, no level has `a` as its parent. -/
theorem bypass_ne_some (a i : T.ι) : T.bypass a i ≠ some a := by
  rw [bypass_def]
  split_ifs with h
  · exact T.parent_ne_some_self a
  · exact h

open Classical in
/-- **The tree with the level `a` taken out**, for a level `a` with at most one child that is not
the root unless it has a child. The levels are those other than `a`; the child of `a`, if it has
one, takes the parent of `a` and its bubbling point `w a`, and the other levels keep theirs. When
`a` is the root, its child becomes the root.

It is reducible, as `recenter` is, so that its levels are seen to be the levels of `T` other than
`a`. -/
abbrev erase (a : T.ι) (hsub : ∀ ⦃b b'⦄, T.parent b = some a → T.parent b' = some a → b = b')
    (hroot : a = T.root → ∃ b, T.parent b = some a) : BubbleLevelTree w₀ where
  ι := {i : T.ι // i ≠ a}
  root := if h : a = T.root then
      ⟨(hroot h).choose, fun e ↦ by
        have := (hroot h).choose_spec
        rw [e, h, parent_root] at this
        exact Option.some_ne_none _ this.symm⟩
    else ⟨T.root, Ne.symm h⟩
  parent i := (T.bypass a i.val).pmap (fun j hj ↦ ⟨j, hj⟩) fun j hj e ↦
    T.bypass_ne_some a i.val (e ▸ hj)
  parent_eq_none_iff i := by
    rw [Option.pmap_eq_none_iff, bypass_def, Subtype.ext_iff]
    split_ifs with hi h h
    · exact ⟨fun _ ↦ hsub hi (hroot h).choose_spec, fun _ ↦ (T.parent_eq_none_iff a).2 h⟩
    · refine ⟨fun e ↦ absurd ((T.parent_eq_none_iff _).1 e) h, fun e ↦ ?_⟩
      have : T.parent i.val = none := (T.parent_eq_none_iff _).2 e
      exact absurd (hi.symm.trans this) (Option.some_ne_none _)
    · refine ⟨fun e ↦ absurd (((T.parent_eq_none_iff _).1 e).trans h.symm) i.property,
        fun e ↦ absurd ?_ hi⟩
      rw [e]
      exact (hroot h).choose_spec
    · exact T.parent_eq_none_iff _
  wellFounded_parent := by
    refine Subrelation.wf (r := InvImage (Relation.TransGen fun i j ↦ T.parent i = some j)
      Subtype.val) ?_ (InvImage.wf _ T.wellFounded_parent.transGen)
    intro i j hij
    simp only [Option.pmap_eq_some_iff] at hij
    obtain ⟨k, hk, hik, rfl⟩ := hij
    change Relation.TransGen _ i.val k
    rw [bypass_def] at hik
    split_ifs at hik with h
    · exact .tail (.single h) hik
    · exact .single hik
  w i := if T.parent i.val = some a then T.w a else T.w i.val
  w_root := by
    split_ifs with h hr hr
    · rw [h]
      exact T.w_root
    · exact absurd (hroot h).choose_spec hr
    · exact absurd hr (by simp)
    · exact T.w_root
  fintype := Fintype.ofFinite _
  injOn_w j := by
    rintro ⟨i, hi⟩ hij ⟨i', hi'⟩ hij' e
    simp only [Set.mem_ofPred_eq, Option.pmap_eq_some_iff, bypass_def] at hij hij'
    obtain ⟨k, hk, hik, rfl⟩ := hij
    obtain ⟨k', hk', hik', hkk'⟩ := hij'
    obtain rfl : k = k' := Subtype.ext_iff.1 hkk'
    simp only at e
    refine Subtype.ext ?_
    split_ifs at hik hik' e with h h'
    · exact hsub h h'
    · exact absurd (T.injOn_w _ hik hik' e).symm hi'
    · exact absurd (T.injOn_w _ hik hik' e) hi
    · exact T.injOn_w _ hik hik' e

variable {T} {a : T.ι} {hsub : ∀ ⦃b b'⦄, T.parent b = some a → T.parent b' = some a → b = b'}
  {hroot : a = T.root → ∃ b, T.parent b = some a}

/-- A level of the tree with `a` taken out has parent `j` exactly when, in `T`, its parent is `j`
or its parent is `a` and the parent of `a` is `j`. -/
theorem erase_parent_eq_some_iff {i j : {i : T.ι // i ≠ a}} :
    (T.erase a hsub hroot).parent i = some j ↔
      T.parent i.val = some j.val ∨ (T.parent i.val = some a ∧ T.parent a = some j.val) := by
  simp only [Option.pmap_eq_some_iff, bypass_def]
  constructor
  · rintro ⟨k, hk, hik, rfl⟩
    split_ifs at hik with h
    · exact .inr ⟨h, hik⟩
    · exact .inl hik
  · rintro (h | ⟨h, h'⟩)
    · refine ⟨j.val, j.property, ?_, rfl⟩
      rw [ite_eq_right (fun e ↦ j.property (Option.some_injective _ (h.symm.trans e))), h]
    · exact ⟨j.val, j.property, by rw [ite_eq_left h, h'], rfl⟩

open Classical in
/-- The child of `a` takes the bubbling point of `a`; the other levels keep theirs. -/
theorem erase_w (i : {i : T.ι // i ≠ a}) :
    (T.erase a hsub hroot).w i = if T.parent i.val = some a then T.w a else T.w i.val :=
  (rfl)

/-- The root of the tree with `a` taken out is the root of `T` when `a` is not the root, and a
child of `a` when it is. -/
theorem erase_root_val_eq_or :
    Subtype.val (T.erase a hsub hroot).root = T.root ∧ a ≠ T.root ∨
      T.parent (Subtype.val (T.erase a hsub hroot).root) = some a ∧ a = T.root := by
  dsimp only [erase]
  split_ifs with h
  · exact .inr ⟨(hroot h).choose_spec, h⟩
  · exact .inl ⟨rfl, h⟩

/-- The tree with `a` taken out has one level fewer. -/
theorem natCard_erase_lt : Nat.card (T.erase a hsub hroot).ι < Nat.card T.ι :=
  Finite.card_subtype_lt (p := (· ≠ a)) (x := a) (not_not.2 rfl)

variable {M : Type*} {u : T.ι → OnePoint ℂ → M}

/-- **Spheres stay attached when a level with a constant sphere is taken out**: the child of `a`
takes at `∞` the value of the constant, which is the value of the sphere of the parent of `a` at
the bubbling point of `a`. -/
theorem IsAttached.erase (hu : T.IsAttached u) (hc : ∀ z z', u a z = u a z') :
    (T.erase a hsub hroot).IsAttached fun i ↦ u (Subtype.val i) := by
  refine isAttached_iff.2 fun i j hij ↦ ?_
  dsimp only
  rcases erase_parent_eq_some_iff.1 hij with h | ⟨h, h'⟩
  · rw [ite_eq_right (fun e ↦ j.property (Option.some_injective _ (h.symm.trans e)))]
    exact hu.apply_infty h
  · rw [ite_eq_left h, hu.apply_infty h, hc _ ∞, hu.apply_infty h']

/-- When the sphere of `a` is constant, the sphere of the root of the tree with `a` taken out
takes at `∞` the value of the sphere of the root of `T`. -/
theorem IsAttached.erase_root_infty (hu : T.IsAttached u) (hc : ∀ z z', u a z = u a z') :
    u (Subtype.val (T.erase a hsub hroot).root) ∞ = u T.root ∞ := by
  rcases erase_root_val_eq_or (hsub := hsub) (hroot := hroot) with ⟨h, -⟩ | ⟨h, rfl⟩
  · rw [h]
  · rw [hu.apply_infty h, hc _ ∞]

/-- **Contraction of the constant levels with fewer than two children.** Given spheres `u` on the
levels of a rooted tree of bubble levels `T` that are attached and not all constant, there are a
rooted tree `T'` and an injective map `f` from its levels to those of `T` such that:

* every level of `T` with a nonconstant sphere is `f b` for a level `b` of `T'`, so that `f`
  matches the levels of `T'` with a nonconstant sphere `u (f b)` one to one with those of `T`;
* the spheres `u (f b)` are attached on `T'`;
* the sphere of the root of `T'` takes at `∞` the value of the sphere of the root of `T`;
* every level of `T'` with a constant sphere has at least two children, the condition of the field
  `two_le_natCard_of_sphere_eq` of `SymplecticGeometry.Floer.BubblingLimit`.

The tree `T'` is obtained by taking out, one at a time, constant levels with at most one child
(`erase`). -/
theorem exists_contraction (T : BubbleLevelTree w₀) {u : T.ι → OnePoint ℂ → M}
    (hu : T.IsAttached u) (hne : ∃ a, ¬ ∀ z z', u a z = u a z') :
    ∃ (T' : BubbleLevelTree w₀) (f : T'.ι → T.ι), Function.Injective f ∧
      (∀ a, (¬ ∀ z z', u a z = u a z') → a ∈ Set.range f) ∧
      T'.IsAttached (fun b ↦ u (f b)) ∧ u (f T'.root) ∞ = u T.root ∞ ∧
      ∀ b, (∀ z z', u (f b) z = u (f b) z') → 2 ≤ Nat.card {c // T'.parent c = some b} := by
  induction hn : Nat.card T.ι using Nat.strong_induction_on generalizing T with
  | _ n ih => ?_
  by_cases hs : ∃ a, (∀ z z', u a z = u a z') ∧ Nat.card {c // T.parent c = some a} < 2
  · obtain ⟨a, hc, ha⟩ := hs
    have hsub : ∀ ⦃b b'⦄, T.parent b = some a → T.parent b' = some a → b = b' :=
      fun b b' hb hb' ↦ congrArg Subtype.val
        (((Finite.card_le_one_iff_subsingleton (α := {c // T.parent c = some a})).1
          (by omega)).elim ⟨b, hb⟩ ⟨b', hb'⟩)
    obtain ⟨a', ha'⟩ := hne
    have haa' : a' ≠ a := fun e ↦ ha' (e ▸ hc)
    have hroot : a = T.root → ∃ b, T.parent b = some a := by
      rintro rfl
      rcases (TauCeti.isAncestor_def.1 (T.isAncestor_root a')).cases_head with e | ⟨b, hb, -⟩
      · exact absurd e.symm haa'
      · exact ⟨b, hb⟩
    obtain ⟨T', f, hf, hrange, hatt, hrt, hstab⟩ :=
      ih _ (hn ▸ natCard_erase_lt (hsub := hsub) (hroot := hroot)) (T.erase a hsub hroot)
        (hu.erase hc) ⟨⟨a', haa'⟩, ha'⟩ rfl
    refine ⟨T', fun b ↦ Subtype.val (f b), Subtype.val_injective.comp hf, fun c hc' ↦ ?_, hatt,
      hrt.trans (hu.erase_root_infty hc), hstab⟩
    obtain ⟨b, hb⟩ := hrange ⟨c, fun e ↦ hc' (e ▸ hc)⟩ hc'
    exact ⟨b, congrArg Subtype.val hb⟩
  · push Not at hs
    exact ⟨T, id, Function.injective_id, fun a _ ↦ ⟨a, rfl⟩, hu, rfl, hs⟩

end BubbleLevelTree

end SymplecticGeometry.Floer

end
