/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.BubbleTreeEmbedding
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.BubbleTreeStable
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.SphereSum

/-!
# Contracting the unstable constant levels of a rooted tree of bubble levels

In a limit of pseudoholomorphic curves, a level of a bubble tree whose sphere is constant is a
stable component of the limit domain only when it carries at least two children: with the node at
`∞` to its parent, its sphere then has three special points. This is the clause `isStable` of the
field `isStablePseudoholomorphic` of `SymplecticGeometry.Floer.BubblingLimit`. A tree of levels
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

When only the root can be unstable, a single erasure suffices, and
`SymplecticGeometry.Floer.BubbleLevelTree.exists_root_contraction` keeps track of more: the
parents and bubbling points of the remaining levels are those of the original tree, so that the
subtrees hanging from its other levels survive unchanged, the levels with a non-constant sphere
are the same (`SymplecticGeometry.Floer.HasSameSpheres`), and so the sums over the levels of any
function that vanishes on constant maps stay the same.

## Main definitions

* `SymplecticGeometry.Floer.BubbleLevelTree.erase`: the tree with a level of at most one child
  taken out, and its child put in its place; `SymplecticGeometry.Floer.BubbleLevelTree.eraseEquiv`
  matches its levels with the other levels of the original tree.

## Main results

* `SymplecticGeometry.Floer.BubbleLevelTree.erase_root`,
  `SymplecticGeometry.Floer.BubbleLevelTree.erase_parent_eq_some_iff`,
  `SymplecticGeometry.Floer.BubbleLevelTree.erase_w`,
  `SymplecticGeometry.Floer.BubbleLevelTree.eraseParent_eq_some_iff`,
  `SymplecticGeometry.Floer.BubbleLevelTree.eraseW_apply`,
  `SymplecticGeometry.Floer.BubbleLevelTree.eraseRoot_val_of_ne`,
  `SymplecticGeometry.Floer.BubbleLevelTree.parent_eraseRoot_val_of_eq`,
  `SymplecticGeometry.Floer.BubbleLevelTree.erase_root_parent_eq_some_iff`: the parents, bubbling
  points and root of that tree.
* `SymplecticGeometry.Floer.BubbleLevelTree.sum_erase`: a function that vanishes at the erased
  level has the same sum over the levels of both trees.
* `SymplecticGeometry.Floer.BubbleLevelTree.IsAttached.erase`: when the erased level's sphere is
  constant, the other spheres stay attached.
* `SymplecticGeometry.Floer.BubbleLevelTree.hasSameSpheres_erase`: when the erased level's sphere
  is constant, the non-constant spheres of both trees are the same.
* `SymplecticGeometry.Floer.BubbleLevelTree.exists_contraction`: the contraction of all constant
  levels with fewer than two children.
* `SymplecticGeometry.Floer.BubbleLevelTree.exists_root_contraction`: the erasure of a constant
  root with fewer than two children from a tree that is stable at its other levels.
* `SymplecticGeometry.Floer.BubbleLevelTree.exists_embedding_comp_eq`: a full subtree that avoids
  the root of a tree is a full subtree of the tree in which the root is erased.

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

/-- The parent map of `T.erase a hsub hroot`: the parent `T.bypass a i` of a level `i ≠ a`, as a
level other than `a`. It is a definition of its own, and not a field of `erase` written out, so
that `simp` computes it by `eraseParent_eq_some_iff`. -/
def eraseParent (a : T.ι) (i : {i : T.ι // i ≠ a}) : Option {i : T.ι // i ≠ a} :=
  (T.bypass a i.val).pmap (fun j hj ↦ ⟨j, hj⟩) fun j hj e ↦ T.bypass_ne_some a i.val (e ▸ hj)

/-- The parent of a level once `a` is removed is `j` exactly when `T.bypass a` sends it to `j`. -/
theorem eraseParent_eq_some_iff_bypass {a : T.ι} {i j : {i : T.ι // i ≠ a}} :
    T.eraseParent a i = some j ↔ T.bypass a i.val = some j.val := by
  rw [eraseParent, Option.pmap_eq_some_iff]
  constructor
  · rintro ⟨k, hk, hik, rfl⟩
    exact hik
  · exact fun h ↦ ⟨j.val, j.property, h, rfl⟩

/-- A level has no parent once `a` is removed exactly when `T.bypass a` sends it to `none`. -/
theorem eraseParent_eq_none_iff {a : T.ι} {i : {i : T.ι // i ≠ a}} :
    T.eraseParent a i = none ↔ T.bypass a i.val = none := by
  rw [eraseParent, Option.pmap_eq_none_iff]

/-- A level has parent `j` once `a` is removed exactly when, in `T`, its parent is `j`, or its
parent is `a` and the parent of `a` is `j`. -/
@[simp]
theorem eraseParent_eq_some_iff {a : T.ι} {i j : {i : T.ι // i ≠ a}} :
    T.eraseParent a i = some j ↔
      T.parent i.val = some j.val ∨ (T.parent i.val = some a ∧ T.parent a = some j.val) := by
  rw [eraseParent_eq_some_iff_bypass, bypass_def]
  split_ifs with h
  · exact ⟨fun h' ↦ .inr ⟨h, h'⟩, fun h' ↦ h'.elim
      (fun e ↦ absurd (Option.some_injective _ (h.symm.trans e)) j.property.symm) And.right⟩
  · exact ⟨.inl, fun h' ↦ h'.elim id fun h'' ↦ absurd h''.1 h⟩

open Classical in
/-- The root of `T.erase a hsub hroot`: the root of `T` when `a` is not the root, and the child of
`a` when it is. `eraseRoot_val_of_ne` and `parent_eraseRoot_val_of_eq` compute it. -/
def eraseRoot (a : T.ι) (hroot : a = T.root → ∃ b, T.parent b = some a) : {i : T.ι // i ≠ a} :=
  if h : a = T.root then
    ⟨(hroot h).choose, fun e ↦ by
      have := (hroot h).choose_spec
      rw [e, h, parent_root] at this
      exact Option.some_ne_none _ this.symm⟩
  else ⟨T.root, Ne.symm h⟩

/-- When `a` is not the root of `T`, the root stays the same once `a` is removed. -/
@[simp]
theorem eraseRoot_val_of_ne {a : T.ι} {hroot : a = T.root → ∃ b, T.parent b = some a}
    (h : a ≠ T.root) : (T.eraseRoot a hroot).val = T.root := by
  rw [eraseRoot, dite_eq_right h]

/-- When `a` is the root of `T`, the new root once `a` is removed is a child of `a`. -/
theorem parent_eraseRoot_val_of_eq {a : T.ι} {hroot : a = T.root → ∃ b, T.parent b = some a}
    (h : a = T.root) : T.parent (T.eraseRoot a hroot).val = some a := by
  rw [eraseRoot, dite_eq_left h]
  exact (hroot h).choose_spec

open Classical in
/-- The bubbling points of `T.erase a hsub hroot`: the child of `a` takes the bubbling point of
`a`, and the other levels keep theirs. -/
def eraseW (a : T.ι) (i : {i : T.ι // i ≠ a}) : ℝ × ℝ :=
  if T.parent i.val = some a then T.w a else T.w i.val

open Classical in
/-- The child of `a` takes the bubbling point of `a`; the other levels keep theirs. -/
@[simp]
theorem eraseW_apply (a : T.ι) (i : {i : T.ι // i ≠ a}) :
    T.eraseW a i = if T.parent i.val = some a then T.w a else T.w i.val :=
  (rfl)

/-- A level with fewer than two children has at most one: any two of its children are equal. This
is the hypothesis `hsub` of `erase`. -/
theorem eq_of_parent_eq_some_of_natCard_lt_two {a : T.ι}
    (h : Nat.card {c // T.parent c = some a} < 2) :
    ∀ ⦃b b'⦄, T.parent b = some a → T.parent b' = some a → b = b' :=
  fun b b' hb hb' ↦ congrArg Subtype.val
    (((Finite.card_le_one_iff_subsingleton (α := {c // T.parent c = some a})).1
      (by omega)).elim ⟨b, hb⟩ ⟨b', hb'⟩)

/-- **The tree with the level `a` taken out**, for a level `a` with at most one child that is not
the root unless it has a child. The levels are those other than `a`; the child of `a`, if it has
one, takes the parent of `a` and its bubbling point `w a`, and the other levels keep theirs. When
`a` is the root, its child becomes the root.

It is a plain definition, so that `simp` does not unfold it: the levels are matched with those of
`T` other than `a` by `eraseEquiv`, and its root, parent map and bubbling points are computed by
`erase_root`, `erase_parent_eq_some_iff` and `erase_w` through the named definitions `eraseRoot`,
`eraseParent` and `eraseW`. -/
def erase (a : T.ι) (hsub : ∀ ⦃b b'⦄, T.parent b = some a → T.parent b' = some a → b = b')
    (hroot : a = T.root → ∃ b, T.parent b = some a) : BubbleLevelTree w₀ where
  ι := {i : T.ι // i ≠ a}
  root := T.eraseRoot a hroot
  parent := T.eraseParent a
  parent_eq_none_iff i := by
    rw [eraseParent_eq_none_iff, bypass_def, Subtype.ext_iff]
    by_cases h : a = T.root
    · have hr := T.parent_eraseRoot_val_of_eq (hroot := hroot) h
      split_ifs with hi
      · exact ⟨fun _ ↦ hsub hi hr, fun _ ↦ (T.parent_eq_none_iff a).2 h⟩
      · refine ⟨fun e ↦ absurd (((T.parent_eq_none_iff _).1 e).trans h.symm) i.property,
          fun e ↦ absurd ?_ hi⟩
        rw [e]
        exact hr
    · rw [T.eraseRoot_val_of_ne h]
      split_ifs with hi
      · refine ⟨fun e ↦ absurd ((T.parent_eq_none_iff _).1 e) h, fun e ↦ ?_⟩
        have : T.parent i.val = none := (T.parent_eq_none_iff _).2 e
        exact absurd (hi.symm.trans this) (Option.some_ne_none _)
      · exact T.parent_eq_none_iff _
  wellFounded_parent := by
    refine Subrelation.wf (r := InvImage (Relation.TransGen fun i j ↦ T.parent i = some j)
      Subtype.val) ?_ (InvImage.wf _ T.wellFounded_parent.transGen)
    intro i j hij
    rw [eraseParent_eq_some_iff_bypass, bypass_def] at hij
    simp only [InvImage]
    split_ifs at hij with h
    · exact .tail (.single h) hij
    · exact .single hij
  w := T.eraseW a
  w_root := by
    rw [eraseW_apply]
    by_cases h : a = T.root
    · rw [ite_eq_left (T.parent_eraseRoot_val_of_eq h), h]
      exact T.w_root
    · rw [T.eraseRoot_val_of_ne h, parent_root, ite_eq_right (by simp)]
      exact T.w_root
  fintype := Fintype.ofFinite _
  injOn_w j := by
    rintro i hij i' hij' e
    simp only [Set.mem_ofPred_eq, eraseParent_eq_some_iff_bypass, bypass_def] at hij hij'
    rw [eraseW_apply, eraseW_apply] at e
    refine Subtype.ext ?_
    split_ifs at hij hij' e with h h'
    · exact hsub h h'
    · exact absurd (T.injOn_w _ hij hij' e).symm i'.property
    · exact absurd (T.injOn_w _ hij hij' e) i.property
    · exact T.injOn_w _ hij hij' e

variable {T} {a : T.ι} {hsub : ∀ ⦃b b'⦄, T.parent b = some a → T.parent b' = some a → b = b'}
  {hroot : a = T.root → ∃ b, T.parent b = some a}

/-- The levels of `T.erase a hsub hroot` are the levels of `T` other than `a`. -/
def eraseEquiv : (T.erase a hsub hroot).ι ≃ {i : T.ι // i ≠ a} :=
  Equiv.refl _

/-- The root of the tree with `a` taken out is `eraseRoot`. -/
@[simp]
theorem erase_root : eraseEquiv (T.erase a hsub hroot).root = T.eraseRoot a hroot :=
  (rfl)

/-- A level of the tree with `a` taken out is its root exactly when `eraseEquiv` sends it to
`eraseRoot`. -/
@[simp]
theorem eq_erase_root_iff {i : (T.erase a hsub hroot).ι} :
    i = (T.erase a hsub hroot).root ↔ eraseEquiv i = T.eraseRoot a hroot := by
  rw [← erase_root, Equiv.apply_eq_iff_eq]

/-- The root of the tree with `a` taken out is a level `i` exactly when `eraseRoot` is the image
of `i` under `eraseEquiv`. -/
@[simp]
theorem erase_root_eq_iff {i : (T.erase a hsub hroot).ι} :
    (T.erase a hsub hroot).root = i ↔ T.eraseRoot a hroot = eraseEquiv i := by
  rw [← erase_root, Equiv.apply_eq_iff_eq]

/-- The parent map of the tree with `a` taken out is `eraseParent`. -/
theorem erase_parent (i : (T.erase a hsub hroot).ι) :
    (T.erase a hsub hroot).parent i = (T.eraseParent a (eraseEquiv i)).map eraseEquiv.symm :=
  Option.map_id'.symm

/-- A level has parent `j` in the tree with `a` taken out exactly when `eraseParent` sends it to
`j`. -/
@[simp]
theorem erase_parent_eq_some_iff {i j : (T.erase a hsub hroot).ι} :
    (T.erase a hsub hroot).parent i = some j ↔
      T.eraseParent a (eraseEquiv i) = some (eraseEquiv j) := by
  rw [erase_parent, Option.map_eq_some_iff]
  exact ⟨fun ⟨k, hk, e⟩ ↦ eraseEquiv.symm_apply_eq.1 e ▸ hk, fun h ↦ ⟨_, h, by simp⟩⟩

/-- A level has no parent in the tree with `a` taken out exactly when `eraseParent` sends it to
`none`. It is not `@[simp]`, since `parent_eq_none_iff` rewrites its left side. -/
theorem erase_parent_eq_none_iff {i : (T.erase a hsub hroot).ι} :
    (T.erase a hsub hroot).parent i = none ↔ T.eraseParent a (eraseEquiv i) = none := by
  rw [erase_parent, Option.map_eq_none_iff]

/-- When the root is taken out, a level has parent `j` in the new tree exactly when it has
parent `j` in `T`: the child of the root becomes the root, and the other levels keep their
parents. -/
theorem erase_root_parent_eq_some_iff (h : a = T.root) {i j : (T.erase a hsub hroot).ι} :
    (T.erase a hsub hroot).parent i = some j ↔
      T.parent (eraseEquiv i).val = some (eraseEquiv j).val := by
  subst h
  simp [parent_root]

/-- The bubbling points of the tree with `a` taken out are given by `eraseW`. -/
@[simp]
theorem erase_w (i : (T.erase a hsub hroot).ι) :
    (T.erase a hsub hroot).w i = T.eraseW a (eraseEquiv i) :=
  (rfl)

/-- The tree with `a` taken out has one level fewer. -/
theorem natCard_erase_lt : Nat.card (T.erase a hsub hroot).ι < Nat.card T.ι :=
  (Nat.card_congr eraseEquiv).trans_lt
    (Finite.card_subtype_lt (p := (· ≠ a)) (x := a) (not_not.2 rfl))

/-- A function on the levels of `T` that vanishes at `a` has the same sum over the levels of `T`
as over those of the tree with `a` taken out. -/
theorem sum_erase {β : Type*} [AddCommMonoid β] (f : T.ι → β) (ha : f a = 0) :
    ∑ i : (T.erase a hsub hroot).ι, f (eraseEquiv i).val = ∑ i, f i := by
  classical
  rw [Fintype.sum_eq_add_sum_subtype_ne f a, ha, zero_add]
  exact Fintype.sum_equiv eraseEquiv _ _ fun _ ↦ rfl

variable {M : Type*} {u : T.ι → OnePoint ℂ → M}

/-- **Spheres stay attached when a level with a constant sphere is taken out**: the child of `a`
takes at `∞` the value of the constant, which is the value of the sphere of the parent of `a` at
the bubbling point of `a`. -/
theorem IsAttached.erase (hu : T.IsAttached u) (hc : ∀ z z', u a z = u a z') :
    (T.erase a hsub hroot).IsAttached fun i ↦ u (eraseEquiv i).val := by
  refine isAttached_iff.2 fun i j hij ↦ ?_
  simp only [erase_w, eraseW_apply]
  rcases T.eraseParent_eq_some_iff.1 (erase_parent_eq_some_iff.1 hij) with h | ⟨h, h'⟩
  · rw [ite_eq_right fun e ↦ (eraseEquiv j).property (Option.some_injective _ (h.symm.trans e))]
    exact hu.apply_infty h
  · rw [ite_eq_left h, hu.apply_infty h, hc _ ∞, hu.apply_infty h']

/-- When the sphere of `a` is constant, the sphere of the root of the tree with `a` taken out
takes at `∞` the value of the sphere of the root of `T`. -/
theorem IsAttached.erase_root_infty (hu : T.IsAttached u) (hc : ∀ z z', u a z = u a z') :
    u (eraseEquiv (T.erase a hsub hroot).root).val ∞ = u T.root ∞ := by
  rw [erase_root]
  by_cases h : a = T.root
  · rw [hu.apply_infty (T.parent_eraseRoot_val_of_eq h), hc _ ∞, h]
  · rw [T.eraseRoot_val_of_ne h]

/-- **Taking out a level with a constant sphere keeps the non-constant spheres**: the levels of
the tree with `a` taken out that have a non-constant sphere correspond one to one, through
`eraseEquiv`, to those of `T`. So the sums over the spheres of a function that vanishes on
constant maps are the same (`HasSameSpheres.hasSphereSum`). -/
theorem hasSameSpheres_erase (hc : ∀ z z', u a z = u a z') :
    HasSameSpheres (fun i : (T.erase a hsub hroot).ι ↦ u (eraseEquiv i).val) u :=
  hasSameSpheres_comp_of_injective u (Subtype.val_injective.comp eraseEquiv.injective)
    fun b hb ↦ ⟨eraseEquiv.symm ⟨b, fun h ↦ hb _ (h ▸ funext fun z ↦ hc z ∞)⟩, by simp⟩

/-- **Contraction of the constant levels with fewer than two children.** Given spheres `u` on the
levels of a rooted tree of bubble levels `T` that are attached and not all constant, there are a
rooted tree `T'` and an injective map `f` from its levels to those of `T` such that:

* every level of `T` with a nonconstant sphere is `f b` for a level `b` of `T'`, so that `f`
  matches the levels of `T'` with a nonconstant sphere `u (f b)` one to one with those of `T`;
* the spheres `u (f b)` are attached on `T'`;
* the sphere of the root of `T'` takes at `∞` the value of the sphere of the root of `T`;
* every level of `T'` with a constant sphere has at least two children, the clause `isStable` of
  the field `isStablePseudoholomorphic` of `SymplecticGeometry.Floer.BubblingLimit`.

The tree `T'` is obtained by taking out, one at a time, constant levels with at most one child
(`erase`). -/
theorem exists_contraction (T : BubbleLevelTree w₀) {u : T.ι → OnePoint ℂ → M}
    (hu : T.IsAttached u) (hne : ∃ a, ¬ ∀ z z', u a z = u a z') :
    ∃ (T' : BubbleLevelTree w₀) (f : T'.ι → T.ι), Function.Injective f ∧
      (∀ a, (¬ ∀ z z', u a z = u a z') → a ∈ Set.range f) ∧
      T'.IsAttached (fun b ↦ u (f b)) ∧ u (f T'.root) ∞ = u T.root ∞ ∧
      T'.IsStable (fun b ↦ u (f b)) := by
  induction hn : Nat.card T.ι using Nat.strong_induction_on generalizing T with
  | _ n ih => ?_
  by_cases hs : ∃ a, (∀ z z', u a z = u a z') ∧ Nat.card {c // T.parent c = some a} < 2
  · obtain ⟨a, hc, ha⟩ := hs
    have hsub := T.eq_of_parent_eq_some_of_natCard_lt_two ha
    obtain ⟨a', ha'⟩ := hne
    have haa' : a' ≠ a := fun e ↦ ha' (e ▸ hc)
    have hroot : a = T.root → ∃ b, T.parent b = some a := by
      rintro rfl
      by_contra! hb
      exact haa' (T.eq_root_of_forall_parent_ne_some_root hb a')
    obtain ⟨T', f, hf, hrange, hatt, hrt, hstab⟩ :=
      ih _ (hn ▸ natCard_erase_lt (hsub := hsub) (hroot := hroot)) (T.erase a hsub hroot)
        (hu.erase hc) ⟨⟨a', haa'⟩, ha'⟩ rfl
    refine ⟨T', fun b ↦ (eraseEquiv (f b)).val,
      Subtype.val_injective.comp (eraseEquiv.injective.comp hf), fun c hc' ↦ ?_, hatt,
      hrt.trans (hu.erase_root_infty hc), hstab⟩
    obtain ⟨b, hb⟩ := hrange (eraseEquiv.symm ⟨c, fun e ↦ hc' (e ▸ hc)⟩) (by simpa using hc')
    exact ⟨b, by simp [hb]⟩
  · push Not at hs
    exact ⟨T, id, Function.injective_id, fun a _ ↦ ⟨a, rfl⟩, hu, rfl, ⟨hs⟩⟩

/-- **Erasing an unstable constant root.** Let `u` be attached spheres on a rooted tree of bubble
levels `T` such that every level other than the root with a constant sphere has at least two
children, and such that `T` has a level other than its root or the sphere of the root is not
constant. Then there are a rooted tree `T'` and an injective map `f` from its levels to those of
`T` such that:

* every level of `T` other than its root is `f b` for a level `b` of `T'`, and so is the root
  when its sphere is not constant or it has at least two children;
* `f` reads the parents of `T'` off `T`: `b'` is the parent of `b` in `T'` exactly when `f b'` is
  the parent of `f b` in `T`;
* the root of `T'` goes to the root of `T`, or to a child of it, and then the sphere of the root
  of `T` is constant; every other level `b` of `T'` has the bubbling point `T.w (f b)`;
* the spheres `u (f b)` are attached on `T'`, and the sphere of the root of `T'` takes at `∞` the
  value of the sphere of the root of `T`;
* every level of `T'` with a constant sphere has at least two children;
* the levels `b` of `T'` with a non-constant sphere `u (f b)` correspond one to one, through
  `f`, to the levels of `T` with a non-constant sphere (`HasSameSpheres`);
* for every `F` that vanishes on constant maps, the sum of `F (u (f b))` over the levels of `T'`
  is the sum of `F (u a)` over the levels of `T`.

The proof takes `T'` to be `T` when the root is stable; otherwise the root has a constant sphere
and exactly one child, and it takes `T.erase T.root`, in which that child becomes the root.
Since `f` matches the parents, a subtree of `T` hanging from a level other than its root is the
image under `f` of the subtree of `T'` hanging from the corresponding level, with the same
bubbling points below its top. -/
theorem exists_root_contraction (T : BubbleLevelTree w₀) {u : T.ι → OnePoint ℂ → M}
    (hu : T.IsAttached u)
    (hstab : ∀ a, a ≠ T.root → (∀ z z', u a z = u a z') →
      2 ≤ Nat.card {c // T.parent c = some a})
    (hne : (∃ a, a ≠ T.root) ∨ ¬ ∀ z z', u T.root z = u T.root z') :
    ∃ (T' : BubbleLevelTree w₀) (f : T'.ι → T.ι), Function.Injective f ∧
      (∀ a, a ≠ T.root → a ∈ Set.range f) ∧
      (((∀ z z', u T.root z = u T.root z') → 2 ≤ Nat.card {c // T.parent c = some T.root}) →
        T.root ∈ Set.range f) ∧
      (∀ b b', T'.parent b = some b' ↔ T.parent (f b) = some (f b')) ∧
      (f T'.root = T.root ∨
        T.parent (f T'.root) = some T.root ∧ ∀ z z', u T.root z = u T.root z') ∧
      (∀ b, b ≠ T'.root → T'.w b = T.w (f b)) ∧
      T'.IsAttached (fun b ↦ u (f b)) ∧ u (f T'.root) ∞ = u T.root ∞ ∧
      T'.IsStable (fun b ↦ u (f b)) ∧
      HasSameSpheres (fun b ↦ u (f b)) u ∧
      HasSphereSum (fun b ↦ u (f b)) fun F ↦ ∑ a, F (u a) := by
  by_cases hs : (∀ z z', u T.root z = u T.root z') ∧ Nat.card {c // T.parent c = some T.root} < 2
  · obtain ⟨hc, hlt⟩ := hs
    have hsub := T.eq_of_parent_eq_some_of_natCard_lt_two hlt
    have hroot : T.root = T.root → ∃ b, T.parent b = some T.root := by
      refine fun _ ↦ by_contra fun hb ↦ ?_
      push Not at hb
      rcases hne with ⟨a, ha⟩ | hne
      exacts [ha (T.eq_root_of_forall_parent_ne_some_root hb a), hne hc]
    have hss : HasSameSpheres (fun b : (T.erase T.root hsub hroot).ι ↦ u (eraseEquiv b).val) u :=
      hasSameSpheres_erase hc
    refine ⟨T.erase T.root hsub hroot, fun b ↦ (eraseEquiv b).val,
      Subtype.val_injective.comp eraseEquiv.injective,
      fun a ha ↦ ⟨eraseEquiv.symm ⟨a, ha⟩, by simp⟩, fun h ↦ absurd (h hc) (by omega),
      fun _ _ ↦ erase_root_parent_eq_some_iff rfl,
      .inr ⟨by simp only [erase_root]; exact T.parent_eraseRoot_val_of_eq rfl, hc⟩, fun b hb ↦ ?_,
      hu.erase hc, hu.erase_root_infty hc, ⟨fun b hb ↦ ?_⟩, hss, hss.hasSphereSum⟩
    · have hn : T.parent (eraseEquiv b).val ≠ some T.root := fun h ↦ hb <|
        eq_erase_root_iff.2 (Subtype.ext (hsub h (T.parent_eraseRoot_val_of_eq rfl)))
      rw [erase_w, eraseW_apply, ite_eq_right hn]
    · refine (hstab _ (eraseEquiv b).property hb).trans
        (Nat.card_le_card_of_surjective
          (fun c ↦ ⟨(eraseEquiv c.val).val, (erase_root_parent_eq_some_iff rfl).1 c.property⟩)
          fun c ↦ ?_)
      have hc' : c.val ≠ T.root := fun e ↦ by simpa [e, parent_root] using c.property
      exact ⟨⟨eraseEquiv.symm ⟨c.val, hc'⟩,
        (erase_root_parent_eq_some_iff rfl).2 (by simpa using c.property)⟩, by simp⟩
  · refine ⟨T, id, Function.injective_id, fun a _ ↦ ⟨a, rfl⟩, fun _ ↦ ⟨_, rfl⟩,
      fun _ _ ↦ Iff.rfl, .inl rfl, fun _ _ ↦ rfl, hu, rfl, ⟨fun b hb ↦ ?_⟩,
      .rfl, HasSameSpheres.rfl.hasSphereSum⟩
    by_cases hb' : b = T.root
    · subst hb'
      exact not_lt.1 fun h ↦ hs ⟨hb, h⟩
    · exact hstab b hb' hb

/-- **A full subtree that avoids the root passes to a contraction of the root.** Let `f` map the
levels of `T'` injectively to those of `T`, reaching every level other than the root, with
`T'.parent b = some b'` exactly when `T.parent (f b) = some (f b')`, and with `T'.w b = T.w (f b)`
for every level `b` other than the root of `T'`, as `exists_root_contraction` gives. Let `ι` embed
a tree `S` with spheres `V` as a full subtree of `T` with spheres `U`, sending the root of `S` to a
level other than the root of `T`. Then `ι` factors as `f ∘ ι'`, where `ι'` embeds `S` with its
spheres `V` as a full subtree of `T'` with the spheres `U (f b)`. -/
theorem exists_embedding_comp_eq {T' : BubbleLevelTree w₀} {w₁ : ℝ × ℝ} {S : BubbleLevelTree w₁}
    {U : T.ι → OnePoint ℂ → M} {V : S.ι → OnePoint ℂ → M}
    {f : T'.ι → T.ι} (hf : Function.Injective f) (hrange : ∀ a, a ≠ T.root → a ∈ Set.range f)
    (hpar : ∀ b b', T'.parent b = some b' ↔ T.parent (f b) = some (f b'))
    (hw : ∀ b, b ≠ T'.root → T'.w b = T.w (f b)) {ι : S.ι ↪ T.ι}
    (hι : T.IsFullSubtreeEmbedding U S V ι) (hιr : ι S.root ≠ T.root) :
    ∃ ι' : S.ι ↪ T'.ι, (∀ j, f (ι' j) = ι j) ∧
      T'.IsFullSubtreeEmbedding (fun b ↦ U (f b)) S V ι' := by
  have hne (j : S.ι) : ι j ≠ T.root := by
    by_cases hj : j = S.root
    · exact hj ▸ hιr
    obtain ⟨j', hj'⟩ := S.exists_parent_eq_some hj
    intro h
    simpa [h, parent_root] using hι.parent_eq j j' hj'
  choose g hg using fun j ↦ hrange (ι j) (hne j)
  obtain ⟨ι', hι'⟩ : ∃ ι' : S.ι ↪ T'.ι, ∀ j, f (ι' j) = ι j :=
    ⟨⟨g, fun j j' h ↦ ι.injective (by rw [← hg, ← hg, h])⟩, hg⟩
  have hpar' (j j' : S.ι) (h : S.parent j = some j') : T'.parent (ι' j) = some (ι' j') :=
    (hpar _ _).2 (by rw [hι', hι']; exact hι.parent_eq j j' h)
  refine ⟨ι', hι', ⟨fun j hj ↦ ?_, fun j r hr ↦ ?_⟩, hpar', fun j ↦ by rw [hι', hι.sphere_eq]⟩
  · obtain ⟨j', hj'⟩ := S.exists_parent_eq_some hj
    have hr : ι' j ≠ T'.root := fun h ↦ by simpa [h, parent_root] using hpar' j j' hj'
    rw [hw _ hr, hι', hι.w_eq j hj]
  · obtain ⟨j', hj', hr'⟩ := hι.exists_eq_of_parent_eq_some j (f r)
      (by rw [← hι']; exact (hpar _ _).1 hr)
    exact ⟨j', hj', hf (hr'.trans (hι' j').symm)⟩

end BubbleLevelTree

end SymplecticGeometry.Floer

end
