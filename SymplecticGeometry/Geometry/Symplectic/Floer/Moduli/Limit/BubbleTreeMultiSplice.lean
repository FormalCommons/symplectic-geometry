/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Data.Fintype.BigOperators
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.BubbleTreeCurve
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.SphereSum
import SymplecticGeometry.Combinatorics.ParentForest

/-!
# Splicing rooted trees of bubble levels into several levels of another at once

Let `T : BubbleLevelTree w₀` be a rooted tree of bubble levels, `ν : κ → T.ι` an injective map
that picks out some of its levels, and for each `k : κ` a tree `R k`, pinned at the bubbling
point `T.w (ν k)`, with a leaf `l k`. `SymplecticGeometry.Floer.BubbleLevelTree.spliceNecks`
puts the tree `R k` into the edge above each level `ν k`, at once for all `k`, with `ν k` in the
place of the leaf `l k`: the root of `R k` takes the parent of `ν k` in `T`, the level `ν k`
takes the parent and the bubbling point of `l k`, and every other level, of `T` or of an `R k`,
keeps its parent and its bubbling point. When `l k` is the root of `R k`, the tree `R k` has no
other level, and `ν k` keeps its parent in `T`.

Indexing the trees by `κ` rather than by the levels of `T` lets a single tree be spliced in with
no cast: for `κ = Unit` and `ν = fun _ ↦ j`, the family is `fun _ ↦ R`, and the levels of
`spliceNecks` are those of `T` and those of `R` other than `l`. For a set `N` of levels, take
`κ = N` and `ν = Subtype.val`, as `AllNeckTrees.lean` does to put trees of components into the
necks above the levels of a tree of spheres. Nothing here depends on what the levels stand for.

## Main definitions

* `SymplecticGeometry.Floer.BubbleLevelTree.spliceNecks`: the trees `R k` spliced in at the
  levels `ν k`.
* `SymplecticGeometry.Floer.BubbleLevelTree.SpliceNecksLevel`: the type of its levels, the sum of
  the levels of `T` and, for each `k`, of the levels `r ≠ l k` of `R k`; `spliceNecksEquiv`
  identifies it with the levels of `spliceNecks`, through `spliceNecksInl` and `spliceNecksInr`.
* `SymplecticGeometry.Floer.BubbleLevelTree.spliceNecksParent`,
  `SymplecticGeometry.Floer.BubbleLevelTree.spliceNecksRoot`,
  `SymplecticGeometry.Floer.BubbleLevelTree.spliceNecksW`: its parent map, root and bubbling
  points, on `SpliceNecksLevel`.
* `SymplecticGeometry.Floer.BubbleLevelTree.spliceNecksSphere`: the spheres of `spliceNecks`,
  given spheres `u` on `T` and `v k` on each `R k`.
* `SymplecticGeometry.Floer.BubbleLevelTree.spliceNecksLeaf`: when the leaf `l k` is `e k none`
  for an embedding `e k` of `Option (σ k)` onto leaves of `R k`, the other leaves `e k (some x)`,
  as levels of `spliceNecks`. It is neither the root (`spliceNecksLeaf_ne_root`) nor a parent
  (`spliceNecks_parent_ne_some_spliceNecksLeaf`), and no level of `T` or of an `R k` outside the
  range of `e k` is in its range (`spliceNecksInl_notMem_range_spliceNecksLeaf`,
  `spliceNecksInr_notMem_range_spliceNecksLeaf`); a level `r ≠ e k none` of `R k` is in its
  range exactly when `r` is in that of `e k` (`spliceNecksInr_mem_range_spliceNecksLeaf_iff`).
  These are the leaves that `replaceLeaves` replaces by trees in `AllNeckTrees.lean`.

## Main results

* `SymplecticGeometry.Floer.BubbleLevelTree.wellFounded_spliceNecksParent`: the relation "is a
  child of" given by `spliceNecksParent` is well founded.
* `SymplecticGeometry.Floer.BubbleLevelTree.spliceNecks_induction`, with `spliceNecksInl_inj`,
  `spliceNecksInr_inj` and `spliceNecksInl_ne_spliceNecksInr`: the levels of `spliceNecks` are
  those of `T` and of the trees `R k`, each once.
* The lemmas `spliceNecks_root_*`, `spliceNecks_parent_*` and `spliceNecks_w_*` (all in
  `SymplecticGeometry.Floer.BubbleLevelTree`): the root, and the parents and bubbling points of
  these levels; `spliceNecks_parent_eq_some_spliceNecksInl_iff` and
  `spliceNecks_parent_eq_some_spliceNecksInr_iff` give the children of each level.
* `SymplecticGeometry.Floer.BubbleLevelTree.natCard_parent_eq_some_le_natCard_spliceNecks_inl`,
  `SymplecticGeometry.Floer.BubbleLevelTree.natCard_parent_eq_some_le_natCard_spliceNecks_inr`:
  no level loses children.
* `SymplecticGeometry.Floer.BubbleLevelTree.isAttached_spliceNecksSphere`,
  `SymplecticGeometry.Floer.BubbleLevelTree.isAttached_spliceNecksSphere_const`: the spheres of
  `spliceNecks` are attached.
* `SymplecticGeometry.Floer.BubbleLevelTree.sum_spliceNecksSphere`: a sum over the spheres of
  `spliceNecks` is the sum over `T` plus the sums over the levels that it keeps of the `R k`.
* `SymplecticGeometry.Floer.BubbleLevelTree.hasSameSpheres_spliceNecksSphere`: the non-constant
  spheres of `spliceNecks` are those of `T` together with those of the levels that it keeps of
  the `R k`, with the same maps.

## Implementation notes

A level `r` of `R k` and the level `ν k`, read as `l k`, find their parents in the same way
(`spliceNecksParentOf`): the parent of `r` in `R k` if it has one, which is not `l k` since
`l k` is a leaf, and otherwise the parent of `ν k` in `T`. The relation "is a child of" is well
founded since it maps into the lexicographic product of that of `T`, read through the map that
sends the levels of `R k` to `ν k`, and of that of the trees `R k`, below which the levels of `T`
are put. The leaves `l k` are left out of the type of levels from the start. The children
counts come from `SymplecticGeometry.natCard_parent_eq_some_le_of_injective_of_ne`.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  the proof of Theorem 5.3.1, where trees are hung in several necks of a tree at once.
-/

public noncomputable section

open Function Set
open scoped OnePoint
open Complex (equivRealProdCLM)

namespace SymplecticGeometry.Floer.BubbleLevelTree

variable {w₀ : ℝ × ℝ}

section spliceNecks

variable (T : BubbleLevelTree w₀) {κ : Type} (ν : κ → T.ι)
  {R : (k : κ) → BubbleLevelTree (T.w (ν k))} (l : (k : κ) → (R k).ι)

/-- The levels of `spliceNecks`: those of `T`, and for each `k` those of `R k` other than
`l k`. -/
abbrev SpliceNecksLevel : Type :=
  T.ι ⊕ Σ k : κ, {r : (R k).ι // r ≠ l k}

variable (hν : Injective ν) (hleaf : ∀ k r, (R k).parent r ≠ some (l k))

/-- **The parent of a level `r` of `R k` in `spliceNecks`**: its parent in `R k` if it has one,
and otherwise, for the root of `R k`, the parent of `ν k` in `T`. The level `ν k` of `T` finds
its parent as `l k` would. -/
def spliceNecksParentOf (k : κ) (r : (R k).ι) : Option (SpliceNecksLevel T ν l) :=
  (((R k).parent r).pmap (fun p hp ↦ .inr ⟨k, ⟨p, ne_of_forall_parent_ne_some (hleaf k) hp⟩⟩)
    fun _ h ↦ h).or ((T.parent (ν k)).map .inl)

open Classical in
/-- **The parent map of `spliceNecks`**: a level `ν k` of `T` has the parent of `l k` in `R k`,
or its parent in `T` when `l k` is the root of `R k`; any other level of `T` keeps its parent;
the root of `R k` has the parent of `ν k` in `T`; every other level of `R k` keeps its parent in
`R k`. -/
def spliceNecksParent : SpliceNecksLevel T ν l → Option (SpliceNecksLevel T ν l)
  | .inl i =>
    if h : ∃ k, ν k = i then spliceNecksParentOf T ν l hleaf h.choose (l h.choose)
    else (T.parent i).map .inl
  | .inr x => spliceNecksParentOf T ν l hleaf x.fst x.snd.val

variable {T ν l hleaf}

/-- A level of `R k` with a parent in `R k` keeps it. -/
theorem spliceNecksParentOf_of_parent_eq_some {k : κ} {r p : (R k).ι}
    (hp : (R k).parent r = some p) :
    spliceNecksParentOf T ν l hleaf k r =
      some (.inr ⟨k, ⟨p, ne_of_forall_parent_ne_some (hleaf k) hp⟩⟩) := by
  have : ((R k).parent r).pmap (fun p hp ↦ (.inr ⟨k,
      ⟨p, ne_of_forall_parent_ne_some (hleaf k) hp⟩⟩ : SpliceNecksLevel T ν l))
      (fun _ h ↦ h) = some (.inr ⟨k, ⟨p, ne_of_forall_parent_ne_some (hleaf k) hp⟩⟩) := by
    rw [Option.pmap_eq_some_iff]
    exact ⟨p, hp, hp, rfl⟩
  rw [spliceNecksParentOf, this, Option.some_or]

/-- The root of `R k` takes the parent of `ν k` in `T`. -/
@[simp]
theorem spliceNecksParentOf_root (k : κ) :
    spliceNecksParentOf T ν l hleaf k (R k).root = (T.parent (ν k)).map .inl := by
  have : ((R k).parent (R k).root).pmap (fun p hp ↦ (.inr ⟨k,
      ⟨p, ne_of_forall_parent_ne_some (hleaf k) hp⟩⟩ : SpliceNecksLevel T ν l))
      (fun _ h ↦ h) = none := by
    rw [Option.pmap_eq_none_iff, parent_root]
  rw [spliceNecksParentOf, this, Option.none_or]

/-- A level of `R k` has a level of `T` as parent exactly when it is the root of `R k` and that
level is the parent of `ν k`. -/
theorem spliceNecksParentOf_eq_some_inl_iff {k : κ} {r : (R k).ι} {i : T.ι} :
    spliceNecksParentOf T ν l hleaf k r = some (.inl i) ↔
      r = (R k).root ∧ T.parent (ν k) = some i := by
  by_cases hr : r = (R k).root
  · subst hr
    simp
  · obtain ⟨p, hp⟩ := (R k).exists_parent_eq_some hr
    simp [spliceNecksParentOf_of_parent_eq_some hp, hr]

/-- A level of `R k` has a level `r'` of `R m` as parent exactly when `m = k` and `r'` is its
parent in `R k`. -/
theorem spliceNecksParentOf_eq_some_inr_iff {k : κ} {r : (R k).ι}
    {y : Σ m : κ, {r : (R m).ι // r ≠ l m}} :
    spliceNecksParentOf T ν l hleaf k r = some (.inr y) ↔
      ∃ (p : (R k).ι) (hp : (R k).parent r = some p),
        y = ⟨k, ⟨p, ne_of_forall_parent_ne_some (hleaf k) hp⟩⟩ := by
  by_cases hr : r = (R k).root
  · subst hr
    simp
  · obtain ⟨p, hp⟩ := (R k).exists_parent_eq_some hr
    rw [spliceNecksParentOf_of_parent_eq_some hp, Option.some_inj, Sum.inr.injEq]
    refine ⟨fun h ↦ ⟨p, hp, h.symm⟩, ?_⟩
    rintro ⟨p', hp', rfl⟩
    obtain rfl : p = p' := Option.some_injective _ (hp.symm.trans hp')
    rfl

include hν

/-- Under `spliceNecksParent`, a level `ν k` of `T` finds its parent as `l k` would in `R k`. -/
theorem spliceNecksParent_inl_self (k : κ) :
    spliceNecksParent T ν l hleaf (.inl (ν k)) = spliceNecksParentOf T ν l hleaf k (l k) := by
  have h : ∃ k', ν k' = ν k := ⟨k, rfl⟩
  rw [spliceNecksParent, dite_eq_left h, hν h.choose_spec]

omit hν in
/-- Under `spliceNecksParent`, a level of `T` that is no `ν k` keeps its parent. -/
theorem spliceNecksParent_inl_of_forall_ne {i : T.ι} (h : ∀ k, ν k ≠ i) :
    spliceNecksParent T ν l hleaf (.inl i) = (T.parent i).map .inl := by
  rw [spliceNecksParent, dite_eq_right (not_exists.2 h)]

omit hν in
/-- Under `spliceNecksParent`, a level of `R k` finds its parent by `spliceNecksParentOf`. -/
theorem spliceNecksParent_inr (x : Σ k : κ, {r : (R k).ι // r ≠ l k}) :
    spliceNecksParent T ν l hleaf (.inr x) = spliceNecksParentOf T ν l hleaf x.fst x.snd.val :=
  (rfl)

/-- **The children of a level `a` of `T`** under `spliceNecksParent` are its children `i` in `T`
that are no `ν m` with `l m` other than the root of `R m`, and the roots of the `R m` for its
children `ν m` with `l m` other than the root of `R m`. -/
theorem spliceNecksParent_eq_some_inl_iff {x : SpliceNecksLevel T ν l} {a : T.ι} :
    spliceNecksParent T ν l hleaf x = some (.inl a) ↔
      (∃ i, T.parent i = some a ∧ (∀ m, ν m = i → l m = (R m).root) ∧ x = .inl i) ∨
        ∃ (m : κ) (h : (R m).root ≠ l m),
          T.parent (ν m) = some a ∧ x = .inr ⟨m, ⟨(R m).root, h⟩⟩ := by
  rcases x with i | ⟨m, r⟩
  · by_cases hi : ∃ m, ν m = i
    · obtain ⟨m, rfl⟩ := hi
      rw [spliceNecksParent_inl_self hν, spliceNecksParentOf_eq_some_inl_iff]
      simp only [Sum.inl.injEq, reduceCtorEq, and_false, exists_false, or_false]
      constructor
      · rintro ⟨hl, hk⟩
        exact ⟨ν m, hk, fun m' hm' ↦ hν hm' ▸ hl, rfl⟩
      · rintro ⟨i, hk, hl, rfl⟩
        exact ⟨hl m rfl, hk⟩
    · rw [spliceNecksParent_inl_of_forall_ne (not_exists.1 hi)]
      simp only [Option.map_eq_some_iff, Sum.inl.injEq, exists_eq_right, reduceCtorEq, and_false,
        exists_false, or_false]
      exact ⟨fun h ↦ ⟨i, h, fun m hm ↦ absurd ⟨m, hm⟩ hi, rfl⟩, fun ⟨_, h, _, he⟩ ↦ he ▸ h⟩
  · rw [spliceNecksParent_inr, spliceNecksParentOf_eq_some_inl_iff]
    simp only [reduceCtorEq, and_false, exists_false, false_or]
    constructor
    · rintro ⟨hr, hk⟩
      obtain ⟨r, hr'⟩ := r
      obtain rfl : r = (R m).root := hr
      exact ⟨m, hr', hk, rfl⟩
    · rintro ⟨m', h', hk, he⟩
      cases he
      exact ⟨rfl, hk⟩

/-- **The children of a level `r'` of `R m`** under `spliceNecksParent` are `ν m`, when `r'` is
the parent of `l m`, and its children in `R m`. -/
theorem spliceNecksParent_eq_some_inr_iff {x : SpliceNecksLevel T ν l} {m : κ}
    {r' : {r : (R m).ι // r ≠ l m}} :
    spliceNecksParent T ν l hleaf x = some (.inr ⟨m, r'⟩) ↔
      ((R m).parent (l m) = some r'.val ∧ x = .inl (ν m)) ∨
        ∃ r : {r : (R m).ι // r ≠ l m}, (R m).parent r.val = some r'.val ∧ x = .inr ⟨m, r⟩ := by
  rcases x with i | ⟨m', r⟩
  · by_cases hi : ∃ m, ν m = i
    · obtain ⟨m', rfl⟩ := hi
      rw [spliceNecksParent_inl_self hν, spliceNecksParentOf_eq_some_inr_iff]
      simp only [Sum.inl.injEq, reduceCtorEq, and_false, exists_false, or_false]
      constructor
      · rintro ⟨p, hp, he⟩
        cases he
        exact ⟨hp, rfl⟩
      · rintro ⟨hp, he⟩
        obtain rfl := hν he
        exact ⟨r'.val, hp, rfl⟩
    · rw [spliceNecksParent_inl_of_forall_ne (not_exists.1 hi)]
      simp only [Option.map_eq_some_iff, reduceCtorEq, and_false, exists_false, Sum.inl.injEq,
        false_iff, not_or, not_and]
      exact ⟨fun _ h ↦ hi ⟨m, h.symm⟩, by simp⟩
  · rw [spliceNecksParent_inr, spliceNecksParentOf_eq_some_inr_iff]
    simp only [reduceCtorEq, and_false, false_or, Sum.inr.injEq]
    constructor
    · rintro ⟨p, hp, he⟩
      cases he
      exact ⟨r, hp, rfl⟩
    · rintro ⟨r₀, hr₀, he⟩
      cases he
      exact ⟨r'.val, hr₀, rfl⟩

/-- **The relation "is a child of" given by `spliceNecksParent` is well founded.** A child of a
level either lies below it in `T`, once the levels of `R k` are read as `ν k`, or reads as the
same level `ν k` of `T` and lies below it in `R k`, the level `ν k` being read below every level
of `R k`. -/
theorem wellFounded_spliceNecksParent :
    WellFounded fun x y ↦ spliceNecksParent T ν l hleaf x = some y := by
  -- the levels of the trees `R k`, ordered lexicographically: by `k`, then by `parent` in `R k`
  let _ : LT (Σ' k, (R k).ι) := ⟨PSigma.Lex emptyRelation fun k r r' ↦ (R k).parent r = some r'⟩
  have : WellFoundedLT (Σ' k, (R k).ι) :=
    ⟨(emptyWf.wf.psigma_lex fun k ↦ (R k).wellFounded_parent).apply⟩
  -- a level `i` of `T` is read as `(i, ⊥)`, below every level of the `R k` spliced above it
  refine Subrelation.wf (r := InvImage
      (Prod.Lex (fun a b ↦ T.parent a = some b) (· < · : WithBot (Σ' k, (R k).ι) → _ → Prop))
      (Sum.elim (fun i ↦ (i, ⊥)) fun x ↦ (ν x.fst, ((⟨x.fst, x.snd.val⟩ : Σ' k, (R k).ι) :
        WithBot (Σ' k, (R k).ι))))) ?_
    (InvImage.wf _ (T.wellFounded_parent.prod_lex wellFounded_lt))
  intro x y h
  rcases y with k | ⟨m, r'⟩
  · rcases (spliceNecksParent_eq_some_inl_iff hν).1 h with
      ⟨i, hi, -, rfl⟩ | ⟨m, -, hm, rfl⟩
    · exact Prod.Lex.left _ _ hi
    · exact Prod.Lex.left _ _ hm
  · rcases (spliceNecksParent_eq_some_inr_iff hν).1 h with ⟨-, rfl⟩ | ⟨r, hr, rfl⟩
    · exact Prod.Lex.right _ (WithBot.bot_lt_coe _)
    · exact Prod.Lex.right _ (WithBot.coe_lt_coe.2 (PSigma.Lex.right _ hr))

omit hν

variable (T ν l) in
open Classical in
/-- **The root of `spliceNecks`**: the root of `R k` when the root of `T` is `ν k` and `l k` is
not the root of `R k`, and the root of `T` otherwise. -/
def spliceNecksRoot : SpliceNecksLevel T ν l :=
  if h : ∃ k, ν k = T.root ∧ (R k).root ≠ l k then .inr ⟨h.choose, ⟨_, h.choose_spec.2⟩⟩
  else .inl T.root

/-- The root of `spliceNecks` is that of `R k` when the root of `T` is `ν k` and `l k` is not the
root of `R k`. -/
theorem spliceNecksRoot_of_eq (hν : Injective ν) {k : κ} (hk : ν k = T.root)
    (h : (R k).root ≠ l k) : spliceNecksRoot T ν l = .inr ⟨k, ⟨(R k).root, h⟩⟩ := by
  have he : ∃ k, ν k = T.root ∧ (R k).root ≠ l k := ⟨k, hk, h⟩
  have key : ∀ (k' : κ) (h' : (R k').root ≠ l k'), k' = k →
      (.inr ⟨k', ⟨(R k').root, h'⟩⟩ : SpliceNecksLevel T ν l) = .inr ⟨k, ⟨(R k).root, h⟩⟩ := by
    rintro _ _ rfl
    rfl
  rw [spliceNecksRoot, dite_eq_left he]
  exact key _ _ (hν (he.choose_spec.1.trans hk.symm))

/-- The root of `spliceNecks` is that of `T` when for every `k` with `ν k` the root of `T`, the
leaf `l k` is the root of `R k`. -/
theorem spliceNecksRoot_of_forall (h : ∀ k, ν k = T.root → l k = (R k).root) :
    spliceNecksRoot T ν l = .inl T.root := by
  rw [spliceNecksRoot, dite_eq_right]
  rintro ⟨k, hk, hl⟩
  exact hl (h k hk).symm

variable (T ν l) in
open Classical in
/-- **The bubbling points of `spliceNecks`**: a level `ν k` of `T` has that of `l k` in `R k`,
and every other level keeps its own. -/
def spliceNecksW : SpliceNecksLevel T ν l → ℝ × ℝ :=
  Sum.elim (fun i ↦ if h : ∃ k, ν k = i then (R h.choose).w (l h.choose) else T.w i)
    fun x ↦ (R x.fst).w x.snd.val

/-- Under `spliceNecksW`, a level `ν k` of `T` has the bubbling point of `l k` in `R k`. -/
theorem spliceNecksW_inl_self (hν : Injective ν) (k : κ) :
    spliceNecksW T ν l (.inl (ν k)) = (R k).w (l k) := by
  have h : ∃ k', ν k' = ν k := ⟨k, rfl⟩
  rw [spliceNecksW, Sum.elim_inl, dite_eq_left h, hν h.choose_spec]

/-- Under `spliceNecksW`, a level of `T` that is no `ν k` keeps its bubbling point. -/
theorem spliceNecksW_inl_of_forall_ne {i : T.ι} (h : ∀ k, ν k ≠ i) :
    spliceNecksW T ν l (.inl i) = T.w i := by
  rw [spliceNecksW, Sum.elim_inl, dite_eq_right (not_exists.2 h)]

/-- Under `spliceNecksW`, a level of `R k` keeps its bubbling point. -/
theorem spliceNecksW_inr (x : Σ k : κ, {r : (R k).ι // r ≠ l k}) :
    spliceNecksW T ν l (.inr x) = (R x.fst).w x.snd.val :=
  (rfl)

/-- Under `spliceNecksW`, the level `ν k` of `T` keeps its bubbling point when `l k` is the root
of `R k`. -/
theorem spliceNecksW_inl_self_of_eq_root (hν : Injective ν) {k : κ} (h : l k = (R k).root) :
    spliceNecksW T ν l (.inl (ν k)) = T.w (ν k) := by
  rw [spliceNecksW_inl_self hν, h, w_root]

/-- Under `spliceNecksW`, a level `i` of `T` keeps its bubbling point when `l m` is the root of
`R m` for every `m` with `ν m = i`. -/
private theorem spliceNecksW_inl_of_forall_eq_root (hν : Injective ν) {i : T.ι}
    (h : ∀ m, ν m = i → l m = (R m).root) : spliceNecksW T ν l (.inl i) = T.w i := by
  by_cases hi : ∃ m, ν m = i
  · obtain ⟨m, rfl⟩ := hi
    exact spliceNecksW_inl_self_of_eq_root hν (h m rfl)
  · exact spliceNecksW_inl_of_forall_ne (not_exists.1 hi)


/-- A level of `R k` has no parent in `spliceNecks` exactly when it is the root of `R k` and
`ν k` is the root of `T`. -/
theorem spliceNecksParentOf_eq_none_iff {k : κ} {r : (R k).ι} :
    spliceNecksParentOf T ν l hleaf k r = none ↔ r = (R k).root ∧ ν k = T.root := by
  by_cases hr : r = (R k).root
  · subst hr
    simp
  · obtain ⟨p, hp⟩ := (R k).exists_parent_eq_some hr
    simp [spliceNecksParentOf_of_parent_eq_some hp, hr]

/-- `spliceNecksRoot` is a level `i` of `T` exactly when `i` is the root of `T` and `l k` is the
root of `R k` for every `k` with `ν k` the root of `T`. -/
theorem spliceNecksRoot_eq_inl_iff {i : T.ι} :
    spliceNecksRoot T ν l = .inl i ↔ i = T.root ∧ ∀ k, ν k = T.root → l k = (R k).root := by
  rw [spliceNecksRoot]
  split_ifs with h
  · simp only [false_iff, not_and, not_forall]
    obtain ⟨k, hk, hl⟩ := h
    exact fun _ ↦ ⟨k, hk, fun h ↦ hl h.symm⟩
  · simp only [Sum.inl.injEq, not_exists, not_and, not_not] at h ⊢
    exact ⟨fun h' ↦ ⟨h'.symm, fun k hk ↦ (h k hk).symm⟩, fun h' ↦ h'.1.symm⟩

/-- `spliceNecksRoot` is a level `r` of `R k` exactly when `ν k` is the root of `T` and `r` is
the root of `R k`. -/
theorem spliceNecksRoot_eq_inr_iff (hν : Injective ν) {k : κ} {r : {r : (R k).ι // r ≠ l k}} :
    spliceNecksRoot T ν l = .inr ⟨k, r⟩ ↔ ν k = T.root ∧ r.val = (R k).root := by
  constructor
  · intro he
    by_cases h : ∃ k, ν k = T.root ∧ (R k).root ≠ l k
    · obtain ⟨k', hk', hl'⟩ := h
      rw [spliceNecksRoot_of_eq hν hk' hl'] at he
      cases he
      exact ⟨hk', rfl⟩
    · rw [spliceNecksRoot, dite_eq_right h] at he
      cases he
  · rintro ⟨hk, hr⟩
    obtain ⟨r, hr'⟩ := r
    obtain rfl : r = (R k).root := hr
    exact spliceNecksRoot_of_eq hν hk hr'

include hν

variable (T ν l hleaf)

include hleaf in
/-- **The trees `R k` spliced into the edges above the levels `ν k` of `T`, at their leaves
`l k`.** Its levels are those of `T` and, for each `k`, those of `R k` other than `l k`. The
root of `R k`, pinned at `T.w (ν k)`, takes the parent of `ν k` in `T`, and is the root when
`ν k` is the root of `T` and `l k` is not the root of `R k`; the level `ν k` takes the parent and
the bubbling point that `l k` has in `R k`, and keeps its parent in `T` when `l k` is the root
of `R k`; every other level keeps its parent and its bubbling point. For `κ = Unit` it splices a
single tree into the edge above one level. It is a plain definition, so that `simp` does not
unfold it: its levels are matched with `SpliceNecksLevel T ν l` by `spliceNecksEquiv`, and those
of `T` and of the trees `R k` are seen in it through `spliceNecksInl` and `spliceNecksInr`. -/
def spliceNecks : BubbleLevelTree w₀ where
  ι := SpliceNecksLevel T ν l
  fintype := have := Finite.of_injective ν hν; Fintype.ofFinite _
  root := spliceNecksRoot T ν l
  parent := spliceNecksParent T ν l hleaf
  parent_eq_none_iff x := by
    refine Iff.trans ?_ eq_comm
    rcases x with i | ⟨k, r⟩
    · by_cases hi : ∃ m, ν m = i
      · obtain ⟨m, rfl⟩ := hi
        rw [spliceNecksParent_inl_self hν, spliceNecksParentOf_eq_none_iff,
          spliceNecksRoot_eq_inl_iff]
        exact ⟨fun ⟨hl, hm⟩ ↦ ⟨hm, fun k hk ↦ hν (hk.trans hm.symm) ▸ hl⟩,
          fun ⟨hm, h⟩ ↦ ⟨h m hm, hm⟩⟩
      · rw [spliceNecksParent_inl_of_forall_ne (not_exists.1 hi), Option.map_eq_none_iff,
          parent_eq_none_iff, spliceNecksRoot_eq_inl_iff]
        exact ⟨fun h ↦ ⟨h, fun k hk ↦ absurd ⟨k, hk.trans h.symm⟩ hi⟩, And.left⟩
    · rw [spliceNecksParent_inr, spliceNecksParentOf_eq_none_iff,
        spliceNecksRoot_eq_inr_iff hν, and_comm]
  wellFounded_parent := wellFounded_spliceNecksParent hν
  w := spliceNecksW T ν l
  w_root := by
    by_cases h : ∃ k, ν k = T.root ∧ (R k).root ≠ l k
    · obtain ⟨k, hk, hl⟩ := h
      rw [spliceNecksRoot_of_eq hν hk hl, spliceNecksW_inr, w_root, hk, w_root]
    · have h' : ∀ k, ν k = T.root → l k = (R k).root :=
        fun k hk ↦ not_not.1 fun hl ↦ h ⟨k, hk, Ne.symm hl⟩
      rw [(spliceNecksRoot_eq_inl_iff.2 ⟨rfl, h'⟩ : spliceNecksRoot T ν l = _),
        spliceNecksW_inl_of_forall_eq_root hν h', w_root]
  injOn_w y := by
    rintro x hx x' hx' h
    simp only [mem_ofPred_eq] at hx hx'
    rcases y with k | ⟨m, r'⟩
    · rcases (spliceNecksParent_eq_some_inl_iff hν).1 hx with
          ⟨i, hik, hi, rfl⟩ | ⟨m, hm, hmk, rfl⟩ <;>
        rcases (spliceNecksParent_eq_some_inl_iff hν).1 hx' with
          ⟨i', hik', hi', rfl⟩ | ⟨m', hm', hmk', rfl⟩
      · rw [spliceNecksW_inl_of_forall_eq_root hν hi,
          spliceNecksW_inl_of_forall_eq_root hν hi'] at h
        rw [T.injOn_w k hik hik' h]
      · rw [spliceNecksW_inl_of_forall_eq_root hν hi, spliceNecksW_inr, w_root] at h
        exact absurd (hi m' (T.injOn_w k hmk' hik h.symm)).symm hm'
      · rw [spliceNecksW_inl_of_forall_eq_root hν hi', spliceNecksW_inr, w_root] at h
        exact absurd (hi' m (T.injOn_w k hmk hik' h)).symm hm
      · rw [spliceNecksW_inr, spliceNecksW_inr, w_root, w_root] at h
        obtain rfl : m = m' := hν (T.injOn_w k hmk hmk' h)
        rfl
    · rcases (spliceNecksParent_eq_some_inr_iff hν).1 hx with ⟨hp, rfl⟩ | ⟨r, hr, rfl⟩ <;>
        rcases (spliceNecksParent_eq_some_inr_iff hν).1 hx' with
          ⟨hp', rfl⟩ | ⟨r₂, hr₂, rfl⟩
      · rfl
      · rw [spliceNecksW_inl_self hν, spliceNecksW_inr] at h
        exact absurd ((R m).injOn_w r'.val hp hr₂ h) r₂.property.symm
      · rw [spliceNecksW_inl_self hν, spliceNecksW_inr] at h
        exact absurd ((R m).injOn_w r'.val hp' hr h.symm) r.property.symm
      · rw [spliceNecksW_inr, spliceNecksW_inr] at h
        obtain rfl : r = r₂ := Subtype.ext ((R m).injOn_w r'.val hr hr₂ h)
        rfl

/-- **The levels of `spliceNecks`** are those of `SpliceNecksLevel T ν l`: the levels of `T`, and
for each `k` the levels of `R k` other than `l k`. -/
def spliceNecksEquiv : SpliceNecksLevel T ν l ≃ (T.spliceNecks ν l hν hleaf).ι :=
  Equiv.refl _

/-- A level of `T`, as a level of `spliceNecks`. -/
def spliceNecksInl (i : T.ι) : (T.spliceNecks ν l hν hleaf).ι :=
  T.spliceNecksEquiv ν l hν hleaf (.inl i)

/-- A level `r ≠ l k` of `R k`, as a level of `spliceNecks`. -/
def spliceNecksInr (k : κ) (r : {r : (R k).ι // r ≠ l k}) : (T.spliceNecks ν l hν hleaf).ι :=
  T.spliceNecksEquiv ν l hν hleaf (.inr ⟨k, r⟩)

/-- The root of `spliceNecks` is `spliceNecksRoot`. -/
theorem spliceNecks_root :
    (T.spliceNecks ν l hν hleaf).root = T.spliceNecksEquiv ν l hν hleaf (spliceNecksRoot T ν l) :=
  (rfl)

/-- The parent map of `spliceNecks` is `spliceNecksParent`. -/
theorem spliceNecks_parent (x : SpliceNecksLevel T ν l) :
    (T.spliceNecks ν l hν hleaf).parent (T.spliceNecksEquiv ν l hν hleaf x) =
      (spliceNecksParent T ν l hleaf x).map (T.spliceNecksEquiv ν l hν hleaf) :=
  -- `spliceNecksEquiv` is the identity of the type of levels
  (congrFun Option.map_id _).symm

/-- The bubbling points of `spliceNecks` are given by `spliceNecksW`. -/
theorem spliceNecks_w (x : SpliceNecksLevel T ν l) :
    (T.spliceNecks ν l hν hleaf).w (T.spliceNecksEquiv ν l hν hleaf x) = spliceNecksW T ν l x :=
  (rfl)

@[simp]
theorem spliceNecksEquiv_inl (i : T.ι) :
    T.spliceNecksEquiv ν l hν hleaf (.inl i) = T.spliceNecksInl ν l hν hleaf i :=
  (rfl)

@[simp]
theorem spliceNecksEquiv_inr (k : κ) (r : {r : (R k).ι // r ≠ l k}) :
    T.spliceNecksEquiv ν l hν hleaf (.inr ⟨k, r⟩) = T.spliceNecksInr ν l hν hleaf k r :=
  (rfl)

theorem spliceNecksEquiv_comp_inl :
    T.spliceNecksEquiv ν l hν hleaf ∘ Sum.inl = T.spliceNecksInl ν l hν hleaf :=
  (rfl)

theorem spliceNecksInl_injective : Injective (T.spliceNecksInl ν l hν hleaf) :=
  fun _ _ h ↦ Sum.inl_injective ((T.spliceNecksEquiv ν l hν hleaf).injective h)

@[simp]
theorem spliceNecksInl_inj {i i' : T.ι} :
    T.spliceNecksInl ν l hν hleaf i = T.spliceNecksInl ν l hν hleaf i' ↔ i = i' :=
  (T.spliceNecksInl_injective ν l hν hleaf).eq_iff

/-- Two levels of the trees `R k` and `R k'` are equal in `spliceNecks` exactly when they are
levels of the same tree, equal there. -/
@[simp]
theorem spliceNecksInr_inj {k k' : κ} {r : {r : (R k).ι // r ≠ l k}}
    {r' : {r : (R k').ι // r ≠ l k'}} :
    T.spliceNecksInr ν l hν hleaf k r = T.spliceNecksInr ν l hν hleaf k' r' ↔ k = k' ∧ r ≍ r' :=
  ((T.spliceNecksEquiv ν l hν hleaf).injective.eq_iff.trans Sum.inr_injective.eq_iff).trans
    Sigma.mk.inj_iff

theorem spliceNecksInr_injective (k : κ) : Injective (T.spliceNecksInr ν l hν hleaf k) :=
  fun _ _ h ↦ eq_of_heq ((T.spliceNecksInr_inj ν l hν hleaf).1 h).2

@[simp]
theorem spliceNecksInl_ne_spliceNecksInr (i : T.ι) (k : κ) (r : {r : (R k).ι // r ≠ l k}) :
    T.spliceNecksInl ν l hν hleaf i ≠ T.spliceNecksInr ν l hν hleaf k r :=
  fun h ↦ Sum.inl_ne_inr ((T.spliceNecksEquiv ν l hν hleaf).injective h)

@[simp]
theorem spliceNecksInr_ne_spliceNecksInl (k : κ) (r : {r : (R k).ι // r ≠ l k}) (i : T.ι) :
    T.spliceNecksInr ν l hν hleaf k r ≠ T.spliceNecksInl ν l hν hleaf i :=
  (T.spliceNecksInl_ne_spliceNecksInr ν l hν hleaf i k r).symm

variable {T ν l hν hleaf}

/-- **Induction on the levels of `spliceNecks`**: a property holds on all of them when it holds
on the levels of `T` and on those of the trees `R k` other than `l k`. -/
@[elab_as_elim]
theorem spliceNecks_induction {motive : (T.spliceNecks ν l hν hleaf).ι → Prop}
    (inl : ∀ i, motive (T.spliceNecksInl ν l hν hleaf i))
    (inr : ∀ k r, motive (T.spliceNecksInr ν l hν hleaf k r))
    (x : (T.spliceNecks ν l hν hleaf).ι) : motive x := by
  obtain ⟨i | ⟨k, r⟩, rfl⟩ := (T.spliceNecksEquiv ν l hν hleaf).surjective x
  · exact inl i
  · exact inr k r

/-- The root of `spliceNecks` is that of `T` when for every `k` with `ν k` the root of `T`, the
leaf `l k` is the root of `R k`. -/
@[simp]
theorem spliceNecks_root_of_forall (h : ∀ k, ν k = T.root → l k = (R k).root) :
    (T.spliceNecks ν l hν hleaf).root = T.spliceNecksInl ν l hν hleaf T.root := by
  rw [spliceNecks_root, spliceNecksRoot_of_forall h, spliceNecksEquiv_inl]

/-- The root of `spliceNecks` is that of `R k` when the root of `T` is `ν k` and `l k` is not the
root of `R k`. -/
theorem spliceNecks_root_of_eq {k : κ} (hk : ν k = T.root) (h : (R k).root ≠ l k) :
    (T.spliceNecks ν l hν hleaf).root = T.spliceNecksInr ν l hν hleaf k ⟨(R k).root, h⟩ := by
  rw [spliceNecks_root, spliceNecksRoot_of_eq hν hk h, spliceNecksEquiv_inr]

/-- A level of `T` that is no `ν k` keeps its parent in `spliceNecks`. -/
@[simp]
theorem spliceNecks_parent_spliceNecksInl_of_forall_ne {i : T.ι} (h : ∀ k, ν k ≠ i) :
    (T.spliceNecks ν l hν hleaf).parent (T.spliceNecksInl ν l hν hleaf i) =
      (T.parent i).map (T.spliceNecksInl ν l hν hleaf) := by
  rw [← spliceNecksEquiv_inl, spliceNecks_parent, spliceNecksParent_inl_of_forall_ne h,
    Option.map_map, spliceNecksEquiv_comp_inl]

/-- A level `ν k` of `T` takes in `spliceNecks` the parent of `l k` in `R k`. -/
theorem spliceNecks_parent_spliceNecksInl_self_of_parent_eq_some {k : κ}
    {p : {r : (R k).ι // r ≠ l k}} (hp : (R k).parent (l k) = some p.val) :
    (T.spliceNecks ν l hν hleaf).parent (T.spliceNecksInl ν l hν hleaf (ν k)) =
      some (T.spliceNecksInr ν l hν hleaf k p) := by
  rw [← spliceNecksEquiv_inl, spliceNecks_parent, spliceNecksParent_inl_self hν,
    spliceNecksParentOf_of_parent_eq_some hp, Option.map_some, spliceNecksEquiv_inr]

/-- When `l k` is the root of `R k`, the level `ν k` of `T` keeps its parent in `spliceNecks`. -/
@[simp]
theorem spliceNecks_parent_spliceNecksInl_self_of_eq_root {k : κ} (h : l k = (R k).root) :
    (T.spliceNecks ν l hν hleaf).parent (T.spliceNecksInl ν l hν hleaf (ν k)) =
      (T.parent (ν k)).map (T.spliceNecksInl ν l hν hleaf) := by
  rw [← spliceNecksEquiv_inl, spliceNecks_parent, spliceNecksParent_inl_self hν, h,
    spliceNecksParentOf_root, Option.map_map, spliceNecksEquiv_comp_inl]

/-- A level of `R k` other than its root keeps its parent in `spliceNecks`. -/
theorem spliceNecks_parent_spliceNecksInr_of_parent_eq_some {k : κ}
    {r r' : {r : (R k).ι // r ≠ l k}} (hr : (R k).parent r.val = some r'.val) :
    (T.spliceNecks ν l hν hleaf).parent (T.spliceNecksInr ν l hν hleaf k r) =
      some (T.spliceNecksInr ν l hν hleaf k r') := by
  rw [← spliceNecksEquiv_inr (k := k) (r := r), spliceNecks_parent, spliceNecksParent_inr,
    spliceNecksParentOf_of_parent_eq_some hr, Option.map_some, spliceNecksEquiv_inr]

/-- The root of `R k` takes in `spliceNecks` the parent of `ν k` in `T`. -/
@[simp]
theorem spliceNecks_parent_spliceNecksInr_root {k : κ} (h : (R k).root ≠ l k) :
    (T.spliceNecks ν l hν hleaf).parent (T.spliceNecksInr ν l hν hleaf k ⟨(R k).root, h⟩) =
      (T.parent (ν k)).map (T.spliceNecksInl ν l hν hleaf) := by
  rw [← spliceNecksEquiv_inr (k := k) (r := ⟨(R k).root, h⟩), spliceNecks_parent,
    spliceNecksParent_inr, spliceNecksParentOf_root, Option.map_map, spliceNecksEquiv_comp_inl]

/-- **The children of a level `a` of `T`** in `spliceNecks` are its children `i` in `T` that are
no `ν m` with `l m` other than the root of `R m`, and the roots of the `R m` for its children
`ν m` with `l m` other than the root of `R m`. -/
theorem spliceNecks_parent_eq_some_spliceNecksInl_iff {x : (T.spliceNecks ν l hν hleaf).ι}
    {a : T.ι} :
    (T.spliceNecks ν l hν hleaf).parent x = some (T.spliceNecksInl ν l hν hleaf a) ↔
      (∃ i, T.parent i = some a ∧ (∀ m, ν m = i → l m = (R m).root) ∧
          x = T.spliceNecksInl ν l hν hleaf i) ∨
        ∃ (m : κ) (h : (R m).root ≠ l m), T.parent (ν m) = some a ∧
          x = T.spliceNecksInr ν l hν hleaf m ⟨(R m).root, h⟩ := by
  obtain ⟨x, rfl⟩ := (T.spliceNecksEquiv ν l hν hleaf).surjective x
  rw [spliceNecks_parent, ← spliceNecksEquiv_inl, ← Option.map_some,
    (Option.map_injective (T.spliceNecksEquiv ν l hν hleaf).injective).eq_iff,
    spliceNecksParent_eq_some_inl_iff hν]
  simp only [← spliceNecksEquiv_inl, ← spliceNecksEquiv_inr, Equiv.apply_eq_iff_eq]

/-- **The children of a level `r'` of `R m`** in `spliceNecks` are `ν m`, when `r'` is the parent
of `l m`, and its children in `R m`. -/
theorem spliceNecks_parent_eq_some_spliceNecksInr_iff {x : (T.spliceNecks ν l hν hleaf).ι}
    {m : κ} {r' : {r : (R m).ι // r ≠ l m}} :
    (T.spliceNecks ν l hν hleaf).parent x = some (T.spliceNecksInr ν l hν hleaf m r') ↔
      ((R m).parent (l m) = some r'.val ∧ x = T.spliceNecksInl ν l hν hleaf (ν m)) ∨
        ∃ r : {r : (R m).ι // r ≠ l m},
          (R m).parent r.val = some r'.val ∧ x = T.spliceNecksInr ν l hν hleaf m r := by
  obtain ⟨x, rfl⟩ := (T.spliceNecksEquiv ν l hν hleaf).surjective x
  rw [spliceNecks_parent, ← spliceNecksEquiv_inr (k := m) (r := r'), ← Option.map_some,
    (Option.map_injective (T.spliceNecksEquiv ν l hν hleaf).injective).eq_iff,
    spliceNecksParent_eq_some_inr_iff hν]
  simp only [← spliceNecksEquiv_inl, ← spliceNecksEquiv_inr, Equiv.apply_eq_iff_eq]

/-- **A leaf of `R k` other than `l k` stays a leaf of `spliceNecks`.** -/
theorem spliceNecks_parent_ne_some_spliceNecksInr {k : κ} {r : {r : (R k).ι // r ≠ l k}}
    (hr : ∀ b, (R k).parent b ≠ some r.val) (x : (T.spliceNecks ν l hν hleaf).ι) :
    (T.spliceNecks ν l hν hleaf).parent x ≠ some (T.spliceNecksInr ν l hν hleaf k r) := by
  intro h
  rcases spliceNecks_parent_eq_some_spliceNecksInr_iff.1 h with ⟨hp, -⟩ | ⟨r₀, hr₀, -⟩
  exacts [hr _ hp, hr _ hr₀]

/-- A level `ν k` of `T` takes in `spliceNecks` the bubbling point of `l k` in `R k`; when `l k`
is the root of `R k`, this is `T.w (ν k)` (`spliceNecks_w_spliceNecksInl_self_of_eq_root`). -/
@[simp]
theorem spliceNecks_w_spliceNecksInl_self (k : κ) :
    (T.spliceNecks ν l hν hleaf).w (T.spliceNecksInl ν l hν hleaf (ν k)) = (R k).w (l k) := by
  rw [← spliceNecksEquiv_inl, spliceNecks_w, spliceNecksW_inl_self hν]

/-- A level `ν k` of `T` keeps its bubbling point in `spliceNecks` when `l k` is the root of
`R k`. -/
theorem spliceNecks_w_spliceNecksInl_self_of_eq_root {k : κ} (h : l k = (R k).root) :
    (T.spliceNecks ν l hν hleaf).w (T.spliceNecksInl ν l hν hleaf (ν k)) = T.w (ν k) := by
  rw [← spliceNecksEquiv_inl, spliceNecks_w, spliceNecksW_inl_self_of_eq_root hν h]

/-- A level of `T` that is no `ν k` keeps its bubbling point in `spliceNecks`. -/
@[simp]
theorem spliceNecks_w_spliceNecksInl_of_forall_ne {i : T.ι} (h : ∀ k, ν k ≠ i) :
    (T.spliceNecks ν l hν hleaf).w (T.spliceNecksInl ν l hν hleaf i) = T.w i := by
  rw [← spliceNecksEquiv_inl, spliceNecks_w, spliceNecksW_inl_of_forall_ne h]

/-- A level of `R k` keeps its bubbling point in `spliceNecks`; for the root of `R k` it is
`T.w (ν k)`. -/
@[simp]
theorem spliceNecks_w_spliceNecksInr (k : κ) (r : {r : (R k).ι // r ≠ l k}) :
    (T.spliceNecks ν l hν hleaf).w (T.spliceNecksInr ν l hν hleaf k r) = (R k).w r := by
  rw [← spliceNecksEquiv_inr (k := k) (r := r), spliceNecks_w, spliceNecksW_inr]

/-- **A level of `T` keeps its children in `spliceNecks`**: it has there at least as many
children as in `T`, the root of `R m` standing for each child `ν m` whose leaf `l m` is not the
root of `R m`. -/
theorem natCard_parent_eq_some_le_natCard_spliceNecks_inl (i : T.ι) :
    Nat.card {b // T.parent b = some i} ≤
      Nat.card {x // (T.spliceNecks ν l hν hleaf).parent x =
        some (T.spliceNecksInl ν l hν hleaf i)} := by
  refine natCard_parent_eq_some_le_of_injective_of_ne (fun b ↦ ∃ m, ν m = b ∧ (R m).root ≠ l m)
    (fun b ↦ T.spliceNecksInr ν l hν hleaf b.property.choose
      ⟨(R b.property.choose).root, b.property.choose_spec.2⟩)
    (fun b ↦ T.spliceNecksInl ν l hν hleaf b.val) (fun b b' e ↦ ?_)
    (fun b b' e ↦ Subtype.ext (spliceNecksInl_injective _ _ _ _ _ e))
    (fun _ _ ↦ spliceNecksInr_ne_spliceNecksInl _ _ _ _ _ _ _ _) (fun b hb ↦ ?_) fun b hb ↦ ?_
  · exact Subtype.ext (b.property.choose_spec.1.symm.trans
      ((congrArg ν ((spliceNecksInr_inj ..).1 e).1).trans b'.property.choose_spec.1))
  · exact spliceNecks_parent_eq_some_spliceNecksInl_iff.2 <| .inr ⟨b.property.choose,
      b.property.choose_spec.2, (congrArg T.parent b.property.choose_spec.1).trans hb, rfl⟩
  · exact spliceNecks_parent_eq_some_spliceNecksInl_iff.2 <| .inl ⟨b.val, hb,
      fun m hm ↦ Classical.byContradiction fun hr ↦ b.property ⟨m, hm, fun he ↦ hr he.symm⟩,
      rfl⟩

/-- **A level of `R k` other than `l k` keeps its children in `spliceNecks`**: it has there at
least as many children as in `R k`, the level `ν k` standing for `l k` under the parent of
`l k`. -/
theorem natCard_parent_eq_some_le_natCard_spliceNecks_inr (k : κ) (r : {r : (R k).ι // r ≠ l k}) :
    Nat.card {b // (R k).parent b = some r.val} ≤
      Nat.card {x // (T.spliceNecks ν l hν hleaf).parent x =
        some (T.spliceNecksInr ν l hν hleaf k r)} :=
  natCard_parent_eq_some_le_of_injective_of_ne (· = l k)
    (fun _ ↦ T.spliceNecksInl ν l hν hleaf (ν k))
    (fun b ↦ T.spliceNecksInr ν l hν hleaf k ⟨b.val, b.property⟩)
    (fun b b' _ ↦ Subtype.ext (b.property.trans b'.property.symm))
    (fun b b' e ↦ Subtype.ext (Subtype.mk.inj (spliceNecksInr_injective _ _ _ _ _ _ e)))
    (fun _ _ ↦ spliceNecksInl_ne_spliceNecksInr _ _ _ _ _ _ _ _)
    (fun ⟨_, h⟩ hb ↦ spliceNecks_parent_spliceNecksInl_self_of_parent_eq_some (h ▸ hb))
    fun b hb ↦ spliceNecks_parent_spliceNecksInr_of_parent_eq_some (r := ⟨b.val, b.property⟩) hb

end spliceNecks

/-! ### The other leaves of the spliced trees -/

section spliceNecksLeaf

variable (T : BubbleLevelTree w₀) {κ : Type} (ν : κ → T.ι) (hν : Injective ν)
  {R : (k : κ) → BubbleLevelTree (T.w (ν k))} {σ : κ → Type}
  {e : (k : κ) → Option (σ k) ↪ (R k).ι} (hleaf : ∀ k x r, (R k).parent r ≠ some (e k x))

/-- **The other leaves of the spliced trees.** Each tree `R k` comes with an embedding `e k` of
`Option (σ k)` onto leaves of `R k`, and is spliced in at the level `ν k` at its leaf
`e k none`. For `x : σ k`, the leaf `e k (some x)` of `R k` is a level of the spliced tree; this
is the embedding of all these leaves into its levels. -/
def spliceNecksLeaf :
    (Σ k, σ k) ↪ (T.spliceNecks ν (fun k ↦ e k none) hν fun k ↦ hleaf k none).ι where
  toFun x := T.spliceNecksInr ν _ hν _ x.1
    ⟨e x.1 (some x.2), fun h ↦ Option.some_ne_none _ ((e x.1).injective h)⟩
  inj' := by
    rintro ⟨k, x⟩ ⟨k', x'⟩ h
    obtain ⟨rfl, h⟩ := (spliceNecksInr_inj ..).1 h
    obtain rfl := Option.some_injective _ ((e k).injective (congrArg Subtype.val (eq_of_heq h)))
    rfl

/-- The other leaf `x` of the spliced trees is the level `e x.1 (some x.2)` of `R x.1`. -/
@[simp]
theorem spliceNecksLeaf_apply (x : Σ k, σ k) :
    T.spliceNecksLeaf ν hν hleaf x = T.spliceNecksInr ν _ hν _ x.1
      ⟨e x.1 (some x.2), fun h ↦ Option.some_ne_none _ ((e x.1).injective h)⟩ :=
  (rfl)

/-- A level of `T` is not one of the other leaves of the spliced trees. -/
theorem spliceNecksInl_notMem_range_spliceNecksLeaf (i : T.ι) :
    T.spliceNecksInl ν _ hν _ i ∉ range (T.spliceNecksLeaf ν hν hleaf) := by
  rintro ⟨x, h⟩
  exact spliceNecksInr_ne_spliceNecksInl _ _ _ _ _ _ _ _ h

/-- A level of `R k` outside the range of `e k` is not one of the other leaves of the spliced
trees. -/
theorem spliceNecksInr_notMem_range_spliceNecksLeaf {k : κ} {r : (R k).ι}
    (hr : r ∉ range (e k)) :
    T.spliceNecksInr ν _ hν _ k ⟨r, fun h ↦ hr ⟨none, h.symm⟩⟩ ∉
      range (T.spliceNecksLeaf ν hν hleaf) := by
  rintro ⟨⟨k', x⟩, h⟩
  obtain ⟨rfl, h⟩ := (spliceNecksInr_inj ..).1 h
  exact hr ⟨_, congrArg Subtype.val (eq_of_heq h)⟩

/-- **The levels of `R k` that are other leaves of the spliced trees**: a level `r ≠ e k none` of
`R k` is one of the other leaves of the spliced trees exactly when it is in the range of
`e k`. -/
theorem spliceNecksInr_mem_range_spliceNecksLeaf_iff {k : κ} {r : (R k).ι} (hr : r ≠ e k none) :
    T.spliceNecksInr ν _ hν _ k ⟨r, hr⟩ ∈ range (T.spliceNecksLeaf ν hν hleaf) ↔
      r ∈ range (e k) := by
  refine ⟨fun h ↦ not_not.1 fun h' ↦
    T.spliceNecksInr_notMem_range_spliceNecksLeaf ν hν hleaf h' h, ?_⟩
  rintro ⟨_ | x, rfl⟩
  · exact (hr rfl).elim
  · exact ⟨⟨k, x⟩, rfl⟩

/-- **The other leaves of the spliced trees are leaves of it.** -/
theorem spliceNecks_parent_ne_some_spliceNecksLeaf (x : Σ k, σ k)
    (b : (T.spliceNecks ν _ hν fun k ↦ hleaf k none).ι) :
    (T.spliceNecks ν _ hν fun k ↦ hleaf k none).parent b ≠
      some (T.spliceNecksLeaf ν hν hleaf x) :=
  spliceNecks_parent_ne_some_spliceNecksInr (hleaf x.1 (some x.2)) b

/-- **The other leaves of the spliced trees are not its root**: a leaf that is the root is the
only level of the spliced trees, which also have the levels of `T`. -/
theorem spliceNecksLeaf_ne_root (x : Σ k, σ k) :
    T.spliceNecksLeaf ν hν hleaf x ≠ (T.spliceNecks ν _ hν fun k ↦ hleaf k none).root := by
  intro h
  have hT := (T.spliceNecks ν _ hν fun k ↦ hleaf k none).eq_root_of_forall_parent_ne_some_root
    (fun b ↦ h ▸ T.spliceNecks_parent_ne_some_spliceNecksLeaf ν hν hleaf x b)
    (T.spliceNecksInl ν _ hν _ T.root)
  exact T.spliceNecksInl_notMem_range_spliceNecksLeaf ν hν hleaf T.root ⟨x, h.trans hT.symm⟩

end spliceNecksLeaf

section Sphere

variable {M : Type*} {T : BubbleLevelTree w₀} {κ : Type} {ν : κ → T.ι}
  {R : (k : κ) → BubbleLevelTree (T.w (ν k))} {l : (k : κ) → (R k).ι} {hν : Injective ν}
  {hleaf : ∀ k r, (R k).parent r ≠ some (l k)}

/-- **The spheres of the levels of `spliceNecks`**, given maps `u i` on the spheres of the levels
`i` of `T` and `v k r` on those of the levels `r` of each tree `R k`. -/
def spliceNecksSphere (u : T.ι → OnePoint ℂ → M) (v : (k : κ) → (R k).ι → OnePoint ℂ → M)
    (x : (T.spliceNecks ν l hν hleaf).ι) : OnePoint ℂ → M :=
  Sum.elim u (fun y ↦ v y.1 y.2.val) ((T.spliceNecksEquiv ν l hν hleaf).symm x)

theorem spliceNecksSphere_def (u : T.ι → OnePoint ℂ → M)
    (v : (k : κ) → (R k).ι → OnePoint ℂ → M) (x : (T.spliceNecks ν l hν hleaf).ι) :
    spliceNecksSphere u v x =
      Sum.elim u (fun y ↦ v y.1 y.2.val) ((T.spliceNecksEquiv ν l hν hleaf).symm x) :=
  (rfl)

/-- **The levels of `T` keep their spheres** in `spliceNecks`. -/
@[simp]
theorem spliceNecksSphere_spliceNecksInl (u : T.ι → OnePoint ℂ → M)
    (v : (k : κ) → (R k).ι → OnePoint ℂ → M) (i : T.ι) :
    spliceNecksSphere u v (T.spliceNecksInl ν l hν hleaf i) = u i := by
  rw [spliceNecksSphere_def, ← spliceNecksEquiv_inl, Equiv.symm_apply_apply, Sum.elim_inl]

/-- The levels of the trees `R k` keep their spheres in `spliceNecks`. -/
@[simp]
theorem spliceNecksSphere_spliceNecksInr (u : T.ι → OnePoint ℂ → M)
    (v : (k : κ) → (R k).ι → OnePoint ℂ → M) (k : κ) (r : {r : (R k).ι // r ≠ l k}) :
    spliceNecksSphere u v (T.spliceNecksInr ν l hν hleaf k r) = v k r := by
  rw [spliceNecksSphere_def, ← spliceNecksEquiv_inr, Equiv.symm_apply_apply, Sum.elim_inr]

/-- **The spheres of `spliceNecks` are attached** when those of `T` and of every `R k` are
attached and they agree at the new nodes: the sphere of the root of `R k` takes at `∞` the
value of the sphere of the parent of `ν k` at `T.w (ν k)`, and the sphere of the parent of
`l k` in `R k` takes at `(R k).w (l k)` the value of the sphere of `ν k` at `∞`. -/
theorem isAttached_spliceNecksSphere {u : T.ι → OnePoint ℂ → M}
    {v : (k : κ) → (R k).ι → OnePoint ℂ → M} (hu : T.IsAttached u)
    (hv : ∀ k, (R k).IsAttached (v k))
    (hroot : ∀ k i, T.parent (ν k) = some i →
      v k (R k).root ∞ = u i (equivRealProdCLM.symm (T.w (ν k)) : ℂ))
    (hlv : ∀ k p, (R k).parent (l k) = some p →
      v k p (equivRealProdCLM.symm ((R k).w (l k)) : ℂ) = u (ν k) ∞) :
    (T.spliceNecks ν l hν hleaf).IsAttached (spliceNecksSphere u v) := by
  refine isAttached_iff.2 fun x y hxy ↦ ?_
  induction x using spliceNecks_induction with
  | inl i =>
    rw [spliceNecksSphere_spliceNecksInl]
    by_cases hi : ∃ k, ν k = i
    · obtain ⟨k, rfl⟩ := hi
      by_cases hl : l k = (R k).root
      · rw [spliceNecks_parent_spliceNecksInl_self_of_eq_root hl] at hxy
        obtain ⟨i, hi, rfl⟩ := Option.map_eq_some_iff.1 hxy
        rw [spliceNecksSphere_spliceNecksInl, spliceNecks_w_spliceNecksInl_self_of_eq_root hl]
        exact hu.apply_infty hi
      · obtain ⟨p, hp⟩ := (R k).exists_parent_eq_some hl
        rw [spliceNecks_parent_spliceNecksInl_self_of_parent_eq_some
          (p := ⟨p, (R k).ne_of_parent_eq_some hp⟩) hp, Option.some_inj] at hxy
        subst hxy
        rw [spliceNecksSphere_spliceNecksInr, spliceNecks_w_spliceNecksInl_self]
        exact (hlv k p hp).symm
    · rw [spliceNecks_parent_spliceNecksInl_of_forall_ne (not_exists.1 hi)] at hxy
      obtain ⟨k, hk, rfl⟩ := Option.map_eq_some_iff.1 hxy
      rw [spliceNecksSphere_spliceNecksInl,
        spliceNecks_w_spliceNecksInl_of_forall_ne (not_exists.1 hi)]
      exact hu.apply_infty hk
  | inr k r =>
    rw [spliceNecksSphere_spliceNecksInr, spliceNecks_w_spliceNecksInr]
    by_cases hr : r.val = (R k).root
    · obtain ⟨r, hr'⟩ := r
      obtain rfl : r = (R k).root := hr
      rw [spliceNecks_parent_spliceNecksInr_root] at hxy
      obtain ⟨i, hi, rfl⟩ := Option.map_eq_some_iff.1 hxy
      rw [spliceNecksSphere_spliceNecksInl, w_root]
      exact hroot k i hi
    · obtain ⟨p, hp⟩ := (R k).exists_parent_eq_some hr
      rw [spliceNecks_parent_spliceNecksInr_of_parent_eq_some
        (r' := ⟨p, ne_of_forall_parent_ne_some (hleaf k) hp⟩) hp, Option.some_inj] at hxy
      subst hxy
      rw [spliceNecksSphere_spliceNecksInr]
      exact (hv k).apply_infty hp

/-- **Spheres of each `R k` that are all constant at the value of the sphere of `ν k` at `∞`**
give, with attached spheres on `T`, attached spheres on `spliceNecks`. -/
theorem isAttached_spliceNecksSphere_const {u : T.ι → OnePoint ℂ → M} (hu : T.IsAttached u) :
    (T.spliceNecks ν l hν hleaf).IsAttached (spliceNecksSphere u fun k _ _ ↦ u (ν k) ∞) :=
  isAttached_spliceNecksSphere hu (fun _ ↦ isAttached_const _ _)
    (fun _ _ hi ↦ hu.apply_infty hi) fun _ _ _ ↦ rfl

/-- **A sum over the spheres of `spliceNecks`** is the sum over the spheres of `T` plus the sum
over the spheres of the levels `r ≠ l k` of the trees `R k`. It holds for any `Fintype`
instance on the levels of `spliceNecks`. -/
theorem sum_spliceNecksSphere {β : Type*} [AddCommMonoid β] (f : (OnePoint ℂ → M) → β)
    (u : T.ι → OnePoint ℂ → M) (v : (k : κ) → (R k).ι → OnePoint ℂ → M)
    {_ : Fintype (T.spliceNecks ν l hν hleaf).ι} [Fintype (Σ k : κ, {r : (R k).ι // r ≠ l k})] :
    ∑ x : (T.spliceNecks ν l hν hleaf).ι, f (spliceNecksSphere u v x) =
      ∑ i, f (u i) + ∑ y : Σ k : κ, {r : (R k).ι // r ≠ l k}, f (v y.1 y.2) := by
  refine ((Fintype.sum_bijective (T.spliceNecksEquiv ν l hν hleaf)
    (T.spliceNecksEquiv ν l hν hleaf).bijective
    (Sum.elim (fun i ↦ f (u i)) fun y ↦ f (v y.1 y.2)) _ ?_).symm.trans
    (Fintype.sum_sum_type _))
  rintro (i | ⟨k, r⟩) <;> simp

/-- **The non-constant spheres of `spliceNecks`** are those of `T` together with those of the
levels `r ≠ l k` of the trees `R k`, with the same maps (`HasSameSpheres`). -/
theorem hasSameSpheres_spliceNecksSphere (u : T.ι → OnePoint ℂ → M)
    (v : (k : κ) → (R k).ι → OnePoint ℂ → M) :
    HasSameSpheres (spliceNecksSphere u v : (T.spliceNecks ν l hν hleaf).ι → OnePoint ℂ → M)
      (Sum.elim u (Sigma.uncurry fun k (r : {r : (R k).ι // r ≠ l k}) ↦ v k r)) := by
  rw [show (spliceNecksSphere u v : (T.spliceNecks ν l hν hleaf).ι → OnePoint ℂ → M) =
      Sum.elim u (fun y ↦ v y.1 y.2.val) ∘ (T.spliceNecksEquiv ν l hν hleaf).symm from
        funext (spliceNecksSphere_def u v)]
  exact hasSameSpheres_comp_equiv _ _

end Sphere

end SymplecticGeometry.Floer.BubbleLevelTree

end
