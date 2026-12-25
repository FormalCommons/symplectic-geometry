/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.BubbleTreeReplaceLeaves

/-!
# Trees of components hung in all the necks of a tree of spheres at once

Let `T : BubbleLevelTree w₀` be a rooted tree of bubble levels. Sphere components may fall in
the neck above any level of `T`, the component `a` in the neck above the level `n a`.
`NeckComponentTrees.lean` treats one neck. This file treats all of them at once.

It does so in two steps. First, `SymplecticGeometry.Floer.BubbleLevelTree.spliceNecks` puts into
the neck above each level `j` of a set `N` a tree `R j`, pinned at `T.w j`, at a leaf `l j` of
`R j` other than its root: this is `SymplecticGeometry.Floer.BubbleLevelTree.splice` for all the
levels of `N` at once. The root of `R j` takes the parent of `j` in `T`, the level `j` takes the
place of `l j`, and every other level keeps its parent and its bubbling point. Then
`SymplecticGeometry.Floer.BubbleLevelTree.spliceAllNeckTrees` takes `N` the range of `n`, the leaf
`l j` the level `e j none` of a tree `R j` with an embedding
`e j : Option {a // n a = j} ↪ (R j).ι`
of its leaves, and replaces the leaf `e (n a) (some ⟨a, rfl⟩)` of every component `a` by a tree
`S a` (`SymplecticGeometry.Floer.BubbleLevelTree.replaceLeaves`). This is the step of the proof of
Theorem 5.3.1 of McDuff and Salamon where the trees found for the components in the necks of a
tree are hung below the constant levels of those necks.

## Main definitions

* `SymplecticGeometry.Floer.BubbleLevelTree.spliceNecks`: the trees `R j` spliced into the necks
  above the levels `j ∈ N`; its levels are `spliceNecksInl i` for the levels `i` of `T` and
  `spliceNecksInr j r` for the levels `r ≠ l j` of `R j`, `j ∈ N`, and `spliceNecksEquiv`
  matches them with `SpliceNecksLevel T N l`.
* `SymplecticGeometry.Floer.BubbleLevelTree.spliceRangeNecks`: `spliceNecks` for the levels in
  the range of `n`, at the leaves `e j none`.
* `SymplecticGeometry.Floer.BubbleLevelTree.rangeNeckLeaf`: the leaf `e (n a) (some ⟨a, rfl⟩)` of
  each component `a`, as a level of `spliceRangeNecks`.
* `SymplecticGeometry.Floer.BubbleLevelTree.spliceAllNeckTrees`: the trees `R j` spliced into the
  necks above the levels in the range of `n`, with the leaf of each component `a` replaced by the
  tree `S a`.
* `SymplecticGeometry.Floer.BubbleLevelTree.spliceAllNeckTreesInl`,
  `SymplecticGeometry.Floer.BubbleLevelTree.spliceAllNeckTreesNeck`,
  `SymplecticGeometry.Floer.BubbleLevelTree.spliceAllNeckTreesInr`: its levels coming from `T`,
  from the levels of the `R j` outside the range of `e j`, and from the trees `S a`.

## Main results

* `SymplecticGeometry.Floer.BubbleLevelTree.spliceNecks_induction`, with `spliceNecksInl_inj`,
  `spliceNecksInr_inj` and `spliceNecksInl_ne_spliceNecksInr`: the levels of `spliceNecks` are
  those of `T` and of the trees `R j`, each once; the lemmas `spliceNecks_parent_*` and
  `spliceNecks_w_*` give their parents and bubbling points.
* `SymplecticGeometry.Floer.BubbleLevelTree.spliceAllNeckTrees_induction`: every level of the new
  tree comes from `T`, from an `R j` or from an `S a`; with the injectivity lemmas and the lemmas
  `spliceAllNeckTreesInl_ne_spliceAllNeckTreesNeck` and its neighbours, the three embeddings
  have disjoint images that cover the levels.
* `spliceAllNeckTrees_parent_spliceAllNeckTreesInl_of_notMem`,
  `spliceAllNeckTrees_parent_spliceAllNeckTreesInl_of_mem`,
  `spliceAllNeckTrees_parent_spliceAllNeckTreesNeck_root`,
  `spliceAllNeckTrees_parent_spliceAllNeckTreesNeck_of_parent_eq_some`,
  `spliceAllNeckTrees_parent_spliceAllNeckTreesInr_root`, and the lemmas on `w` next to them
  (all in `SymplecticGeometry.Floer.BubbleLevelTree`): the parent and the bubbling point of every
  level of `T`, of every level of an `R j`, and of the root of every `S a`.
  A level of `S a` other than its root keeps its parent and its bubbling point by the API of
  `replaceLeaves`, which applies to `spliceAllNeckTreesInr` as it stands
  (`replaceLeaves_parent_replaceLeavesInr_of_parent_eq_some`,
  `replaceLeaves_w_replaceLeavesInr_of_parent_eq_some`).

## Implementation notes

The construction of `spliceNecks` follows that of `splice` (`insertAt` and
`wellFounded_insertParent`), with the levels `l j` left out of the type of levels from the start
instead of being erased afterwards, and with a dependent lexicographic order
(`WellFounded.psigma_lex`) to show that the relation "is a child of" is well founded.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  the proof of Theorem 5.3.1.
-/

public noncomputable section

open Function Set
open scoped OnePoint

namespace SymplecticGeometry.Floer.BubbleLevelTree

variable {w₀ : ℝ × ℝ}

section spliceNecks

variable (T : BubbleLevelTree w₀) (N : Set T.ι)
  {R : (j : T.ι) → BubbleLevelTree (T.w j)} (l : (j : T.ι) → (R j).ι)

/-- The levels of `spliceNecks`: those of `T`, and for each `j ∈ N` those of `R j` other than
`l j`. -/
abbrev SpliceNecksLevel : Type :=
  T.ι ⊕ Σ j : N, {r : (R j).ι // r ≠ l j}

variable (hleaf : ∀ j r, (R j).parent r ≠ some (l j))

open Classical in
/-- **The parent map of `spliceNecks`**: a level `j ∈ N` of `T` has the parent of `l j` in
`R j`; a level of `T` outside `N` keeps its parent; the root of `R j` has the parent of `j` in
`T`; every other level of `R j` keeps its parent in `R j`. -/
def spliceNecksParent : SpliceNecksLevel T N l → Option (SpliceNecksLevel T N l)
  | .inl i =>
    if h : i ∈ N then
      ((R i).parent (l i)).pmap (fun p hp ↦ .inr ⟨⟨i, h⟩,
        ⟨p, (R i).ne_of_parent_eq_some hp⟩⟩) fun _ h ↦ h
    else (T.parent i).map .inl
  | .inr x =>
    (((R x.fst).parent x.snd.val).pmap (fun r' hr' ↦ .inr ⟨x.fst,
        ⟨r', ne_of_forall_parent_ne_some (hleaf x.fst) hr'⟩⟩) fun _ h ↦ h).or
      ((T.parent x.fst).map .inl)

variable {T N l hleaf}

/-- Under `spliceNecksParent`, a level `i ∈ N` of `T` has the parent of `l i` in `R i`. -/
theorem spliceNecksParent_inl_of_mem {i : T.ι} (h : i ∈ N) {p : {r : (R i).ι // r ≠ l i}}
    (hp : (R i).parent (l i) = some p.val) :
    spliceNecksParent T N l hleaf (.inl i) = some (.inr ⟨⟨i, h⟩, p⟩) := by
  simp only [spliceNecksParent, h, ↓reduceDIte]
  rw [Option.pmap_eq_some_iff]
  exact ⟨p.val, hp, hp, rfl⟩

/-- Under `spliceNecksParent`, a level of `T` outside `N` keeps its parent. -/
theorem spliceNecksParent_inl_of_notMem {i : T.ι} (h : i ∉ N) :
    spliceNecksParent T N l hleaf (.inl i) = (T.parent i).map .inl := by
  simp only [spliceNecksParent, h, ↓reduceDIte]

/-- Under `spliceNecksParent`, a level of `R j` with a parent in `R j` keeps it. -/
theorem spliceNecksParent_inr_of_parent_eq_some {j : N} {r r' : {r : (R j).ι // r ≠ l j}}
    (hr : (R j).parent r.val = some r'.val) :
    spliceNecksParent T N l hleaf (.inr ⟨j, r⟩) = some (.inr ⟨j, r'⟩) := by
  have : ((R j).parent r.val).pmap (fun r'' hr'' ↦ (.inr ⟨j,
      ⟨r'', ne_of_forall_parent_ne_some (hleaf j) hr''⟩⟩ : SpliceNecksLevel T N l))
      (fun _ h ↦ h) =
      some (.inr ⟨j, r'⟩) := by
    rw [Option.pmap_eq_some_iff]
    exact ⟨r'.val, hr, hr, rfl⟩
  simp only [spliceNecksParent]
  rw [this, Option.some_or]

/-- Under `spliceNecksParent`, the root of `R j` has the parent of `j` in `T`. -/
theorem spliceNecksParent_inr_root {j : N} (h : (R j).root ≠ l j) :
    spliceNecksParent T N l hleaf (.inr ⟨j, ⟨(R j).root, h⟩⟩) = (T.parent j).map .inl := by
  have : ((R j).parent (R j).root).pmap (fun r'' hr'' ↦ (.inr ⟨j,
      ⟨r'', ne_of_forall_parent_ne_some (hleaf j) hr''⟩⟩ : SpliceNecksLevel T N l))
      (fun _ h ↦ h) =
      none := by
    rw [Option.pmap_eq_none_iff, parent_root]
  simp only [spliceNecksParent]
  rw [this, Option.none_or]

variable (hl : ∀ j, l j ≠ (R j).root)
include hl

/-- **The children of a level `k` of `T`** under `spliceNecksParent` are its children in `T`
outside `N`, and the roots of the `R j` for its children `j ∈ N`. -/
theorem spliceNecksParent_eq_some_inl_iff {x : SpliceNecksLevel T N l} {k : T.ι} :
    spliceNecksParent T N l hleaf x = some (.inl k) ↔
      (∃ i, i ∉ N ∧ T.parent i = some k ∧ x = .inl i) ∨
        ∃ (j : N) (h : (R j).root ≠ l j),
          T.parent j = some k ∧ x = .inr ⟨j, ⟨(R j).root, h⟩⟩ := by
  rcases x with i | ⟨j, r⟩
  · by_cases hi : i ∈ N
    · obtain ⟨p, hp⟩ := (R i).exists_parent_eq_some (hl i)
      rw [spliceNecksParent_inl_of_mem hi (p := ⟨p, (R i).ne_of_parent_eq_some hp⟩)
        hp]
      simp only [Option.some.injEq, reduceCtorEq, false_iff, not_or, not_exists, not_and]
      exact ⟨fun i' hi' _ h ↦ hi' (Sum.inl_injective h ▸ hi), fun _ _ _ h ↦ h⟩
    · rw [spliceNecksParent_inl_of_notMem hi]
      simp only [Option.map_eq_some_iff, Sum.inl.injEq, exists_eq_right, reduceCtorEq, and_false,
        exists_false, or_false]
      exact ⟨fun h ↦ ⟨i, hi, h, rfl⟩, fun ⟨_, _, h, he⟩ ↦ he ▸ h⟩
  · by_cases hr : r.val = (R j).root
    · obtain ⟨r, hr'⟩ := r
      obtain rfl : r = (R j).root := hr
      rw [spliceNecksParent_inr_root hr']
      simp only [Option.map_eq_some_iff, Sum.inl.injEq, exists_eq_right, reduceCtorEq, and_false,
        exists_false, false_or]
      refine ⟨fun h ↦ ⟨j, hr', h, rfl⟩, ?_⟩
      rintro ⟨j', h', hj', he⟩
      cases he
      exact hj'
    · obtain ⟨r', hr'⟩ := (R j).exists_parent_eq_some hr
      rw [spliceNecksParent_inr_of_parent_eq_some
        (r' := ⟨r', ne_of_forall_parent_ne_some (hleaf j) hr'⟩) hr']
      simp only [Option.some.injEq, reduceCtorEq, false_iff, not_or, not_exists, not_and]
      refine ⟨fun _ _ _ h ↦ h, fun j' h' _ he ↦ hr ?_⟩
      cases he
      rfl

/-- **The children of a level `r'` of `R j`** under `spliceNecksParent` are `j`, when `r'` is the
parent of `l j`, and its children in `R j`. -/
theorem spliceNecksParent_eq_some_inr_iff {x : SpliceNecksLevel T N l} {j : N}
    {r' : {r : (R j).ι // r ≠ l j}} :
    spliceNecksParent T N l hleaf x = some (.inr ⟨j, r'⟩) ↔
      ((R j).parent (l j) = some r'.val ∧ x = .inl j.val) ∨
        ∃ r : {r : (R j).ι // r ≠ l j},
          (R j).parent r.val = some r'.val ∧ x = .inr ⟨j, r⟩ := by
  rcases x with i | ⟨j', r⟩
  · by_cases hi : i ∈ N
    · obtain ⟨p, hp⟩ := (R i).exists_parent_eq_some (hl i)
      rw [spliceNecksParent_inl_of_mem hi (p := ⟨p, (R i).ne_of_parent_eq_some hp⟩)
        hp]
      simp only [Option.some.injEq, Sum.inr.injEq, Sum.inl.injEq, reduceCtorEq, and_false,
        exists_false, or_false]
      constructor
      · intro he
        cases he
        exact ⟨hp, rfl⟩
      · rintro ⟨hp', rfl⟩
        obtain rfl : p = r'.val := Option.some_injective _ (hp.symm.trans hp')
        rfl
    · rw [spliceNecksParent_inl_of_notMem hi]
      simp only [Option.map_eq_some_iff, reduceCtorEq, and_false, exists_false, Sum.inl.injEq,
        false_iff, not_or, not_and]
      exact ⟨fun _ h ↦ hi (h ▸ j.property), not_false⟩
  · by_cases hr : r.val = (R j').root
    · obtain ⟨r, hr'⟩ := r
      obtain rfl : r = (R j').root := hr
      rw [spliceNecksParent_inr_root hr']
      simp only [Option.map_eq_some_iff, reduceCtorEq, and_false, exists_false, false_iff,
        not_or, not_and, not_exists]
      refine ⟨not_false, fun r₀ hr₀ he ↦ ?_⟩
      cases he
      simp at hr₀
    · obtain ⟨p, hp⟩ := (R j').exists_parent_eq_some hr
      rw [spliceNecksParent_inr_of_parent_eq_some
        (r' := ⟨p, ne_of_forall_parent_ne_some (hleaf j') hp⟩) hp]
      simp only [Option.some.injEq, Sum.inr.injEq, reduceCtorEq, and_false, false_or]
      constructor
      · intro he
        cases he
        exact ⟨r, hp, rfl⟩
      · rintro ⟨r₀, hr₀, he⟩
        cases he
        obtain rfl : p = r'.val := Option.some_injective _ (hp.symm.trans hr₀)
        rfl

omit hl in
/-- **The relation "is a child of" given by `spliceNecksParent` is well founded.** A child of a
level either lies below it in `T`, once the levels of `R j` are read as `j`, or reads as the same
level `j` of `T` and lies below it in `R j`, the level `j` being read as `l j`. -/
theorem wellFounded_spliceNecksParent (hl : ∀ j, l j ≠ (R j).root) :
    WellFounded fun x y ↦ spliceNecksParent T N l hleaf x = some y := by
  refine Subrelation.wf (r := InvImage (PSigma.Lex (fun a b ↦ T.parent a = some b)
      fun j (r r' : (R j).ι) ↦ (R j).parent r = some r')
      (Sum.elim (fun i ↦ ⟨i, l i⟩) fun x ↦ ⟨x.fst.val, x.snd.val⟩)) ?_
    (InvImage.wf _ (T.wellFounded_parent.psigma_lex fun j ↦ (R j).wellFounded_parent))
  intro x y h
  rcases y with k | ⟨j, r'⟩
  · rcases (spliceNecksParent_eq_some_inl_iff hl).1 h with
      ⟨i, -, hi, rfl⟩ | ⟨j, -, hjk, rfl⟩
    · exact PSigma.Lex.left _ _ hi
    · exact PSigma.Lex.left _ _ hjk
  · rcases (spliceNecksParent_eq_some_inr_iff hl).1 h with ⟨hp, rfl⟩ | ⟨r, hr, rfl⟩
    · exact PSigma.Lex.right _ hp
    · exact PSigma.Lex.right _ hr

variable (T N l) in
open Classical in
/-- **The root of `spliceNecks`**: the root of `R T.root` when the root of `T` is in `N`, and the
root of `T` otherwise. -/
def spliceNecksRoot : SpliceNecksLevel T N l :=
  if h : T.root ∈ N then .inr ⟨⟨T.root, h⟩, ⟨(R T.root).root, (hl T.root).symm⟩⟩
  else .inl T.root

variable (T N l) in
open Classical in
/-- **The bubbling points of `spliceNecks`**: a level `j ∈ N` of `T` has that of `l j` in `R j`,
and every other level keeps its own. -/
def spliceNecksW : SpliceNecksLevel T N l → ℝ × ℝ :=
  Sum.elim (fun i ↦ if i ∈ N then (R i).w (l i) else T.w i) fun x ↦ (R x.fst).w x.snd.val

omit hl in
/-- Under `spliceNecksW`, a level `i ∈ N` of `T` has the bubbling point of `l i` in `R i`. -/
theorem spliceNecksW_inl_of_mem {i : T.ι} (h : i ∈ N) :
    spliceNecksW T N l (.inl i) = (R i).w (l i) := by
  simp [spliceNecksW, h]

omit hl in
/-- Under `spliceNecksW`, a level of `T` outside `N` keeps its bubbling point. -/
theorem spliceNecksW_inl_of_notMem {i : T.ι} (h : i ∉ N) :
    spliceNecksW T N l (.inl i) = T.w i := by
  simp [spliceNecksW, h]

omit hl in
/-- Under `spliceNecksW`, a level of `R j` keeps its bubbling point. -/
theorem spliceNecksW_inr (x : Σ j : N, {r : (R j).ι // r ≠ l j}) :
    spliceNecksW T N l (.inr x) = (R x.fst).w x.snd.val := by
  simp [spliceNecksW]

variable (T N l hleaf)

/-- **The trees `R j` spliced into the necks above the levels `j ∈ N` of `T`, at their leaves
`l j`.** Its levels are those of `T` and, for `j ∈ N`, those of `R j` other than `l j`. The root
of `R j`, pinned at `T.w j`, takes the parent of `j` in `T`, and is the root when `j` is the root
of `T`; the level `j` takes the parent and the bubbling point that `l j` has in `R j`; every other
level keeps its parent and its bubbling point. It does at every level of `N` what `splice` does
at one level. It is a plain definition, so that `simp` does not unfold it: its levels are
matched with `SpliceNecksLevel T N l` by `spliceNecksEquiv`, and those of `T` and of the trees
`R j` are seen in it through `spliceNecksInl` and `spliceNecksInr`. -/
def spliceNecks : BubbleLevelTree w₀ where
  ι := SpliceNecksLevel T N l
  fintype := Fintype.ofFinite _
  root := spliceNecksRoot T N l hl
  parent := spliceNecksParent T N l hleaf
  parent_eq_none_iff x := by
    rcases x with i | ⟨j, r⟩
    · by_cases hi : i ∈ N
      · obtain ⟨p, hp⟩ := (R i).exists_parent_eq_some (hl i)
        rw [spliceNecksParent_inl_of_mem hi
          (p := ⟨p, (R i).ne_of_parent_eq_some hp⟩) hp, spliceNecksRoot]
        split_ifs with hr
        · simp
        · simp only [false_iff, Sum.inl.injEq]
          rintro rfl
          exact hr hi
      · rw [spliceNecksParent_inl_of_notMem hi, spliceNecksRoot, Option.map_eq_none_iff,
          parent_eq_none_iff]
        split_ifs with hr
        · simp only [iff_false]
          rintro rfl
          exact hi hr
        · simp
    · by_cases hr : r.val = (R j).root
      · obtain ⟨r, hr'⟩ := r
        obtain rfl : r = (R j).root := hr
        rw [spliceNecksParent_inr_root hr', spliceNecksRoot, Option.map_eq_none_iff,
          parent_eq_none_iff]
        obtain ⟨j, hj⟩ := j
        split_ifs with h
        · constructor
          · rintro rfl
            rfl
          · intro he
            cases he
            rfl
        · simp only [iff_false]
          rintro rfl
          exact h hj
      · obtain ⟨p, hp⟩ := (R j).exists_parent_eq_some hr
        rw [spliceNecksParent_inr_of_parent_eq_some
          (r' := ⟨p, ne_of_forall_parent_ne_some (hleaf j) hp⟩) hp,
          spliceNecksRoot]
        split_ifs with h
        · simp only [false_iff]
          intro he
          cases he
          exact hr rfl
        · simp
  wellFounded_parent := wellFounded_spliceNecksParent hl
  w := spliceNecksW T N l
  w_root := by
    rw [spliceNecksRoot]
    split_ifs with h
    · rw [spliceNecksW_inr, w_root, w_root]
    · rw [spliceNecksW_inl_of_notMem h, w_root]
  injOn_w y := by
    rintro x hx x' hx' h
    simp only [mem_ofPred_eq] at hx hx'
    rcases y with k | ⟨j, r'⟩
    · rcases (spliceNecksParent_eq_some_inl_iff hl).1 hx with
          ⟨i, hi, hik, rfl⟩ | ⟨j, hj, hjk, rfl⟩ <;>
        rcases (spliceNecksParent_eq_some_inl_iff hl).1 hx' with
          ⟨i', hi', hik', rfl⟩ | ⟨j', hj', hjk', rfl⟩
      · rw [spliceNecksW_inl_of_notMem hi, spliceNecksW_inl_of_notMem hi'] at h
        rw [T.injOn_w k hik hik' h]
      · rw [spliceNecksW_inl_of_notMem hi, spliceNecksW_inr, w_root] at h
        exact absurd (T.injOn_w k hik hjk' h ▸ j'.property) hi
      · rw [spliceNecksW_inl_of_notMem hi', spliceNecksW_inr, w_root] at h
        exact absurd (T.injOn_w k hik' hjk h.symm ▸ j.property) hi'
      · rw [spliceNecksW_inr, spliceNecksW_inr, w_root, w_root] at h
        obtain rfl : j = j' := Subtype.ext (T.injOn_w k hjk hjk' h)
        rfl
    · rcases (spliceNecksParent_eq_some_inr_iff hl).1 hx with ⟨hp, rfl⟩ | ⟨r, hr, rfl⟩ <;>
        rcases (spliceNecksParent_eq_some_inr_iff hl).1 hx' with
          ⟨hp', rfl⟩ | ⟨r₂, hr₂, rfl⟩
      · rfl
      · rw [spliceNecksW_inl_of_mem j.property, spliceNecksW_inr] at h
        exact absurd ((R j).injOn_w r'.val hp hr₂ h) r₂.property.symm
      · rw [spliceNecksW_inl_of_mem j.property, spliceNecksW_inr] at h
        exact absurd ((R j).injOn_w r'.val hp' hr h.symm) r.property.symm
      · rw [spliceNecksW_inr, spliceNecksW_inr] at h
        obtain rfl : r = r₂ := Subtype.ext ((R j).injOn_w r'.val hr hr₂ h)
        rfl

/-- **The levels of `spliceNecks`** are those of `SpliceNecksLevel T N l`: the levels of `T`, and
for each `j ∈ N` the levels of `R j` other than `l j`. -/
def spliceNecksEquiv : SpliceNecksLevel T N l ≃ (T.spliceNecks N l hleaf hl).ι :=
  Equiv.refl _

/-- A level of `T`, as a level of `spliceNecks`. -/
def spliceNecksInl (i : T.ι) : (T.spliceNecks N l hleaf hl).ι :=
  T.spliceNecksEquiv N l hleaf hl (.inl i)

/-- A level `r ≠ l j` of `R j`, for `j ∈ N`, as a level of `spliceNecks`. -/
def spliceNecksInr (j : N) (r : {r : (R j).ι // r ≠ l j}) : (T.spliceNecks N l hleaf hl).ι :=
  T.spliceNecksEquiv N l hleaf hl (.inr ⟨j, r⟩)

/-- The root of `spliceNecks` is `spliceNecksRoot`. -/
theorem spliceNecks_root :
    (T.spliceNecks N l hleaf hl).root =
      T.spliceNecksEquiv N l hleaf hl (spliceNecksRoot T N l hl) :=
  (rfl)

/-- The parent map of `spliceNecks` is `spliceNecksParent`. -/
theorem spliceNecks_parent (x : SpliceNecksLevel T N l) :
    (T.spliceNecks N l hleaf hl).parent (T.spliceNecksEquiv N l hleaf hl x) =
      (spliceNecksParent T N l hleaf x).map (T.spliceNecksEquiv N l hleaf hl) :=
  -- `spliceNecksEquiv` is the identity of the type of levels
  (congrFun Option.map_id _).symm

/-- The bubbling points of `spliceNecks` are given by `spliceNecksW`. -/
theorem spliceNecks_w (x : SpliceNecksLevel T N l) :
    (T.spliceNecks N l hleaf hl).w (T.spliceNecksEquiv N l hleaf hl x) = spliceNecksW T N l x :=
  (rfl)

@[simp]
theorem spliceNecksEquiv_inl (i : T.ι) :
    T.spliceNecksEquiv N l hleaf hl (.inl i) = T.spliceNecksInl N l hleaf hl i :=
  (rfl)

@[simp]
theorem spliceNecksEquiv_inr (j : N) (r : {r : (R j).ι // r ≠ l j}) :
    T.spliceNecksEquiv N l hleaf hl (.inr ⟨j, r⟩) = T.spliceNecksInr N l hleaf hl j r :=
  (rfl)

theorem spliceNecksEquiv_comp_inl :
    T.spliceNecksEquiv N l hleaf hl ∘ Sum.inl = T.spliceNecksInl N l hleaf hl :=
  (rfl)

theorem spliceNecksInl_injective : Injective (T.spliceNecksInl N l hleaf hl) :=
  fun _ _ h ↦ Sum.inl_injective ((T.spliceNecksEquiv N l hleaf hl).injective h)

@[simp]
theorem spliceNecksInl_inj {i i' : T.ι} :
    T.spliceNecksInl N l hleaf hl i = T.spliceNecksInl N l hleaf hl i' ↔ i = i' :=
  (T.spliceNecksInl_injective N l hleaf hl).eq_iff

/-- Two levels of the trees `R j` and `R j'` are equal in `spliceNecks` exactly when they are
levels of the same tree, equal there. -/
@[simp]
theorem spliceNecksInr_inj {j j' : N} {r : {r : (R j).ι // r ≠ l j}}
    {r' : {r : (R j').ι // r ≠ l j'}} :
    T.spliceNecksInr N l hleaf hl j r = T.spliceNecksInr N l hleaf hl j' r' ↔ j = j' ∧ r ≍ r' :=
  ((T.spliceNecksEquiv N l hleaf hl).injective.eq_iff.trans Sum.inr_injective.eq_iff).trans
    Sigma.mk.inj_iff

theorem spliceNecksInr_injective (j : N) : Injective (T.spliceNecksInr N l hleaf hl j) :=
  fun _ _ h ↦ eq_of_heq ((T.spliceNecksInr_inj N l hleaf hl).1 h).2

@[simp]
theorem spliceNecksInl_ne_spliceNecksInr (i : T.ι) (j : N) (r : {r : (R j).ι // r ≠ l j}) :
    T.spliceNecksInl N l hleaf hl i ≠ T.spliceNecksInr N l hleaf hl j r :=
  fun h ↦ Sum.inl_ne_inr ((T.spliceNecksEquiv N l hleaf hl).injective h)

@[simp]
theorem spliceNecksInr_ne_spliceNecksInl (j : N) (r : {r : (R j).ι // r ≠ l j}) (i : T.ι) :
    T.spliceNecksInr N l hleaf hl j r ≠ T.spliceNecksInl N l hleaf hl i :=
  (T.spliceNecksInl_ne_spliceNecksInr N l hleaf hl i j r).symm

variable {T N l hleaf hl}

/-- **Induction on the levels of `spliceNecks`**: a property holds on all of them when it holds
on the levels of `T` and on those of the trees `R j`, `j ∈ N`, other than `l j`. -/
@[elab_as_elim]
theorem spliceNecks_induction {motive : (T.spliceNecks N l hleaf hl).ι → Prop}
    (inl : ∀ i, motive (T.spliceNecksInl N l hleaf hl i))
    (inr : ∀ j r, motive (T.spliceNecksInr N l hleaf hl j r))
    (x : (T.spliceNecks N l hleaf hl).ι) : motive x := by
  obtain ⟨i | ⟨j, r⟩, rfl⟩ := (T.spliceNecksEquiv N l hleaf hl).surjective x
  · exact inl i
  · exact inr j r

/-- The root of `spliceNecks` is that of `T` when the root of `T` is not in `N`. -/
@[simp]
theorem spliceNecks_root_of_notMem (h : T.root ∉ N) :
    (T.spliceNecks N l hleaf hl).root = T.spliceNecksInl N l hleaf hl T.root := by
  simp only [spliceNecks_root, spliceNecksRoot, h, ↓reduceDIte, spliceNecksEquiv_inl]

/-- The root of `spliceNecks` is that of `R T.root` when the root of `T` is in `N`. -/
@[simp]
theorem spliceNecks_root_of_mem (h : T.root ∈ N) :
    (T.spliceNecks N l hleaf hl).root =
      T.spliceNecksInr N l hleaf hl ⟨T.root, h⟩ ⟨(R T.root).root, (hl T.root).symm⟩ := by
  simp only [spliceNecks_root, spliceNecksRoot, h, ↓reduceDIte, spliceNecksEquiv_inr]

/-- A level of `T` outside `N` keeps its parent in `spliceNecks`. -/
@[simp]
theorem spliceNecks_parent_spliceNecksInl_of_notMem {i : T.ι} (h : i ∉ N) :
    (T.spliceNecks N l hleaf hl).parent (T.spliceNecksInl N l hleaf hl i) =
      (T.parent i).map (T.spliceNecksInl N l hleaf hl) := by
  rw [← spliceNecksEquiv_inl, spliceNecks_parent, spliceNecksParent_inl_of_notMem h,
    Option.map_map, spliceNecksEquiv_comp_inl]

/-- A level `i ∈ N` of `T` takes in `spliceNecks` the parent of `l i` in `R i`. -/
theorem spliceNecks_parent_spliceNecksInl_of_mem {i : T.ι} (h : i ∈ N)
    {p : {r : (R i).ι // r ≠ l i}} (hp : (R i).parent (l i) = some p.val) :
    (T.spliceNecks N l hleaf hl).parent (T.spliceNecksInl N l hleaf hl i) =
      some (T.spliceNecksInr N l hleaf hl ⟨i, h⟩ p) := by
  rw [← spliceNecksEquiv_inl, spliceNecks_parent, spliceNecksParent_inl_of_mem h hp,
    Option.map_some, spliceNecksEquiv_inr]

/-- A level of `R j` other than its root keeps its parent in `spliceNecks`. -/
theorem spliceNecks_parent_spliceNecksInr_of_parent_eq_some {j : N}
    {r r' : {r : (R j).ι // r ≠ l j}} (hr : (R j).parent r.val = some r'.val) :
    (T.spliceNecks N l hleaf hl).parent (T.spliceNecksInr N l hleaf hl j r) =
      some (T.spliceNecksInr N l hleaf hl j r') := by
  rw [← spliceNecksEquiv_inr (j := j) (r := r), spliceNecks_parent,
    spliceNecksParent_inr_of_parent_eq_some hr, Option.map_some, spliceNecksEquiv_inr]

/-- The root of `R j` takes in `spliceNecks` the parent of `j` in `T`. -/
@[simp]
theorem spliceNecks_parent_spliceNecksInr_root (j : N) :
    (T.spliceNecks N l hleaf hl).parent
        (T.spliceNecksInr N l hleaf hl j ⟨(R j).root, (hl j).symm⟩) =
      (T.parent j).map (T.spliceNecksInl N l hleaf hl) := by
  rw [← spliceNecksEquiv_inr (j := j), spliceNecks_parent, spliceNecksParent_inr_root,
    Option.map_map, spliceNecksEquiv_comp_inl]

/-- **The children of a level `k` of `T`** in `spliceNecks` are its children in `T` outside `N`,
and the roots of the `R j` for its children `j ∈ N`. -/
theorem spliceNecks_parent_eq_some_spliceNecksInl_iff {x : (T.spliceNecks N l hleaf hl).ι}
    {k : T.ι} :
    (T.spliceNecks N l hleaf hl).parent x = some (T.spliceNecksInl N l hleaf hl k) ↔
      (∃ i, i ∉ N ∧ T.parent i = some k ∧ x = T.spliceNecksInl N l hleaf hl i) ∨
        ∃ j : N, T.parent j = some k ∧
          x = T.spliceNecksInr N l hleaf hl j ⟨(R j).root, (hl j).symm⟩ := by
  obtain ⟨x, rfl⟩ := (T.spliceNecksEquiv N l hleaf hl).surjective x
  rw [spliceNecks_parent, ← spliceNecksEquiv_inl, ← Option.map_some,
    (Option.map_injective (T.spliceNecksEquiv N l hleaf hl).injective).eq_iff,
    spliceNecksParent_eq_some_inl_iff hl]
  simp only [← spliceNecksEquiv_inl, ← spliceNecksEquiv_inr, Equiv.apply_eq_iff_eq]
  refine or_congr Iff.rfl ⟨fun ⟨j, _, hj, hx⟩ ↦ ⟨j, hj, hx⟩, fun ⟨j, hj, hx⟩ ↦ ⟨j, _, hj, hx⟩⟩

/-- **The children of a level `r'` of `R j`** in `spliceNecks` are `j`, when `r'` is the parent of
`l j`, and its children in `R j`. -/
theorem spliceNecks_parent_eq_some_spliceNecksInr_iff {x : (T.spliceNecks N l hleaf hl).ι}
    {j : N} {r' : {r : (R j).ι // r ≠ l j}} :
    (T.spliceNecks N l hleaf hl).parent x = some (T.spliceNecksInr N l hleaf hl j r') ↔
      ((R j).parent (l j) = some r'.val ∧ x = T.spliceNecksInl N l hleaf hl j) ∨
        ∃ r : {r : (R j).ι // r ≠ l j},
          (R j).parent r.val = some r'.val ∧ x = T.spliceNecksInr N l hleaf hl j r := by
  obtain ⟨x, rfl⟩ := (T.spliceNecksEquiv N l hleaf hl).surjective x
  rw [spliceNecks_parent, ← spliceNecksEquiv_inr (j := j) (r := r'), ← Option.map_some,
    (Option.map_injective (T.spliceNecksEquiv N l hleaf hl).injective).eq_iff,
    spliceNecksParent_eq_some_inr_iff hl]
  simp only [← spliceNecksEquiv_inl, ← spliceNecksEquiv_inr, Equiv.apply_eq_iff_eq]

/-- A level `i ∈ N` of `T` takes in `spliceNecks` the bubbling point of `l i` in `R i`. -/
@[simp]
theorem spliceNecks_w_spliceNecksInl_of_mem {i : T.ι} (h : i ∈ N) :
    (T.spliceNecks N l hleaf hl).w (T.spliceNecksInl N l hleaf hl i) = (R i).w (l i) := by
  rw [← spliceNecksEquiv_inl, spliceNecks_w, spliceNecksW_inl_of_mem h]

/-- A level of `T` outside `N` keeps its bubbling point in `spliceNecks`. -/
@[simp]
theorem spliceNecks_w_spliceNecksInl_of_notMem {i : T.ι} (h : i ∉ N) :
    (T.spliceNecks N l hleaf hl).w (T.spliceNecksInl N l hleaf hl i) = T.w i := by
  rw [← spliceNecksEquiv_inl, spliceNecks_w, spliceNecksW_inl_of_notMem h]

/-- A level of `R j` keeps its bubbling point in `spliceNecks`; for the root of `R j` it is
`T.w j`. -/
@[simp]
theorem spliceNecks_w_spliceNecksInr (j : N) (r : {r : (R j).ι // r ≠ l j}) :
    (T.spliceNecks N l hleaf hl).w (T.spliceNecksInr N l hleaf hl j r) = (R j).w r := by
  rw [← spliceNecksEquiv_inr (j := j) (r := r), spliceNecks_w, spliceNecksW_inr]

end spliceNecks

section spliceAllNeckTrees

variable (T : BubbleLevelTree w₀) {s : Type} (n : s → T.ι)
  {R : (j : T.ι) → BubbleLevelTree (T.w j)}
  {e : (j : T.ι) → Option {a // n a = j} ↪ (R j).ι}
  (hroot : ∀ j, (R j).root ∉ range (e j)) (hleaf : ∀ j x r, (R j).parent r ≠ some (e j x))

/-- The trees `R j` spliced into the necks above the levels in the range of `n`, at their leaves
`e j none`. -/
abbrev spliceRangeNecks : BubbleLevelTree w₀ :=
  T.spliceNecks (range n) (fun j ↦ e j none) (fun j ↦ hleaf j none)
    fun j h ↦ hroot j ⟨none, h⟩

/-- **The leaves of the components in the spliced tree**: the level `e (n a) (some ⟨a, rfl⟩)` of
`R (n a)`, as a level of `T.spliceRangeNecks n hroot hleaf`. -/
def rangeNeckLeaf : s ↪ (T.spliceRangeNecks n hroot hleaf).ι where
  toFun a := T.spliceNecksInr _ _ _ _ ⟨n a, mem_range_self a⟩
    ⟨e (n a) (some ⟨a, rfl⟩), fun h ↦ Option.some_ne_none _ ((e (n a)).injective h)⟩
  inj' a a' h := by
    obtain ⟨hj, hr⟩ := (spliceNecksInr_inj ..).1 h
    -- the neck of `a'` is that of `a`, and its leaf there is the leaf of `a`
    have key : ∀ (j : range n), (⟨n a, mem_range_self a⟩ : range n) = j →
        ∀ r : {r : (R j).ι // r ≠ e j none},
        (⟨e (n a) (some ⟨a, rfl⟩), fun h ↦ Option.some_ne_none _ ((e (n a)).injective h)⟩ :
          {r : (R (n a)).ι // r ≠ e (n a) none}) ≍ r →
        ∃ x : {b // n b = j}, x.val = a ∧ e j (some x) = r.val := by
      rintro _ rfl _ hr
      exact ⟨⟨a, rfl⟩, rfl, congrArg Subtype.val (eq_of_heq hr)⟩
    obtain ⟨x, rfl, hx⟩ := key _ hj _ hr
    exact congrArg Subtype.val (Option.some_injective _ ((e _).injective hx))

/-- The leaf of the component `a` is the level `e (n a) (some ⟨a, rfl⟩)` of `R (n a)`. -/
theorem rangeNeckLeaf_apply (a : s) :
    T.rangeNeckLeaf n hroot hleaf a = T.spliceNecksInr _ _ _ _ ⟨n a, mem_range_self a⟩
      ⟨e (n a) (some ⟨a, rfl⟩), fun h ↦ Option.some_ne_none _ ((e (n a)).injective h)⟩ :=
  (rfl)

/-- A level of `T` is not a leaf of a component. -/
theorem spliceNecksInl_notMem_range_rangeNeckLeaf (i : T.ι) :
    T.spliceNecksInl _ _ _ _ i ∉ range (T.rangeNeckLeaf n hroot hleaf) := by
  rintro ⟨a, h⟩
  rw [rangeNeckLeaf_apply] at h
  exact spliceNecksInr_ne_spliceNecksInl _ _ _ _ _ _ _ _ h

/-- A level of `R j` outside the range of `e j` is not a leaf of a component. -/
theorem spliceNecksInr_notMem_range_rangeNeckLeaf {j : T.ι} (hj : j ∈ range n) {r : (R j).ι}
    (hr : r ∉ range (e j)) :
    T.spliceNecksInr _ _ _ (fun j h ↦ hroot j ⟨none, h⟩) ⟨j, hj⟩
        ⟨r, fun h ↦ hr ⟨none, h.symm⟩⟩ ∉ range (T.rangeNeckLeaf n hroot hleaf) := by
  rintro ⟨a, h⟩
  rw [rangeNeckLeaf_apply] at h
  obtain ⟨hj', hr'⟩ := (spliceNecksInr_inj ..).1 h
  obtain rfl : n a = j := congrArg Subtype.val hj'
  exact hr ⟨_, congrArg Subtype.val (eq_of_heq hr')⟩

/-- The leaves of the components are not the root of the spliced tree. -/
theorem rangeNeckLeaf_ne_root (a : s) :
    T.rangeNeckLeaf n hroot hleaf a ≠ (T.spliceRangeNecks n hroot hleaf).root := by
  by_cases h : T.root ∈ range n
  · rw [spliceNecks_root_of_mem h]
    intro he
    exact (T.spliceNecksInr_notMem_range_rangeNeckLeaf n hroot hleaf h (hroot T.root))
      ⟨a, he⟩
  · rw [spliceNecks_root_of_notMem h]
    exact fun he ↦ T.spliceNecksInl_notMem_range_rangeNeckLeaf n hroot hleaf T.root ⟨a, he⟩

/-- The leaves of the components are leaves of the spliced tree. -/
theorem spliceRangeNecks_parent_ne_some_rangeNeckLeaf (a : s)
    (b : (T.spliceRangeNecks n hroot hleaf).ι) :
    (T.spliceRangeNecks n hroot hleaf).parent b ≠ some (T.rangeNeckLeaf n hroot hleaf a) := by
  intro h
  rw [rangeNeckLeaf_apply] at h
  rcases spliceNecks_parent_eq_some_spliceNecksInr_iff.1 h with ⟨hp, -⟩ | ⟨r, hr, -⟩
  · exact hleaf _ _ _ hp
  · exact hleaf _ _ _ hr

variable [Fintype s] {w₁ : ℝ × ℝ} (S : s → BubbleLevelTree w₁)

/-- **The trees of the components hung in all the necks of `T` at once.** For each level `j` in
the range of `n`, the tree `R j` is spliced into the neck above `j`, with `j` in place of its
leaf `e j none`, and the leaf `e (n a) (some ⟨a, rfl⟩)` of each component `a` is replaced by the
tree `S a`: its root takes the parent and the bubbling point of that leaf. -/
abbrev spliceAllNeckTrees : BubbleLevelTree w₀ :=
  (T.spliceRangeNecks n hroot hleaf).replaceLeaves (T.rangeNeckLeaf n hroot hleaf)
    (T.rangeNeckLeaf_ne_root n hroot hleaf)
    (T.spliceRangeNecks_parent_ne_some_rangeNeckLeaf n hroot hleaf) S

/-- A level of `T`, as a level of `T.spliceAllNeckTrees n hroot hleaf S`. -/
abbrev spliceAllNeckTreesInl (i : T.ι) : (T.spliceAllNeckTrees n hroot hleaf S).ι :=
  replaceLeavesInl _ _ _ _ S _ (T.spliceNecksInl_notMem_range_rangeNeckLeaf n hroot hleaf i)

/-- A level of `R j` outside the range of `e j`, for `j` in the range of `n`, as a level of
`T.spliceAllNeckTrees n hroot hleaf S`. -/
abbrev spliceAllNeckTreesNeck {j : T.ι} (hj : j ∈ range n) (r : (R j).ι)
    (hr : r ∉ range (e j)) : (T.spliceAllNeckTrees n hroot hleaf S).ι :=
  replaceLeavesInl _ _ _ _ S _ (T.spliceNecksInr_notMem_range_rangeNeckLeaf n hroot hleaf hj hr)

/-- A level of the tree `S a`, as a level of `T.spliceAllNeckTrees n hroot hleaf S`. -/
abbrev spliceAllNeckTreesInr (a : s) (k : (S a).ι) : (T.spliceAllNeckTrees n hroot hleaf S).ι :=
  replaceLeavesInr _ _ _ _ S a k

/-- **The levels of `T` embed** in the new tree. -/
theorem spliceAllNeckTreesInl_injective :
    Injective (T.spliceAllNeckTreesInl n hroot hleaf S) :=
  fun _ _ h ↦ (spliceNecksInl_injective ..) ((replaceLeavesInl_inj ..).1 h)

/-- **The levels of the trees `R j` outside the ranges of `e j` embed** in the new tree: two of
them are equal there exactly when they are levels of the same tree, equal there. -/
theorem spliceAllNeckTreesNeck_inj {j j' : T.ι} {hj : j ∈ range n} {hj' : j' ∈ range n}
    {r : (R j).ι} {r' : (R j').ι} {hr : r ∉ range (e j)} {hr' : r' ∉ range (e j')} :
    T.spliceAllNeckTreesNeck n hroot hleaf S hj r hr =
      T.spliceAllNeckTreesNeck n hroot hleaf S hj' r' hr' ↔ j = j' ∧ r ≍ r' := by
  rw [replaceLeavesInl_inj, spliceNecksInr_inj]
  constructor
  · rintro ⟨h₁, h₂⟩
    obtain rfl : j = j' := congrArg Subtype.val h₁
    exact ⟨rfl, heq_of_eq (congrArg Subtype.val (eq_of_heq h₂))⟩
  · rintro ⟨rfl, h⟩
    obtain rfl := eq_of_heq h
    exact ⟨rfl, HEq.rfl⟩

/-- **The levels of each `S a` embed** in the new tree. -/
theorem spliceAllNeckTreesInr_injective (a : s) :
    Injective (T.spliceAllNeckTreesInr n hroot hleaf S a) :=
  replaceLeavesInr_injective ..

/-- Levels of the trees `S a` and `S a'` that are equal in the new tree are levels of the same
tree, equal there. -/
theorem spliceAllNeckTreesInr_inj {a a' : s} {k : (S a).ι} {k' : (S a').ι} :
    T.spliceAllNeckTreesInr n hroot hleaf S a k =
        T.spliceAllNeckTreesInr n hroot hleaf S a' k' ↔
      a = a' ∧ k ≍ k' :=
  replaceLeavesInr_inj ..

/-- A level of `T` is not a level of an `R j` in the new tree. -/
theorem spliceAllNeckTreesInl_ne_spliceAllNeckTreesNeck (i : T.ι) {j : T.ι} (hj : j ∈ range n)
    (r : (R j).ι) (hr : r ∉ range (e j)) :
    T.spliceAllNeckTreesInl n hroot hleaf S i ≠
      T.spliceAllNeckTreesNeck n hroot hleaf S hj r hr :=
  fun h ↦ spliceNecksInl_ne_spliceNecksInr _ _ _ _ _ _ _ _ ((replaceLeavesInl_inj ..).1 h)

/-- A level of `T` is not a level of an `S a` in the new tree. -/
theorem spliceAllNeckTreesInl_ne_spliceAllNeckTreesInr (i : T.ι) (a : s) (k : (S a).ι) :
    T.spliceAllNeckTreesInl n hroot hleaf S i ≠ T.spliceAllNeckTreesInr n hroot hleaf S a k :=
  replaceLeavesInl_ne_replaceLeavesInr _ _ _ _ _ _ _ _ _

/-- A level of an `R j` is not a level of an `S a` in the new tree. -/
theorem spliceAllNeckTreesNeck_ne_spliceAllNeckTreesInr {j : T.ι} (hj : j ∈ range n)
    (r : (R j).ι) (hr : r ∉ range (e j)) (a : s) (k : (S a).ι) :
    T.spliceAllNeckTreesNeck n hroot hleaf S hj r hr ≠
      T.spliceAllNeckTreesInr n hroot hleaf S a k :=
  replaceLeavesInl_ne_replaceLeavesInr _ _ _ _ _ _ _ _ _

variable {T n hroot hleaf S}

/-- **Induction on the levels of the new tree**: a property holds on all of them when it holds
on the levels of `T`, on the levels of the trees `R j` outside the range of `e j`, for `j` in the
range of `n`, and on the levels of the trees `S a`. -/
@[elab_as_elim]
theorem spliceAllNeckTrees_induction {motive : (T.spliceAllNeckTrees n hroot hleaf S).ι → Prop}
    (inl : ∀ i, motive (T.spliceAllNeckTreesInl n hroot hleaf S i))
    (neck : ∀ j (hj : j ∈ range n) r (hr : r ∉ range (e j)),
      motive (T.spliceAllNeckTreesNeck n hroot hleaf S hj r hr))
    (inr : ∀ a k, motive (T.spliceAllNeckTreesInr n hroot hleaf S a k))
    (x : (T.spliceAllNeckTrees n hroot hleaf S).ι) : motive x := by
  induction x using replaceLeaves_induction with
  | inl y hy =>
    induction y using spliceNecks_induction with
    | inl i => exact inl i
    | inr j r =>
      obtain ⟨j, hj⟩ := j
      obtain ⟨r, hr⟩ := r
      have hr' : r ∉ range (e j) := by
        rintro ⟨x | x, rfl⟩
        · exact hr rfl
        · obtain ⟨a, rfl⟩ := x
          exact hy ⟨a, rangeNeckLeaf_apply ..⟩
      exact neck j hj r hr'
  | inr a k => exact inr a k

/-- **The root of the new tree is that of `T`** when the root of `T` is not in the range of
`n`. -/
theorem spliceAllNeckTrees_root_of_notMem (h : T.root ∉ range n) :
    (T.spliceAllNeckTrees n hroot hleaf S).root =
      T.spliceAllNeckTreesInl n hroot hleaf S T.root := by
  rw [replaceLeaves_root, replaceLeavesInl_inj, spliceNecks_root_of_notMem h]

/-- **The root of the new tree is that of `R T.root`** when the root of `T` is in the range of
`n`. -/
theorem spliceAllNeckTrees_root_of_mem (h : T.root ∈ range n) :
    (T.spliceAllNeckTrees n hroot hleaf S).root =
      T.spliceAllNeckTreesNeck n hroot hleaf S h (R T.root).root (hroot T.root) := by
  rw [replaceLeaves_root, replaceLeavesInl_inj, spliceNecks_root_of_mem h]

/-- **A level of `T` outside the range of `n` keeps its parent** in the new tree. -/
theorem spliceAllNeckTrees_parent_spliceAllNeckTreesInl_of_notMem {i : T.ι}
    (hi : i ∉ range n) :
    (T.spliceAllNeckTrees n hroot hleaf S).parent (T.spliceAllNeckTreesInl n hroot hleaf S i) =
      (T.parent i).map (T.spliceAllNeckTreesInl n hroot hleaf S) := by
  cases h : T.parent i with
  | none =>
    obtain rfl := (T.parent_eq_none_iff i).1 h
    rw [Option.map_none, parent_eq_none_iff, spliceAllNeckTrees_root_of_notMem hi]
  | some k =>
    exact replaceLeaves_parent_replaceLeavesInl_of_parent_eq_some _
      (by rw [spliceNecks_parent_spliceNecksInl_of_notMem hi, h, Option.map_some])

/-- **A level `j` in the range of `n` hangs below the parent of `e j none` in `R j`** in the new
tree. -/
theorem spliceAllNeckTrees_parent_spliceAllNeckTreesInl_of_mem {j : T.ι} (hj : j ∈ range n)
    {p : (R j).ι} (hp : (R j).parent (e j none) = some p) :
    (T.spliceAllNeckTrees n hroot hleaf S).parent (T.spliceAllNeckTreesInl n hroot hleaf S j) =
      some (T.spliceAllNeckTreesNeck n hroot hleaf S hj p
        ((R j).notMem_range_of_parent_eq_some (e j) (hleaf j) hp)) :=
  replaceLeaves_parent_replaceLeavesInl_of_parent_eq_some _
    (spliceNecks_parent_spliceNecksInl_of_mem hj (p := ⟨p, (R j).ne_of_parent_eq_some hp⟩) hp)

/-- **The root of `R j` takes the parent of `j` in `T`** in the new tree, and is its root when
`j` is the root of `T`. -/
theorem spliceAllNeckTrees_parent_spliceAllNeckTreesNeck_root {j : T.ι} (hj : j ∈ range n) :
    (T.spliceAllNeckTrees n hroot hleaf S).parent
        (T.spliceAllNeckTreesNeck n hroot hleaf S hj (R j).root (hroot j)) =
      (T.parent j).map (T.spliceAllNeckTreesInl n hroot hleaf S) := by
  cases h : T.parent j with
  | none =>
    obtain rfl := (T.parent_eq_none_iff j).1 h
    rw [Option.map_none, parent_eq_none_iff, spliceAllNeckTrees_root_of_mem hj]
  | some k =>
    exact replaceLeaves_parent_replaceLeavesInl_of_parent_eq_some _
      (by rw [spliceNecks_parent_spliceNecksInr_root, h, Option.map_some])

/-- **A level of `R j` other than its root keeps its parent** in the new tree. -/
theorem spliceAllNeckTrees_parent_spliceAllNeckTreesNeck_of_parent_eq_some {j : T.ι}
    (hj : j ∈ range n) {r r' : (R j).ι} (hr : r ∉ range (e j)) (h : (R j).parent r = some r') :
    (T.spliceAllNeckTrees n hroot hleaf S).parent
        (T.spliceAllNeckTreesNeck n hroot hleaf S hj r hr) =
      some (T.spliceAllNeckTreesNeck n hroot hleaf S hj r'
        ((R j).notMem_range_of_parent_eq_some (e j) (hleaf j) h)) :=
  replaceLeaves_parent_replaceLeavesInl_of_parent_eq_some _
    (spliceNecks_parent_spliceNecksInr_of_parent_eq_some (hleaf := fun j ↦ hleaf j none)
      (hl := fun j h ↦ hroot j ⟨none, h⟩) (j := ⟨j, hj⟩)
      (r := ⟨r, fun h ↦ hr ⟨none, h.symm⟩⟩)
      (r' := ⟨r', ne_of_forall_parent_ne_some (hleaf j none) h⟩) h)

/-- **The root of `S a` hangs below the parent of `e (n a) (some ⟨a, rfl⟩)` in `R (n a)`** in
the new tree. -/
theorem spliceAllNeckTrees_parent_spliceAllNeckTreesInr_root {a : s} {p : (R (n a)).ι}
    (hp : (R (n a)).parent (e (n a) (some ⟨a, rfl⟩)) = some p) :
    (T.spliceAllNeckTrees n hroot hleaf S).parent
        (T.spliceAllNeckTreesInr n hroot hleaf S a (S a).root) =
      some (T.spliceAllNeckTreesNeck n hroot hleaf S (mem_range_self a) p
        ((R (n a)).notMem_range_of_parent_eq_some (e (n a)) (hleaf (n a)) hp)) :=
  replaceLeaves_parent_replaceLeavesInr_root <| by
    rw [rangeNeckLeaf_apply]
    exact spliceNecks_parent_spliceNecksInr_of_parent_eq_some (hleaf := fun j ↦ hleaf j none)
      (hl := fun j h ↦ hroot j ⟨none, h⟩) (j := ⟨n a, mem_range_self a⟩)
      (r := ⟨e (n a) (some ⟨a, rfl⟩),
        fun h ↦ Option.some_ne_none _ ((e (n a)).injective h)⟩)
      (r' := ⟨p, ne_of_forall_parent_ne_some (hleaf (n a) none) hp⟩) hp

/-- A level of `T` outside the range of `n` keeps its bubbling point in the new tree. -/
theorem spliceAllNeckTrees_w_spliceAllNeckTreesInl_of_notMem {i : T.ι} (hi : i ∉ range n) :
    (T.spliceAllNeckTrees n hroot hleaf S).w (T.spliceAllNeckTreesInl n hroot hleaf S i) =
      T.w i := by
  rw [replaceLeaves_w_replaceLeavesInl, spliceNecks_w_spliceNecksInl_of_notMem hi]

/-- A level `j` in the range of `n` has in the new tree the bubbling point of `e j none` in
`R j`. -/
theorem spliceAllNeckTrees_w_spliceAllNeckTreesInl_of_mem {j : T.ι} (hj : j ∈ range n) :
    (T.spliceAllNeckTrees n hroot hleaf S).w (T.spliceAllNeckTreesInl n hroot hleaf S j) =
      (R j).w (e j none) := by
  rw [replaceLeaves_w_replaceLeavesInl, spliceNecks_w_spliceNecksInl_of_mem hj]

/-- A level of `R j` keeps its bubbling point in the new tree; for the root of `R j` it is
`T.w j`. -/
theorem spliceAllNeckTrees_w_spliceAllNeckTreesNeck {j : T.ι} (hj : j ∈ range n) (r : (R j).ι)
    (hr : r ∉ range (e j)) :
    (T.spliceAllNeckTrees n hroot hleaf S).w
        (T.spliceAllNeckTreesNeck n hroot hleaf S hj r hr) = (R j).w r := by
  rw [replaceLeaves_w_replaceLeavesInl, spliceNecks_w_spliceNecksInr]

/-- The root of `S a` has in the new tree the bubbling point of `e (n a) (some ⟨a, rfl⟩)` in
`R (n a)`. -/
theorem spliceAllNeckTrees_w_spliceAllNeckTreesInr_root (a : s) :
    (T.spliceAllNeckTrees n hroot hleaf S).w
        (T.spliceAllNeckTreesInr n hroot hleaf S a (S a).root) =
      (R (n a)).w (e (n a) (some ⟨a, rfl⟩)) := by
  rw [replaceLeaves_w_replaceLeavesInr_root, rangeNeckLeaf_apply, spliceNecks_w_spliceNecksInr]

end spliceAllNeckTrees

end SymplecticGeometry.Floer.BubbleLevelTree

end
