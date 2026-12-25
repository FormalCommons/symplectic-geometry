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
  `spliceNecksInr j r` for the levels `r ≠ l j` of `R j`, `j ∈ N`.
* `SymplecticGeometry.Floer.BubbleLevelTree.spliceAllNeckTrees`: the trees `R j` spliced into the
  necks above the levels in the range of `n`, with the leaf of each component `a` replaced by the
  tree `S a`.
* `SymplecticGeometry.Floer.BubbleLevelTree.spliceAllNeckTreesInl`,
  `SymplecticGeometry.Floer.BubbleLevelTree.spliceAllNeckTreesNeck`,
  `SymplecticGeometry.Floer.BubbleLevelTree.spliceAllNeckTreesInr`: its levels coming from `T`,
  from the levels of the `R j` outside the range of `e j`, and from the trees `S a`.

## Main results

* `SymplecticGeometry.Floer.BubbleLevelTree.spliceAllNeckTrees_induction`: every level of the new
  tree comes from `T`, from an `R j` or from an `S a`; with the injectivity lemmas and the lemmas
  `spliceAllNeckTreesInl_ne_spliceAllNeckTreesNeck` and its neighbours, the three embeddings
  have disjoint images that cover the levels.
* `spliceAllNeckTrees_parent_spliceAllNeckTreesInl_of_notMem`,
  `spliceAllNeckTrees_parent_spliceAllNeckTreesInl_of_mem`,
  `spliceAllNeckTrees_parent_spliceAllNeckTreesNeck_root`,
  `spliceAllNeckTrees_parent_spliceAllNeckTreesNeck_of_parent_eq_some`,
  `spliceAllNeckTrees_parent_spliceAllNeckTreesInr_root`,
  `spliceAllNeckTrees_parent_spliceAllNeckTreesInr_of_parent_eq_some`, and the lemmas on `w`
  next to them (all in `SymplecticGeometry.Floer.BubbleLevelTree`): the parent and the bubbling
  point of every level.

## Implementation notes

The construction of `spliceNecks` follows that of `splice` (`insertAt` and
`wellFounded_insertParent`), with the levels `l j` left out of the type of levels from the start
instead of being erased afterwards, and with a dependent lexicographic order (`PSigma.lex_wf`) to
show that the relation "is a child of" is well founded.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  the proof of Theorem 5.3.1.
-/

public noncomputable section

open Function Set
open scoped OnePoint

namespace SymplecticGeometry.Floer.BubbleLevelTree

variable {w₀ : ℝ × ℝ}

/-- A level is not the parent of itself, in the form that a level differs from its parent. -/
theorem ne_of_parent_eq_some (T : BubbleLevelTree w₀) {i j : T.ι} (h : T.parent i = some j) :
    j ≠ i := by
  rintro rfl
  exact T.parent_ne_some_self _ h

/-- The parent of a level is not a level without children. -/
theorem ne_of_forall_parent_ne_some {T : BubbleLevelTree w₀} {l : T.ι}
    (hleaf : ∀ r, T.parent r ≠ some l) {i j : T.ι} (h : T.parent i = some j) : j ≠ l := by
  rintro rfl
  exact hleaf i h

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

theorem spliceNecksParent_inl_of_mem {i : T.ι} (h : i ∈ N) {p : {r : (R i).ι // r ≠ l i}}
    (hp : (R i).parent (l i) = some p.val) :
    spliceNecksParent T N l hleaf (.inl i) = some (.inr ⟨⟨i, h⟩, p⟩) := by
  simp only [spliceNecksParent, h, ↓reduceDIte]
  rw [Option.pmap_eq_some_iff]
  exact ⟨p.val, hp, hp, rfl⟩

theorem spliceNecksParent_inl_of_notMem {i : T.ι} (h : i ∉ N) :
    spliceNecksParent T N l hleaf (.inl i) = (T.parent i).map .inl := by
  simp only [spliceNecksParent, h, ↓reduceDIte]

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
theorem spliceNecksW_inl_of_mem {i : T.ι} (h : i ∈ N) :
    spliceNecksW T N l (.inl i) = (R i).w (l i) := by
  simp [spliceNecksW, h]

omit hl in
theorem spliceNecksW_inl_of_notMem {i : T.ι} (h : i ∉ N) :
    spliceNecksW T N l (.inl i) = T.w i := by
  simp [spliceNecksW, h]

omit hl in
theorem spliceNecksW_inr (x : Σ j : N, {r : (R j).ι // r ≠ l j}) :
    spliceNecksW T N l (.inr x) = (R x.fst).w x.snd.val := by
  simp [spliceNecksW]

variable (T N l hleaf)

/-- **The trees `R j` spliced into the necks above the levels `j ∈ N` of `T`, at their leaves
`l j`.** Its levels are those of `T` and, for `j ∈ N`, those of `R j` other than `l j`. The root
of `R j`, pinned at `T.w j`, takes the parent of `j` in `T`, and is the root when `j` is the root
of `T`; the level `j` takes the parent and the bubbling point that `l j` has in `R j`; every other
level keeps its parent and its bubbling point. For one level `j` this is `T.splice j (R j) (l j)`.

It is reducible, so that its levels are seen to be the sum `SpliceNecksLevel T N l`. -/
abbrev spliceNecks : BubbleLevelTree w₀ where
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

/-- A level of `T`, as a level of `spliceNecks`. -/
abbrev spliceNecksInl (i : T.ι) : (T.spliceNecks N l hleaf hl).ι :=
  .inl i

/-- A level `r ≠ l j` of `R j`, for `j ∈ N`, as a level of `spliceNecks`. -/
abbrev spliceNecksInr (j : N) (r : {r : (R j).ι // r ≠ l j}) : (T.spliceNecks N l hleaf hl).ι :=
  .inr ⟨j, r⟩

variable {T N l hleaf hl}

/-- The root of `spliceNecks` is that of `T` when the root of `T` is not in `N`. -/
theorem spliceNecks_root_of_notMem (h : T.root ∉ N) :
    (T.spliceNecks N l hleaf hl).root = T.spliceNecksInl N l hleaf hl T.root := by
  simp [spliceNecksRoot, h]

/-- The root of `spliceNecks` is that of `R T.root` when the root of `T` is in `N`. -/
theorem spliceNecks_root_of_mem (h : T.root ∈ N) :
    (T.spliceNecks N l hleaf hl).root =
      T.spliceNecksInr N l hleaf hl ⟨T.root, h⟩ ⟨(R T.root).root, (hl T.root).symm⟩ := by
  simp [spliceNecksRoot, h]

/-- A level of `T` outside `N` keeps its parent in `spliceNecks`. -/
theorem spliceNecks_parent_spliceNecksInl_of_notMem {i : T.ι} (h : i ∉ N) :
    (T.spliceNecks N l hleaf hl).parent (T.spliceNecksInl N l hleaf hl i) =
      (T.parent i).map (T.spliceNecksInl N l hleaf hl) :=
  spliceNecksParent_inl_of_notMem (hleaf := hleaf) h

/-- A level `i ∈ N` of `T` takes in `spliceNecks` the parent of `l i` in `R i`. -/
theorem spliceNecks_parent_spliceNecksInl_of_mem {i : T.ι} (h : i ∈ N)
    {p : {r : (R i).ι // r ≠ l i}} (hp : (R i).parent (l i) = some p.val) :
    (T.spliceNecks N l hleaf hl).parent (T.spliceNecksInl N l hleaf hl i) =
      some (T.spliceNecksInr N l hleaf hl ⟨i, h⟩ p) :=
  spliceNecksParent_inl_of_mem (hleaf := hleaf) h hp

/-- A level of `R j` other than its root keeps its parent in `spliceNecks`. -/
theorem spliceNecks_parent_spliceNecksInr_of_parent_eq_some {j : N}
    {r r' : {r : (R j).ι // r ≠ l j}} (hr : (R j).parent r.val = some r'.val) :
    (T.spliceNecks N l hleaf hl).parent (T.spliceNecksInr N l hleaf hl j r) =
      some (T.spliceNecksInr N l hleaf hl j r') :=
  spliceNecksParent_inr_of_parent_eq_some (hleaf := hleaf) hr

/-- The root of `R j` takes in `spliceNecks` the parent of `j` in `T`. -/
theorem spliceNecks_parent_spliceNecksInr_root (j : N) :
    (T.spliceNecks N l hleaf hl).parent
        (T.spliceNecksInr N l hleaf hl j ⟨(R j).root, (hl j).symm⟩) =
      (T.parent j).map (T.spliceNecksInl N l hleaf hl) :=
  spliceNecksParent_inr_root (hleaf := hleaf) _

/-- A level `i ∈ N` of `T` takes in `spliceNecks` the bubbling point of `l i` in `R i`. -/
theorem spliceNecks_w_spliceNecksInl_of_mem {i : T.ι} (h : i ∈ N) :
    (T.spliceNecks N l hleaf hl).w (T.spliceNecksInl N l hleaf hl i) = (R i).w (l i) :=
  spliceNecksW_inl_of_mem h

/-- A level of `T` outside `N` keeps its bubbling point in `spliceNecks`. -/
theorem spliceNecks_w_spliceNecksInl_of_notMem {i : T.ι} (h : i ∉ N) :
    (T.spliceNecks N l hleaf hl).w (T.spliceNecksInl N l hleaf hl i) = T.w i :=
  spliceNecksW_inl_of_notMem h

/-- A level of `R j` keeps its bubbling point in `spliceNecks`; for the root of `R j` it is
`T.w j`. -/
theorem spliceNecks_w_spliceNecksInr (j : N) (r : {r : (R j).ι // r ≠ l j}) :
    (T.spliceNecks N l hleaf hl).w (T.spliceNecksInr N l hleaf hl j r) = (R j).w r :=
  spliceNecksW_inr _

end spliceNecks

end SymplecticGeometry.Floer.BubbleLevelTree

end
