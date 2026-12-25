/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.BubbleTreeMultiSplice
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.BubbleTreeReplaceLeaves

/-!
# Trees of components hung in all the necks of a tree of spheres at once

Let `T : BubbleLevelTree w₀` be a rooted tree of bubble levels. Sphere components may fall in
the neck above any level of `T`, the component `a` in the neck above the level `n a`.
`NeckComponentTrees.lean` treats one neck. This file treats all of them at once.

For each level `j` in the range of `n`, take a tree `R j`, pinned at `T.w j`, with an embedding
`e j : Option {a // n a = j} ↪ (R j).ι`
of its leaves. `SymplecticGeometry.Floer.BubbleLevelTree.spliceRangeNecks` splices each `R j`
into the neck above `j`, with `j` in the place of the leaf `e j none`: this is
`SymplecticGeometry.Floer.BubbleLevelTree.spliceNecks` of `BubbleTreeMultiSplice.lean` for the
range of `n`. Then `SymplecticGeometry.Floer.BubbleLevelTree.spliceAllNeckTrees` replaces the
leaf `e (n a) (some ⟨a, rfl⟩)` of every component `a` by a tree `S a`
(`SymplecticGeometry.Floer.BubbleLevelTree.replaceLeaves`). This is the step of the proof of
Theorem 5.3.1 of McDuff and Salamon where the trees found for the components in the necks of a
tree are hung below the constant levels of those necks.

## Main definitions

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
* `natCard_parent_eq_some_le_natCard_spliceAllNeckTrees_neck` and
  `two_le_natCard_spliceAllNeckTrees_neck` (in `SymplecticGeometry.Floer.BubbleLevelTree`): a
  level of an `R j` has in the new tree at least the children it has in `R j`, so at least two
  when it has two there.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  the proof of Theorem 5.3.1.
-/

public noncomputable section

open Function Set
open scoped OnePoint

namespace SymplecticGeometry.Floer.BubbleLevelTree

variable {w₀ : ℝ × ℝ}

section spliceAllNeckTrees

variable (T : BubbleLevelTree w₀) {s : Type} (n : s → T.ι)
  {R : (j : T.ι) → BubbleLevelTree (T.w j)}
  {e : (j : T.ι) → Option {a // n a = j} ↪ (R j).ι}
  (hroot : ∀ j, (R j).root ∉ range (e j)) (hleaf : ∀ j x r, (R j).parent r ≠ some (e j x))

/-- The trees `R j` spliced into the necks above the levels in the range of `n`, at their leaves
`e j none`. -/
abbrev spliceRangeNecks : BubbleLevelTree w₀ :=
  T.spliceNecks (Subtype.val : range n → T.ι) (R := fun j ↦ R j) (fun j ↦ e j none)
    Subtype.val_injective fun j ↦ hleaf j none

/-- **The leaves of the components in the spliced tree**: the level `e (n a) (some ⟨a, rfl⟩)` of
`R (n a)`, as a level of `T.spliceRangeNecks n hleaf`. -/
def rangeNeckLeaf : s ↪ (T.spliceRangeNecks n hleaf).ι where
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
    T.rangeNeckLeaf n hleaf a = T.spliceNecksInr _ _ _ _ ⟨n a, mem_range_self a⟩
      ⟨e (n a) (some ⟨a, rfl⟩), fun h ↦ Option.some_ne_none _ ((e (n a)).injective h)⟩ :=
  (rfl)

/-- A level of `T` is not a leaf of a component. -/
theorem spliceNecksInl_notMem_range_rangeNeckLeaf (i : T.ι) :
    T.spliceNecksInl _ _ _ _ i ∉ range (T.rangeNeckLeaf n hleaf) := by
  rintro ⟨a, h⟩
  rw [rangeNeckLeaf_apply] at h
  exact spliceNecksInr_ne_spliceNecksInl _ _ _ _ _ _ _ _ h

/-- A level of `R j` outside the range of `e j` is not a leaf of a component. -/
theorem spliceNecksInr_notMem_range_rangeNeckLeaf {j : T.ι} (hj : j ∈ range n) {r : (R j).ι}
    (hr : r ∉ range (e j)) :
    T.spliceNecksInr _ _ _ _ ⟨j, hj⟩
        ⟨r, fun h ↦ hr ⟨none, h.symm⟩⟩ ∉ range (T.rangeNeckLeaf n hleaf) := by
  rintro ⟨a, h⟩
  rw [rangeNeckLeaf_apply] at h
  obtain ⟨hj', hr'⟩ := (spliceNecksInr_inj ..).1 h
  obtain rfl : n a = j := congrArg Subtype.val hj'
  exact hr ⟨_, congrArg Subtype.val (eq_of_heq hr')⟩

/-- A level of `R j` other than the root that is not a leaf of a component is outside the range
of `e j`. -/
theorem notMem_range_of_spliceNecksInr_notMem_range_rangeNeckLeaf {j : T.ι} (hj : j ∈ range n)
    {r : (R j).ι} (hr : r ≠ e j none)
    (h : T.spliceNecksInr _ _ _ _ ⟨j, hj⟩ ⟨r, hr⟩ ∉ range (T.rangeNeckLeaf n hleaf)) :
    r ∉ range (e j) := by
  rintro ⟨x | ⟨a, rfl⟩, rfl⟩
  · exact hr rfl
  · exact h ⟨a, rangeNeckLeaf_apply ..⟩

include hroot in
/-- The leaves of the components are not the root of the spliced tree. -/
theorem rangeNeckLeaf_ne_root (a : s) :
    T.rangeNeckLeaf n hleaf a ≠ (T.spliceRangeNecks n hleaf).root := by
  by_cases h : T.root ∈ range n
  · rw [spliceNecks_root_of_eq (ν := Subtype.val) (k := (⟨T.root, h⟩ : range n)) rfl
      fun h' ↦ hroot T.root ⟨none, h'.symm⟩]
    intro he
    exact (T.spliceNecksInr_notMem_range_rangeNeckLeaf n hleaf h (hroot T.root))
      ⟨a, he⟩
  · rw [spliceNecks_root_of_forall
      fun (m : range n) hm ↦ (ne_of_mem_of_not_mem m.property h hm).elim]
    exact fun he ↦ T.spliceNecksInl_notMem_range_rangeNeckLeaf n hleaf T.root ⟨a, he⟩

/-- The leaves of the components are leaves of the spliced tree. -/
theorem spliceRangeNecks_parent_ne_some_rangeNeckLeaf (a : s)
    (b : (T.spliceRangeNecks n hleaf).ι) :
    (T.spliceRangeNecks n hleaf).parent b ≠ some (T.rangeNeckLeaf n hleaf a) := by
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
  (T.spliceRangeNecks n hleaf).replaceLeaves (T.rangeNeckLeaf n hleaf)
    (T.rangeNeckLeaf_ne_root n hroot hleaf)
    (T.spliceRangeNecks_parent_ne_some_rangeNeckLeaf n hleaf) S

/-- A level of `T`, as a level of `T.spliceAllNeckTrees n hroot hleaf S`. -/
abbrev spliceAllNeckTreesInl (i : T.ι) : (T.spliceAllNeckTrees n hroot hleaf S).ι :=
  replaceLeavesInl _ _ _ _ S _ (T.spliceNecksInl_notMem_range_rangeNeckLeaf n hleaf i)

/-- A level of `R j` outside the range of `e j`, for `j` in the range of `n`, as a level of
`T.spliceAllNeckTrees n hroot hleaf S`. -/
abbrev spliceAllNeckTreesNeck {j : T.ι} (hj : j ∈ range n) (r : (R j).ι)
    (hr : r ∉ range (e j)) : (T.spliceAllNeckTrees n hroot hleaf S).ι :=
  replaceLeavesInl _ _ _ _ S _ (T.spliceNecksInr_notMem_range_rangeNeckLeaf n hleaf hj hr)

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
      exact neck j hj r (notMem_range_of_spliceNecksInr_notMem_range_rangeNeckLeaf _ _ _ hj hr hy)
  | inr a k => exact inr a k

/-- **The root of the new tree is that of `T`** when the root of `T` is not in the range of
`n`. -/
theorem spliceAllNeckTrees_root_of_notMem (h : T.root ∉ range n) :
    (T.spliceAllNeckTrees n hroot hleaf S).root =
      T.spliceAllNeckTreesInl n hroot hleaf S T.root := by
  rw [replaceLeaves_root, replaceLeavesInl_inj, spliceNecks_root_of_forall
    fun (m : range n) hm ↦ (ne_of_mem_of_not_mem m.property h hm).elim]

/-- **The root of the new tree is that of `R T.root`** when the root of `T` is in the range of
`n`. -/
theorem spliceAllNeckTrees_root_of_mem (h : T.root ∈ range n) :
    (T.spliceAllNeckTrees n hroot hleaf S).root =
      T.spliceAllNeckTreesNeck n hroot hleaf S h (R T.root).root (hroot T.root) := by
  rw [replaceLeaves_root, replaceLeavesInl_inj,
    spliceNecks_root_of_eq (ν := Subtype.val) (k := (⟨T.root, h⟩ : range n)) rfl
    fun h' ↦ hroot T.root ⟨none, h'.symm⟩]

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
      (by rw [spliceNecks_parent_spliceNecksInl_of_forall_ne
        fun m : range n ↦ ne_of_mem_of_not_mem m.property hi, h, Option.map_some])

/-- **A level `j` in the range of `n` hangs below the parent of `e j none` in `R j`** in the new
tree. -/
theorem spliceAllNeckTrees_parent_spliceAllNeckTreesInl_of_mem {j : T.ι} (hj : j ∈ range n)
    {p : (R j).ι} (hp : (R j).parent (e j none) = some p) :
    (T.spliceAllNeckTrees n hroot hleaf S).parent (T.spliceAllNeckTreesInl n hroot hleaf S j) =
      some (T.spliceAllNeckTreesNeck n hroot hleaf S hj p
        ((R j).notMem_range_of_parent_eq_some (e j) (hleaf j) hp)) :=
  replaceLeaves_parent_replaceLeavesInl_of_parent_eq_some _ <| by
    -- the level `(⟨j, hj⟩ : range n).val` is `j`
    exact spliceNecks_parent_spliceNecksInl_self_of_parent_eq_some (R := fun j : range n ↦ R j)
      (l := fun j ↦ e j none) (k := ⟨j, hj⟩)
      (p := ⟨p, (R j).ne_of_parent_eq_some hp⟩) hp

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
      (by rw [spliceNecks_parent_spliceNecksInr_root (ν := Subtype.val) (k := (⟨j, hj⟩ : range n))
        fun h' ↦ hroot j ⟨none, h'.symm⟩, h, Option.map_some])

/-- **A level of `R j` other than its root keeps its parent** in the new tree. -/
theorem spliceAllNeckTrees_parent_spliceAllNeckTreesNeck_of_parent_eq_some {j : T.ι}
    (hj : j ∈ range n) {r r' : (R j).ι} (hr : r ∉ range (e j)) (h : (R j).parent r = some r') :
    (T.spliceAllNeckTrees n hroot hleaf S).parent
        (T.spliceAllNeckTreesNeck n hroot hleaf S hj r hr) =
      some (T.spliceAllNeckTreesNeck n hroot hleaf S hj r'
        ((R j).notMem_range_of_parent_eq_some (e j) (hleaf j) h)) :=
  replaceLeaves_parent_replaceLeavesInl_of_parent_eq_some _
    (spliceNecks_parent_spliceNecksInr_of_parent_eq_some (hleaf := fun j ↦ hleaf j none)
      (ν := Subtype.val) (k := (⟨j, hj⟩ : range n))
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
      (ν := Subtype.val) (k := (⟨n a, mem_range_self a⟩ : range n))
      (r := ⟨e (n a) (some ⟨a, rfl⟩),
        fun h ↦ Option.some_ne_none _ ((e (n a)).injective h)⟩)
      (r' := ⟨p, ne_of_forall_parent_ne_some (hleaf (n a) none) hp⟩) hp

/-- A level of `T` outside the range of `n` keeps its bubbling point in the new tree. -/
theorem spliceAllNeckTrees_w_spliceAllNeckTreesInl_of_notMem {i : T.ι} (hi : i ∉ range n) :
    (T.spliceAllNeckTrees n hroot hleaf S).w (T.spliceAllNeckTreesInl n hroot hleaf S i) =
      T.w i := by
  rw [replaceLeaves_w_replaceLeavesInl, spliceNecks_w_spliceNecksInl_of_forall_ne
    fun m : range n ↦ ne_of_mem_of_not_mem m.property hi]

/-- A level `j` in the range of `n` has in the new tree the bubbling point of `e j none` in
`R j`. -/
theorem spliceAllNeckTrees_w_spliceAllNeckTreesInl_of_mem {j : T.ι} (hj : j ∈ range n) :
    (T.spliceAllNeckTrees n hroot hleaf S).w (T.spliceAllNeckTreesInl n hroot hleaf S j) =
      (R j).w (e j none) := by
  rw [replaceLeaves_w_replaceLeavesInl]
  -- the level `(⟨j, hj⟩ : range n).val` is `j`
  exact spliceNecks_w_spliceNecksInl_self (⟨j, hj⟩ : range n)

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

/-- **A level of an `R j` keeps its children**: a level of `R j` outside the range of `e j`, for
`j` in the range of `n`, has in the new tree at least as many children as in `R j`. -/
theorem natCard_parent_eq_some_le_natCard_spliceAllNeckTrees_neck {j : T.ι} (hj : j ∈ range n)
    (r : (R j).ι) (hr : r ∉ range (e j)) :
    Nat.card {b // (R j).parent b = some r} ≤
      Nat.card {x // (T.spliceAllNeckTrees n hroot hleaf S).parent x =
        some (T.spliceAllNeckTreesNeck n hroot hleaf S hj r hr)} :=
  (natCard_parent_eq_some_le_natCard_spliceNecks_inr (ν := Subtype.val)
    (hleaf := fun j ↦ hleaf j none) (hν := Subtype.val_injective)
    ⟨j, hj⟩ ⟨r, fun h ↦ hr ⟨none, h.symm⟩⟩).trans
    (natCard_parent_eq_some_le_natCard_replaceLeaves_parent_eq_some_inl _ _ _ _ S _
      (T.spliceNecksInr_notMem_range_rangeNeckLeaf n hleaf hj hr))

/-- **Every level of an `R j` has at least two children** in the new tree, when every level of
`R j` outside the range of `e j` has at least two children in `R j`. -/
theorem two_le_natCard_spliceAllNeckTrees_neck {j : T.ι}
    (hR : ∀ r ∉ range (e j), 2 ≤ Nat.card {b // (R j).parent b = some r}) (hj : j ∈ range n)
    (r : (R j).ι) (hr : r ∉ range (e j)) :
    2 ≤ Nat.card {x // (T.spliceAllNeckTrees n hroot hleaf S).parent x =
      some (T.spliceAllNeckTreesNeck n hroot hleaf S hj r hr)} :=
  (hR r hr).trans (natCard_parent_eq_some_le_natCard_spliceAllNeckTrees_neck hj r hr)

end spliceAllNeckTrees

end SymplecticGeometry.Floer.BubbleLevelTree

end
