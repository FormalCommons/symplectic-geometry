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

For each level `j` in the range of `n`, as `j : range n`, take a tree `R j`, pinned at `T.w j`,
with an embedding `e j : Option {a // n a = j} ↪ (R j).ι` of its leaves; nothing is asked at
the levels outside the range of `n`. `SymplecticGeometry.Floer.BubbleLevelTree.spliceRangeNecks`
splices each `R j` into the neck above `j`, with `j` in the place of the leaf `e j none`: this is
`SymplecticGeometry.Floer.BubbleLevelTree.spliceNecks` of `BubbleTreeMultiSplice.lean` for the
range of `n`. Then `SymplecticGeometry.Floer.BubbleLevelTree.spliceAllNeckTrees` replaces the
leaf `e ⟨n a, _⟩ (some ⟨a, rfl⟩)` of every component `a` by a tree `S a`
(`SymplecticGeometry.Floer.BubbleLevelTree.replaceLeaves`). This is the step of the proof of
Theorem 5.3.1 of McDuff and Salamon where the trees found for the components in the necks of a
tree are hung below the constant levels of those necks.

## Main definitions

* `SymplecticGeometry.Floer.BubbleLevelTree.spliceRangeNecks`: `spliceNecks` for the levels in
  the range of `n`, at the leaves `e j none`.
* `SymplecticGeometry.Floer.BubbleLevelTree.rangeNeckLeaf`: the leaf `e ⟨n a, _⟩ (some ⟨a, rfl⟩)`
  of each component `a`, as a level of `spliceRangeNecks`.
* `SymplecticGeometry.Floer.BubbleLevelTree.spliceAllNeckTrees`: the trees `R j` spliced into the
  necks above the levels in the range of `n`, with the leaf of each component `a` replaced by the
  tree `S a`.
* `SymplecticGeometry.Floer.BubbleLevelTree.spliceAllNeckTreesInl`,
  `SymplecticGeometry.Floer.BubbleLevelTree.spliceAllNeckTreesNeck`,
  `SymplecticGeometry.Floer.BubbleLevelTree.spliceAllNeckTreesInr`: its levels coming from `T`,
  from the levels of the `R j` outside the range of `e j`, and from the trees `S a`.
* `SymplecticGeometry.Floer.BubbleLevelTree.spliceAllNeckTreesInlEmbedding`,
  `SymplecticGeometry.Floer.BubbleLevelTree.spliceAllNeckTreesInrEmbedding`: the first and the
  last of these as embeddings.

## Main results

* `SymplecticGeometry.Floer.BubbleLevelTree.spliceAllNeckTrees_induction`: every level of the new
  tree comes from `T`, from an `R j` or from an `S a`; with the injectivity lemmas and the lemmas
  `spliceAllNeckTreesInl_ne_spliceAllNeckTreesNeck` and its neighbours, the three embeddings
  have disjoint images that cover the levels. By `spliceAllNeckTreesInl_ne_root` and
  `replaceLeavesInr_ne_root`, only the root of `T` or of an `R j` can be its root.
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
* `spliceAllNeckTrees_parent_eq_some_spliceAllNeckTreesInl_iff` and
  `spliceAllNeckTrees_parent_eq_some_spliceAllNeckTreesNeck_iff` (in
  `SymplecticGeometry.Floer.BubbleLevelTree`): the children of a level of `T` and of a level of an
  `R j`; those of a level of `S a` are its children in `S a`, by
  `replaceLeaves_parent_eq_some_replaceLeavesInr_iff`.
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
  {R : (j : range n) → BubbleLevelTree (T.w j)}
  {e : (j : range n) → Option {a // n a = j} ↪ (R j).ι}
  (hleaf : ∀ j x r, (R j).parent r ≠ some (e j x))

/-- The trees `R j` spliced into the necks above the levels in the range of `n`, at their leaves
`e j none`. -/
abbrev spliceRangeNecks : BubbleLevelTree w₀ :=
  T.spliceNecks (Subtype.val : range n → T.ι) (R := R) (fun j ↦ e j none)
    Subtype.val_injective fun j ↦ hleaf j none

/-- **The leaves of the components in the spliced tree**: the level
`e ⟨n a, _⟩ (some ⟨a, rfl⟩)` of `R ⟨n a, _⟩`, as a level of `T.spliceRangeNecks n hleaf`. It is
`spliceNecksLeaf` for the trees indexed by the range of `n`, read through the fibres of `n`. -/
def rangeNeckLeaf : s ↪ (T.spliceRangeNecks n hleaf).ι :=
  (Equiv.sigmaSubtypeFiberEquiv n (· ∈ range n) mem_range_self).symm.toEmbedding.trans
    (T.spliceNecksLeaf (Subtype.val : range n → T.ι) Subtype.val_injective (R := R)
      (σ := fun j ↦ {a // n a = j.val}) (e := e) hleaf)

/-- The leaf of the component `a` is the level `e ⟨n a, _⟩ (some ⟨a, rfl⟩)` of
`R ⟨n a, _⟩`. -/
@[simp]
theorem rangeNeckLeaf_apply (a : s) :
    T.rangeNeckLeaf n hleaf a = T.spliceNecksInr _ _ _ _ ⟨n a, mem_range_self a⟩
      ⟨e ⟨n a, mem_range_self a⟩ (some ⟨a, rfl⟩),
        fun h ↦ Option.some_ne_none _ ((e _).injective h)⟩ :=
  T.spliceNecksLeaf_apply Subtype.val Subtype.val_injective hleaf _

/-- A level of `T` is not a leaf of a component. -/
theorem spliceNecksInl_notMem_range_rangeNeckLeaf (i : T.ι) :
    T.spliceNecksInl _ _ _ _ i ∉ range (T.rangeNeckLeaf n hleaf) := fun ⟨_, h⟩ ↦
  T.spliceNecksInl_notMem_range_spliceNecksLeaf Subtype.val Subtype.val_injective hleaf i ⟨_, h⟩

/-- A level of `R j` outside the range of `e j` is not a leaf of a component. -/
theorem spliceNecksInr_notMem_range_rangeNeckLeaf {j : range n} {r : (R j).ι}
    (hr : r ∉ range (e j)) :
    T.spliceNecksInr _ _ _ _ j
        ⟨r, fun h ↦ hr ⟨none, h.symm⟩⟩ ∉ range (T.rangeNeckLeaf n hleaf) := fun ⟨_, h⟩ ↦
  T.spliceNecksInr_notMem_range_spliceNecksLeaf Subtype.val Subtype.val_injective hleaf hr ⟨_, h⟩

/-- A level `r ≠ e j none` of `R j` is a leaf of a component exactly when it is in the range of
`e j`. -/
theorem spliceNecksInr_mem_range_rangeNeckLeaf_iff {j : range n} {r : (R j).ι}
    (hr : r ≠ e j none) :
    T.spliceNecksInr _ _ _ _ j ⟨r, hr⟩ ∈ range (T.rangeNeckLeaf n hleaf) ↔ r ∈ range (e j) := by
  rw [← T.spliceNecksInr_mem_range_spliceNecksLeaf_iff Subtype.val Subtype.val_injective
    hleaf hr, rangeNeckLeaf, Function.Embedding.coe_trans, Equiv.coe_toEmbedding,
    EquivLike.range_comp]

include hleaf in
/-- The root of `R j` is not in the range of `e j`: the leaves `e j x` are at least two. -/
theorem neckTree_root_notMem_range (j : range n) : (R j).root ∉ range (e j) :=
  have : Nonempty {a // n a = j} := j.property.elim fun a ha ↦ ⟨⟨a, ha⟩⟩
  (R j).root_notMem_range_of_forall_parent_ne_some (e j) (hleaf j)

/-- The leaves of the components are not the root of the spliced tree. -/
theorem rangeNeckLeaf_ne_root (a : s) :
    T.rangeNeckLeaf n hleaf a ≠ (T.spliceRangeNecks n hleaf).root :=
  T.spliceNecksLeaf_ne_root Subtype.val Subtype.val_injective hleaf _

/-- The leaves of the components are leaves of the spliced tree. -/
theorem spliceRangeNecks_parent_ne_some_rangeNeckLeaf (a : s)
    (b : (T.spliceRangeNecks n hleaf).ι) :
    (T.spliceRangeNecks n hleaf).parent b ≠ some (T.rangeNeckLeaf n hleaf a) :=
  T.spliceNecks_parent_ne_some_spliceNecksLeaf Subtype.val Subtype.val_injective hleaf _ b

variable [Fintype s] {w₁ : ℝ × ℝ} (S : s → BubbleLevelTree w₁)

/-- **The trees of the components hung in all the necks of `T` at once.** For each level `j` in
the range of `n`, the tree `R j` is spliced into the neck above `j`, with `j` in place of its
leaf `e j none`, and the leaf `e ⟨n a, _⟩ (some ⟨a, rfl⟩)` of each component `a` is replaced by
the tree `S a`: its root takes the parent and the bubbling point of that leaf. -/
abbrev spliceAllNeckTrees : BubbleLevelTree w₀ :=
  (T.spliceRangeNecks n hleaf).replaceLeaves (T.rangeNeckLeaf n hleaf)
    (T.rangeNeckLeaf_ne_root n hleaf)
    (T.spliceRangeNecks_parent_ne_some_rangeNeckLeaf n hleaf) S

/-- A level of `T`, as a level of `T.spliceAllNeckTrees n hleaf S`. -/
abbrev spliceAllNeckTreesInl (i : T.ι) : (T.spliceAllNeckTrees n hleaf S).ι :=
  replaceLeavesInl _ _ _ _ S _ (T.spliceNecksInl_notMem_range_rangeNeckLeaf n hleaf i)

/-- A level of `R j` outside the range of `e j`, for `j` in the range of `n`, as a level of
`T.spliceAllNeckTrees n hleaf S`. -/
abbrev spliceAllNeckTreesNeck (j : range n) (r : (R j).ι) (hr : r ∉ range (e j)) :
    (T.spliceAllNeckTrees n hleaf S).ι :=
  replaceLeavesInl _ _ _ _ S _ (T.spliceNecksInr_notMem_range_rangeNeckLeaf n hleaf hr)

/-- A level of the tree `S a`, as a level of `T.spliceAllNeckTrees n hleaf S`. -/
abbrev spliceAllNeckTreesInr (a : s) (k : (S a).ι) : (T.spliceAllNeckTrees n hleaf S).ι :=
  replaceLeavesInr _ _ _ _ S a k

/-- **The levels of `T` embed** in the new tree. -/
theorem spliceAllNeckTreesInl_injective :
    Injective (T.spliceAllNeckTreesInl n hleaf S) :=
  fun _ _ h ↦ (spliceNecksInl_injective ..) ((replaceLeavesInl_inj ..).1 h)

/-- **The levels of the trees `R j` outside the ranges of `e j` embed** in the new tree: two of
them are equal there exactly when they are levels of the same tree, equal there. -/
theorem spliceAllNeckTreesNeck_inj {j j' : range n} {r : (R j).ι} {r' : (R j').ι}
    {hr : r ∉ range (e j)} {hr' : r' ∉ range (e j')} :
    T.spliceAllNeckTreesNeck n hleaf S j r hr =
      T.spliceAllNeckTreesNeck n hleaf S j' r' hr' ↔ j = j' ∧ r ≍ r' := by
  rw [replaceLeavesInl_inj, spliceNecksInr_inj]
  constructor
  · rintro ⟨rfl, h₂⟩
    exact ⟨rfl, heq_of_eq (congrArg Subtype.val (eq_of_heq h₂))⟩
  · rintro ⟨rfl, h⟩
    obtain rfl := eq_of_heq h
    exact ⟨rfl, HEq.rfl⟩

/-- `spliceAllNeckTreesInl`, the levels of `T` in the new tree, as an embedding. -/
def spliceAllNeckTreesInlEmbedding : T.ι ↪ (T.spliceAllNeckTrees n hleaf S).ι :=
  ⟨_, T.spliceAllNeckTreesInl_injective n hleaf S⟩

theorem spliceAllNeckTreesInlEmbedding_def :
    T.spliceAllNeckTreesInlEmbedding n hleaf S =
      ⟨_, T.spliceAllNeckTreesInl_injective n hleaf S⟩ :=
  (rfl)

@[simp]
theorem spliceAllNeckTreesInlEmbedding_apply (i : T.ι) :
    T.spliceAllNeckTreesInlEmbedding n hleaf S i = T.spliceAllNeckTreesInl n hleaf S i :=
  (rfl)

/-- `spliceAllNeckTreesInr`, the levels of the tree `S a` in the new tree, as an embedding. -/
def spliceAllNeckTreesInrEmbedding (a : s) : (S a).ι ↪ (T.spliceAllNeckTrees n hleaf S).ι :=
  replaceLeavesInrEmbedding _ _ _ _ S a

theorem spliceAllNeckTreesInrEmbedding_def (a : s) :
    T.spliceAllNeckTreesInrEmbedding n hleaf S a = replaceLeavesInrEmbedding _ _ _ _ S a :=
  (rfl)

@[simp]
theorem spliceAllNeckTreesInrEmbedding_apply (a : s) (k : (S a).ι) :
    T.spliceAllNeckTreesInrEmbedding n hleaf S a k = T.spliceAllNeckTreesInr n hleaf S a k :=
  replaceLeavesInrEmbedding_apply ..

/-- Levels of the trees `S a` and `S a'` that are equal in the new tree are levels of the same
tree, equal there. -/
theorem spliceAllNeckTreesInr_inj {a a' : s} {k : (S a).ι} {k' : (S a').ι} :
    T.spliceAllNeckTreesInr n hleaf S a k =
        T.spliceAllNeckTreesInr n hleaf S a' k' ↔
      a = a' ∧ k ≍ k' :=
  replaceLeavesInr_inj ..

/-- A level of `T` is not a level of an `R j` in the new tree. -/
theorem spliceAllNeckTreesInl_ne_spliceAllNeckTreesNeck (i : T.ι) (j : range n)
    (r : (R j).ι) (hr : r ∉ range (e j)) :
    T.spliceAllNeckTreesInl n hleaf S i ≠
      T.spliceAllNeckTreesNeck n hleaf S j r hr :=
  fun h ↦ spliceNecksInl_ne_spliceNecksInr _ _ _ _ _ _ _ _ ((replaceLeavesInl_inj ..).1 h)

/-- A level of `T` is not a level of an `S a` in the new tree. -/
theorem spliceAllNeckTreesInl_ne_spliceAllNeckTreesInr (i : T.ι) (a : s) (k : (S a).ι) :
    T.spliceAllNeckTreesInl n hleaf S i ≠ T.spliceAllNeckTreesInr n hleaf S a k :=
  replaceLeavesInl_ne_replaceLeavesInr _ _ _ _ _ _ _ _ _

/-- A level of an `R j` is not a level of an `S a` in the new tree. -/
theorem spliceAllNeckTreesNeck_ne_spliceAllNeckTreesInr (j : range n)
    (r : (R j).ι) (hr : r ∉ range (e j)) (a : s) (k : (S a).ι) :
    T.spliceAllNeckTreesNeck n hleaf S j r hr ≠
      T.spliceAllNeckTreesInr n hleaf S a k :=
  replaceLeavesInl_ne_replaceLeavesInr _ _ _ _ _ _ _ _ _

variable {T n hleaf S}

/-- **Induction on the levels of the new tree**: a property holds on all of them when it holds
on the levels of `T`, on the levels of the trees `R j` outside the range of `e j`, for `j` in the
range of `n`, and on the levels of the trees `S a`. -/
@[elab_as_elim]
theorem spliceAllNeckTrees_induction {motive : (T.spliceAllNeckTrees n hleaf S).ι → Prop}
    (inl : ∀ i, motive (T.spliceAllNeckTreesInl n hleaf S i))
    (neck : ∀ j r (hr : r ∉ range (e j)),
      motive (T.spliceAllNeckTreesNeck n hleaf S j r hr))
    (inr : ∀ a k, motive (T.spliceAllNeckTreesInr n hleaf S a k))
    (x : (T.spliceAllNeckTrees n hleaf S).ι) : motive x := by
  induction x using replaceLeaves_induction with
  | inl y hy =>
    induction y using spliceNecks_induction with
    | inl i => exact inl i
    | inr j r =>
      obtain ⟨r, hr⟩ := r
      exact neck j r ((spliceNecksInr_mem_range_rangeNeckLeaf_iff _ _ _ hr).not.1 hy)
  | inr a k => exact inr a k

/-- **The root of the new tree is that of `T`** when the root of `T` is not in the range of
`n`. -/
theorem spliceAllNeckTrees_root_of_notMem (h : T.root ∉ range n) :
    (T.spliceAllNeckTrees n hleaf S).root =
      T.spliceAllNeckTreesInl n hleaf S T.root := by
  rw [replaceLeaves_root, replaceLeavesInl_inj, spliceNecks_root_of_forall
    fun (m : range n) hm ↦ (ne_of_mem_of_not_mem m.property h hm).elim]

/-- **The root of the new tree is that of `R ⟨T.root, h⟩`** when the root of `T` is in the range
of `n`. -/
theorem spliceAllNeckTrees_root_of_mem (h : T.root ∈ range n) :
    (T.spliceAllNeckTrees n hleaf S).root =
      T.spliceAllNeckTreesNeck n hleaf S ⟨T.root, h⟩ (R ⟨T.root, h⟩).root
        (T.neckTree_root_notMem_range n hleaf ⟨T.root, h⟩) := by
  rw [replaceLeaves_root, replaceLeavesInl_inj,
    spliceNecks_root_of_eq (ν := Subtype.val) (k := (⟨T.root, h⟩ : range n)) rfl
    fun h' ↦ T.neckTree_root_notMem_range n hleaf _ ⟨none, h'.symm⟩]

/-- A level of `T` other than its root is not the root of the new tree. -/
theorem spliceAllNeckTreesInl_ne_root {i : T.ι} (hi : i ≠ T.root) :
    T.spliceAllNeckTreesInl n hleaf S i ≠ (T.spliceAllNeckTrees n hleaf S).root := by
  by_cases h : T.root ∈ range n
  · rw [spliceAllNeckTrees_root_of_mem h]
    exact spliceAllNeckTreesInl_ne_spliceAllNeckTreesNeck T n hleaf S _ _ _ _
  · rw [spliceAllNeckTrees_root_of_notMem h]
    exact fun h' ↦ hi (spliceAllNeckTreesInl_injective T n hleaf S h')

/-- **A level of `T` outside the range of `n` keeps its parent** in the new tree. -/
theorem spliceAllNeckTrees_parent_spliceAllNeckTreesInl_of_notMem {i : T.ι}
    (hi : i ∉ range n) :
    (T.spliceAllNeckTrees n hleaf S).parent (T.spliceAllNeckTreesInl n hleaf S i) =
      (T.parent i).map (T.spliceAllNeckTreesInl n hleaf S) := by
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
theorem spliceAllNeckTrees_parent_spliceAllNeckTreesInl_of_mem (j : range n)
    {p : (R j).ι} (hp : (R j).parent (e j none) = some p) :
    (T.spliceAllNeckTrees n hleaf S).parent (T.spliceAllNeckTreesInl n hleaf S j) =
      some (T.spliceAllNeckTreesNeck n hleaf S j p
        ((R j).notMem_range_of_parent_eq_some (e j) (hleaf j) hp)) :=
  replaceLeaves_parent_replaceLeavesInl_of_parent_eq_some _ <|
    spliceNecks_parent_spliceNecksInl_self_of_parent_eq_some (l := fun j ↦ e j none) (k := j)
      (p := ⟨p, (R j).ne_of_parent_eq_some hp⟩) hp

/-- **The root of `R j` takes the parent of `j` in `T`** in the new tree, and is its root when
`j` is the root of `T`. -/
theorem spliceAllNeckTrees_parent_spliceAllNeckTreesNeck_root (j : range n) :
    (T.spliceAllNeckTrees n hleaf S).parent
        (T.spliceAllNeckTreesNeck n hleaf S j (R j).root (T.neckTree_root_notMem_range n hleaf j)) =
      (T.parent j).map (T.spliceAllNeckTreesInl n hleaf S) := by
  obtain ⟨j, hj⟩ := j
  cases h : T.parent j with
  | none =>
    obtain rfl := (T.parent_eq_none_iff j).1 h
    rw [Option.map_none, parent_eq_none_iff, spliceAllNeckTrees_root_of_mem hj]
  | some k =>
    exact replaceLeaves_parent_replaceLeavesInl_of_parent_eq_some _
      (by rw [spliceNecks_parent_spliceNecksInr_root (ν := Subtype.val) (k := (⟨j, hj⟩ : range n))
        fun h' ↦ T.neckTree_root_notMem_range n hleaf _ ⟨none, h'.symm⟩, h, Option.map_some])

/-- **A level of `R j` other than its root keeps its parent** in the new tree. -/
theorem spliceAllNeckTrees_parent_spliceAllNeckTreesNeck_of_parent_eq_some {j : range n}
    {r r' : (R j).ι} (hr : r ∉ range (e j)) (h : (R j).parent r = some r') :
    (T.spliceAllNeckTrees n hleaf S).parent
        (T.spliceAllNeckTreesNeck n hleaf S j r hr) =
      some (T.spliceAllNeckTreesNeck n hleaf S j r'
        ((R j).notMem_range_of_parent_eq_some (e j) (hleaf j) h)) :=
  replaceLeaves_parent_replaceLeavesInl_of_parent_eq_some _
    (spliceNecks_parent_spliceNecksInr_of_parent_eq_some (hleaf := fun j ↦ hleaf j none)
      (ν := Subtype.val) (k := j)
      (r := ⟨r, fun h ↦ hr ⟨none, h.symm⟩⟩)
      (r' := ⟨r', ne_of_forall_parent_ne_some (hleaf j none) h⟩) h)

/-- **The root of `S a` hangs below the parent of the leaf `e j (some a)` of `R j`** in the new
tree, for `a` with `n a = j`. -/
theorem spliceAllNeckTrees_parent_spliceAllNeckTreesInr_root {j : range n} {a : {a // n a = j}}
    {p : (R j).ι} (hp : (R j).parent (e j (some a)) = some p) :
    (T.spliceAllNeckTrees n hleaf S).parent
        (T.spliceAllNeckTreesInr n hleaf S a (S a).root) =
      some (T.spliceAllNeckTreesNeck n hleaf S j p
        ((R j).notMem_range_of_parent_eq_some (e j) (hleaf j) hp)) := by
  obtain ⟨j, hj⟩ := j
  obtain ⟨a, ha : n a = j⟩ := a
  subst ha
  exact replaceLeaves_parent_replaceLeavesInr_root <| by
    rw [rangeNeckLeaf_apply]
    exact spliceNecks_parent_spliceNecksInr_of_parent_eq_some (hleaf := fun j ↦ hleaf j none)
      (ν := Subtype.val) (k := (⟨n a, mem_range_self a⟩ : range n))
      (r := ⟨e ⟨n a, mem_range_self a⟩ (some ⟨a, rfl⟩),
        fun h ↦ Option.some_ne_none _ ((e _).injective h)⟩)
      (r' := ⟨p, ne_of_forall_parent_ne_some (hleaf _ none) hp⟩) hp

/-- **The children of a level of `T`** in the new tree: each comes
from a child `c` of it in `T`, and is `c` itself when `c` is outside the range of `n`, and the
root of the tree `R ⟨c, _⟩` spliced into the neck above `c` otherwise. -/
theorem spliceAllNeckTrees_parent_eq_some_spliceAllNeckTreesInl_iff {i : T.ι}
    {x : (T.spliceAllNeckTrees n hleaf S).ι} :
    (T.spliceAllNeckTrees n hleaf S).parent x = some (T.spliceAllNeckTreesInl n hleaf S i) ↔
      ∃ c, T.parent c = some i ∧ ((c ∉ range n ∧ x = T.spliceAllNeckTreesInl n hleaf S c) ∨
        ∃ hc : c ∈ range n, x = T.spliceAllNeckTreesNeck n hleaf S ⟨c, hc⟩ (R ⟨c, hc⟩).root
          (T.neckTree_root_notMem_range n hleaf ⟨c, hc⟩)) := by
  refine ⟨fun hx ↦ ?_, ?_⟩
  · rcases replaceLeaves_parent_eq_some_replaceLeavesInl_iff.1 hx with
      ⟨y, hy, rfl, hyi⟩ | ⟨a, ha, -⟩
    · rcases spliceNecks_parent_eq_some_spliceNecksInl_iff.1 hyi with
        ⟨c, hc, hcr, rfl⟩ | ⟨m, hm, hc, rfl⟩
      · refine ⟨c, hc, .inl ⟨fun hcn ↦ ?_, rfl⟩⟩
        exact T.neckTree_root_notMem_range n hleaf ⟨c, hcn⟩ ⟨none, hcr ⟨c, hcn⟩ rfl⟩
      · exact ⟨m, hc, .inr ⟨m.property, rfl⟩⟩
    · exfalso
      rw [rangeNeckLeaf_apply] at ha
      rcases spliceNecks_parent_eq_some_spliceNecksInl_iff.1 ha with
        ⟨c, -, -, h⟩ | ⟨m, hm, -, h⟩
      · exact spliceNecksInr_ne_spliceNecksInl _ _ _ _ _ _ _ _ h
      · obtain ⟨rfl, h⟩ := (spliceNecksInr_inj ..).1 h
        exact T.neckTree_root_notMem_range n hleaf _ ⟨_, congrArg Subtype.val (eq_of_heq h)⟩
  · rintro ⟨c, hc, ⟨hcn, rfl⟩ | ⟨hcn, rfl⟩⟩
    · rw [spliceAllNeckTrees_parent_spliceAllNeckTreesInl_of_notMem hcn, hc, Option.map_some]
    · rw [spliceAllNeckTrees_parent_spliceAllNeckTreesNeck_root, hc, Option.map_some]

/-- **A level of `T` has no more children in the new tree than in `T`**: by
`spliceAllNeckTrees_parent_eq_some_spliceAllNeckTreesInl_iff`, each of its children in the new
tree comes from one of its children in `T`. -/
theorem natCard_spliceAllNeckTrees_parent_eq_some_spliceAllNeckTreesInl_le (i : T.ι) :
    Nat.card {x // (T.spliceAllNeckTrees n hleaf S).parent x =
        some (T.spliceAllNeckTreesInl n hleaf S i)} ≤
      Nat.card {c // T.parent c = some i} := by
  classical
  refine Nat.card_le_card_of_surjective (fun c ↦ ⟨if hc : c.val ∈ range n then
      T.spliceAllNeckTreesNeck n hleaf S ⟨c, hc⟩ (R ⟨c, hc⟩).root
        (T.neckTree_root_notMem_range n hleaf ⟨c, hc⟩)
    else T.spliceAllNeckTreesInl n hleaf S c,
    spliceAllNeckTrees_parent_eq_some_spliceAllNeckTreesInl_iff.2 ⟨c, c.property, by
      by_cases hc : c.val ∈ range n
      · exact .inr ⟨hc, dite_eq_left hc⟩
      · exact .inl ⟨hc, dite_eq_right hc⟩⟩⟩) fun x ↦ ?_
  obtain ⟨c, hc, ⟨hn, h⟩ | ⟨hm, h⟩⟩ :=
    spliceAllNeckTrees_parent_eq_some_spliceAllNeckTreesInl_iff.1 x.property
  · exact ⟨⟨c, hc⟩, Subtype.ext (by simp only [hn, ↓reduceDIte, h])⟩
  · exact ⟨⟨c, hc⟩, Subtype.ext (by simp only [hm, ↓reduceDIte, h])⟩

/-- **The children of a level `r` of an `R j`** in the new tree, for `r` outside the range of
`e j`: the level `j` of `T`, when `r` is the parent of `e j none`; its children `r'` in `R j`,
which are outside the range of `e j`; and the root of `S a`, when `r` is the parent of
`e j (some a)`. -/
theorem spliceAllNeckTrees_parent_eq_some_spliceAllNeckTreesNeck_iff {j : range n} {r : (R j).ι}
    {hr : r ∉ range (e j)} {x : (T.spliceAllNeckTrees n hleaf S).ι} :
    (T.spliceAllNeckTrees n hleaf S).parent x = some (T.spliceAllNeckTreesNeck n hleaf S j r hr) ↔
      ((R j).parent (e j none) = some r ∧ x = T.spliceAllNeckTreesInl n hleaf S j) ∨
        (∃ r' hr', (R j).parent r' = some r ∧ x = T.spliceAllNeckTreesNeck n hleaf S j r' hr') ∨
        ∃ a : {a // n a = j}, (R j).parent (e j (some a)) = some r ∧
          x = T.spliceAllNeckTreesInr n hleaf S a (S a).root := by
  refine ⟨fun hx ↦ ?_, ?_⟩
  · rcases replaceLeaves_parent_eq_some_replaceLeavesInl_iff.1 hx with
      ⟨y, hy, rfl, hyr⟩ | ⟨a, ha, rfl⟩
    · rcases spliceNecks_parent_eq_some_spliceNecksInr_iff.1 hyr with ⟨h, rfl⟩ | ⟨r', h, rfl⟩
      · exact .inl ⟨h, rfl⟩
      · exact .inr (.inl ⟨r'.val,
          (spliceNecksInr_mem_range_rangeNeckLeaf_iff _ _ _ r'.property).not.1 hy, h, rfl⟩)
    · rw [rangeNeckLeaf_apply] at ha
      rcases spliceNecks_parent_eq_some_spliceNecksInr_iff.1 ha with ⟨-, h⟩ | ⟨r', h, h'⟩
      · exact (spliceNecksInr_ne_spliceNecksInl _ _ _ _ _ _ _ _ h).elim
      · obtain ⟨rfl, h'⟩ := (spliceNecksInr_inj ..).1 h'
        rw [← congrArg Subtype.val (eq_of_heq h')] at h
        exact .inr (.inr ⟨⟨a, rfl⟩, h, rfl⟩)
  · rintro (⟨h, rfl⟩ | ⟨r', hr', h, rfl⟩ | ⟨a, h, rfl⟩)
    · exact spliceAllNeckTrees_parent_spliceAllNeckTreesInl_of_mem j h
    · exact spliceAllNeckTrees_parent_spliceAllNeckTreesNeck_of_parent_eq_some hr' h
    · exact spliceAllNeckTrees_parent_spliceAllNeckTreesInr_root h

/-- A level of `T` outside the range of `n` keeps its bubbling point in the new tree. -/
theorem spliceAllNeckTrees_w_spliceAllNeckTreesInl_of_notMem {i : T.ι} (hi : i ∉ range n) :
    (T.spliceAllNeckTrees n hleaf S).w (T.spliceAllNeckTreesInl n hleaf S i) =
      T.w i := by
  rw [replaceLeaves_w_replaceLeavesInl, spliceNecks_w_spliceNecksInl_of_forall_ne
    fun m : range n ↦ ne_of_mem_of_not_mem m.property hi]

/-- A level `j` in the range of `n` has in the new tree the bubbling point of `e j none` in
`R j`. -/
theorem spliceAllNeckTrees_w_spliceAllNeckTreesInl_of_mem (j : range n) :
    (T.spliceAllNeckTrees n hleaf S).w (T.spliceAllNeckTreesInl n hleaf S j) =
      (R j).w (e j none) := by
  rw [replaceLeaves_w_replaceLeavesInl, spliceNecks_w_spliceNecksInl_self]

/-- A level of `R j` keeps its bubbling point in the new tree; for the root of `R j` it is
`T.w j`. -/
theorem spliceAllNeckTrees_w_spliceAllNeckTreesNeck (j : range n) (r : (R j).ι)
    (hr : r ∉ range (e j)) :
    (T.spliceAllNeckTrees n hleaf S).w
        (T.spliceAllNeckTreesNeck n hleaf S j r hr) = (R j).w r := by
  rw [replaceLeaves_w_replaceLeavesInl, spliceNecks_w_spliceNecksInr]

/-- The root of `S a` has in the new tree the bubbling point of the leaf `e j (some a)` of `R j`,
for `a` with `n a = j`. -/
theorem spliceAllNeckTrees_w_spliceAllNeckTreesInr_root {j : range n} (a : {a // n a = j}) :
    (T.spliceAllNeckTrees n hleaf S).w (T.spliceAllNeckTreesInr n hleaf S a (S a).root) =
      (R j).w (e j (some a)) := by
  obtain ⟨j, hj⟩ := j
  obtain ⟨a, ha : n a = j⟩ := a
  subst ha
  rw [replaceLeaves_w_replaceLeavesInr_root, rangeNeckLeaf_apply, spliceNecks_w_spliceNecksInr]

/-- **A level of an `R j` keeps its children**: a level of `R j` outside the range of `e j`, for
`j` in the range of `n`, has in the new tree at least as many children as in `R j`. -/
theorem natCard_parent_eq_some_le_natCard_spliceAllNeckTrees_neck (j : range n)
    (r : (R j).ι) (hr : r ∉ range (e j)) :
    Nat.card {b // (R j).parent b = some r} ≤
      Nat.card {x // (T.spliceAllNeckTrees n hleaf S).parent x =
        some (T.spliceAllNeckTreesNeck n hleaf S j r hr)} :=
  (natCard_parent_eq_some_le_natCard_spliceNecks_inr (ν := Subtype.val)
    (hleaf := fun j ↦ hleaf j none) (hν := Subtype.val_injective)
    j ⟨r, fun h ↦ hr ⟨none, h.symm⟩⟩).trans
    (natCard_parent_eq_some_le_natCard_replaceLeaves_parent_eq_some_inl _ _ _ _ S _
      (T.spliceNecksInr_notMem_range_rangeNeckLeaf n hleaf hr))

/-- **Every level of an `R j` has at least two children** in the new tree, when every level of
`R j` outside the range of `e j` has at least two children in `R j`. -/
theorem two_le_natCard_spliceAllNeckTrees_neck {j : range n}
    (hR : ∀ r ∉ range (e j), 2 ≤ Nat.card {b // (R j).parent b = some r})
    (r : (R j).ι) (hr : r ∉ range (e j)) :
    2 ≤ Nat.card {x // (T.spliceAllNeckTrees n hleaf S).parent x =
      some (T.spliceAllNeckTreesNeck n hleaf S j r hr)} :=
  (hR r hr).trans (natCard_parent_eq_some_le_natCard_spliceAllNeckTrees_neck j r hr)

end spliceAllNeckTrees

end SymplecticGeometry.Floer.BubbleLevelTree

end
