/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.BubbleTreeMultiSplice

/-!
# Splicing a rooted tree of bubble levels into an edge of another, or above its root

Given a rooted tree of bubble levels `T : BubbleLevelTree w₀`, a level `j` of `T`, a tree
`R : BubbleLevelTree (T.w j)` pinned at the bubbling point of `j`, and a leaf `l` of `R`, the
spliced tree `SymplecticGeometry.Floer.BubbleLevelTree.splice` cuts the edge between `j` and its
parent `i` and puts `R` there. Its levels are those of `T` and those of `R` other than `l`. When
`l` is not the root of `R`, the root of `R` becomes a child of `i`, found at `T.w j`; the level
`j` takes the place of `l`, with the parent and the bubbling point that `l` has in `R`; every
other level keeps its parent and its bubbling point. When moreover `j` is the root of `T`, so
that `R` is pinned at `w₀`, the root of `R` becomes the root of the spliced tree, and the root of
`T` hangs where `l` was: this puts `R` above the root of `T`. When `l` is the root of `R`, for
any `j`, the leaf `l` is the only level of `R`, and the spliced tree is `T` again: every level,
`j` included, keeps its parent and its bubbling point.
This is how constant levels are put into a neck of a tree of spheres, in the proof of
Theorem 5.3.1 of McDuff and Salamon.

The spliced tree is the case of a single tree of
`SymplecticGeometry.Floer.BubbleLevelTree.spliceNecks` (`BubbleTreeMultiSplice.lean`), which
splices trees into several levels at once: the index type is `Unit`, the level is `j`, the tree
is `R` and the leaf is `l`. This file states its API in terms of `j`, `R` and `l` alone.

## Main definitions

* `SymplecticGeometry.Floer.BubbleLevelTree.splice`: `R` spliced into the edge above `j`, at its
  leaf `l`.
* `SymplecticGeometry.Floer.BubbleLevelTree.spliceInl`,
  `SymplecticGeometry.Floer.BubbleLevelTree.spliceInr`: its levels, as those of `T` and those of
  `R` other than `l` (`splice_induction`).
* `SymplecticGeometry.Floer.BubbleLevelTree.spliceSphere`: the maps on the spheres of its levels
  given by maps `u` on those of `T` and `v` on those of `R`.
* `SymplecticGeometry.Floer.BubbleLevelTree.spliceLeaf`: for an embedding `e` of `Option s` onto
  leaves of `R`, with `l = e none`, the other leaves `e (some a)` as levels of the spliced tree:
  `spliceNecksLeaf` at `Unit`, with its lemmas (`spliceLeaf_ne_root`,
  `splice_parent_ne_some_spliceLeaf`, `spliceInl_notMem_range_spliceLeaf`,
  `spliceInr_notMem_range_spliceLeaf`, `spliceInr_mem_range_spliceLeaf_iff`) read off from those
  of `spliceNecksLeaf`.

## Main results

* `SymplecticGeometry.Floer.BubbleLevelTree.splice_parent_spliceInl_self`,
  `SymplecticGeometry.Floer.BubbleLevelTree.splice_w_spliceInl_self`,
  `SymplecticGeometry.Floer.BubbleLevelTree.splice_parent_spliceInr_root`: `j` has the parent and
  the bubbling point of `l`, and the root of `R` has the parent of `j`; the other parents and
  bubbling points are kept (`splice_parent_spliceInl_of_ne`,
  `splice_parent_spliceInr_of_parent_eq_some`, `splice_w_spliceInl_of_ne`, `splice_w_spliceInr`).
  When `l` is the root of `R`, the level `j` keeps its parent in `T`
  (`splice_parent_spliceInl_self_of_eq_root`).
* `SymplecticGeometry.Floer.BubbleLevelTree.splice_parent_eq_some_spliceInl_iff`,
  `SymplecticGeometry.Floer.BubbleLevelTree.splice_parent_eq_some_spliceInr_iff`: the children of
  each level of the spliced tree, in terms of the parent maps of `T` and `R`.
* `SymplecticGeometry.Floer.BubbleLevelTree.splice_root`: the root is that of `R` when `j` is
  the root of `T` and `l` is not the root of `R`, and that of `T` otherwise. The cases are
  `splice_root_of_eq`, `splice_root_of_ne` and `splice_root_of_eq_root`, which `simp` uses.
* `SymplecticGeometry.Floer.BubbleLevelTree.isAttached_spliceSphere`,
  `SymplecticGeometry.Floer.BubbleLevelTree.isAttached_spliceSphere_const`: the spheres of the
  spliced tree are attached when those of `T` and `R` are and they agree at the two new nodes; in
  particular when the spheres of `R` are all constant at the value of the sphere of `j` at `∞`.
* `SymplecticGeometry.Floer.BubbleLevelTree.spliceSphere_splice_root_of_eq`: when `j` is the root
  of `T`, the sphere of the new root is that of the root of `R`.
* `SymplecticGeometry.Floer.BubbleLevelTree.sum_spliceSphere`: a sum over the spheres of the
  spliced tree is the sum over those of `T` plus the sum over those of `R` other than `l`.
* `SymplecticGeometry.Floer.BubbleLevelTree.natCard_parent_eq_some_le_natCard_splice_inl`,
  `SymplecticGeometry.Floer.BubbleLevelTree.natCard_parent_eq_some_le_natCard_splice_inr`,
  `SymplecticGeometry.Floer.BubbleLevelTree.two_le_natCard_splice_of_spliceSphere_eq`: no level
  has fewer children than in `T` or in `R`, so a level with a constant sphere has at least two
  children when this holds on `T` and on `R`.

## Implementation notes

`splice` is a plain definition, so that `simp` does not unfold it, but its value is the tree
`spliceNecks` above, and `spliceInl`, `spliceInr` and `spliceSphere` are by definition
`spliceNecksInl`, `spliceNecksInr` at `()` and `spliceNecksSphere`. Most lemmas below are
therefore the lemmas of `spliceNecks` applied as they stand, the definitions being unfolded when
their statements are matched.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  the proof of Theorem 5.3.1.
-/

public noncomputable section

open Set
open scoped OnePoint
open Complex (equivRealProdCLM)

namespace SymplecticGeometry.Floer.BubbleLevelTree

variable {w₀ : ℝ × ℝ} (T : BubbleLevelTree w₀) (j : T.ι) (R : BubbleLevelTree (T.w j)) (l : R.ι)
  (hleaf : ∀ r, R.parent r ≠ some l)

/-- **The tree `R` spliced into the edge above the level `j` of `T`, at the leaf `l` of `R`.**
Its levels are those of `T` and those of `R` other than `l`. When `l` is not the root of `R`, the
root of `R`, pinned at `T.w j`, becomes a child of the parent of `j`, found at `T.w j`, or the
root when `j` is the root of `T` (so that `R` is pinned at `w₀`); the level `j` takes the place
of `l`, with the parent and the bubbling point of `l` in `R`; every other level keeps its parent
and its bubbling point. When `l` is the root of `R`, for any `j`, the leaf `l` is the only level
of `R`, and the spliced tree is `T` again: every level, `j` included, keeps its parent and its
bubbling point.

It is `spliceNecks` for the single tree `R`, indexed by `Unit` (`splice_def`). It is a plain
definition, so that `simp` does not unfold it: the levels of `T` and of `R` are seen in it
through `spliceInl` and `spliceInr`. -/
def splice : BubbleLevelTree w₀ :=
  T.spliceNecks (fun _ : Unit ↦ j) (R := fun _ ↦ R) (fun _ ↦ l) (fun _ _ _ ↦ rfl) fun _ ↦ hleaf

theorem splice_def :
    T.splice j R l hleaf =
      T.spliceNecks (fun _ : Unit ↦ j) (R := fun _ ↦ R) (fun _ ↦ l) (fun _ _ _ ↦ rfl)
        fun _ ↦ hleaf :=
  (rfl)

/-- A level of `T`, as a level of the spliced tree. -/
def spliceInl (a : T.ι) : (T.splice j R l hleaf).ι :=
  T.spliceNecksInl (fun _ : Unit ↦ j) (R := fun _ ↦ R) (fun _ ↦ l) (fun _ _ _ ↦ rfl)
    (fun _ ↦ hleaf) a

/-- A level of `R` other than `l`, as a level of the spliced tree. -/
def spliceInr (r : {r : R.ι // r ≠ l}) : (T.splice j R l hleaf).ι :=
  T.spliceNecksInr (fun _ : Unit ↦ j) (R := fun _ ↦ R) (fun _ ↦ l) (fun _ _ _ ↦ rfl)
    (fun _ ↦ hleaf) () r

theorem spliceInl_injective : Function.Injective (T.spliceInl j R l hleaf) :=
  spliceNecksInl_injective T (fun _ : Unit ↦ j) (R := fun _ ↦ R) (fun _ ↦ l) _ _

theorem spliceInr_injective : Function.Injective (T.spliceInr j R l hleaf) :=
  spliceNecksInr_injective T (fun _ : Unit ↦ j) (R := fun _ ↦ R) (fun _ ↦ l) _ _ ()

@[simp]
theorem spliceInl_inj {a b : T.ι} :
    T.spliceInl j R l hleaf a = T.spliceInl j R l hleaf b ↔ a = b :=
  (T.spliceInl_injective j R l hleaf).eq_iff

@[simp]
theorem spliceInr_inj {r r' : {r : R.ι // r ≠ l}} :
    T.spliceInr j R l hleaf r = T.spliceInr j R l hleaf r' ↔ r = r' :=
  (T.spliceInr_injective j R l hleaf).eq_iff

@[simp]
theorem spliceInl_ne_spliceInr (a : T.ι) (r : {r : R.ι // r ≠ l}) :
    T.spliceInl j R l hleaf a ≠ T.spliceInr j R l hleaf r :=
  spliceNecksInl_ne_spliceNecksInr T (fun _ : Unit ↦ j) (R := fun _ ↦ R) (fun _ ↦ l) _ _ a () r

@[simp]
theorem spliceInr_ne_spliceInl (r : {r : R.ι // r ≠ l}) (a : T.ι) :
    T.spliceInr j R l hleaf r ≠ T.spliceInl j R l hleaf a :=
  (T.spliceInl_ne_spliceInr j R l hleaf a r).symm

variable {T j R l hleaf}

/-- **Induction on the levels of a spliced tree**: a property holds on all of them when it holds
on the levels of `T` and on those of `R` other than `l`. -/
@[elab_as_elim]
theorem splice_induction {motive : (T.splice j R l hleaf).ι → Prop}
    (inl : ∀ a, motive (T.spliceInl j R l hleaf a))
    (inr : ∀ r, motive (T.spliceInr j R l hleaf r)) (x : (T.splice j R l hleaf).ι) :
    motive x :=
  spliceNecks_induction (motive := motive) inl (fun _ ↦ inr) x

/-- **The level `j` has in the spliced tree the bubbling point that `l` has in `R`.** -/
@[simp]
theorem splice_w_spliceInl_self :
    (T.splice j R l hleaf).w (T.spliceInl j R l hleaf j) = R.w l :=
  spliceNecks_w_spliceNecksInl_self (R := fun _ ↦ R) ()

/-- A level of `T` other than `j` keeps its bubbling point in the spliced tree. -/
@[simp]
theorem splice_w_spliceInl_of_ne {a : T.ι} (h : a ≠ j) :
    (T.splice j R l hleaf).w (T.spliceInl j R l hleaf a) = T.w a :=
  spliceNecks_w_spliceNecksInl_of_forall_ne fun _ ↦ h.symm

/-- A level of `R` other than `l` keeps its bubbling point in the spliced tree. -/
@[simp]
theorem splice_w_spliceInr (r : {r : R.ι // r ≠ l}) :
    (T.splice j R l hleaf).w (T.spliceInr j R l hleaf r) = R.w r :=
  spliceNecks_w_spliceNecksInr (R := fun _ ↦ R) (l := fun _ ↦ l) () r

/-- **The root of the spliced tree is that of `T`** when `j` is not the root of `T`. -/
@[simp]
theorem splice_root_of_ne (hj : j ≠ T.root) :
    (T.splice j R l hleaf).root = T.spliceInl j R l hleaf T.root :=
  spliceNecks_root_of_forall fun _ h ↦ absurd h hj

/-- **The root of the spliced tree is that of `R`** when `j` is the root of `T` and `l` is not
the root of `R`. -/
@[simp]
theorem splice_root_of_eq (hl : l ≠ R.root) (hj : j = T.root) :
    (T.splice j R l hleaf).root = T.spliceInr j R l hleaf ⟨R.root, hl.symm⟩ :=
  spliceNecks_root_of_eq (R := fun _ ↦ R) (k := ()) hj hl.symm

/-- **The root of the spliced tree is that of `T`** when `l` is the root of `R`. -/
@[simp]
theorem splice_root_of_eq_root (hl : l = R.root) :
    (T.splice j R l hleaf).root = T.spliceInl j R l hleaf T.root :=
  spliceNecks_root_of_forall fun _ _ ↦ hl

open Classical in
/-- **The root of the spliced tree**: the root of `R` when `j` is the root of `T` and `l` is not
the root of `R`, and the root of `T` otherwise. -/
theorem splice_root :
    (T.splice j R l hleaf).root =
      if h : j = T.root ∧ l ≠ R.root then T.spliceInr j R l hleaf ⟨R.root, h.2.symm⟩
      else T.spliceInl j R l hleaf T.root := by
  split_ifs with h
  · exact splice_root_of_eq h.2 h.1
  · by_cases hj : j = T.root
    · exact splice_root_of_eq_root (not_not.1 fun hl ↦ h ⟨hj, hl⟩)
    · exact splice_root_of_ne hj

/-- **The level `j` has in the spliced tree the parent that `l` has in `R`.** -/
theorem splice_parent_spliceInl_self {p : R.ι} (hp : R.parent l = some p) :
    (T.splice j R l hleaf).parent (T.spliceInl j R l hleaf j) =
      some (T.spliceInr j R l hleaf ⟨p, fun h ↦ R.parent_ne_some_self l (h ▸ hp)⟩) :=
  spliceNecks_parent_spliceNecksInl_self_of_parent_eq_some (R := fun _ ↦ R) (k := ()) hp

/-- A level of `T` other than `j` keeps its parent in the spliced tree. -/
@[simp]
theorem splice_parent_spliceInl_of_ne {a : T.ι} (h : a ≠ j) :
    (T.splice j R l hleaf).parent (T.spliceInl j R l hleaf a) =
      (T.parent a).map (T.spliceInl j R l hleaf) :=
  spliceNecks_parent_spliceNecksInl_of_forall_ne fun _ ↦ h.symm

/-- **The root of `R` has in the spliced tree the parent that `j` has in `T`** (none when `j` is
the root of `T`). -/
@[simp]
theorem splice_parent_spliceInr_root (hl : R.root ≠ l) :
    (T.splice j R l hleaf).parent (T.spliceInr j R l hleaf ⟨R.root, hl⟩) =
      (T.parent j).map (T.spliceInl j R l hleaf) :=
  spliceNecks_parent_spliceNecksInr_root (R := fun _ ↦ R) (k := ()) hl

/-- A level of `R` other than `l` with a parent in `R` keeps it in the spliced tree; that parent
is not `l`, since `l` is a leaf. -/
theorem splice_parent_spliceInr_of_parent_eq_some {r : {r : R.ι // r ≠ l}} {r' : R.ι}
    (h : R.parent r = some r') :
    (T.splice j R l hleaf).parent (T.spliceInr j R l hleaf r) =
      some (T.spliceInr j R l hleaf ⟨r', fun e ↦ hleaf r (e ▸ h)⟩) :=
  spliceNecks_parent_spliceNecksInr_of_parent_eq_some (R := fun _ ↦ R) (k := ()) h

/-- When `l` is the root of `R`, **the level `j` keeps in the spliced tree its parent in `T`**. -/
@[simp]
theorem splice_parent_spliceInl_self_of_eq_root (hl : l = R.root) :
    (T.splice j R l hleaf).parent (T.spliceInl j R l hleaf j) =
      (T.parent j).map (T.spliceInl j R l hleaf) :=
  spliceNecks_parent_spliceNecksInl_self_of_eq_root (R := fun _ ↦ R) (k := ()) hl

/-- **The children of a level `a` of `T`** in the spliced tree are its children in `T` other than
`j`; and, when `a` is the parent of `j`, the root of `R` if it is not `l`, and `j` if it is. -/
theorem splice_parent_eq_some_spliceInl_iff {x : (T.splice j R l hleaf).ι} {a : T.ι} :
    (T.splice j R l hleaf).parent x = some (T.spliceInl j R l hleaf a) ↔
      (∃ b, x = T.spliceInl j R l hleaf b ∧ b ≠ j ∧ T.parent b = some a) ∨
        (∃ h : R.root ≠ l, x = T.spliceInr j R l hleaf ⟨R.root, h⟩ ∧ T.parent j = some a) ∨
          (x = T.spliceInl j R l hleaf j ∧ l = R.root ∧ T.parent j = some a) := by
  refine (spliceNecks_parent_eq_some_spliceNecksInl_iff (R := fun _ ↦ R)).trans ⟨?_, ?_⟩
  · rintro (⟨b, hb, hl, rfl⟩ | ⟨-, h, hj, rfl⟩)
    · by_cases hbj : b = j
      · subst hbj
        exact .inr (.inr ⟨rfl, hl () rfl, hb⟩)
      · exact .inl ⟨b, rfl, hbj, hb⟩
    · exact .inr (.inl ⟨h, rfl, hj⟩)
  · rintro (⟨b, rfl, hbj, hb⟩ | ⟨h, rfl, hj⟩ | ⟨rfl, hl, hj⟩)
    · exact .inl ⟨b, hb, fun _ e ↦ absurd e.symm hbj, rfl⟩
    · exact .inr ⟨(), h, hj, rfl⟩
    · exact .inl ⟨j, hj, fun _ _ ↦ hl, rfl⟩

/-- **The children of a level `r` of `R` other than `l`** in the spliced tree are its children
in `R`, and `j` when `r` is the parent of `l`. -/
theorem splice_parent_eq_some_spliceInr_iff {x : (T.splice j R l hleaf).ι}
    {r : {r : R.ι // r ≠ l}} :
    (T.splice j R l hleaf).parent x = some (T.spliceInr j R l hleaf r) ↔
      (∃ r₀ : {r : R.ι // r ≠ l}, x = T.spliceInr j R l hleaf r₀ ∧ R.parent r₀ = some r.val) ∨
        (x = T.spliceInl j R l hleaf j ∧ R.parent l = some r.val) := by
  refine (spliceNecks_parent_eq_some_spliceNecksInr_iff (R := fun _ ↦ R) (m := ())).trans ⟨?_, ?_⟩
  · rintro (⟨hp, rfl⟩ | ⟨r₀, hr₀, rfl⟩)
    · exact .inr ⟨rfl, hp⟩
    · exact .inl ⟨r₀, rfl, hr₀⟩
  · rintro (⟨r₀, rfl, hr₀⟩ | ⟨rfl, hp⟩)
    · exact .inr ⟨r₀, hr₀, rfl⟩
    · exact .inl ⟨hp, rfl⟩

/-- **A leaf of `R` other than `l` stays a leaf of the spliced tree.** -/
theorem splice_parent_ne_some_spliceInr {r : {r : R.ι // r ≠ l}}
    (hr : ∀ b, R.parent b ≠ some r.val) (b : (T.splice j R l hleaf).ι) :
    (T.splice j R l hleaf).parent b ≠ some (T.spliceInr j R l hleaf r) := fun h ↦ by
  rcases splice_parent_eq_some_spliceInr_iff.1 h with ⟨r₀, -, h⟩ | ⟨-, h⟩
  exacts [hr _ h, hr _ h]

section spliceLeaf

variable (T j R) {s : Type} {e : Option s ↪ R.ι} (hle : ∀ a r, R.parent r ≠ some (e a))

/-- **The other leaves of the spliced tree**: for an embedding `e` of `Option s` onto leaves of
`R`, with `R` spliced in at its leaf `e none`, the leaf `e (some a)` of `R`, as a level of the
spliced tree. It is `spliceNecksLeaf` for the single tree `R`, indexed by `Unit`. -/
def spliceLeaf : s ↪ (T.splice j R (e none) (hle none)).ι :=
  (Function.Embedding.sigmaMk (β := fun _ : Unit ↦ s) ()).trans
    (T.spliceNecksLeaf (fun _ : Unit ↦ j) (fun _ _ _ ↦ rfl) (e := fun _ ↦ e) fun _ ↦ hle)

/-- The other leaf `a` of the spliced tree is the level `e (some a)` of `R`. -/
@[simp]
theorem spliceLeaf_apply (a : s) :
    T.spliceLeaf j R hle a = T.spliceInr j R (e none) (hle none)
      ⟨e (some a), fun h ↦ Option.some_ne_none a (e.injective h)⟩ :=
  T.spliceNecksLeaf_apply (fun _ : Unit ↦ j) _ (fun _ ↦ hle) ⟨(), a⟩

/-- The other leaves of the spliced tree are not its root, when the root of `R` is not in the
range of `e`. -/
theorem spliceLeaf_ne_root (hroot : R.root ∉ range e) (a : s) :
    T.spliceLeaf j R hle a ≠ (T.splice j R (e none) (hle none)).root :=
  T.spliceNecksLeaf_ne_root _ _ (fun _ ↦ hle) (fun _ ↦ hroot) ⟨(), a⟩

/-- The other leaves of the spliced tree are leaves of it. -/
theorem splice_parent_ne_some_spliceLeaf (a : s) (b : (T.splice j R (e none) (hle none)).ι) :
    (T.splice j R (e none) (hle none)).parent b ≠ some (T.spliceLeaf j R hle a) :=
  T.spliceNecks_parent_ne_some_spliceNecksLeaf _ _ (fun _ ↦ hle) ⟨(), a⟩ b

/-- A level of `T` is not one of the other leaves of the spliced tree. -/
theorem spliceInl_notMem_range_spliceLeaf (i : T.ι) :
    T.spliceInl j R (e none) (hle none) i ∉ range (T.spliceLeaf j R hle) := fun ⟨a, h⟩ ↦
  T.spliceNecksInl_notMem_range_spliceNecksLeaf _ _ (fun _ ↦ hle) i ⟨⟨(), a⟩, h⟩

/-- A level of `R` outside the range of `e` is not one of the other leaves of the spliced
tree. -/
theorem spliceInr_notMem_range_spliceLeaf {r : R.ι} (hr : r ∉ range e) :
    T.spliceInr j R (e none) (hle none) ⟨r, fun h ↦ hr ⟨none, h.symm⟩⟩ ∉
      range (T.spliceLeaf j R hle) := fun ⟨a, h⟩ ↦
  T.spliceNecksInr_notMem_range_spliceNecksLeaf _ _ (fun _ ↦ hle) (k := ()) hr ⟨⟨(), a⟩, h⟩

/-- A level `r ≠ e none` of `R` is one of the other leaves of the spliced tree exactly when it is
in the range of `e`. -/
theorem spliceInr_mem_range_spliceLeaf_iff {r : R.ι} (hr : r ≠ e none) :
    T.spliceInr j R (e none) (hle none) ⟨r, hr⟩ ∈ range (T.spliceLeaf j R hle) ↔
      r ∈ range e :=
  ⟨fun ⟨a, h⟩ ↦ (T.spliceNecksInr_mem_range_spliceNecksLeaf_iff _ _ (fun _ ↦ hle) (k := ())
    hr).1 ⟨⟨(), a⟩, h⟩, fun h ↦
      have ⟨⟨_, a⟩, h⟩ := (T.spliceNecksInr_mem_range_spliceNecksLeaf_iff _ _ (fun _ ↦ hle)
        (k := ()) hr).2 h
      ⟨a, h⟩⟩

end spliceLeaf

section Sphere

variable {M : Type*}

/-- **The spheres of the levels of a spliced tree**, given maps `u a` on the spheres of the levels
`a` of `T` and `v r` on those of the levels `r` of `R`. -/
def spliceSphere (u : T.ι → OnePoint ℂ → M) (v : R.ι → OnePoint ℂ → M) :
    (T.splice j R l hleaf).ι → OnePoint ℂ → M :=
  spliceNecksSphere (T := T) (ν := fun _ : Unit ↦ j) (R := fun _ ↦ R) (l := fun _ ↦ l)
    (hν := fun _ _ _ ↦ rfl) (hleaf := fun _ ↦ hleaf) u fun _ ↦ v

/-- **The levels of `T` keep their spheres** in the spliced tree. -/
@[simp]
theorem spliceSphere_spliceInl (u : T.ι → OnePoint ℂ → M) (v : R.ι → OnePoint ℂ → M) (a : T.ι) :
    spliceSphere u v (T.spliceInl j R l hleaf a) = u a :=
  spliceNecksSphere_spliceNecksInl ..

/-- The levels of `R` other than `l` keep their spheres in the spliced tree. -/
@[simp]
theorem spliceSphere_spliceInr (u : T.ι → OnePoint ℂ → M) (v : R.ι → OnePoint ℂ → M)
    (r : {r : R.ι // r ≠ l}) : spliceSphere u v (T.spliceInr j R l hleaf r) = v r :=
  spliceNecksSphere_spliceNecksInr (T := T) (ν := fun _ : Unit ↦ j) (R := fun _ ↦ R)
    (l := fun _ ↦ l) u (fun _ ↦ v) () r

/-- **The sphere of the root of the spliced tree** is that of the root of `T` when `j` is not the
root of `T`. -/
theorem spliceSphere_splice_root_of_ne (u : T.ι → OnePoint ℂ → M) (v : R.ι → OnePoint ℂ → M)
    (hj : j ≠ T.root) : spliceSphere u v (T.splice j R l hleaf).root = u T.root := by
  rw [splice_root_of_ne hj, spliceSphere_spliceInl]

/-- **The sphere of the root of the spliced tree is that of the root of `R`** when `j` is the root
of `T`; in particular it takes at `∞` the value of the sphere of the root of `R` at `∞`. -/
theorem spliceSphere_splice_root_of_eq (u : T.ι → OnePoint ℂ → M) (v : R.ι → OnePoint ℂ → M)
    (hl : l ≠ R.root) (hj : j = T.root) :
    spliceSphere u v (T.splice j R l hleaf).root = v R.root := by
  rw [splice_root_of_eq hl hj, spliceSphere_spliceInr]

/-- **The spheres of a spliced tree are attached** when those of `T` and of `R` are attached and
they agree at the two new nodes: the sphere of the root of `R` takes at `∞` the value of the
sphere of the parent of `j` at `T.w j`, and the sphere of the parent of `l` in `R` takes at
`R.w l` the value of the sphere of `j` at `∞`. -/
theorem isAttached_spliceSphere {u : T.ι → OnePoint ℂ → M} {v : R.ι → OnePoint ℂ → M}
    (hu : T.IsAttached u) (hv : R.IsAttached v)
    (hroot : ∀ i, T.parent j = some i → v R.root ∞ = u i (equivRealProdCLM.symm (T.w j) : ℂ))
    (hl : ∀ p, R.parent l = some p → v p (equivRealProdCLM.symm (R.w l) : ℂ) = u j ∞) :
    (T.splice j R l hleaf).IsAttached (spliceSphere u v) :=
  isAttached_spliceNecksSphere (R := fun _ ↦ R) hu (fun _ ↦ hv) (fun _ ↦ hroot) fun _ ↦ hl

/-- **Spheres of `R` that are all constant at the value of the sphere of `j` at `∞`** give,
with attached spheres on `T`, attached spheres on the spliced tree. -/
theorem isAttached_spliceSphere_const {u : T.ι → OnePoint ℂ → M} (hu : T.IsAttached u) :
    (T.splice j R l hleaf).IsAttached (spliceSphere u fun _ _ ↦ u j ∞) :=
  isAttached_spliceNecksSphere_const (R := fun _ ↦ R) hu

/-- **A sum over the spheres of a spliced tree** is the sum over the spheres of `T` plus the sum
over the spheres of the levels of `R` other than `l`.

The `Fintype` instance on the levels of the spliced tree is an implicit argument, so that the
lemma applies to a sum written with any instance on them, such as the tree's own instance
`(T.splice j R l hleaf).fintype`. -/
theorem sum_spliceSphere {β : Type*} [AddCommMonoid β] (f : (OnePoint ℂ → M) → β)
    (u : T.ι → OnePoint ℂ → M) (v : R.ι → OnePoint ℂ → M)
    {_ : Fintype (T.splice j R l hleaf).ι} [Fintype {r : R.ι // r ≠ l}] :
    ∑ x : (T.splice j R l hleaf).ι, f (spliceSphere u v x) =
      ∑ a, f (u a) + ∑ r : {r : R.ι // r ≠ l}, f (v r) :=
  (sum_spliceNecksSphere (R := fun _ ↦ R) f u fun _ ↦ v).trans <| congrArg _ <|
    Fintype.sum_equiv (Equiv.uniqueSigma fun _ : Unit ↦ {r : R.ι // r ≠ l}) _ _ fun _ ↦ rfl

end Sphere

/-- **A level of `T` keeps its children in the spliced tree**: it has there at least as many
children as in `T`, the root of `R` standing for `j` under the parent of `j` when `l` is not the
root of `R`. -/
theorem natCard_parent_eq_some_le_natCard_splice_inl (a : T.ι) :
    Nat.card {b // T.parent b = some a} ≤
      Nat.card {b // (T.splice j R l hleaf).parent b = some (T.spliceInl j R l hleaf a)} :=
  natCard_parent_eq_some_le_natCard_spliceNecks_inl (R := fun _ ↦ R) a

/-- **A level of `R` other than `l` keeps its children in the spliced tree**: it has there at
least as many children as in `R`, the level `j` standing for `l` under the parent of `l`. -/
theorem natCard_parent_eq_some_le_natCard_splice_inr (r : {r : R.ι // r ≠ l}) :
    Nat.card {b // R.parent b = some r.val} ≤
      Nat.card {b // (T.splice j R l hleaf).parent b = some (T.spliceInr j R l hleaf r)} :=
  natCard_parent_eq_some_le_natCard_spliceNecks_inr (T := T) (ν := fun _ : Unit ↦ j)
    (R := fun _ ↦ R) (l := fun _ ↦ l) () r

/-- **Splicing keeps constant levels stable**: if every level of `T`, and every level of `R`
other than `l`, with a constant sphere has at least two children, so has every level of the
spliced tree, since no level has fewer children there than in `T` or in `R`. -/
theorem two_le_natCard_splice_of_spliceSphere_eq {M : Type*}
    {u : T.ι → OnePoint ℂ → M} {v : R.ι → OnePoint ℂ → M}
    (hT : ∀ a, (∀ z z', u a z = u a z') → 2 ≤ Nat.card {b // T.parent b = some a})
    (hR : ∀ r, r ≠ l → (∀ z z', v r z = v r z') → 2 ≤ Nat.card {b // R.parent b = some r})
    (x : (T.splice j R l hleaf).ι)
    (hx : ∀ z z', spliceSphere u v x z = spliceSphere u v x z') :
    2 ≤ Nat.card {b // (T.splice j R l hleaf).parent b = some x} := by
  induction x using splice_induction with
  | inl a =>
    simp only [spliceSphere_spliceInl] at hx
    exact (hT a hx).trans (natCard_parent_eq_some_le_natCard_splice_inl a)
  | inr r =>
    simp only [spliceSphere_spliceInr] at hx
    exact (hR r r.property hx).trans (natCard_parent_eq_some_le_natCard_splice_inr r)

end SymplecticGeometry.Floer.BubbleLevelTree

end
