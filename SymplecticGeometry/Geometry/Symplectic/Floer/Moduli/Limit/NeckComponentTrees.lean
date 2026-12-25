/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.BubbleTreeReplaceLeaves
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.NeckConstantLevels

/-!
# Trees of components in a neck of a tree of spheres

Let `T : BubbleLevelTree w₀` carry attached spheres `u`, and let `j` be a level of `T`. Sphere
components may fall in the neck above `j`. `NeckConstantLevels.lean` puts there a tree `R` of
constant levels (`SymplecticGeometry.Floer.BubbleLevelTree.splice`) whose leaves `e (some a)`
carry the limit spheres of the components `a`. This file goes one step further: each component
comes with a whole tree `S a` with attached spheres `V a`, rooted at its limit sphere, and the
leaf `e (some a)` of the spliced tree is replaced by `S a`
(`SymplecticGeometry.Floer.BubbleLevelTree.replaceLeaves`). This is the step of the proof of
Theorem 5.3.1 of McDuff and Salamon where the trees found for the components in one neck are
hung below the constant levels of that neck.

On the new tree the spheres are those of `T` on the levels of `T`, those of `S a` on the levels of
`S a`, and the constant map at `u j ∞` on the levels of `R` outside the range of `e`. Since
`replaceLeaves` does not read the spheres of the leaves it replaces, these are the spheres
`replaceLeavesSphere (spliceSphere u fun _ _ ↦ u j ∞) V`, which are also those built from the
spheres `neckSphere e v (u j ∞)` of `R` for any spheres `v a` on the leaves
(`SymplecticGeometry.Floer.BubbleLevelTree.replaceLeavesSphere_spliceSphere_neckSphere`).

## Main definitions

* `SymplecticGeometry.Floer.BubbleLevelTree.neckLeaf`: the leaves `e (some a)` of `R`, as levels
  of the spliced tree.
* `SymplecticGeometry.Floer.BubbleLevelTree.spliceNeckTrees`: the tree `R` spliced into the neck
  above `j`, with the leaf of each component `a` replaced by `S a`.
* `SymplecticGeometry.Floer.BubbleLevelTree.spliceNeckTreesInl`,
  `SymplecticGeometry.Floer.BubbleLevelTree.spliceNeckTreesNeck`,
  `SymplecticGeometry.Floer.BubbleLevelTree.spliceNeckTreesInr`: its levels coming from `T`, from
  the levels of `R` outside the range of `e`, and from the trees `S a`.

## Main results

* `SymplecticGeometry.Floer.BubbleLevelTree.isAttached_spliceNeckTrees`: the spheres are attached.
* `SymplecticGeometry.Floer.BubbleLevelTree.spliceNeckTrees_parent_spliceNeckTreesInl_of_ne`,
  `SymplecticGeometry.Floer.BubbleLevelTree.spliceNeckTrees_w_spliceNeckTreesInl_of_ne`: `T` is a
  subtree, apart from the level `j`, which hangs below a level of `R`
  (`SymplecticGeometry.Floer.BubbleLevelTree.spliceNeckTrees_parent_spliceNeckTreesInl_self`).
  Each `S a` is a subtree by the API of `replaceLeaves`, which applies to `spliceNeckTreesInr`
  as it stands (`replaceLeavesInr_injective`,
  `replaceLeaves_parent_replaceLeavesInr_of_parent_eq_some`,
  `replaceLeaves_w_replaceLeavesInr_of_parent_eq_some`),
  its root hanging below a level of `R`
  (`SymplecticGeometry.Floer.BubbleLevelTree.spliceNeckTrees_parent_spliceNeckTreesInr_root`).
* `SymplecticGeometry.Floer.BubbleLevelTree.two_le_natCard_spliceNeckTrees_neck`,
  `SymplecticGeometry.Floer.BubbleLevelTree.two_le_natCard_spliceNeckTrees_of_forall_eq`: the
  inserted constant levels keep at least two children, and every level with a constant sphere has
  at least two children when this holds on `T` and on every `S a`.
* `SymplecticGeometry.Floer.BubbleLevelTree.sum_spliceNeckTrees`: a sum over the spheres of a
  function that vanishes on the constant map at `u j ∞`, such as the energy, is the sum over `T`
  plus the sums over the trees `S a`.
* `SymplecticGeometry.Floer.BubbleLevelTree.exists_strictMono_isRescalingTree_spliceNeckTrees`:
  along a subsequence, with `R` the tree of rescaled differences of the centre of `j` and the
  points of the components, the new tree has these properties. It extends
  `SymplecticGeometry.Floer.BubbleLevelTree.exists_strictMono_isRescalingTree_splice` from limit
  spheres on the leaves to trees.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  the proof of Theorem 5.3.1.
-/

public noncomputable section

open Filter Function Set Topology
open scoped OnePoint

namespace SymplecticGeometry.Floer.BubbleLevelTree

variable {w₀ : ℝ × ℝ} (T : BubbleLevelTree w₀) (j : T.ι) {R : BubbleLevelTree (T.w j)} {s : Type}
  {e : Option s ↪ R.ι}

section neckLeaf

variable (hleaf : ∀ a r, R.parent r ≠ some (e a))

/-- **The leaves of the components in the spliced tree**: the level `e (some a)` of `R`, as a
level of the tree `T.splice j R (e none) _` that puts `R` into the neck above `j`. -/
def neckLeaf : s ↪ (T.splice j R (e none) (hleaf none)).ι where
  toFun a := T.spliceInr j R (e none) (hleaf none)
    ⟨e (some a), fun h ↦ Option.some_ne_none a (e.injective h)⟩
  inj' _ _ h := Option.some_injective _ <| e.injective <|
    congrArg Subtype.val (T.spliceInr_injective j R _ _ h)

@[simp]
theorem neckLeaf_apply (a : s) :
    T.neckLeaf j hleaf a = T.spliceInr j R (e none) (hleaf none)
      ⟨e (some a), fun h ↦ Option.some_ne_none a (e.injective h)⟩ :=
  (rfl)

/-- The leaves of the components are not the root of the spliced tree, when the root of `R` is
not in the range of `e`. -/
theorem neckLeaf_ne_root (hroot : R.root ∉ range e) (a : s) :
    T.neckLeaf j hleaf a ≠ (T.splice j R (e none) (hleaf none)).root := by
  intro h
  obtain ⟨p, hp⟩ := R.exists_parent_eq_some fun h' ↦ hroot ⟨some a, h'⟩
  have h₀ := (T.splice j R (e none) (hleaf none)).parent_root
  rw [← h, neckLeaf_apply, splice_parent_spliceInr_of_parent_eq_some hp] at h₀
  exact Option.some_ne_none _ h₀

/-- The leaves of the components are leaves of the spliced tree. -/
theorem splice_parent_ne_some_neckLeaf (a : s) (b : (T.splice j R (e none) (hleaf none)).ι) :
    (T.splice j R (e none) (hleaf none)).parent b ≠ some (T.neckLeaf j hleaf a) :=
  splice_parent_ne_some_spliceInr (hleaf (some a)) b

/-- A level of `T` is not a leaf of a component in the spliced tree. -/
theorem spliceInl_notMem_range_neckLeaf (i : T.ι) :
    T.spliceInl j R (e none) (hleaf none) i ∉ range (T.neckLeaf j hleaf) := by
  rintro ⟨a, h⟩
  rw [neckLeaf_apply] at h
  exact spliceInr_ne_spliceInl _ _ _ _ _ _ _ h

/-- A level of `R` outside the range of `e` is not a leaf of a component in the spliced tree. -/
theorem spliceInr_notMem_range_neckLeaf {r : R.ι} (hr : r ∉ range e) :
    T.spliceInr j R (e none) (hleaf none) ⟨r, fun h ↦ hr ⟨none, h.symm⟩⟩ ∉
      range (T.neckLeaf j hleaf) := by
  rintro ⟨a, h⟩
  rw [neckLeaf_apply, spliceInr_inj, Subtype.mk.injEq] at h
  exact hr ⟨some a, h⟩

end neckLeaf

variable (hroot : R.root ∉ range e) (hleaf : ∀ a r, R.parent r ≠ some (e a)) [Fintype s]
  {w₁ : ℝ × ℝ} (S : s → BubbleLevelTree w₁)

/-- **The trees of the components hung in the neck above `j`.** The tree `R` is spliced into
the neck above `j`, with `j` in place of its leaf `e none`, and the leaf `e (some a)` of each
component is replaced by the tree `S a`: its root takes the parent and the bubbling point of
`e (some a)`. -/
abbrev spliceNeckTrees : BubbleLevelTree w₀ :=
  (T.splice j R (e none) (hleaf none)).replaceLeaves (T.neckLeaf j hleaf)
    (T.neckLeaf_ne_root j hleaf hroot) (T.splice_parent_ne_some_neckLeaf j hleaf) S

/-- A level of `T`, as a level of `T.spliceNeckTrees j hroot hleaf S`. -/
abbrev spliceNeckTreesInl (i : T.ι) : (T.spliceNeckTrees j hroot hleaf S).ι :=
  replaceLeavesInl _ _ _ _ S _ (T.spliceInl_notMem_range_neckLeaf j hleaf i)

/-- A level of `R` outside the range of `e`, as a level of `T.spliceNeckTrees j hroot hleaf S`. -/
abbrev spliceNeckTreesNeck (r : R.ι) (hr : r ∉ range e) : (T.spliceNeckTrees j hroot hleaf S).ι :=
  replaceLeavesInl _ _ _ _ S _ (T.spliceInr_notMem_range_neckLeaf j hleaf hr)

/-- A level of the tree `S a`, as a level of `T.spliceNeckTrees j hroot hleaf S`. -/
abbrev spliceNeckTreesInr (a : s) (k : (S a).ι) : (T.spliceNeckTrees j hroot hleaf S).ι :=
  replaceLeavesInr _ _ _ _ S a k

/-- **The levels of `T` embed** in the new tree. -/
theorem spliceNeckTreesInl_injective : Injective (T.spliceNeckTreesInl j hroot hleaf S) :=
  fun _ _ h ↦ T.spliceInl_injective j R _ _ ((replaceLeavesInl_inj ..).1 h)

variable {T j hroot hleaf S}

/-- **A level of `T` other than `j` keeps its parent** in the new tree. -/
theorem spliceNeckTrees_parent_spliceNeckTreesInl_of_ne {i : T.ι} (hi : i ≠ j) :
    (T.spliceNeckTrees j hroot hleaf S).parent (T.spliceNeckTreesInl j hroot hleaf S i) =
      (T.parent i).map (T.spliceNeckTreesInl j hroot hleaf S) := by
  cases h : T.parent i with
  | none =>
    obtain rfl := (T.parent_eq_none_iff i).1 h
    rw [Option.map_none, parent_eq_none_iff, replaceLeaves_root, replaceLeavesInl_inj,
      splice_root_of_ne hi.symm]
  | some k =>
    exact replaceLeaves_parent_replaceLeavesInl_of_parent_eq_some _
      (by rw [splice_parent_spliceInl_of_ne hi, h, Option.map_some])

/-- **The level `j` hangs below the parent of `e none` in `R`** in the new tree. -/
theorem spliceNeckTrees_parent_spliceNeckTreesInl_self {p : R.ι} (hp : R.parent (e none) = some p) :
    (T.spliceNeckTrees j hroot hleaf S).parent (T.spliceNeckTreesInl j hroot hleaf S j) =
      some (T.spliceNeckTreesNeck j hroot hleaf S p
        (R.notMem_range_of_parent_eq_some e hleaf hp)) :=
  replaceLeaves_parent_replaceLeavesInl_of_parent_eq_some _ (splice_parent_spliceInl_self hp)

/-- A level of `T` other than `j` keeps its bubbling point in the new tree. -/
theorem spliceNeckTrees_w_spliceNeckTreesInl_of_ne {i : T.ι} (hi : i ≠ j) :
    (T.spliceNeckTrees j hroot hleaf S).w (T.spliceNeckTreesInl j hroot hleaf S i) = T.w i := by
  rw [replaceLeaves_w_replaceLeavesInl, splice_w_spliceInl_of_ne hi]

/-- The level `j` has in the new tree the bubbling point of `e none` in `R`. -/
theorem spliceNeckTrees_w_spliceNeckTreesInl_self :
    (T.spliceNeckTrees j hroot hleaf S).w (T.spliceNeckTreesInl j hroot hleaf S j) =
      R.w (e none) := by
  rw [replaceLeaves_w_replaceLeavesInl, splice_w_spliceInl_self]

/-- **The root of `S a` hangs below the parent of `e (some a)` in `R`** in the new tree. -/
theorem spliceNeckTrees_parent_spliceNeckTreesInr_root {a : s} {p : R.ι}
    (hp : R.parent (e (some a)) = some p) :
    (T.spliceNeckTrees j hroot hleaf S).parent (T.spliceNeckTreesInr j hroot hleaf S a (S a).root) =
      some (T.spliceNeckTreesNeck j hroot hleaf S p
        (R.notMem_range_of_parent_eq_some e hleaf hp)) :=
  replaceLeaves_parent_replaceLeavesInr_root (splice_parent_spliceInr_of_parent_eq_some hp)

/-- The root of `S a` has in the new tree the bubbling point of `e (some a)` in `R`. -/
theorem spliceNeckTrees_w_spliceNeckTreesInr_root (a : s) :
    (T.spliceNeckTrees j hroot hleaf S).w (T.spliceNeckTreesInr j hroot hleaf S a (S a).root) =
      R.w (e (some a)) := by
  rw [replaceLeaves_w_replaceLeavesInr_root, neckLeaf_apply, splice_w_spliceInr]

/-- **An inserted constant level keeps its children**: a level of `R` outside the range of `e`
has in the new tree at least as many children as in `R`. -/
theorem natCard_parent_eq_some_le_natCard_spliceNeckTrees_neck (r : R.ι) (hr : r ∉ range e) :
    Nat.card {b // R.parent b = some r} ≤
      Nat.card {x // (T.spliceNeckTrees j hroot hleaf S).parent x =
        some (T.spliceNeckTreesNeck j hroot hleaf S r hr)} :=
  (natCard_parent_eq_some_le_natCard_splice_inr (T := T) (hleaf := hleaf none) _).trans
    (natCard_parent_eq_some_le_natCard_replaceLeaves_parent_eq_some_inl _ _ _ _ S _
      (T.spliceInr_notMem_range_neckLeaf j hleaf hr))

/-- **Every inserted constant level has at least two children** in the new tree, when every level
of `R` outside the range of `e` has at least two children in `R`. -/
theorem two_le_natCard_spliceNeckTrees_neck
    (hR : ∀ r ∉ range e, 2 ≤ Nat.card {b // R.parent b = some r}) (r : R.ι) (hr : r ∉ range e) :
    2 ≤ Nat.card {x // (T.spliceNeckTrees j hroot hleaf S).parent x =
      some (T.spliceNeckTreesNeck j hroot hleaf S r hr)} :=
  (hR r hr).trans (natCard_parent_eq_some_le_natCard_spliceNeckTrees_neck r hr)

section Sphere

variable {M : Type*}

/-- **The spheres of the new tree do not depend on those of the replaced leaves**: putting the
spheres `v a` of `neckSphere` on the leaves of the components before replacing them by the trees
`S a` gives the same spheres as putting the constant map at `u j ∞` there. -/
theorem replaceLeavesSphere_spliceSphere_neckSphere (u : T.ι → OnePoint ℂ → M)
    (v : s → OnePoint ℂ → M) (V : (a : s) → (S a).ι → OnePoint ℂ → M) :
    (replaceLeavesSphere (spliceSphere u (neckSphere e v (u j ∞))) V :
        (T.spliceNeckTrees j hroot hleaf S).ι → OnePoint ℂ → M) =
      replaceLeavesSphere (spliceSphere u fun _ _ ↦ u j ∞) V := by
  funext x
  induction x using replaceLeaves_induction with
  | inl i hi =>
    rw [replaceLeavesSphere_replaceLeavesInl, replaceLeavesSphere_replaceLeavesInl]
    induction i using splice_induction with
    | inl a => rw [spliceSphere_spliceInl, spliceSphere_spliceInl]
    | inr r =>
      rw [spliceSphere_spliceInr, spliceSphere_spliceInr]
      refine neckSphere_of_ne e v _ fun a h ↦ hi ⟨a, ?_⟩
      rw [neckLeaf_apply]
      congr 1
      exact Subtype.ext h
  | inr a k => rw [replaceLeavesSphere_replaceLeavesInr, replaceLeavesSphere_replaceLeavesInr]

/-- The sphere of a level of `T` in the new tree is its sphere `u i`. -/
theorem replaceLeavesSphere_spliceNeckTreesInl (u : T.ι → OnePoint ℂ → M)
    (V : (a : s) → (S a).ι → OnePoint ℂ → M) (i : T.ι) :
    replaceLeavesSphere (spliceSphere u fun _ _ ↦ u j ∞) V
      (T.spliceNeckTreesInl j hroot hleaf S i) = u i := by
  rw [replaceLeavesSphere_replaceLeavesInl, spliceSphere_spliceInl]

/-- The sphere of an inserted constant level in the new tree is the constant map at `u j ∞`. -/
theorem replaceLeavesSphere_spliceNeckTreesNeck (u : T.ι → OnePoint ℂ → M)
    (V : (a : s) → (S a).ι → OnePoint ℂ → M) (r : R.ι) (hr : r ∉ range e) :
    replaceLeavesSphere (spliceSphere u fun _ _ ↦ u j ∞) V
      (T.spliceNeckTreesNeck j hroot hleaf S r hr) = fun _ ↦ u j ∞ := by
  rw [replaceLeavesSphere_replaceLeavesInl, spliceSphere_spliceInr]

/-- **The spheres of the new tree are attached** when those of `T` and of every `S a` are, and
the sphere of the root of each `S a` takes at `∞` the value of the sphere of `j` at `∞`. -/
theorem isAttached_spliceNeckTrees {u : T.ι → OnePoint ℂ → M}
    {V : (a : s) → (S a).ι → OnePoint ℂ → M} (hu : T.IsAttached u)
    (hV : ∀ a, (S a).IsAttached (V a)) (hVroot : ∀ a, V a (S a).root ∞ = u j ∞) :
    (T.spliceNeckTrees j hroot hleaf S).IsAttached
      (replaceLeavesSphere (spliceSphere u fun _ _ ↦ u j ∞) V) :=
  isAttached_replaceLeavesSphere (isAttached_spliceSphere_const hu) hV fun a ↦ by
    rw [hVroot, neckLeaf_apply, spliceSphere_spliceInr]

/-- **Constant levels stay stable in the new tree**: when every level of `R` outside the range of
`e` has at least two children in `R`, and every level of `T` and of every `S a` with a constant
sphere has at least two children, so has every level of the new tree with a constant sphere. -/
theorem two_le_natCard_spliceNeckTrees_of_forall_eq
    (hR : ∀ r ∉ range e, 2 ≤ Nat.card {b // R.parent b = some r}) {u : T.ι → OnePoint ℂ → M}
    {V : (a : s) → (S a).ι → OnePoint ℂ → M}
    (hT : ∀ i, (∀ z z', u i z = u i z') → 2 ≤ Nat.card {b // T.parent b = some i})
    (hS : ∀ a k, (∀ z z', V a k z = V a k z') → 2 ≤ Nat.card {b // (S a).parent b = some k})
    (x : (T.spliceNeckTrees j hroot hleaf S).ι)
    (hx : ∀ z z', replaceLeavesSphere (spliceSphere u fun _ _ ↦ u j ∞) V x z =
      replaceLeavesSphere (spliceSphere u fun _ _ ↦ u j ∞) V x z') :
    2 ≤ Nat.card {b // (T.spliceNeckTrees j hroot hleaf S).parent b = some x} := by
  refine two_le_natCard_replaceLeaves_of_replaceLeavesSphere_eq (fun y hy hcst ↦ ?_) hS x hx
  induction y using splice_induction with
  | inl i =>
    rw [spliceSphere_spliceInl] at hcst
    exact (hT i hcst).trans (natCard_parent_eq_some_le_natCard_splice_inl
      (fun h ↦ hroot ⟨none, h⟩) i)
  | inr r =>
    refine (hR r.val fun ⟨a, ha⟩ ↦ ?_).trans (natCard_parent_eq_some_le_natCard_splice_inr r)
    cases a with
    | none => exact r.property ha.symm
    | some a => exact hy ⟨a, by rw [neckLeaf_apply]; congr 1; exact Subtype.ext ha⟩

/-- **The sum over the spheres of the new tree.** For a function `f` of the spheres that vanishes
on the constant map at `u j ∞`, such as the energy, the sum of `f` over the spheres of the new
tree is its sum over the spheres of `T` plus its sums over the spheres of the trees `S a`. It
holds for any `Fintype` instance on the levels of the new tree. -/
theorem sum_spliceNeckTrees {β : Type*} [AddCommMonoid β] (f : (OnePoint ℂ → M) → β)
    (u : T.ι → OnePoint ℂ → M) (V : (a : s) → (S a).ι → OnePoint ℂ → M)
    (hf : f (fun _ ↦ u j ∞) = 0) {_ : Fintype (T.spliceNeckTrees j hroot hleaf S).ι} :
    ∑ x : (T.spliceNeckTrees j hroot hleaf S).ι,
        f (replaceLeavesSphere (spliceSphere u fun _ _ ↦ u j ∞) V x) =
      ∑ i, f (u i) + ∑ a, ∑ k, f (V a k) := by
  classical
  have h := @sum_replaceLeavesSphere_add_sum _ _ _ (T.neckLeaf j hleaf)
    (T.neckLeaf_ne_root j hleaf hroot) (T.splice_parent_ne_some_neckLeaf j hleaf) _ _ S _ _ _ f
    (spliceSphere u fun _ _ ↦ u j ∞) V ‹_›
  simp only [neckLeaf_apply, spliceSphere_spliceInr, hf, Finset.sum_const_zero, add_zero] at h
  rw [h, sum_spliceSphere]
  simp [hf]

end Sphere

/-- **The trees of the components hung in one neck of a tree of spheres.** Let `T` be a rooted
tree of bubble levels and `j` a level of `T`. Let `p ν` (the centre of `j`) and `y a ν` (the
points of the components `a`, for `a` in a finite nonempty type `s`), read in the coordinates of
the level above `j`, be pairwise distinct for each `ν` and tend to `T.w j`.

Then along a subsequence `φ` there are a tree `R` of rescaled differences of these points, pinned
at `T.w j`, with its embedding `e` of `Option s` (`none` for the centre of `j`), and centres and
scales of its levels (`IsRescalingTree`), such that for trees `S a` with attached spheres `V a`
whose roots take at `∞` the value at `∞` of attached spheres `u` of `T` on `j`, the tree
`T.spliceNeckTrees j _ _ S`, which puts `R` into the neck above `j` and hangs `S a` at the leaf of
the component `a`, has the following properties for the spheres
`replaceLeavesSphere (spliceSphere u fun _ _ ↦ u j ∞) V` (those of `T` on the levels of `T`,
those of `S a` on the levels of `S a`, and the constant map at `u j ∞` on the other levels of
`R`):

* they are attached;
* every inserted constant level has at least two children;
* every level with a constant sphere has at least two children when this holds on `T` and on
  every `S a`;
* the sum over them of a function `f` of the spheres that vanishes on the constant map at
  `u j ∞` is the sum over the spheres of `T` plus the sums over the spheres of the `S a`.

That `T` and every `S a` are subtrees of the new tree, with their spheres, is the API of
`spliceNeckTrees` (`spliceNeckTrees_parent_spliceNeckTreesInl_of_ne` and the lemmas around it). -/
theorem exists_strictMono_isRescalingTree_spliceNeckTrees {s : Type} [Fintype s] [Nonempty s]
    (T : BubbleLevelTree w₀) (j : T.ι) {p : ℕ → ℝ × ℝ} {y : s → ℕ → ℝ × ℝ}
    (hinj : ∀ ν, Injective fun a : Option s ↦ a.elim (p ν) (y · ν))
    (hp : Tendsto p atTop (𝓝 (T.w j))) (hy : ∀ a, Tendsto (y a) atTop (𝓝 (T.w j))) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ (R : BubbleLevelTree (T.w j)) (e : Option s ↪ R.ι)
      (c : R.ι → ℕ → ℝ × ℝ) (ε : R.ι → ℕ → ℝ)
      (hR : R.IsRescalingTree (fun a ν ↦ a.elim (p ν) (y · ν)) (T.w j) φ e c ε),
      ∀ {w₁ : ℝ × ℝ} (S : s → BubbleLevelTree w₁) {M : Type*} {u : T.ι → OnePoint ℂ → M}
        {V : (a : s) → (S a).ι → OnePoint ℂ → M}, T.IsAttached u →
        (∀ a, (S a).IsAttached (V a)) → (∀ a, V a (S a).root ∞ = u j ∞) →
        (T.spliceNeckTrees j hR.root_notMem_range hR.parent_ne_some_apply S).IsAttached
            (replaceLeavesSphere (spliceSphere u fun _ _ ↦ u j ∞) V) ∧
          (∀ r hr, 2 ≤ Nat.card {x //
            (T.spliceNeckTrees j hR.root_notMem_range hR.parent_ne_some_apply S).parent x =
              some (T.spliceNeckTreesNeck j hR.root_notMem_range hR.parent_ne_some_apply S
                r hr)}) ∧
          ((∀ i, (∀ z z', u i z = u i z') → 2 ≤ Nat.card {b // T.parent b = some i}) →
            (∀ a k, (∀ z z', V a k z = V a k z') →
              2 ≤ Nat.card {b // (S a).parent b = some k}) →
            ∀ x, (∀ z z', replaceLeavesSphere (spliceSphere u fun _ _ ↦ u j ∞) V x z =
              replaceLeavesSphere (spliceSphere u fun _ _ ↦ u j ∞) V x z') →
            2 ≤ Nat.card {b //
              (T.spliceNeckTrees j hR.root_notMem_range hR.parent_ne_some_apply S).parent b =
                some x}) ∧
          ∀ {β : Type*} [AddCommMonoid β] (f : (OnePoint ℂ → M) → β), f (fun _ ↦ u j ∞) = 0 →
            ∑ x : (T.spliceNeckTrees j hR.root_notMem_range hR.parent_ne_some_apply S).ι,
                f (replaceLeavesSphere (spliceSphere u fun _ _ ↦ u j ∞) V x) =
              ∑ i, f (u i) + ∑ a, ∑ k, f (V a k) := by
  have hs : 1 < Fintype.card (Option s) := by
    rw [Fintype.card_option]
    exact Nat.lt_add_of_pos_left Fintype.card_pos
  obtain ⟨φ, hφ, R, e, c, ε, hR⟩ := exists_strictMono_bubbleLevelTree_of_tendsto hs hinj
    (fun a ↦ a.rec hp hy) (T.w j)
  refine ⟨φ, hφ, R, e, c, ε, hR, fun S _ u V hu hV hVroot ↦
    ⟨isAttached_spliceNeckTrees hu hV hVroot,
      two_le_natCard_spliceNeckTrees_neck (fun _ ↦ hR.two_le_natCard),
      fun hT hS ↦ two_le_natCard_spliceNeckTrees_of_forall_eq (fun _ ↦ hR.two_le_natCard) hT hS,
      fun f hf ↦ sum_spliceNeckTrees f u V hf⟩⟩

end SymplecticGeometry.Floer.BubbleLevelTree

end
