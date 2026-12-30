/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.BubbleTreeGraft
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.BubbleTreeRestrict
import SymplecticGeometry.Combinatorics.ParentForest

/-!
# Replacing leaves of a rooted tree of bubble levels by trees

Given a rooted tree of bubble levels `T : BubbleLevelTree w₀`, a family `l : s ↪ T.ι` of leaves
of `T` other than its root, and for each `a : s` a tree `S a`, the tree
`SymplecticGeometry.Floer.BubbleLevelTree.replaceLeaves` has as levels those of `T` other than the
`l a`, and those of every `S a`. The root of `S a` takes the place of `l a`: its parent is the
parent of `l a` in `T`, and its bubbling point is `T.w (l a)`. Every other level keeps its parent
and its bubbling point.

It is built in two steps. First `SymplecticGeometry.Floer.BubbleLevelTree.restrict` keeps the
levels of a set that holds the root and the parent of each of its levels; the levels that are not
leaves `l a` form such a set. Then the trees `S a`, with their roots pinned at `T.w (l a)`
(`SymplecticGeometry.Floer.BubbleLevelTree.recenter`), are grafted onto the parents of the leaves
(`SymplecticGeometry.Floer.BubbleLevelTree.graft`).

In the merge of the limits of the components of a sequence of pseudoholomorphic curves (the proof
of Theorem 5.3.1 of McDuff and Salamon), a component may first appear as a leaf of a tree, with
only its limit sphere, and then be replaced by its whole tree, whose root carries that sphere. The
spheres of the result stay attached, their sum of energies is that of `T` and of the `S a`,
counted once for each replaced sphere, and the stability of the constant levels passes to the new
tree, since no level loses children.

## Main definitions

* `SymplecticGeometry.Floer.BubbleLevelTree.replaceLeaves`: the tree with the leaves `l a`
  replaced by the trees `S a`; its levels are `replaceLeavesInl i hi` for the levels `i` of `T`
  that are not leaves `l a`, and `replaceLeavesInr a j` for the levels `j` of `S a`.
* `SymplecticGeometry.Floer.BubbleLevelTree.replaceLeavesInlEmbedding`: `replaceLeavesInl`, as an
  embedding of the levels of `T` other than the leaves.
* `SymplecticGeometry.Floer.BubbleLevelTree.replaceLeavesInrEmbedding`: `replaceLeavesInr a`, as
  an embedding of the levels of `S a`.
* `SymplecticGeometry.Floer.BubbleLevelTree.replaceLeavesEquiv`: its levels are matched with the
  sum of the levels of `T` other than the `l a` and of the levels of all the `S a`.
* `SymplecticGeometry.Floer.BubbleLevelTree.replaceLeavesSphere`: the maps on the spheres of its
  levels given by maps `u` on those of `T` and `V a` on those of `S a`.

## Main results

* `SymplecticGeometry.Floer.BubbleLevelTree.replaceLeaves_parent_eq_some_replaceLeavesInl_iff`,
  `SymplecticGeometry.Floer.BubbleLevelTree.replaceLeaves_parent_eq_some_replaceLeavesInr_iff`:
  the children of the levels of the new tree.
* `SymplecticGeometry.Floer.BubbleLevelTree.replaceLeavesInr_injective`,
  `SymplecticGeometry.Floer.BubbleLevelTree.replaceLeaves_parent_eq_some_replaceLeavesInr_iff`,
  `SymplecticGeometry.Floer.BubbleLevelTree.replaceLeaves_w_replaceLeavesInr_of_parent_eq_some`:
  every `S a` is a subtree of the new tree, with the parents and bubbling points of its levels
  other than its root.
* `SymplecticGeometry.Floer.BubbleLevelTree.isFullSubtreeEmbedding_replaceLeavesInr`: every `S a`
  is a full subtree of the new tree, with its spheres.
* `SymplecticGeometry.Floer.BubbleLevelTree.isAttached_replaceLeavesSphere`: the spheres are
  attached when those of `T` and of every `S a` are, and the root sphere of `S a` takes at `∞`
  the value at `∞` of the sphere of `l a`.
* `SymplecticGeometry.Floer.BubbleLevelTree.replaceLeavesInr_ne_root`: no level of an `S a` is
  the root of the new tree.
* `SymplecticGeometry.Floer.BubbleLevelTree.replaceLeavesSphere_root`: the sphere of the root is
  that of the root of `T`.
* `SymplecticGeometry.Floer.BubbleLevelTree.sum_replaceLeavesSphere_add_sum`,
  `SymplecticGeometry.Floer.BubbleLevelTree.sum_replaceLeavesSphere_add_sum_root`: how a sum over
  the spheres, such as their energy, compares with the sums over `T` and over the `S a`.
* `SymplecticGeometry.Floer.BubbleLevelTree.hasSameSpheres_replaceLeavesSphere`,
  `SymplecticGeometry.Floer.BubbleLevelTree.hasSameSpheres_sumElim_replaceLeavesSphere`,
  `SymplecticGeometry.Floer.BubbleLevelTree.hasSameSpheres_sumElim_replaceLeavesSphere_root`:
  which non-constant sphere of the new tree is which non-constant sphere of `T` or of an `S a`;
  by `SymplecticGeometry.Floer.BubbleLevelTree.hasSameSpheres_replaceLeavesSphere_of_forall_const`,
  those of the trees `S a` alone when the levels of `T` other than the leaves carry constant
  spheres.
* `SymplecticGeometry.Floer.BubbleLevelTree.two_le_natCard_replaceLeaves_of_replaceLeavesSphere_eq`:
  a constant level `x` of the new tree has at least two children when this holds on every `S a`
  and at the level of `T` other than the leaves `l a` that is `x`, if there is one.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  the proof of Theorem 5.3.1.
-/

public noncomputable section

open Set
open scoped OnePoint

namespace SymplecticGeometry.Floer.BubbleLevelTree

variable {w₀ : ℝ × ℝ} (T : BubbleLevelTree w₀)

/-! ### Replacing leaves by trees -/

section replaceLeaves

variable {s : Type} (l : s ↪ T.ι)

/-- When no `l a` is a parent, a level that is a parent is not one of the `l a`. -/
theorem notMem_range_of_parent_eq_some (hleaf : ∀ a b, T.parent b ≠ some (l a)) {i j : T.ι}
    (h : T.parent i = some j) : j ∉ range l := by
  rintro ⟨a, rfl⟩
  exact hleaf a i h

/-- When no `l a` is the root, the root is not one of the `l a`. -/
theorem root_notMem_range (hl : ∀ a, l a ≠ T.root) : T.root ∉ range l := by
  rintro ⟨a, ha⟩
  exact hl a ha

variable (hl : ∀ a, l a ≠ T.root) (hleaf : ∀ a b, T.parent b ≠ some (l a))

/-- The tree `T` with the leaves `l a` taken out, onto which `replaceLeaves` grafts. -/
private abbrev eraseLeaves : BubbleLevelTree w₀ :=
  T.restrict (range l)ᶜ (T.root_notMem_range l hl)
    fun _ _ h _ ↦ T.notMem_range_of_parent_eq_some l hleaf h

/-- The parent of the leaf `l a`, as a level of the tree with the leaves taken out. -/
private def leafParent (a : s) : (eraseLeaves T l hl hleaf).ι :=
  restrictEquiv.symm ⟨(T.parent (l a)).get (T.isSome_parent (hl a)),
    T.notMem_range_of_parent_eq_some l hleaf (Option.some_get _).symm⟩

private theorem parent_eq_some_leafParent (a : s) :
    T.parent (l a) = some (restrictEquiv (leafParent T l hl hleaf a)).val := by
  rw [leafParent, Equiv.apply_symm_apply]
  exact (Option.some_get _).symm

private theorem leafParent_injOn (a a' : s)
    (h : leafParent T l hl hleaf a = leafParent T l hl hleaf a') (hw : T.w (l a) = T.w (l a')) :
    a = a' :=
  l.injective <| T.injOn_w _ (T.parent_eq_some_leafParent l hl hleaf a)
    ((T.parent_eq_some_leafParent l hl hleaf a').trans (by rw [h])) hw

private theorem w_ne_of_parent_eq_some_leafParent (a : s) (b : (eraseLeaves T l hl hleaf).ι)
    (h : (eraseLeaves T l hl hleaf).parent b = some (leafParent T l hl hleaf a)) :
    (eraseLeaves T l hl hleaf).w b ≠ T.w (l a) := fun e ↦
  (restrictEquiv b).property ⟨a, (T.injOn_w _ (restrict_parent_eq_some_iff.1 h)
    (T.parent_eq_some_leafParent l hl hleaf a) ((restrict_w b).symm.trans e)).symm⟩

variable [Fintype s] {w₁ : ℝ × ℝ} (S : s → BubbleLevelTree w₁)

/-- **The tree with the leaves `l a` replaced by the trees `S a`.** For leaves `l a` of `T` other
than its root (`hl`, `hleaf`), its levels are those of `T` other than the `l a`
(`replaceLeavesInl`) and those of the trees `S a` (`replaceLeavesInr`). The root of `S a` has
as parent the parent of `l a` in `T` and as bubbling point `T.w (l a)`; every other level keeps
its parent and bubbling point, in `T` or in `S a`. The root is that of `T`.

It is the tree on the levels other than the `l a` (`restrict`), onto which the trees `S a`, with
their roots pinned at `T.w (l a)` (`recenter`), are grafted (`graft`). -/
def replaceLeaves : BubbleLevelTree w₀ :=
  (eraseLeaves T l hl hleaf).graft (leafParent T l hl hleaf) (fun a ↦ T.w (l a))
    (fun a ↦ (S a).recenter (T.w (l a))) (leafParent_injOn T l hl hleaf)
    (w_ne_of_parent_eq_some_leafParent T l hl hleaf)

/-- A level of `T` other than the leaves `l a`, as a level of `T.replaceLeaves l hl hleaf S`. -/
def replaceLeavesInl (i : T.ι) (hi : i ∉ range l) : (T.replaceLeaves l hl hleaf S).ι :=
  graftInl _ _ _ _ _ _ (restrictEquiv.symm ⟨i, hi⟩)

/-- A level of the tree `S a`, as a level of `T.replaceLeaves l hl hleaf S`. -/
def replaceLeavesInr (a : s) (j : (S a).ι) : (T.replaceLeaves l hl hleaf S).ι :=
  graftInr _ _ _ _ _ _ a j

/-- **The levels of the tree with the leaves replaced** are the levels of `T` other than the
leaves `l a` and those of the trees `S a`. -/
def replaceLeavesEquiv :
    (T.replaceLeaves l hl hleaf S).ι ≃ {i // i ∉ range l} ⊕ Σ a, (S a).ι :=
  (graftEquiv ..).symm.trans (Equiv.sumCongr restrictEquiv (Equiv.refl _))

@[simp]
theorem replaceLeavesEquiv_replaceLeavesInl (i : T.ι) (hi : i ∉ range l) :
    T.replaceLeavesEquiv l hl hleaf S (T.replaceLeavesInl l hl hleaf S i hi) = .inl ⟨i, hi⟩ := by
  -- `replaceLeavesEquiv` and `replaceLeavesInl` are `graftEquiv` and `graftInl` of this file's
  -- grafted tree, whose `symm` and `inl` cancel by `graftEquiv_symm_graftInl`.
  exact (congrArg (Equiv.sumCongr restrictEquiv (Equiv.refl _))
    (graftEquiv_symm_graftInl (S := fun a ↦ (S a).recenter (T.w (l a))) ..)).trans
      (by rw [Equiv.sumCongr_apply, Sum.map_inl, Equiv.apply_symm_apply])

@[simp]
theorem replaceLeavesEquiv_replaceLeavesInr (a : s) (j : (S a).ι) :
    T.replaceLeavesEquiv l hl hleaf S (T.replaceLeavesInr l hl hleaf S a j) = .inr ⟨a, j⟩ := by
  -- As for `replaceLeavesEquiv_replaceLeavesInl`, by `graftEquiv_symm_graftInr`.
  exact (congrArg (Equiv.sumCongr restrictEquiv (Equiv.refl _))
    (graftEquiv_symm_graftInr (S := fun a ↦ (S a).recenter (T.w (l a))) ..)).trans
      (by rw [Equiv.sumCongr_apply, Sum.map_inr, Equiv.refl_apply])

@[simp]
theorem replaceLeavesEquiv_symm_inl (i : {i // i ∉ range l}) :
    (T.replaceLeavesEquiv l hl hleaf S).symm (.inl i) =
      T.replaceLeavesInl l hl hleaf S i.val i.property := by
  rw [Equiv.symm_apply_eq, replaceLeavesEquiv_replaceLeavesInl]

@[simp]
theorem replaceLeavesEquiv_symm_inr (x : Σ a, (S a).ι) :
    (T.replaceLeavesEquiv l hl hleaf S).symm (.inr x) =
      T.replaceLeavesInr l hl hleaf S x.1 x.2 := by
  rw [Equiv.symm_apply_eq, replaceLeavesEquiv_replaceLeavesInr]

/-- A level of the grafted tree that `replaceLeaves` is built as, coming from `T`. -/
private theorem graftInl_eq_replaceLeavesInl (i : (eraseLeaves T l hl hleaf).ι) :
    graftInl _ _ _ (fun a ↦ (S a).recenter (T.w (l a))) _ _ i =
      T.replaceLeavesInl l hl hleaf S (restrictEquiv i).val (restrictEquiv i).property := by
  rw [replaceLeavesInl, Subtype.coe_eta, Equiv.symm_apply_apply]

variable {T l hl hleaf S}

/-- **Induction on the levels of the tree with the leaves replaced**: a property holds on all of
them when it holds on the levels of `T` other than the leaves and on those of every `S a`. -/
@[elab_as_elim]
theorem replaceLeaves_induction {motive : (T.replaceLeaves l hl hleaf S).ι → Prop}
    (inl : ∀ i hi, motive (T.replaceLeavesInl l hl hleaf S i hi))
    (inr : ∀ a j, motive (T.replaceLeavesInr l hl hleaf S a j))
    (x : (T.replaceLeaves l hl hleaf S).ι) : motive x := by
  induction x using graft_induction with
  | inl i =>
    rw [graftInl_eq_replaceLeavesInl]
    exact inl _ _
  | inr a j => exact inr a j

variable (T l hl hleaf S)

/-- The levels of `T` other than the leaves embed in the new tree. -/
theorem replaceLeavesInl_injective :
    Function.Injective fun i : {i // i ∉ range l} ↦
      T.replaceLeavesInl l hl hleaf S i.val i.property :=
  fun i i₂ h ↦ by
    simpa using congrArg (T.replaceLeavesEquiv l hl hleaf S) h

/-- `replaceLeavesInl`, the levels of `T` other than the leaves in the new tree, as an
embedding. -/
def replaceLeavesInlEmbedding : {i // i ∉ range l} ↪ (T.replaceLeaves l hl hleaf S).ι :=
  ⟨_, T.replaceLeavesInl_injective l hl hleaf S⟩

theorem replaceLeavesInlEmbedding_def :
    T.replaceLeavesInlEmbedding l hl hleaf S = ⟨_, T.replaceLeavesInl_injective l hl hleaf S⟩ :=
  (rfl)

@[simp]
theorem replaceLeavesInlEmbedding_apply (i : {i // i ∉ range l}) :
    T.replaceLeavesInlEmbedding l hl hleaf S i = T.replaceLeavesInl l hl hleaf S i.val i.property :=
  (rfl)

@[simp]
theorem replaceLeavesInl_inj {i i' : T.ι} {hi : i ∉ range l} {hi' : i' ∉ range l} :
    T.replaceLeavesInl l hl hleaf S i hi = T.replaceLeavesInl l hl hleaf S i' hi' ↔ i = i' := by
  refine (graftInl_inj (S := fun a ↦ (S a).recenter (T.w (l a))) ..).trans ?_
  rw [Equiv.apply_eq_iff_eq, Subtype.mk.injEq]

/-- Two levels of the trees `S a` are equal in the new tree exactly when they are levels of the
same tree `S a` and equal there. -/
@[simp]
theorem replaceLeavesInr_inj {a a' : s} {j : (S a).ι} {j' : (S a').ι} :
    T.replaceLeavesInr l hl hleaf S a j = T.replaceLeavesInr l hl hleaf S a' j' ↔
      a = a' ∧ j ≍ j' :=
  graftInr_inj (S := fun a ↦ (S a).recenter (T.w (l a))) ..

/-- **Each tree `S a` embeds in the new tree.** -/
theorem replaceLeavesInr_injective (a : s) :
    Function.Injective (T.replaceLeavesInr l hl hleaf S a) :=
  graftInr_injective (S := fun a ↦ (S a).recenter (T.w (l a))) ..

/-- `replaceLeavesInr a`, the levels of the tree `S a` in the new tree, as an embedding. -/
def replaceLeavesInrEmbedding (a : s) : (S a).ι ↪ (T.replaceLeaves l hl hleaf S).ι :=
  ⟨_, T.replaceLeavesInr_injective l hl hleaf S a⟩

theorem replaceLeavesInrEmbedding_def (a : s) :
    T.replaceLeavesInrEmbedding l hl hleaf S a = ⟨_, T.replaceLeavesInr_injective l hl hleaf S a⟩ :=
  (rfl)

@[simp]
theorem replaceLeavesInrEmbedding_apply (a : s) (j : (S a).ι) :
    T.replaceLeavesInrEmbedding l hl hleaf S a j = T.replaceLeavesInr l hl hleaf S a j :=
  (rfl)

@[simp]
theorem replaceLeavesInl_ne_replaceLeavesInr (i : T.ι) (hi : i ∉ range l) (a : s)
    (j : (S a).ι) : T.replaceLeavesInl l hl hleaf S i hi ≠ T.replaceLeavesInr l hl hleaf S a j :=
  graftInl_ne_graftInr _ _ _ (fun a ↦ (S a).recenter (T.w (l a))) _ _ _ _ _

@[simp]
theorem replaceLeavesInr_ne_replaceLeavesInl (a : s) (j : (S a).ι) (i : T.ι)
    (hi : i ∉ range l) :
    T.replaceLeavesInr l hl hleaf S a j ≠ T.replaceLeavesInl l hl hleaf S i hi :=
  graftInr_ne_graftInl _ _ _ (fun a ↦ (S a).recenter (T.w (l a))) _ _ _ _ _

/-- The root of the new tree is the root of `T`. -/
@[simp]
theorem replaceLeaves_root :
    (T.replaceLeaves l hl hleaf S).root =
      T.replaceLeavesInl l hl hleaf S T.root (T.root_notMem_range l hl) := by
  refine (graft_root (S := fun a ↦ (S a).recenter (T.w (l a))) ..).trans
    ((graftInl_eq_replaceLeavesInl T l hl hleaf S _).trans ?_)
  exact (T.replaceLeavesInl_inj l hl hleaf S).2 (by rw [restrict_root])

/-- A level of a tree `S a` is not the root of the new tree. -/
theorem replaceLeavesInr_ne_root (a : s) (j : (S a).ι) :
    T.replaceLeavesInr l hl hleaf S a j ≠ (T.replaceLeaves l hl hleaf S).root := by
  rw [replaceLeaves_root]
  exact fun h ↦ replaceLeavesInl_ne_replaceLeavesInr _ _ _ _ _ _ _ _ _ h.symm

variable {T l hl hleaf S}

/-- A level of `T` other than the leaves keeps its parent in the new tree. -/
theorem replaceLeaves_parent_replaceLeavesInl_of_parent_eq_some {i j : T.ι} (hi : i ∉ range l)
    (h : T.parent i = some j) :
    (T.replaceLeaves l hl hleaf S).parent (T.replaceLeavesInl l hl hleaf S i hi) =
      some (T.replaceLeavesInl l hl hleaf S j (T.notMem_range_of_parent_eq_some l hleaf h)) := by
  refine (graft_parent_graftInl (S := fun a ↦ (S a).recenter (T.w (l a))) ..).trans ?_
  exact Option.map_eq_some_iff.2 ⟨_, restrict_parent_eq_some_iff.2 (by simpa using h), rfl⟩

/-- The root of `S a` has in the new tree the parent of `l a` in `T`. -/
theorem replaceLeaves_parent_replaceLeavesInr_root {a : s} {j : T.ι}
    (h : T.parent (l a) = some j) :
    (T.replaceLeaves l hl hleaf S).parent (T.replaceLeavesInr l hl hleaf S a (S a).root) =
      some (T.replaceLeavesInl l hl hleaf S j (T.notMem_range_of_parent_eq_some l hleaf h)) := by
  have hj : leafParent T l hl hleaf a =
      restrictEquiv.symm ⟨j, T.notMem_range_of_parent_eq_some l hleaf h⟩ := by
    refine restrictEquiv.injective (Subtype.ext ?_)
    rw [Equiv.apply_symm_apply]
    exact Option.some_injective _ ((T.parent_eq_some_leafParent l hl hleaf a).symm.trans h)
  refine (graft_parent_graftInr_root (S := fun a ↦ (S a).recenter (T.w (l a))) ..).trans ?_
  rw [hj]
  rfl

/-- **A level of `S a` with a parent in `S a` keeps it in the new tree.** -/
theorem replaceLeaves_parent_replaceLeavesInr_of_parent_eq_some {a : s} {j j' : (S a).ι}
    (h : (S a).parent j = some j') :
    (T.replaceLeaves l hl hleaf S).parent (T.replaceLeavesInr l hl hleaf S a j) =
      some (T.replaceLeavesInr l hl hleaf S a j') :=
  graft_parent_graftInr_of_parent_eq_some (S := fun a ↦ (S a).recenter (T.w (l a))) h

/-- **The children of a level of `T`** in the new tree are its children in `T` other than the
leaves `l a`, and the roots of the trees `S a` for the leaves `l a` among its children. -/
theorem replaceLeaves_parent_eq_some_replaceLeavesInl_iff {x : (T.replaceLeaves l hl hleaf S).ι}
    {j : T.ι} {hj : j ∉ range l} :
    (T.replaceLeaves l hl hleaf S).parent x = some (T.replaceLeavesInl l hl hleaf S j hj) ↔
      (∃ i hi, x = T.replaceLeavesInl l hl hleaf S i hi ∧ T.parent i = some j) ∨
        ∃ a, T.parent (l a) = some j ∧ x = T.replaceLeavesInr l hl hleaf S a (S a).root := by
  refine ⟨fun hx ↦ ?_, ?_⟩
  · rcases (graft_parent_eq_some_graftInl_iff
      (S := fun a ↦ (S a).recenter (T.w (l a)))).1 hx with ⟨i, rfl, hi⟩ | ⟨a, ha, rfl⟩
    · refine .inl ⟨(restrictEquiv i).val, (restrictEquiv i).property,
        graftInl_eq_replaceLeavesInl T l hl hleaf S i, ?_⟩
      simpa using restrict_parent_eq_some_iff.1 hi
    · refine .inr ⟨a, ?_, rfl⟩
      rw [T.parent_eq_some_leafParent l hl hleaf a, ha, Equiv.apply_symm_apply]
  · rintro (⟨i, hi, rfl, h⟩ | ⟨a, h, rfl⟩)
    · exact replaceLeaves_parent_replaceLeavesInl_of_parent_eq_some hi h
    · exact replaceLeaves_parent_replaceLeavesInr_root h

/-- **The children of a level of `S a`** in the new tree are its children in `S a`. -/
theorem replaceLeaves_parent_eq_some_replaceLeavesInr_iff {x : (T.replaceLeaves l hl hleaf S).ι}
    {a : s} {j : (S a).ι} :
    (T.replaceLeaves l hl hleaf S).parent x = some (T.replaceLeavesInr l hl hleaf S a j) ↔
      ∃ j', x = T.replaceLeavesInr l hl hleaf S a j' ∧ (S a).parent j' = some j :=
  graft_parent_eq_some_graftInr_iff (S := fun a ↦ (S a).recenter (T.w (l a)))

variable (T l hl hleaf S)

/-- A level of `T` other than the leaves keeps its bubbling point in the new tree. -/
@[simp]
theorem replaceLeaves_w_replaceLeavesInl (i : T.ι) (hi : i ∉ range l) :
    (T.replaceLeaves l hl hleaf S).w (T.replaceLeavesInl l hl hleaf S i hi) = T.w i := by
  refine (graft_w_graftInl (S := fun a ↦ (S a).recenter (T.w (l a))) ..).trans ?_
  rw [restrict_w, Equiv.apply_symm_apply]

/-- The root of `S a` has in the new tree the bubbling point `T.w (l a)` of `l a`. -/
@[simp]
theorem replaceLeaves_w_replaceLeavesInr_root (a : s) :
    (T.replaceLeaves l hl hleaf S).w (T.replaceLeavesInr l hl hleaf S a (S a).root) =
      T.w (l a) :=
  (graft_w_graftInr (S := fun a ↦ (S a).recenter (T.w (l a))) ..).trans
    ((S a).recenter (T.w (l a))).w_root

variable {T l hl hleaf S} in
/-- **A level of `S a` with a parent in `S a` keeps its bubbling point in the new tree.** -/
theorem replaceLeaves_w_replaceLeavesInr_of_parent_eq_some {a : s} {j j' : (S a).ι}
    (h : (S a).parent j = some j') :
    (T.replaceLeaves l hl hleaf S).w (T.replaceLeavesInr l hl hleaf S a j) = (S a).w j :=
  (graft_w_graftInr (S := fun a ↦ (S a).recenter (T.w (l a))) ..).trans
    ((S a).recenter_w_of_parent_eq_some _ h)

/-- **A level of `T` other than the leaves keeps its children**: it has in the new tree at least
as many children as in `T`, a leaf `l a` among them being replaced by the root of `S a`. -/
theorem natCard_parent_eq_some_le_natCard_replaceLeaves_parent_eq_some_inl (j : T.ι)
    (hj : j ∉ range l) :
    Nat.card {b // T.parent b = some j} ≤ Nat.card {x // (T.replaceLeaves l hl hleaf S).parent x =
      some (T.replaceLeavesInl l hl hleaf S j hj)} := by
  refine natCard_parent_eq_some_le_of_injective_of_ne (· ∈ range l)
    (fun b ↦ T.replaceLeavesInr l hl hleaf S b.property.choose (S b.property.choose).root)
    (fun b ↦ T.replaceLeavesInl l hl hleaf S b.val b.property) (fun b b' e ↦ ?_)
    (fun b b' e ↦ Subtype.ext ((T.replaceLeavesInl_inj l hl hleaf S).1 e)) (fun _ _ ↦ by simp)
    (fun b hb ↦ replaceLeaves_parent_eq_some_replaceLeavesInl_iff.2 <| .inr
      ⟨b.property.choose, by rw [b.property.choose_spec, hb], rfl⟩)
    fun b hb ↦ replaceLeaves_parent_replaceLeavesInl_of_parent_eq_some b.property hb
  rw [Subtype.ext_iff, ← b.property.choose_spec, ← b'.property.choose_spec,
    ((T.replaceLeavesInr_inj l hl hleaf S).1 e).1]

/-- **A level of `S a` keeps its children**: it has in the new tree at least as many children as
in `S a`. -/
theorem natCard_parent_eq_some_le_natCard_replaceLeaves_parent_eq_some_inr (a : s)
    (j : (S a).ι) :
    Nat.card {b // (S a).parent b = some j} ≤
      Nat.card {x // (T.replaceLeaves l hl hleaf S).parent x =
        some (T.replaceLeavesInr l hl hleaf S a j)} :=
  natCard_parent_eq_some_le_natCard_graft_inr (S := fun a ↦ (S a).recenter (T.w (l a))) ..

section Sphere

variable {T l hl hleaf S} {M : Type*}

/-- **The spheres of the levels of the tree with the leaves replaced**, given maps `u i` on the
spheres of the levels `i` of `T` and `V a j` on those of the levels `j` of each tree `S a`. The
maps `u (l a)` on the replaced leaves are not used. -/
def replaceLeavesSphere (u : T.ι → OnePoint ℂ → M) (V : (a : s) → (S a).ι → OnePoint ℂ → M) :
    (T.replaceLeaves l hl hleaf S).ι → OnePoint ℂ → M :=
  Sum.elim (fun i ↦ u i.val) (fun x ↦ V x.1 x.2) ∘ T.replaceLeavesEquiv l hl hleaf S

theorem replaceLeavesSphere_def (u : T.ι → OnePoint ℂ → M)
    (V : (a : s) → (S a).ι → OnePoint ℂ → M) :
    (replaceLeavesSphere u V : (T.replaceLeaves l hl hleaf S).ι → OnePoint ℂ → M) =
      Sum.elim (fun i ↦ u i.val) (fun x ↦ V x.1 x.2) ∘ T.replaceLeavesEquiv l hl hleaf S :=
  (rfl)

/-- The sphere of a level of `T` in the new tree is its sphere `u i`. -/
@[simp]
theorem replaceLeavesSphere_replaceLeavesInl (u : T.ι → OnePoint ℂ → M)
    (V : (a : s) → (S a).ι → OnePoint ℂ → M) (i : T.ι) (hi : i ∉ range l) :
    replaceLeavesSphere u V (T.replaceLeavesInl l hl hleaf S i hi) = u i := by
  simp [replaceLeavesSphere_def]

/-- The sphere of a level of `S a` in the new tree is its sphere `V a j`. -/
@[simp]
theorem replaceLeavesSphere_replaceLeavesInr (u : T.ι → OnePoint ℂ → M)
    (V : (a : s) → (S a).ι → OnePoint ℂ → M) (a : s) (j : (S a).ι) :
    replaceLeavesSphere u V (T.replaceLeavesInr l hl hleaf S a j) = V a j := by
  simp [replaceLeavesSphere_def]

/-- **A tree `S a` is a full subtree of the tree with the leaves replaced**: through
`replaceLeavesInr a`, the levels of `S a` keep their parents and their spheres `V a`, those other
than the root keep their bubbling points, and the children in the new tree of the image of a
level of `S a` are the images of its children there. The image of the root of `S a` takes the
place of `l a` (`replaceLeaves_parent_replaceLeavesInr_root`,
`replaceLeaves_w_replaceLeavesInr_root`). -/
theorem isFullSubtreeEmbedding_replaceLeavesInr (u : T.ι → OnePoint ℂ → M)
    (V : (a : s) → (S a).ι → OnePoint ℂ → M) (a : s) :
    (T.replaceLeaves l hl hleaf S).IsFullSubtreeEmbedding (replaceLeavesSphere u V) (S a) (V a)
      (T.replaceLeavesInrEmbedding l hl hleaf S a) where
  w_eq j hj := by
    obtain ⟨j', hj'⟩ := Option.isSome_iff_exists.1 ((S a).isSome_parent hj)
    exact replaceLeaves_w_replaceLeavesInr_of_parent_eq_some hj'
  exists_eq_of_parent_eq_some _ _ h := by
    obtain ⟨j', rfl, hj'⟩ := replaceLeaves_parent_eq_some_replaceLeavesInr_iff.1 h
    exact ⟨j', hj', rfl⟩
  parent_eq _ _ h := replaceLeaves_parent_replaceLeavesInr_of_parent_eq_some h
  sphere_eq := replaceLeavesSphere_replaceLeavesInr u V a

/-- **The spheres of the new tree do not depend on those of the replaced leaves**: maps `u` and
`u'` that agree on the levels of `T` outside the range of `l` give the same spheres. -/
theorem replaceLeavesSphere_congr {u u' : T.ι → OnePoint ℂ → M} (h : ∀ i ∉ range l, u i = u' i)
    (V : (a : s) → (S a).ι → OnePoint ℂ → M) :
    (replaceLeavesSphere u V : (T.replaceLeaves l hl hleaf S).ι → OnePoint ℂ → M) =
      replaceLeavesSphere u' V := by
  funext x
  induction x using replaceLeaves_induction with
  | inl i hi =>
    rw [replaceLeavesSphere_replaceLeavesInl, replaceLeavesSphere_replaceLeavesInl, h i hi]
  | inr a j => rw [replaceLeavesSphere_replaceLeavesInr, replaceLeavesSphere_replaceLeavesInr]

/-- The spheres of the new tree are those of the grafted tree that it is built as. -/
private theorem replaceLeavesSphere_eq_graftSphere (u : T.ι → OnePoint ℂ → M)
    (V : (a : s) → (S a).ι → OnePoint ℂ → M) :
    replaceLeavesSphere u V = graftSphere (T := eraseLeaves T l hl hleaf)
      (S := fun a ↦ (S a).recenter (T.w (l a))) (fun i ↦ u (restrictEquiv i).val) V := by
  funext x
  induction x using replaceLeaves_induction with
  | inl i hi =>
    rw [replaceLeavesSphere_replaceLeavesInl, replaceLeavesInl, graftSphere_graftInl,
      Equiv.apply_symm_apply]
  | inr a j => rw [replaceLeavesSphere_replaceLeavesInr, replaceLeavesInr, graftSphere_graftInr]

/-- **The sphere of the root of the new tree** is that of the root of `T`. -/
theorem replaceLeavesSphere_root (u : T.ι → OnePoint ℂ → M)
    (V : (a : s) → (S a).ι → OnePoint ℂ → M) :
    replaceLeavesSphere u V (T.replaceLeaves l hl hleaf S).root = u T.root := by
  rw [replaceLeaves_root, replaceLeavesSphere_replaceLeavesInl]

/-- **The spheres of the tree with the leaves replaced are attached** when those of `T` and of
every `S a` are, and the sphere of the root of each `S a` takes at `∞` the value at `∞` of the
sphere of the leaf `l a` that it replaces. -/
theorem isAttached_replaceLeavesSphere {u : T.ι → OnePoint ℂ → M}
    {V : (a : s) → (S a).ι → OnePoint ℂ → M} (hu : T.IsAttached u)
    (hV : ∀ a, (S a).IsAttached (V a)) (hroot : ∀ a, V a (S a).root ∞ = u (l a) ∞) :
    (T.replaceLeaves l hl hleaf S).IsAttached (replaceLeavesSphere u V) := by
  rw [replaceLeavesSphere_eq_graftSphere]
  exact isAttached_graftSphere (hu := hu.restrict)
    (hv := fun a ↦ (isAttached_recenter_iff ..).2 (hV a))
    (hroot := fun a ↦ (hroot a).trans
      (hu.apply_infty (T.parent_eq_some_leafParent l hl hleaf a)))

/-- **A sum over the spheres of the tree with the leaves replaced**, plus the terms of the
replaced leaves `l a`, is the sum over the spheres of `T` plus the sums over the spheres of the
trees `S a`. It holds for any `Fintype` instance on the levels of the new tree. -/
theorem sum_replaceLeavesSphere_add_sum {β : Type*} [AddCommMonoid β]
    (f : (OnePoint ℂ → M) → β) (u : T.ι → OnePoint ℂ → M)
    (V : (a : s) → (S a).ι → OnePoint ℂ → M) {_ : Fintype (T.replaceLeaves l hl hleaf S).ι} :
    ∑ x : (T.replaceLeaves l hl hleaf S).ι, f (replaceLeavesSphere u V x) + ∑ a, f (u (l a)) =
      ∑ i, f (u i) + ∑ a, ∑ j, f (V a j) := by
  classical
  have h : ∑ x : (T.replaceLeaves l hl hleaf S).ι, f (replaceLeavesSphere u V x) =
      ∑ i : (eraseLeaves T l hl hleaf).ι, f (u (restrictEquiv i).val) + ∑ a, ∑ j, f (V a j) := by
    rw [replaceLeavesSphere_eq_graftSphere]
    exact sum_graftSphere (S := fun a ↦ (S a).recenter (T.w (l a))) (f := f)
      (u := fun i ↦ u (restrictEquiv i).val) (v := V) ..
  have hc : ∑ i : (eraseLeaves T l hl hleaf).ι, f (u (restrictEquiv i).val) +
      ∑ a, f (u (l a)) = ∑ i, f (u i) := by
    rw [← Fintype.sum_subtype_add_sum_subtype (· ∉ range l) fun i ↦ f (u i)]
    congr 1
    · exact Fintype.sum_equiv restrictEquiv _ _ fun _ ↦ rfl
    · exact Fintype.sum_equiv ((Equiv.ofInjective l l.injective).trans
        (Equiv.subtypeEquivRight fun _ ↦ not_not.symm)) _ _ fun _ ↦ rfl
  rw [h, add_right_comm, hc]

/-- **The sum over the spheres of the tree with the leaves replaced**, when the term of each leaf
`l a` is that of the root of `S a`, as when both carry the same sphere: the sum over the new tree
plus the terms of the roots of the `S a` is the sum over `T` plus the sums over the `S a`. -/
theorem sum_replaceLeavesSphere_add_sum_root {β : Type*} [AddCommMonoid β]
    (f : (OnePoint ℂ → M) → β) (u : T.ι → OnePoint ℂ → M)
    (V : (a : s) → (S a).ι → OnePoint ℂ → M) (hf : ∀ a, f (u (l a)) = f (V a (S a).root))
    {_ : Fintype (T.replaceLeaves l hl hleaf S).ι} :
    ∑ x : (T.replaceLeaves l hl hleaf S).ι, f (replaceLeavesSphere u V x) +
        ∑ a, f (V a (S a).root) =
      ∑ i, f (u i) + ∑ a, ∑ j, f (V a j) := by
  simp_rw [← hf]
  exact sum_replaceLeavesSphere_add_sum f u V

/-- **The non-constant spheres of the tree with the leaves replaced** are those of the levels of
`T` other than the leaves `l a` together with those of the trees `S a`, with the same maps
(`HasSameSpheres`). -/
theorem hasSameSpheres_replaceLeavesSphere (u : T.ι → OnePoint ℂ → M)
    (V : (a : s) → (S a).ι → OnePoint ℂ → M) :
    HasSameSpheres (replaceLeavesSphere u V : (T.replaceLeaves l hl hleaf S).ι → OnePoint ℂ → M)
      (Sum.elim (fun i : {i // i ∉ range l} ↦ u i) (Sigma.uncurry V)) := by
  rw [replaceLeavesSphere_def]
  exact hasSameSpheres_comp_equiv _ _

/-- **The non-constant spheres of the tree with the leaves replaced, when the other levels of `T`
carry constant spheres,** are those of the trees `S a`, with the same maps (`HasSameSpheres`). -/
theorem hasSameSpheres_replaceLeavesSphere_of_forall_const {u : T.ι → OnePoint ℂ → M}
    (hu : ∀ i ∉ range l, ∃ m, u i = fun _ ↦ m) (V : (a : s) → (S a).ι → OnePoint ℂ → M) :
    HasSameSpheres (replaceLeavesSphere u V : (T.replaceLeaves l hl hleaf S).ι → OnePoint ℂ → M)
      (Sigma.uncurry V) :=
  (hasSameSpheres_replaceLeavesSphere u V).trans
    (hasSameSpheres_sumElim_of_forall_const_left (fun i : {i // i ∉ range l} ↦ hu i i.prop) _)

/-- **The non-constant spheres of the tree with the leaves replaced**, together with those of the
replaced leaves `l a`, are those of `T` together with those of the trees `S a`, with the same
maps (`HasSameSpheres`). -/
theorem hasSameSpheres_sumElim_replaceLeavesSphere (u : T.ι → OnePoint ℂ → M)
    (V : (a : s) → (S a).ι → OnePoint ℂ → M) :
    HasSameSpheres
      (Sum.elim (replaceLeavesSphere u V : (T.replaceLeaves l hl hleaf S).ι → OnePoint ℂ → M)
        fun a ↦ u (l a))
      (Sum.elim u (Sigma.uncurry V)) := by
  classical
  -- The levels of `T` other than the leaves, together with the leaves, are the levels of `T`.
  let g : {i // i ∉ range l} ⊕ s ≃ T.ι :=
    ((Equiv.refl _).sumCongr ((Equiv.ofInjective l l.injective).trans
      (Equiv.subtypeEquivRight fun _ ↦ not_not.symm))).trans (Equiv.sumCompl (· ∉ range l))
  refine ((hasSameSpheres_replaceLeavesSphere u V).sumElim .rfl).trans ?_
  convert hasSameSpheres_comp_equiv (Sum.elim u (Sigma.uncurry V))
    ((Equiv.sumAssoc _ _ _).trans (((Equiv.refl _).sumCongr (Equiv.sumComm _ _)).trans
      ((Equiv.sumAssoc _ _ _).symm.trans (g.sumCongr (Equiv.refl _))))) using 1
  funext x
  rcases x with (i | x) | a <;> simp [g]

/-- **The non-constant spheres of the tree with the leaves replaced**, when each leaf `l a`
carries the sphere of the root of `S a`: together with the spheres of the roots of the `S a`,
they are those of `T` together with those of the trees `S a`, with the same maps
(`HasSameSpheres`). -/
theorem hasSameSpheres_sumElim_replaceLeavesSphere_root (u : T.ι → OnePoint ℂ → M)
    (V : (a : s) → (S a).ι → OnePoint ℂ → M) (hu : ∀ a, u (l a) = V a (S a).root) :
    HasSameSpheres
      (Sum.elim (replaceLeavesSphere u V : (T.replaceLeaves l hl hleaf S).ι → OnePoint ℂ → M)
        fun a ↦ V a (S a).root)
      (Sum.elim u (Sigma.uncurry V)) := by
  simp_rw [← hu]
  exact hasSameSpheres_sumElim_replaceLeavesSphere u V

/-- **Replacing leaves keeps constant levels stable**: if every level of every `S a` with a
constant sphere has at least two children, so has a level `x` of the new tree with a constant
sphere, provided that this holds for the level of `T` other than the leaves `l a` that is `x`, if
there is one; no level loses children. -/
theorem two_le_natCard_replaceLeaves_of_replaceLeavesSphere_eq {u : T.ι → OnePoint ℂ → M}
    {V : (a : s) → (S a).ι → OnePoint ℂ → M} (x : (T.replaceLeaves l hl hleaf S).ι)
    (hT : ∀ i (hi : i ∉ range l), T.replaceLeavesInl l hl hleaf S i hi = x →
      (∀ z z', u i z = u i z') → 2 ≤ Nat.card {b // T.parent b = some i})
    (hS : ∀ a, (S a).IsStable (V a))
    (hx : ∀ z z', replaceLeavesSphere u V x z = replaceLeavesSphere u V x z') :
    2 ≤ Nat.card {b // (T.replaceLeaves l hl hleaf S).parent b = some x} := by
  induction x using replaceLeaves_induction with
  | inl i hi =>
    exact (hT i hi rfl (by simpa using hx)).trans
      (natCard_parent_eq_some_le_natCard_replaceLeaves_parent_eq_some_inl T l hl hleaf S i hi)
  | inr a j =>
    exact ((hS a).two_le_natCard j (by simpa using hx)).trans
      (natCard_parent_eq_some_le_natCard_replaceLeaves_parent_eq_some_inr T l hl hleaf S a j)

end Sphere

end replaceLeaves

end SymplecticGeometry.Floer.BubbleLevelTree

end
