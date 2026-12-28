/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.BubbleTreeCurve
import SymplecticGeometry.Combinatorics.ParentForest

/-!
# The subtree of a rooted tree of bubble levels on a set of levels closed under parents

Given a rooted tree of bubble levels `T : BubbleLevelTree w₀` and a set `P` of its levels that
holds the root and the parent of each of its levels, the tree
`SymplecticGeometry.Floer.BubbleLevelTree.restrict` has the levels of `P`, with the parents and
bubbling points they have in `T`. Spheres attached on `T` stay attached on it. It is used to take
leaves out of a tree before other trees are grafted in their place.

## Main definitions

* `SymplecticGeometry.Floer.BubbleLevelTree.restrict`: the tree on such a set `P`.
* `SymplecticGeometry.Floer.BubbleLevelTree.restrictEquiv`: its levels are those of `P`.

## Main results

* `SymplecticGeometry.Floer.BubbleLevelTree.restrict_root`,
  `SymplecticGeometry.Floer.BubbleLevelTree.restrict_parent_eq_some_iff`,
  `SymplecticGeometry.Floer.BubbleLevelTree.restrict_w`: its root, parents and bubbling points
  are those of `T`.
* `SymplecticGeometry.Floer.BubbleLevelTree.IsAttached.restrict`: spheres attached on `T` stay
  attached on it.
-/

public noncomputable section

namespace SymplecticGeometry.Floer.BubbleLevelTree

variable {w₀ : ℝ × ℝ} (T : BubbleLevelTree w₀)

/-- The parent map of `T.restrict P hroot hP`: the parent in `T` of a level of `P`, which lies in
`P` by `hP`. -/
def restrictParent (P : Set T.ι) (hP : ∀ ⦃i j⦄, T.parent i = some j → i ∈ P → j ∈ P) (i : P) :
    Option P :=
  (T.parent i.val).pmap (fun j hj ↦ ⟨j, hj⟩) fun _ h ↦ hP h i.property

/-- A level of `P` has the parent `j` under `restrictParent` exactly when it has it in `T`. -/
@[simp]
theorem restrictParent_eq_some_iff {P : Set T.ι}
    {hP : ∀ ⦃i j⦄, T.parent i = some j → i ∈ P → j ∈ P} {i j : P} :
    T.restrictParent P hP i = some j ↔ T.parent i.val = some j.val := by
  rw [restrictParent, Option.pmap_eq_some_iff]
  constructor
  · rintro ⟨k, -, hik, rfl⟩
    exact hik
  · exact fun h ↦ ⟨j.val, hP h i.property, h, rfl⟩

/-- **The tree on a set `P` of levels** that holds the root and the parent of each of its levels:
its levels are those of `P`, with their parents and bubbling points in `T`.

It is a plain definition: its levels are matched with `P` by `restrictEquiv`, and its root,
parent map and bubbling points are computed by `restrict_root`, `restrict_parent_eq_some_iff` and
`restrict_w`. -/
def restrict (P : Set T.ι) (hroot : T.root ∈ P)
    (hP : ∀ ⦃i j⦄, T.parent i = some j → i ∈ P → j ∈ P) : BubbleLevelTree w₀ where
  ι := P
  fintype := Fintype.ofFinite _
  root := ⟨T.root, hroot⟩
  parent := T.restrictParent P hP
  parent_eq_none_iff i := by
    rw [restrictParent, Option.pmap_eq_none_iff, T.parent_eq_none_iff, Subtype.ext_iff]
  wellFounded_parent :=
    wellFounded_parent_of_parent_eq_some_imp Subtype.val
      (fun _ _ ↦ T.restrictParent_eq_some_iff.1) T.wellFounded_parent
  w i := T.w i.val
  w_root := T.w_root
  injOn_w j _ hi _ hi' e := Subtype.ext <|
    T.injOn_w j.val (T.restrictParent_eq_some_iff.1 hi) (T.restrictParent_eq_some_iff.1 hi') e

variable {T} {P : Set T.ι} {hroot : T.root ∈ P}
  {hP : ∀ ⦃i j⦄, T.parent i = some j → i ∈ P → j ∈ P}

/-- The levels of `T.restrict P hroot hP` are those of `P`. -/
def restrictEquiv : (T.restrict P hroot hP).ι ≃ P :=
  Equiv.refl _

/-- The root of the tree on `P` is the root of `T`. -/
@[simp]
theorem restrict_root : restrictEquiv (T.restrict P hroot hP).root = ⟨T.root, hroot⟩ :=
  (rfl)

/-- A level of the tree on `P` has the parent `j` exactly when it has it in `T`. -/
@[simp]
theorem restrict_parent_eq_some_iff {i j : (T.restrict P hroot hP).ι} :
    (T.restrict P hroot hP).parent i = some j ↔
      T.parent (restrictEquiv i).val = some (restrictEquiv j).val :=
  T.restrictParent_eq_some_iff (hP := hP)

/-- The levels of the tree on `P` keep their bubbling points. -/
@[simp]
theorem restrict_w (i : (T.restrict P hroot hP).ι) :
    (T.restrict P hroot hP).w i = T.w (restrictEquiv i).val :=
  (rfl)

/-- **Spheres stay attached on the tree on `P`**, which has the parents and bubbling points of
`T`. -/
theorem IsAttached.restrict {M : Type*} {u : T.ι → OnePoint ℂ → M} (hu : T.IsAttached u) :
    (T.restrict P hroot hP).IsAttached fun i ↦ u (restrictEquiv i).val :=
  isAttached_iff.2 fun _ _ h ↦ by
    rw [restrict_w]
    exact hu.apply_infty (restrict_parent_eq_some_iff.1 h)

end SymplecticGeometry.Floer.BubbleLevelTree

end
