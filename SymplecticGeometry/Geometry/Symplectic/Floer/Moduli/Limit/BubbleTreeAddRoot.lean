/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.BubbleTreeGraft
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.SphereSum

/-!
# A new root level above a tree of bubble levels

For a tree `T : BubbleLevelTree w`, pinned at the point `w` where it is to hang, and any point
`w₁`, the tree `SymplecticGeometry.Floer.BubbleLevelTree.addRoot T w₁` is pinned at `w₁`; its
root is a new level, and `T` is its only subtree, the root of `T` being found on the new root at
the point `w`. It is the graft (`SymplecticGeometry.Floer.BubbleLevelTree.graft`) of the single
tree `T` onto the tree `single w₁` with one level, at the point `w`, and it is reducible, so that
the lemmas of `BubbleTreeGraft.lean` apply to it as they stand.

Given spheres `u` on the levels of `T`, the spheres
`SymplecticGeometry.Floer.BubbleLevelTree.addRootSphere` of the new tree are the constant map
`u T.root ∞` on the new root and `u` on the levels of `T`. They are attached when the spheres `u`
are, and a sum over them of a function that vanishes on constant maps is the sum over the spheres
`u`, since the non-constant spheres of the new tree are those of `T`, with the same maps.

In the limit of a sequence of Floer trajectories, this places the components found in the neck
between the limit cylinder and the root of the tree of a bubbling point: under the new root, the
neck above the old root is the neck above a level with a parent.

## Main definitions

* `SymplecticGeometry.Floer.BubbleLevelTree.addRoot`: the tree with a new root above `T`.
* `SymplecticGeometry.Floer.BubbleLevelTree.addRootEmb`: the levels of `T` as levels of it.
* `SymplecticGeometry.Floer.BubbleLevelTree.addRootSphere`: its spheres, constant on the new root.

## Main results

* `SymplecticGeometry.Floer.BubbleLevelTree.addRoot_parent_addRootEmb`: a level of `T` keeps its
  parent, and the root of `T` has the new root as parent; every level keeps its bubbling point
  (`SymplecticGeometry.Floer.BubbleLevelTree.addRoot_w_addRootEmb`).
* `SymplecticGeometry.Floer.BubbleLevelTree.eq_root_or_exists_addRootEmb_eq`: every level is the
  new root or a level of `T`.
* `SymplecticGeometry.Floer.BubbleLevelTree.natCard_addRoot_parent_eq_some_root`: the new root has
  exactly one child; the other levels with constant spheres have at least two children when those
  of `T` have them
  (`SymplecticGeometry.Floer.BubbleLevelTree.two_le_natCard_addRoot_of_addRootSphere_eq`).
* `SymplecticGeometry.Floer.BubbleLevelTree.exists_eq_addRootEmb_of_parent_eq_some`: the children
  of a level of `T` are its children in `T`.
* `SymplecticGeometry.Floer.BubbleLevelTree.isFullSubtreeEmbedding_addRootEmb`: `T` with its
  spheres is a full subtree of the new tree.
* `SymplecticGeometry.Floer.BubbleLevelTree.isAttached_addRootSphere`,
  `SymplecticGeometry.Floer.BubbleLevelTree.hasSphereSum_addRootSphere`: the spheres are
  attached, and sums over them of functions vanishing on constant maps are those over the spheres
  of `T`.
* `SymplecticGeometry.Floer.BubbleLevelTree.hasSameSpheres_addRootSphere`: the non-constant
  spheres of the new tree are those of `T`, with the same maps.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  the proof of Theorem 5.3.1.
-/

public noncomputable section

open scoped OnePoint

namespace SymplecticGeometry.Floer.BubbleLevelTree

variable {w : ℝ × ℝ} (T : BubbleLevelTree w) (w₁ : ℝ × ℝ) {M : Type*}

/-- **A new root level above a tree.** The tree pinned at `w₁` whose root is a new level with the
tree `T` as its only subtree, the root of `T` being found on the new root at the point `w` at
which `T` is pinned: the graft of `T` onto the tree `single w₁` with one level, at `w`. It is
reducible, so that the lemmas on `graft` apply to it. -/
abbrev addRoot : BubbleLevelTree w₁ :=
  (single w₁).graft (fun _ : Unit ↦ ()) (fun _ ↦ w) (fun _ ↦ T) (fun _ _ _ _ ↦ rfl)
    (fun _ _ h ↦ nomatch h)

/-- **The levels of `T` as levels of `addRoot T w₁`**, through `graftInrEmbedding`. -/
def addRootEmb : T.ι ↪ (T.addRoot w₁).ι :=
  (single w₁).graftInrEmbedding (fun _ : Unit ↦ ()) (fun _ ↦ w) (fun _ ↦ T) (fun _ _ _ _ ↦ rfl)
    (fun _ _ h ↦ nomatch h) ()

theorem addRootEmb_def :
    T.addRootEmb w₁ = (single w₁).graftInrEmbedding (fun _ : Unit ↦ ()) (fun _ ↦ w) (fun _ ↦ T)
      (fun _ _ _ _ ↦ rfl) (fun _ _ h ↦ nomatch h) () :=
  (rfl)

theorem addRootEmb_apply (a : T.ι) :
    T.addRootEmb w₁ a = (single w₁).graftInr (fun _ : Unit ↦ ()) (fun _ ↦ w) (fun _ ↦ T)
      (fun _ _ _ _ ↦ rfl) (fun _ _ h ↦ nomatch h) () a := by
  rw [addRootEmb_def, graftInrEmbedding_apply]

/-- No level of `T` is the new root. -/
theorem addRootEmb_ne_root (a : T.ι) : T.addRootEmb w₁ a ≠ (T.addRoot w₁).root := by
  rw [addRootEmb_apply, graft_root]
  exact graftInr_ne_graftInl _ _ _ _ _ _ _ _ _

/-- No level of `T` is the new root, with the new root in the form to which `simp` rewrites
`(T.addRoot w₁).root` (`graft_root`). -/
@[simp]
theorem addRootEmb_ne_graftInl (a : T.ι) (i : (single w₁).ι) :
    T.addRootEmb w₁ a ≠ (single w₁).graftInl (fun _ : Unit ↦ ()) (fun _ ↦ w) (fun _ ↦ T)
      (fun _ _ _ _ ↦ rfl) (fun _ _ h ↦ nomatch h) i := by
  rw [addRootEmb_apply]
  exact graftInr_ne_graftInl _ _ _ _ _ _ _ _ _

/-- **The parents in `addRoot T w₁` of the levels of `T`**: a level of `T` with a parent keeps
it, and the root of `T` has the new root as parent. -/
@[simp]
theorem addRoot_parent_addRootEmb (a : T.ι) :
    (T.addRoot w₁).parent (T.addRootEmb w₁ a) =
      some ((T.parent a).elim (T.addRoot w₁).root (T.addRootEmb w₁)) := by
  rw [addRootEmb_apply, graft_parent_graftInr, graft_root]
  cases T.parent a <;> simp [addRootEmb_apply]

/-- The root of `T` has the new root as parent in `addRoot T w₁`. -/
theorem addRoot_parent_addRootEmb_root :
    (T.addRoot w₁).parent (T.addRootEmb w₁ T.root) = some (T.addRoot w₁).root := by
  rw [addRoot_parent_addRootEmb, parent_root, Option.elim_none]

/-- A level of `T` with a parent in `T` keeps it in `addRoot T w₁`. -/
theorem addRoot_parent_addRootEmb_of_parent_eq_some {a b : T.ι} (h : T.parent a = some b) :
    (T.addRoot w₁).parent (T.addRootEmb w₁ a) = some (T.addRootEmb w₁ b) := by
  rw [addRoot_parent_addRootEmb, h, Option.elim_some]

/-- **Every level of `T` keeps its bubbling point** in `addRoot T w₁`, its root included, since
`T` is pinned at the point `w` at which its root is found on the new root. -/
@[simp]
theorem addRoot_w_addRootEmb (a : T.ι) : (T.addRoot w₁).w (T.addRootEmb w₁ a) = T.w a := by
  rw [addRootEmb_apply, graft_w_graftInr]

/-- **Every level of `addRoot T w₁` is the new root or a level of `T`.** -/
theorem eq_root_or_exists_addRootEmb_eq (x : (T.addRoot w₁).ι) :
    x = (T.addRoot w₁).root ∨ ∃ a, T.addRootEmb w₁ a = x := by
  induction x using graft_induction with
  | inl a => exact .inl (graft_root _ _ _ _ _ _).symm
  | inr k j => exact .inr ⟨j, addRootEmb_apply T w₁ j⟩

/-- **The children of the new root** are the root of `T` alone. -/
theorem addRoot_parent_eq_some_root_iff {x : (T.addRoot w₁).ι} :
    (T.addRoot w₁).parent x = some (T.addRoot w₁).root ↔ x = T.addRootEmb w₁ T.root := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ T.addRoot_parent_addRootEmb_root w₁⟩
  rw [graft_root] at h
  rcases graft_parent_eq_some_graftInl_iff.1 h with ⟨i, -, hi⟩ | ⟨k, -, rfl⟩
  · exact absurd hi (by simp)
  · exact (addRootEmb_apply T w₁ T.root).symm

/-- **The new root has exactly one child**, the root of `T`. -/
theorem natCard_addRoot_parent_eq_some_root :
    Nat.card {r // (T.addRoot w₁).parent r = some (T.addRoot w₁).root} = 1 := by
  rw [Nat.card_eq_one_iff_unique]
  exact ⟨⟨fun r r' ↦ Subtype.ext <| ((T.addRoot_parent_eq_some_root_iff w₁).1 r.property).trans
    ((T.addRoot_parent_eq_some_root_iff w₁).1 r'.property).symm⟩,
    ⟨⟨_, T.addRoot_parent_addRootEmb_root w₁⟩⟩⟩

/-- **The children of a level of `T`** in `addRoot T w₁` are the images of its children in `T`;
this is the hypothesis on children of `IsLevelData.map`. -/
theorem exists_eq_addRootEmb_of_parent_eq_some {a : T.ι} {r : (T.addRoot w₁).ι}
    (h : (T.addRoot w₁).parent r = some (T.addRootEmb w₁ a)) :
    ∃ j, r = T.addRootEmb w₁ j ∧ T.parent j = some a := by
  rw [addRootEmb_apply] at h
  obtain ⟨j, rfl, hj⟩ := graft_parent_eq_some_graftInr_iff.1 h
  exact ⟨j, (addRootEmb_apply ..).symm, hj⟩

/-- **A level of `T` has the image of a level `b` of `T` as parent** in `addRoot T w₁` exactly
when it has `b` as parent in `T`. -/
theorem addRoot_parent_addRootEmb_eq_some_addRootEmb_iff {a b : T.ι} :
    (T.addRoot w₁).parent (T.addRootEmb w₁ a) = some (T.addRootEmb w₁ b) ↔
      T.parent a = some b := by
  refine ⟨fun h ↦ ?_, T.addRoot_parent_addRootEmb_of_parent_eq_some w₁⟩
  obtain ⟨j, hj, h'⟩ := T.exists_eq_addRootEmb_of_parent_eq_some w₁ h
  rwa [(T.addRootEmb w₁).injective hj]

section Sphere

/-- **The spheres of `addRoot T w₁`** given spheres `u` on the levels of `T`: the constant map
`u T.root ∞` on the new root and `u` on the levels of `T` (`graftSphere`). -/
def addRootSphere (u : T.ι → OnePoint ℂ → M) : (T.addRoot w₁).ι → OnePoint ℂ → M :=
  graftSphere (fun _ _ ↦ u T.root ∞) fun _ ↦ u

theorem addRootSphere_def (u : T.ι → OnePoint ℂ → M) :
    T.addRootSphere w₁ u = graftSphere (fun _ _ ↦ u T.root ∞) fun _ ↦ u :=
  (rfl)

/-- The sphere of the new root is the constant map `u T.root ∞`. -/
theorem addRootSphere_root (u : T.ι → OnePoint ℂ → M) :
    T.addRootSphere w₁ u (T.addRoot w₁).root = fun _ ↦ u T.root ∞ := by
  rw [addRootSphere_def, graft_root, graftSphere_graftInl]

/-- The sphere of the new root is the constant map `u T.root ∞`, with the new root in the form
to which `simp` rewrites `(T.addRoot w₁).root` (`graft_root`). -/
@[simp]
theorem addRootSphere_graftInl (u : T.ι → OnePoint ℂ → M) (i : (single w₁).ι) :
    T.addRootSphere w₁ u ((single w₁).graftInl (fun _ : Unit ↦ ()) (fun _ ↦ w) (fun _ ↦ T)
      (fun _ _ _ _ ↦ rfl) (fun _ _ h ↦ nomatch h) i) = fun _ ↦ u T.root ∞ := by
  rw [addRootSphere_def, graftSphere_graftInl]

/-- A level of `T` keeps its sphere in `addRoot T w₁`. -/
@[simp]
theorem addRootSphere_addRootEmb (u : T.ι → OnePoint ℂ → M) (a : T.ι) :
    T.addRootSphere w₁ u (T.addRootEmb w₁ a) = u a := by
  rw [addRootSphere_def, addRootEmb_apply, graftSphere_graftInr]

/-- **The spheres of `addRoot T w₁` are attached** when the spheres `u` of `T` are. -/
theorem isAttached_addRootSphere {u : T.ι → OnePoint ℂ → M} (hu : T.IsAttached u) :
    (T.addRoot w₁).IsAttached (T.addRootSphere w₁ u) := by
  rw [addRootSphere_def]
  exact isAttached_graftSphere (isAttached_const _ _) (fun _ ↦ hu) fun _ ↦ rfl

/-- **The non-constant spheres of `addRoot T w₁`** are those of `T`, with the same maps
(`HasSameSpheres`): the sphere of the new root is constant. -/
theorem hasSameSpheres_addRootSphere (u : T.ι → OnePoint ℂ → M) :
    HasSameSpheres (T.addRootSphere w₁ u) u := by
  have h : T.addRootSphere w₁ u ∘ T.addRootEmb w₁ = u := funext (addRootSphere_addRootEmb T w₁ u)
  nth_rw 2 [← h]
  refine (hasSameSpheres_comp_of_injective _ (T.addRootEmb w₁).injective fun x hx ↦ ?_).symm
  rcases T.eq_root_or_exists_addRootEmb_eq w₁ x with rfl | ⟨a, rfl⟩
  · exact (hx _ (T.addRootSphere_root w₁ u)).elim
  · exact ⟨a, rfl⟩

/-- **A sum over the spheres of `addRoot T w₁`** of a function that vanishes on constant maps is
its sum over the spheres `u` of `T`. It holds for any `Fintype` instance on the levels. -/
theorem hasSphereSum_addRootSphere (u : T.ι → OnePoint ℂ → M) {_ : Fintype (T.addRoot w₁).ι} :
    HasSphereSum (T.addRootSphere w₁ u) fun F ↦ ∑ a, F (u a) :=
  (T.hasSameSpheres_addRootSphere w₁ u).hasSphereSum

/-- **`T` with its spheres is a full subtree of `addRoot T w₁`** through `addRootEmb`: a level of
`T` with a parent keeps it, a level other than the root keeps its bubbling point, every level
keeps its sphere, and the children of the image of a level are the images of its children
(`isFullSubtreeEmbedding_graftInr`). -/
theorem isFullSubtreeEmbedding_addRootEmb (u : T.ι → OnePoint ℂ → M) :
    (T.addRoot w₁).IsFullSubtreeEmbedding (T.addRootSphere w₁ u) T u (T.addRootEmb w₁) := by
  rw [addRootSphere_def, addRootEmb_def]
  exact isFullSubtreeEmbedding_graftInr (T := single w₁) _ (fun _ ↦ u) ()

/-- **The new root keeps the levels of `T` stable**: if every level of `T` with a constant sphere
has at least two children, so has every level of `addRoot T w₁` other than its root with a
constant sphere. -/
theorem two_le_natCard_addRoot_of_addRootSphere_eq {u : T.ι → OnePoint ℂ → M}
    (hu : T.IsStable u) {x : (T.addRoot w₁).ι} (hx : x ≠ (T.addRoot w₁).root)
    (hc : ∀ z z', T.addRootSphere w₁ u x z = T.addRootSphere w₁ u x z') :
    2 ≤ Nat.card {c // (T.addRoot w₁).parent c = some x} :=
  two_le_natCard_graft_of_graftSphere_eq x (fun _ hi _ ↦ absurd (hi ▸ graft_root ..).symm hx)
    (fun _ ↦ hu) (addRootSphere_def T w₁ u ▸ hc)

end Sphere

end SymplecticGeometry.Floer.BubbleLevelTree

end
