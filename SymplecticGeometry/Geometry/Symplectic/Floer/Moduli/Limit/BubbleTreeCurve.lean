/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Tree.Basic
public import TauCeti.Combinatorics.DepthFirstForest.Basic
import SymplecticGeometry.AlgebraicGeometry.Curves.NodalGluing.Connected
import SymplecticGeometry.AlgebraicGeometry.Curves.NodalGluing.SerreGraph
import SymplecticGeometry.Combinatorics.ParentForest
import SymplecticGeometry.Geometry.Manifold.Instances.OnePoint.InvChart

/-!
# Rooted trees of bubble levels and their trees of spheres

A rooted tree of bubble levels, `SymplecticGeometry.Floer.BubbleLevelTree w₀`, is the
combinatorial data that a bubble tree in a limit of pseudoholomorphic curves leaves behind: a
finite type `ι` of levels, a level `root`, a parent map `parent : ι → Option ι` whose only level
without a parent is `root` and whose relation "`i` is a child of `j`" is well founded, and the
point `w i ∈ ℝ × ℝ` of its parent's plane at which each level `i` is found, distinct for distinct
children of one level. The root has no parent, so its value `w root` carries no information; it
is pinned to the parameter `w₀`, so that two trees with the same levels, root, parents and
bubbling points are equal. A family of levels of a bubble tree,
`TauCeti.SmoothTwoForm.BubbleTreeLevels`, extends it, with `w₀` the point of the first rescaling
at which its root is found; a bubbling limit of Floer trajectories,
`SymplecticGeometry.Floer.BubblingLimit`, has one with `w₀ = 0` at each point of attachment.

Such a tree defines a tree of spheres with one mark,
`SymplecticGeometry.Floer.BubbleLevelTree.treeCurve`. Its components are the levels, each a copy
of the Riemann sphere `OnePoint ℂ`, the plane of a level being read in `ℂ` through
`Complex.equivRealProdCLM`; its nodes are the levels other than the root, the node of `i` gluing
the point `∞` of the sphere of `i` to the point `w i` of the sphere of its parent; and its mark,
labelled `none`, is the point `∞` of the root's sphere. This is how the spheres of the levels of
a bubble tree hang together in a limit of pseudoholomorphic curves: each child level is attached
at its point at infinity to its bubbling point on its parent.

Its Serre graph is a tree: it is connected, since every level is joined to the root by the chain
of its ancestors (`SymplecticGeometry.isAncestor_of_forall_parent_eq_none_imp_eq`,
`TauCeti.IsAncestor.nonempty_path`), and it has one node fewer than components, so
`TauCeti.NodalGluing.isTree_serreGraph_of_natCard_add_one` applies.

## Main definitions

* `SymplecticGeometry.Floer.BubbleLevelTree`: a rooted tree of bubble levels.
* `SymplecticGeometry.Floer.BubbleLevelTree.IsAttached`: maps on the spheres of the levels in
  which each child's sphere takes at `∞` the value of its parent's sphere at its point `w`.
* `SymplecticGeometry.Floer.BubbleLevelTree.recenter`: the same tree with its root pinned to
  another point.
* `SymplecticGeometry.Floer.BubbleLevelTree.single`: the tree with a single level.
* `SymplecticGeometry.Floer.BubbleLevelTree.nodeData`: the nodes of its tree of spheres.
* `SymplecticGeometry.Floer.BubbleLevelTree.treeCurve`: its tree of spheres, with its mark at
  `∞` of the root's sphere.
* `SymplecticGeometry.Floer.BubbleLevelTree.lift`: the map on that tree of spheres given by maps
  on the spheres of the levels that are attached.

## Main results

* `SymplecticGeometry.Floer.BubbleLevelTree.isAncestor_root`: the root is an ancestor of every
  level.
* `SymplecticGeometry.Floer.BubbleLevelTree.exists_parent_eq_some_root_isAncestor`: every level
  other than the root lies below a child of the root.
* `SymplecticGeometry.Floer.BubbleLevelTree.apply_ne_root`,
  `SymplecticGeometry.Floer.BubbleLevelTree.apply_root_eq_of_apply_eq`: a tree mapped into `T`
  along the parents, with its root sent to a level that has a parent, avoids the root of `T`;
  two such trees whose roots go to distinct children of one level share no level.
* `SymplecticGeometry.Floer.BubbleLevelTree.apply_ne_apply_of_w_ne`: two such trees whose roots
  go to children of one level at distinct points share no level.
* `SymplecticGeometry.Floer.BubbleLevelTree.eq_of_apply_eq_of_w_eq`,
  `SymplecticGeometry.Floer.BubbleLevelTree.eq_of_apply_eq_of_w_eq_inv`,
  `SymplecticGeometry.Floer.BubbleLevelTree.apply_ne_apply_of_w_eq_inv`: two such trees whose
  roots go to children of one level at points `z` and `z'`, or `1 / z` and `1 / z'`, share a
  level only if `z = z'`; and they share none if the points are `z` with `|z| < r` and
  `1 / z'` with `z' ≠ 0` and `|z'| < r⁻¹`, since these points of the Riemann sphere differ
  (`OnePoint.coe_ne_invChart_symm_of_norm_le_of_norm_lt`).
* `SymplecticGeometry.Floer.BubbleLevelTree.injective_sumElim_sigma`,
  `SymplecticGeometry.Floer.BubbleLevelTree.root_notMem_range_sumElim_sigma`: so injective
  maps of families of such trees, at injective families of points of both kinds, together map
  the levels of all of them injectively into those of `T`, and none of them to its root.
* `SymplecticGeometry.Floer.BubbleLevelTree.nodeData_fst_eq_iff`,
  `SymplecticGeometry.Floer.BubbleLevelTree.nodeData_fstPt`,
  `SymplecticGeometry.Floer.BubbleLevelTree.nodeData_snd`,
  `SymplecticGeometry.Floer.BubbleLevelTree.nodeData_sndPt`: the node of a level `i` with
  parent `j` joins the point `w i` of the sphere of `j` to the point `∞` of the sphere of `i`.
* `SymplecticGeometry.Floer.BubbleLevelTree.notMem_flagPointSet_nodeData`: the point `∞` of the
  root's sphere is not a node point.
* `SymplecticGeometry.Floer.BubbleLevelTree.isAttached_recenter_iff`: maps on the spheres of
  the levels that are attached are so for the tree pinned at another point too.
* `SymplecticGeometry.Floer.BubbleLevelTree.isTree_serreGraph_nodeData`: the components and
  nodes form a tree.
* `SymplecticGeometry.Floer.BubbleLevelTree.specialPoints_treeCurve`: the special points of the
  sphere of a level are its point `∞` and the points `w` of its children.
* `SymplecticGeometry.Floer.BubbleLevelTree.lift_mk`,
  `SymplecticGeometry.Floer.BubbleLevelTree.continuous_lift`: that map reads as the given map on
  the sphere of each level, and is continuous when they are.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  Section 5.3 and Appendix D.
-/

public noncomputable section

open Set TauCeti NodalGluing
open scoped OnePoint
open Complex (equivRealProdCLM)

namespace SymplecticGeometry.Floer

/-- **A rooted tree of bubble levels**, with the bubbling point of the root pinned to `w₀`: a
finite type `ι` of levels with a level `root`, a parent map whose only level without a parent is
`root` and under which the relation "`i` is a child of `j`" is well founded, and the point
`w i ∈ ℝ × ℝ` of the plane of its parent at which each level `i` is found, distinct for distinct
children of one level. The root has no parent, and its value of `w` is `w₀`. -/
structure BubbleLevelTree (w₀ : ℝ × ℝ) where
  /-- The type of the levels. -/
  ι : Type
  [fintype : Fintype ι]
  /-- The level at the root of the tree. -/
  root : ι
  /-- The parent of a level: `none` for `root`, and otherwise the level at one of whose bubbling
  points it is found. -/
  parent : ι → Option ι
  /-- The level `root` is the only one without a parent. -/
  parent_eq_none_iff (i : ι) : parent i = none ↔ i = root
  /-- No level is its own ancestor: the relation "`i` is a child of `j`" is well founded. -/
  wellFounded_parent : WellFounded fun i j ↦ parent i = some j
  /-- The bubbling point of a level, on the plane of its parent. -/
  w : ι → ℝ × ℝ
  /-- The root has no parent; its value of `w` is pinned to `w₀`. -/
  w_root : w root = w₀
  /-- Distinct children of one level are found at distinct points. -/
  injOn_w (j : ι) : InjOn w {i | parent i = some j}

namespace BubbleLevelTree

attribute [instance] fintype

attribute [simp] w_root parent_eq_none_iff

variable {w₀ : ℝ × ℝ} (T : BubbleLevelTree w₀)

/-- Two rooted trees of bubble levels are equal when they have the same levels, root, parent map
and bubbling points. -/
@[ext]
theorem ext {T T' : BubbleLevelTree w₀} (hι : T.ι = T'.ι) (hroot : T.root ≍ T'.root)
    (hparent : T.parent ≍ T'.parent) (hw : T.w ≍ T'.w) : T = T' := by
  cases T with | @mk ι hfin root parent _ _ w _ _ => ?_
  cases T' with | @mk ι' hfin' root' parent' _ _ w' _ _ => ?_
  obtain rfl : ι = ι' := hι
  obtain rfl : root = root' := eq_of_heq hroot
  obtain rfl : parent = parent' := eq_of_heq hparent
  obtain rfl : w = w' := eq_of_heq hw
  obtain rfl : hfin = hfin' := Subsingleton.elim _ _
  rfl

/-- The level `root` has no parent. -/
@[simp]
theorem parent_root : T.parent T.root = none :=
  (T.parent_eq_none_iff _).2 rfl

/-- Every level other than `root` has a parent, in the form `Option.isSome` that `Option.get`
asks for. -/
theorem isSome_parent {i : T.ι} (h : i ≠ T.root) : (T.parent i).isSome :=
  Option.isSome_iff_ne_none.2 (mt (T.parent_eq_none_iff i).1 h)

/-- Every level other than `root` has a parent. -/
theorem exists_parent_eq_some {i : T.ι} (h : i ≠ T.root) : ∃ j, T.parent i = some j :=
  Option.isSome_iff_exists.1 (T.isSome_parent h)

/-- No level is its own parent. -/
@[simp]
theorem parent_ne_some_self (i : T.ι) : T.parent i ≠ some i :=
  fun h ↦ T.wellFounded_parent.irrefl.irrefl i h

/-- A level differs from its parent. -/
theorem ne_of_parent_eq_some {i j : T.ι} (h : T.parent i = some j) : j ≠ i := by
  rintro rfl
  exact T.parent_ne_some_self _ h

/-- The parent of a level is not a level without children. -/
theorem ne_of_forall_parent_ne_some {T : BubbleLevelTree w₀} {l : T.ι}
    (hleaf : ∀ r, T.parent r ≠ some l) {i j : T.ι} (h : T.parent i = some j) : j ≠ l := by
  rintro rfl
  exact hleaf i h

/-- The level `root` is an ancestor of every level: every level reaches the root in finitely many
steps from a level to its parent. -/
theorem isAncestor_root (i : T.ι) : IsAncestor T.parent T.root i :=
  isAncestor_of_forall_parent_eq_none_imp_eq T.wellFounded_parent
    (fun r ↦ (T.parent_eq_none_iff r).1) i

/-- A map `f` from the levels of a tree `S` to those of `T` that sends the parent of each level
to the parent of its image sends the root of `S` to an ancestor of every image. -/
theorem isAncestor_apply_root {w₁ : ℝ × ℝ} (S : BubbleLevelTree w₁) {f : S.ι → T.ι}
    (hf : ∀ j i, S.parent j = some i → T.parent (f j) = some (f i)) (i : S.ι) :
    IsAncestor T.parent (f S.root) (f i) :=
  (S.isAncestor_root i).map f fun _ _ h ↦ hf _ _ h

/-- **A subtree hanging from a level does not contain the root.** If a map `f` from the levels
of a tree `S` to those of `T` sends the parent of each level to the parent of its image, and the
root of `S` to a level with a parent, then no level of `S` goes to the root of `T`. -/
theorem apply_ne_root {w₁ : ℝ × ℝ} (S : BubbleLevelTree w₁) {f : S.ι → T.ι}
    (hf : ∀ j i, S.parent j = some i → T.parent (f j) = some (f i)) {j : T.ι}
    (hroot : T.parent (f S.root) = some j) (i : S.ι) : f i ≠ T.root := fun h ↦ by
  have h' := (T.isAncestor_apply_root S hf i).eq_of_parent_eq_none (h ▸ T.parent_root)
  rw [h', h, parent_root] at hroot
  exact Option.some_ne_none _ hroot.symm

/-- **Subtrees hanging from distinct siblings are disjoint.** Let `f` and `f'` be maps from the
levels of trees `S` and `S'` to those of `T`, each sending the parent of a level to the parent of
its image, and the roots of `S` and `S'` to children of one level of `T`. If a level of `S` and a
level of `S'` have the same image, then the roots of `S` and `S'` have the same image. -/
theorem apply_root_eq_of_apply_eq {w₁ w₂ : ℝ × ℝ} {S : BubbleLevelTree w₁}
    {S' : BubbleLevelTree w₂} {f : S.ι → T.ι} {f' : S'.ι → T.ι}
    (hf : ∀ j i, S.parent j = some i → T.parent (f j) = some (f i))
    (hf' : ∀ j i, S'.parent j = some i → T.parent (f' j) = some (f' i)) {j : T.ι}
    (hroot : T.parent (f S.root) = some j) (hroot' : T.parent (f' S'.root) = some j)
    {i : S.ι} {i' : S'.ι} (h : f i = f' i') : f S.root = f' S'.root :=
  eq_of_isAncestor_of_parent_eq_some T.wellFounded_parent hroot hroot'
    (T.isAncestor_apply_root S hf i) (h ▸ T.isAncestor_apply_root S' hf' i')

/-- **Subtrees hanging from children at distinct points are disjoint.** Let `f` and `f'` be maps
from the levels of trees `S` and `S'` to those of `T`, each sending the parent of a level to the
parent of its image, and the roots of `S` and `S'` to children of one level of `T` whose points
`T.w` differ. Then no level of `S` has the same image as a level of `S'`. -/
theorem apply_ne_apply_of_w_ne {w₁ w₂ : ℝ × ℝ} {S : BubbleLevelTree w₁}
    {S' : BubbleLevelTree w₂} {f : S.ι → T.ι} {f' : S'.ι → T.ι}
    (hf : ∀ j i, S.parent j = some i → T.parent (f j) = some (f i))
    (hf' : ∀ j i, S'.parent j = some i → T.parent (f' j) = some (f' i)) {j : T.ι}
    (hroot : T.parent (f S.root) = some j) (hroot' : T.parent (f' S'.root) = some j)
    (hw : T.w (f S.root) ≠ T.w (f' S'.root)) (i : S.ι) (i' : S'.ι) : f i ≠ f' i' := fun h ↦
  hw (congrArg T.w (T.apply_root_eq_of_apply_eq hf hf' hroot hroot' h))

section Disjoint

variable {w₁ w₂ : ℝ × ℝ} {S : BubbleLevelTree w₁}
  {S' : BubbleLevelTree w₂} {f : S.ι → T.ι} {f' : S'.ι → T.ι} {a : T.ι}

/-- **The trees at bubbling points of the affine chart are disjoint.** Let `f` and `f'` be maps
from the levels of trees `S` and `S'` to those of `T`, each sending the parent of a level to the
parent of its image, and the roots of `S` and `S'` to children of one level of `T`, found at the
points `z` and `z'`. If a level of `S` and a level of `S'` have the same image, then `z = z'`.
This is the case of the trees that `Trajectory.SphereBubbleTreeLimit.exists_bubbleLevelTree`
hangs at two bubbling points of `L.affine`. -/
theorem eq_of_apply_eq_of_w_eq (hf : ∀ j i, S.parent j = some i → T.parent (f j) = some (f i))
    (hf' : ∀ j i, S'.parent j = some i → T.parent (f' j) = some (f' i))
    (hroot : T.parent (f S.root) = some a) (hroot' : T.parent (f' S'.root) = some a)
    {z z' : ℝ × ℝ} (hw : T.w (f S.root) = z) (hw' : T.w (f' S'.root) = z') {i : S.ι}
    {i' : S'.ι} (h : f i = f' i') : z = z' := by
  by_contra hzz'
  exact T.apply_ne_apply_of_w_ne hf hf' hroot hroot' (by rwa [hw, hw']) i i' h

/-- **The trees at bubbling points of the chart at `∞` are disjoint.** Let `f` and `f'` be maps
from the levels of trees `S` and `S'` to those of `T`, each sending the parent of a level to the
parent of its image, and the roots of `S` and `S'` to children of one level of `T`, found at the
coordinates `1 / z` and `1 / z'` of points `z` and `z'` of the chart at `∞`. If a level of `S` and
a level of `S'` have the same image, then `z = z'`. This is the case of the trees that
`Trajectory.SphereBubbleTreeLimit.exists_bubbleLevelTree` hangs at two bubbling points of
`L.atInfty`. -/
theorem eq_of_apply_eq_of_w_eq_inv
    (hf : ∀ j i, S.parent j = some i → T.parent (f j) = some (f i))
    (hf' : ∀ j i, S'.parent j = some i → T.parent (f' j) = some (f' i))
    (hroot : T.parent (f S.root) = some a) (hroot' : T.parent (f' S'.root) = some a)
    {z z' : ℝ × ℝ} (hw : T.w (f S.root) = equivRealProdCLM (equivRealProdCLM.symm z)⁻¹)
    (hw' : T.w (f' S'.root) = equivRealProdCLM (equivRealProdCLM.symm z')⁻¹) {i : S.ι}
    {i' : S'.ι} (h : f i = f' i') : z = z' := by
  by_contra hzz'
  refine T.apply_ne_apply_of_w_ne hf hf' hroot hroot' ?_ i i' h
  rwa [hw, hw', Ne, equivRealProdCLM.injective.eq_iff, inv_inj,
    equivRealProdCLM.symm.injective.eq_iff]

/-- **The trees at bubbling points of the two charts are disjoint.** Let `f` and `f'` be maps
from the levels of trees `S` and `S'` to those of `T`, each sending the parent of a level to the
parent of its image, and the roots of `S` and `S'` to children of one level of `T`, found at a
point `z` with `|z| < r` and at the coordinate `1 / z'` of a point `z' ≠ 0` with `|z'| < r⁻¹`.
Then no level of `S` has the same image as a level of `S'`. This is the case of the trees that
`Trajectory.SphereBubbleTreeLimit.exists_bubbleLevelTree` hangs at a bubbling point of `L.affine`
and at one of `L.atInfty`. -/
theorem apply_ne_apply_of_w_eq_inv
    (hf : ∀ j i, S.parent j = some i → T.parent (f j) = some (f i))
    (hf' : ∀ j i, S'.parent j = some i → T.parent (f' j) = some (f' i))
    (hroot : T.parent (f S.root) = some a) (hroot' : T.parent (f' S'.root) = some a)
    {z z' : ℝ × ℝ} {r : ℝ} (hz : ‖equivRealProdCLM.symm z‖ < r)
    (hz' : ‖equivRealProdCLM.symm z'‖ < r⁻¹) (hz0 : equivRealProdCLM.symm z' ≠ 0)
    (hw : T.w (f S.root) = z)
    (hw' : T.w (f' S'.root) = equivRealProdCLM (equivRealProdCLM.symm z')⁻¹)
    (i : S.ι) (i' : S'.ι) : f i ≠ f' i' := by
  refine T.apply_ne_apply_of_w_ne hf hf' hroot hroot' (fun h ↦
    OnePoint.coe_ne_invChart_symm_of_norm_le_of_norm_lt hz.le hz' ?_) i i'
  rw [OnePoint.invChart_symm_of_ne_zero hz0, OnePoint.coe_eq_coe, ← hw, h, hw',
    ContinuousLinearEquiv.symm_apply_apply]

section Levels

open Function

variable {A B : Type*} {wA : A → ℝ × ℝ} {wB : B → ℝ × ℝ}
  {SA : (z : A) → BubbleLevelTree (wA z)}
  {SB : (z : B) → BubbleLevelTree (wB z)} {fA : ∀ z, (SA z).ι → T.ι} {fB : ∀ z, (SB z).ι → T.ι}

/-- **The trees at the bubbling points of both charts map injectively into `T`.** Let `fA z` and
`fB z` be injective maps from the levels of trees `SA z` and `SB z` to those of `T`, each sending
the parent of a level to the parent of its image, and the roots to children of one level of `T`:
the root of `SA z` at the point `zA z`, with `|zA z| < r` and `zA` injective, and the root of
`SB z` at the coordinate `1 / zB z` of a point `zB z ≠ 0`, with `|zB z| < r⁻¹` and `zB`
injective. Then the map from the levels of all these trees to those of `T` is injective. -/
theorem injective_sumElim_sigma (hfA : ∀ z, Injective (fA z)) (hfB : ∀ z, Injective (fB z))
    (hpA : ∀ z j i, (SA z).parent j = some i → T.parent (fA z j) = some (fA z i))
    (hpB : ∀ z j i, (SB z).parent j = some i → T.parent (fB z j) = some (fB z i))
    (hrA : ∀ z, T.parent (fA z (SA z).root) = some a)
    (hrB : ∀ z, T.parent (fB z (SB z).root) = some a) {zA : A → ℝ × ℝ} {zB : B → ℝ × ℝ}
    (hzA : Injective zA) (hzB : Injective zB) {r : ℝ}
    (hzAr : ∀ z, ‖equivRealProdCLM.symm (zA z)‖ < r)
    (hzBr : ∀ z, ‖equivRealProdCLM.symm (zB z)‖ < r⁻¹)
    (hzB0 : ∀ z, equivRealProdCLM.symm (zB z) ≠ 0)
    (hwA : ∀ z, T.w (fA z (SA z).root) = zA z)
    (hwB : ∀ z, T.w (fB z (SB z).root) = equivRealProdCLM (equivRealProdCLM.symm (zB z))⁻¹) :
    Injective (Sum.elim (fun x : Σ z, (SA z).ι ↦ fA x.1 x.2)
      fun x : Σ z, (SB z).ι ↦ fB x.1 x.2) := by
  refine Injective.sumElim ?_ ?_ fun x x' h ↦ ?_
  · rintro ⟨z, i⟩ ⟨z', i'⟩ h
    obtain rfl := hzA (T.eq_of_apply_eq_of_w_eq (hpA z) (hpA z') (hrA z) (hrA z') (hwA z)
      (hwA z') h)
    exact congrArg (Sigma.mk z) (hfA z h)
  · rintro ⟨z, i⟩ ⟨z', i'⟩ h
    obtain rfl := hzB (T.eq_of_apply_eq_of_w_eq_inv (hpB z) (hpB z') (hrB z) (hrB z') (hwB z)
      (hwB z') h)
    exact congrArg (Sigma.mk z) (hfB z h)
  · exact T.apply_ne_apply_of_w_eq_inv (hpA x.1) (hpB x'.1) (hrA x.1) (hrB x'.1) (hzAr x.1)
      (hzBr x'.1) (hzB0 x'.1) (hwA x.1) (hwB x'.1) x.2 x'.2 h

/-- **The trees hanging from a level of `T` avoid its root.** If maps `fA z` and `fB z` from the
levels of trees `SA z` and `SB z` to those of `T` send the parent of each level to the parent of
its image, and the roots to levels with a parent, then the root of `T` is the image of no level
of these trees. -/
theorem root_notMem_range_sumElim_sigma
    (hpA : ∀ z j i, (SA z).parent j = some i → T.parent (fA z j) = some (fA z i))
    (hpB : ∀ z j i, (SB z).parent j = some i → T.parent (fB z j) = some (fB z i))
    (hrA : ∀ z, T.parent (fA z (SA z).root) = some a)
    (hrB : ∀ z, T.parent (fB z (SB z).root) = some a) :
    T.root ∉ range (Sum.elim (fun x : Σ z, (SA z).ι ↦ fA x.1 x.2)
      fun x : Σ z, (SB z).ι ↦ fB x.1 x.2) := by
  rintro ⟨x | x, hx⟩
  exacts [T.apply_ne_root (SA x.1) (hpA x.1) (hrA x.1) x.2 hx,
    T.apply_ne_root (SB x.1) (hpB x.1) (hrB x.1) x.2 hx]

end Levels

end Disjoint

/-- **A tree whose root has no children has no other level.** -/
theorem eq_root_of_forall_parent_ne_some_root (h : ∀ r, T.parent r ≠ some T.root) (i : T.ι) :
    i = T.root := by
  rcases isAncestor_iff_eq_or_exists_parent_eq_some.1 (T.isAncestor_root i) with
    hi | ⟨c, hc, -⟩
  exacts [hi.symm, (h c hc).elim]

/-- **Every level other than the root lies below a child of the root.** -/
theorem exists_parent_eq_some_root_isAncestor {i : T.ι} (hi : i ≠ T.root) :
    ∃ c, T.parent c = some T.root ∧ IsAncestor T.parent c i := by
  rcases isAncestor_iff_eq_or_exists_parent_eq_some.1 (T.isAncestor_root i) with
    h | ⟨c, hc, hci⟩
  exacts [absurd h.symm hi, ⟨c, hc, hci⟩]

/-- When a tree has at least two levels without children, given by an embedding `l` of a
nontrivial type, none of them is the root. -/
theorem root_notMem_range_of_forall_parent_ne_some {α : Type*} [Nontrivial α] (l : α ↪ T.ι)
    (hleaf : ∀ a b, T.parent b ≠ some (l a)) : T.root ∉ range l := by
  rintro ⟨a, ha⟩
  obtain ⟨b, c, hbc⟩ := exists_pair_ne α
  have h := T.eq_root_of_forall_parent_ne_some_root (ha ▸ hleaf a)
  exact hbc (l.injective ((h (l b)).trans (h (l c)).symm))

/-- **The nodes of the tree of spheres of a rooted tree of levels.** The components are the
levels, each a copy of `OnePoint ℂ`, and there is one node for each level `i` other than the
root: it glues the point `w i`, read in `ℂ` through `Complex.equivRealProdCLM`, of the sphere of
the parent of `i` (its first point) to the point `∞` of the sphere of `i` (its second point).
The flag points are distinct since distinct children of a level have distinct points `w`. -/
def nodeData : FlagPairData T.ι {i // i ≠ T.root} (fun _ ↦ OnePoint ℂ) where
  fst f := (T.parent f.val).get (T.isSome_parent f.property)
  snd f := f.val
  fstPt f := (equivRealProdCLM.symm (T.w f.val) : ℂ)
  sndPt _ := ∞
  flagPointOf_injective' := by
    rintro ⟨f, _ | _⟩ ⟨g, _ | _⟩ h <;>
      simp only [flagPointOf_false, flagPointOf_true, Sigma.mk.injEq, heq_eq_eq] at h
    · obtain ⟨hfg, hwfg⟩ := h
      have hf := (Option.some_get (T.isSome_parent f.property)).symm
      have hg := (Option.some_get (T.isSome_parent g.property)).symm
      rw [← hfg] at hg
      rw [Subtype.ext
        (T.injOn_w _ hf hg (equivRealProdCLM.symm.injective (OnePoint.coe_injective hwfg)))]
    · exact absurd h.2 (OnePoint.coe_ne_infty _)
    · exact absurd h.2.symm (OnePoint.coe_ne_infty _)
    · rw [Subtype.ext h.1]

variable {T}

/-- The first component of the node of a level is `j` exactly when `j` is the parent of that
level. -/
theorem nodeData_fst_eq_iff {f : {i // i ≠ T.root}} {j : T.ι} :
    T.nodeData.fst f = j ↔ T.parent f.val = some j := by
  rw [← Option.some_inj]
  exact Eq.congr_left (Option.some_get _)

/-- The second component of the node of a level is that level. -/
@[simp]
theorem nodeData_snd (f : {i // i ≠ T.root}) : T.nodeData.snd f = f.val :=
  (rfl)

/-- The node of a level `i` sits at the point `w i` of the sphere of its parent. -/
@[simp]
theorem nodeData_fstPt (f : {i // i ≠ T.root}) :
    T.nodeData.fstPt f = (equivRealProdCLM.symm (T.w f.val) : ℂ) :=
  (rfl)

/-- The node of a level sits at the point `∞` of the sphere of that level. -/
@[simp]
theorem nodeData_sndPt (f : {i // i ≠ T.root}) : T.nodeData.sndPt f = ∞ :=
  (rfl)

variable (T)

/-- **The point `∞` of the root's sphere is not a node point.** -/
theorem notMem_flagPointSet_nodeData :
    (⟨T.root, ∞⟩ : Σ _ : T.ι, OnePoint ℂ) ∉ flagPointSet T.nodeData := by
  rw [mem_flagPointSet]
  rintro ⟨f, h | h⟩
  · rw [fstPoint_def, Sigma.mk.injEq, nodeData_fstPt, heq_eq_eq] at h
    exact OnePoint.coe_ne_infty _ h.2.symm
  · rw [sndPoint_def, Sigma.mk.injEq, nodeData_snd] at h
    exact f.property h.1.symm

/-- **The components and nodes of the tree of spheres of a rooted tree of levels form a tree.**
Every level is joined to the root by the chain of its ancestors, so the Serre graph is
connected, and there is one node fewer than levels. -/
theorem isTree_serreGraph_nodeData : (serreGraph T.nodeData).IsTree := by
  -- Every level is reached from the root along the darts from a parent to a child.
  have hpath (i : T.ι) : Nonempty ((serreGraph T.nodeData).Path T.root i) := by
    refine (T.isAncestor_root i).nonempty_path fun a b hab ↦ ?_
    have hb : b ≠ T.root := fun h ↦ by simp [h] at hab
    refine ⟨⟨(⟨b, hb⟩, false), ?_, ?_⟩⟩
    · rw [serreGraph_src_false]
      exact nodeData_fst_eq_iff.2 hab
    · rw [serreGraph_tgt_false]
      exact nodeData_snd _
  have hconn : (serreGraph T.nodeData).Connected :=
    (serreGraph T.nodeData).connected_iff.2
      ⟨⟨T.root⟩, (serreGraph T.nodeData).preconnected_of_forall_nonempty_path T.root hpath⟩
  have := connectedSpace_gluedCurve_of_connected hconn
  classical
  refine isTree_serreGraph_of_natCard_add_one ?_
  have hcard : Fintype.card {i // i ≠ T.root} = Fintype.card T.ι - 1 := by simp
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, hcard]
  have : 0 < Fintype.card T.ι := Fintype.card_pos_iff.2 ⟨T.root⟩
  omega

section IsAttached

variable {M : Type*}

/-- **Maps on the spheres of the levels that are attached at the nodes**: a family of maps
`u a : OnePoint ℂ → M`, one on the sphere of each level `a`, in which the sphere of each level
`a` with parent `b` takes at `∞` the value of the sphere of `b` at the point `w a`, read in `ℂ`
through `Complex.equivRealProdCLM`. These are the families that define a map on the tree of
spheres (`lift`). -/
def IsAttached (u : T.ι → OnePoint ℂ → M) : Prop :=
  ∀ ⦃a b : T.ι⦄, T.parent a = some b → u a ∞ = u b (equivRealProdCLM.symm (T.w a) : ℂ)

variable {T}

theorem isAttached_iff {u : T.ι → OnePoint ℂ → M} :
    T.IsAttached u ↔
      ∀ ⦃a b : T.ι⦄, T.parent a = some b → u a ∞ = u b (equivRealProdCLM.symm (T.w a) : ℂ) :=
  Iff.rfl

/-- In an attached family of maps, the sphere of a level `a` with parent `b` takes at `∞` the
value of the sphere of `b` at the point `w a`. -/
theorem IsAttached.apply_infty {u : T.ι → OnePoint ℂ → M} (hu : T.IsAttached u) {a b : T.ι}
    (h : T.parent a = some b) : u a ∞ = u b (equivRealProdCLM.symm (T.w a) : ℂ) :=
  isAttached_iff.1 hu h

variable (T)

/-- Constant maps, all with the same value, are attached. -/
theorem isAttached_const (m : M) : T.IsAttached fun _ _ ↦ m :=
  isAttached_iff.2 fun _ _ _ ↦ rfl

end IsAttached

section recenter

open Classical in
/-- **A rooted tree of bubble levels with its root pinned to another point** `w₁`: the same
levels, root, parent map and bubbling points of the levels other than the root, with the value of
`w` at the root changed from `w₀` to `w₁`. The root has no parent, so only the pinned value
changes. A family of levels `TauCeti.SmoothTwoForm.BubbleTreeLevels`, whose tree is pinned at the
point of the first rescaling at which its root is found, gives in this way a tree pinned at `0`,
as a bubbling limit `SymplecticGeometry.Floer.BubblingLimit` holds at each point of attachment.

It is reducible, so that the levels of `T.recenter w₁` are seen to be those of `T`, and maps on
the levels of `T`, such as spheres, serve as maps on those of `T.recenter w₁`. -/
abbrev recenter (w₁ : ℝ × ℝ) : BubbleLevelTree w₁ where
  ι := T.ι
  root := T.root
  parent := T.parent
  parent_eq_none_iff := T.parent_eq_none_iff
  wellFounded_parent := T.wellFounded_parent
  w := Function.update T.w T.root w₁
  w_root := Function.update_self _ _ _
  injOn_w j := (T.injOn_w j).congr fun i hi ↦
    (Function.update_of_ne (fun h ↦ by simp [h] at hi) _ _).symm

variable (w₁ : ℝ × ℝ)

@[simp]
theorem recenter_root : (T.recenter w₁).root = T.root :=
  rfl

@[simp]
theorem recenter_parent : (T.recenter w₁).parent = T.parent :=
  rfl

open Classical in
theorem recenter_w : (T.recenter w₁).w = Function.update T.w T.root w₁ :=
  rfl

/-- The bubbling point of a level other than the root does not change under `recenter`. -/
theorem recenter_w_of_ne {i : T.ι} (hi : i ≠ T.root) : (T.recenter w₁).w i = T.w i :=
  by classical exact Function.update_of_ne hi _ _

/-- The bubbling point of a level with a parent does not change under `recenter`. -/
theorem recenter_w_of_parent_eq_some {i j : T.ι} (h : T.parent i = some j) :
    (T.recenter w₁).w i = T.w i :=
  T.recenter_w_of_ne w₁ fun hi ↦ by simp [hi] at h

open Classical in
/-- Pinning the root of a tree to the point at which it is pinned gives the same tree. -/
@[simp]
theorem recenter_self : T.recenter w₀ = T :=
  BubbleLevelTree.ext rfl .rfl .rfl <| heq_of_eq <|
    Function.update_eq_self_iff.2 T.w_root.symm

open Classical in
/-- Pinning the root twice is pinning it to the second point. -/
@[simp]
theorem recenter_recenter (w₂ : ℝ × ℝ) : (T.recenter w₁).recenter w₂ = T.recenter w₂ :=
  BubbleLevelTree.ext rfl .rfl .rfl <| heq_of_eq <| Function.update_idem (f := T.w) _ _

/-- **Pinning the root does not change how spheres are attached**: maps on the spheres of the
levels are attached (`IsAttached`) for `T.recenter w₁` exactly when they are for `T`, since the
root, the only level whose point `w` changes, has no parent. -/
@[simp]
theorem isAttached_recenter_iff {M : Type*} {u : T.ι → OnePoint ℂ → M} :
    (T.recenter w₁).IsAttached u ↔ T.IsAttached u := by
  rw [isAttached_iff, isAttached_iff, recenter_parent]
  refine forall₂_congr fun a b ↦ forall_congr' fun h ↦ ?_
  rw [T.recenter_w_of_parent_eq_some w₁ h]

end recenter

section single

/-- **The tree of bubble levels with a single level**, its root, pinned at `w₀`. It is reducible,
so that its levels are seen to be `Unit`. -/
abbrev single (w₀ : ℝ × ℝ) : BubbleLevelTree w₀ where
  ι := Unit
  root := ()
  parent _ := none
  parent_eq_none_iff _ := iff_of_true rfl rfl
  wellFounded_parent := ⟨fun _ ↦ ⟨_, fun _ h ↦ by simp at h⟩⟩
  w _ := w₀
  w_root := rfl
  injOn_w _ _ h := by simp at h

/-- The levels of `single w₀` are `Unit`. -/
@[simp]
theorem single_ι : (single w₀).ι = Unit :=
  rfl

/-- The root of `single w₀` is its only level. -/
@[simp]
theorem single_root : (single w₀).root = () :=
  rfl

/-- The only level of `single w₀` has no parent. -/
@[simp]
theorem single_parent (i : (single w₀).ι) : (single w₀).parent i = none :=
  rfl

end single

section lift

variable {M : Type*}

/-- **A map on the tree of spheres of a rooted tree of levels**, given one map `u a` on the
sphere of each level `a`, attached at the nodes (`IsAttached`): the map `u a` on the component
of `a` (`lift_mk`). It descends from the disjoint union of the spheres through
`TauCeti.NodalGluing.GluedCurve.lift`, since the maps agree at the two points of every node. -/
def lift (u : T.ι → OnePoint ℂ → M) (hu : T.IsAttached u) : GluedCurve T.nodeData → M :=
  GluedCurve.lift _ (fun y ↦ u y.1 y.2) fun f ↦ by
    simp only [fstPoint_def, sndPoint_def, nodeData_fstPt, nodeData_snd, nodeData_sndPt]
    exact (hu.apply_infty (nodeData_fst_eq_iff.1 rfl)).symm

theorem lift_def (u : T.ι → OnePoint ℂ → M) (hu : T.IsAttached u) :
    T.lift u hu =
      GluedCurve.lift _ (fun y ↦ u y.1 y.2) fun f ↦ by
        simp only [fstPoint_def, sndPoint_def, nodeData_fstPt, nodeData_snd, nodeData_sndPt]
        exact (hu.apply_infty (nodeData_fst_eq_iff.1 rfl)).symm :=
  (rfl)

/-- **The map on a tree of spheres reads as `u a` on the sphere of the level `a`.** -/
@[simp]
theorem lift_mk (u : T.ι → OnePoint ℂ → M) (hu : T.IsAttached u) (a : T.ι) (z : OnePoint ℂ) :
    T.lift u hu (Quotient.mk _ ⟨a, z⟩) = u a z :=
  GluedCurve.lift_mk _ _ _ _

/-- **The map on a tree of spheres is continuous** when every `u a` is. -/
theorem continuous_lift [TopologicalSpace M] {u : T.ι → OnePoint ℂ → M} (hu : T.IsAttached u)
    (hc : ∀ a, Continuous (u a)) : Continuous (T.lift u hu) :=
  GluedCurve.continuous_lift _ _ _ (continuous_sigma hc)

end lift

/-- **The tree of spheres of a rooted tree of levels**: the tree of spheres with one sphere for
each level, in which the sphere of each level `i` other than the root is glued by its point `∞`
to the point `w i` of the sphere of its parent (`nodeData`), with one mark, labelled `none`, at
the point `∞` of the root's sphere.

It is reducible, as `StableCurve.TreeCurve.clutch` is, so that its components are seen to be the
levels `ι` and its nodes the levels other than the root. -/
abbrev treeCurve : StableCurve.TreeCurve (Option Empty) :=
  letI := Classical.decEq T.ι
  { V := T.ι
    Flag := {i // i ≠ T.root}
    data := T.nodeData
    marking :=
      { point := fun _ ↦ ⟨T.root, ∞⟩
        point_injective := fun a b _ ↦ Subsingleton.elim a b
        point_notMem_flagPointSet := fun _ ↦ T.notMem_flagPointSet_nodeData }
    isTree := T.isTree_serreGraph_nodeData }

/-- The mark of the tree of spheres of a rooted tree of levels is the point `∞` of the root's
sphere. -/
theorem marking_point_treeCurve (l : Option Empty) :
    T.treeCurve.marking.point l = ⟨T.root, ∞⟩ :=
  (rfl)

/-- **The special points of the sphere of a level `a`** in the tree of spheres of a rooted tree of
levels are its point `∞`, which is the point of the node to its parent or, at the root, the mark,
and the points `w b` of the children `b` of `a`, the points of their nodes. -/
theorem specialPoints_treeCurve (a : T.ι) :
    T.treeCurve.marking.specialPoints a =
      insert ∞ ((fun b ↦ ((equivRealProdCLM.symm (T.w b) : ℂ) : OnePoint ℂ)) ''
        {b | T.parent b = some a}) := by
  ext z
  rw [Marking.mem_specialPoints_iff, mem_flagPointSet]
  simp only [mem_insert_iff, mem_image, mem_ofPred_eq]
  constructor
  · rintro (⟨f, h | h⟩ | ⟨-, h⟩)
    · rw [fstPoint_def, Sigma.mk.injEq, nodeData_fstPt, heq_eq_eq] at h
      exact .inr ⟨f.val, nodeData_fst_eq_iff.1 h.1.symm, h.2.symm⟩
    · rw [sndPoint_def, Sigma.mk.injEq, nodeData_sndPt, heq_eq_eq] at h
      exact .inl h.2
    · rw [Sigma.mk.injEq, heq_eq_eq] at h
      exact .inl h.2.symm
  · rintro (rfl | ⟨b, hb, rfl⟩)
    · by_cases ha : a = T.root
      · exact .inr ⟨none, by rw [ha]⟩
      · refine .inl ⟨⟨a, ha⟩, .inr ?_⟩
        rw [sndPoint_def, nodeData_snd, nodeData_sndPt]
    · have hb' : b ≠ T.root := fun h ↦ by simp [h] at hb
      refine .inl ⟨⟨b, hb'⟩, .inl ?_⟩
      rw [fstPoint_def, nodeData_fstPt, nodeData_fst_eq_iff.2 hb]

end BubbleLevelTree

end SymplecticGeometry.Floer

end
