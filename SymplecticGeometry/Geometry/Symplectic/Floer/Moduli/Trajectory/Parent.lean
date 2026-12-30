/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicGeometry.Curves.NodalGluing.SerreGraph
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Trajectory.Basic
public import TauCeti.Combinatorics.DepthFirstForest.Basic
public import TauCeti.Combinatorics.Graph.Serre.Degree
public import TauCeti.Geometry.Manifold.Instances.OnePoint.Basic
import SymplecticGeometry.Combinatorics.Graph.Serre.Between
import SymplecticGeometry.Combinatorics.ParentForest
import SymplecticGeometry.Geometry.Manifold.Instances.OnePoint.AffineChart

/-!
# The parent of a sphere component of a trajectory domain

Let `D` be the domain of a Floer trajectory and `v` a component of `D` that is not a cylinder.
The path in the dual tree from `v` to the cylinder `D.attachedCylinder v` to which `v` is attached
starts with a unique branch out of `v`, `D.parentDart v`. Its target is the parent of `v`: the
neighbour of `v` towards its cylinder. When the parent is itself a cylinder, it is the cylinder to
which `v` is attached, and `v` is a root of the forest of sphere components; otherwise it is a
sphere component, attached to the same cylinder as `v` and at the same point. This gives a parent
map `D.parent` on the components that are not cylinders, with values in `Option`, `none` marking
the roots, in the form of `TauCeti.IsAncestor`.

The distance in the dual tree to the attached cylinder drops by one from a component to its
parent, so the relation "is a child of" is well founded, and following the parent map from any
sphere component reaches `none` within as many steps as there are sphere components
(`SymplecticGeometry.iterate_bind_parent_eq_none`).

## Main definitions

* `SymplecticGeometry.Floer.TrajectoryDomain.parentDart`: the branch of the dual tree out of a
  component that is not a cylinder towards the cylinder to which it is attached.
* `SymplecticGeometry.Floer.TrajectoryDomain.parent`: the parent of a component that is not a
  cylinder among such components, or `none` when its neighbour towards its cylinder is that
  cylinder.
* `SymplecticGeometry.Floer.TrajectoryDomain.parentFlagEquiv`: the bijection from the components
  that are not cylinders to the nodes of the punctured domain, sending a component to the node of
  its branch towards its attached cylinder.

## Main results

* `SymplecticGeometry.Floer.TrajectoryDomain.parent_eq_some_iff_exists`: the parent of `v` is the
  sphere component joined to `v` by a node and lying between `v` and its attached cylinder.
* `SymplecticGeometry.Floer.TrajectoryDomain.parent_eq_none_iff_exists`: a component has no parent
  exactly when it is joined by a node to its attached cylinder; then its attachment point is the
  flag point of that node on the cylinder
  (`SymplecticGeometry.Floer.TrajectoryDomain.attachmentPoint_of_parent_eq_none`).
* `SymplecticGeometry.Floer.TrajectoryDomain.attachedCylinder_of_parent_eq_some`,
  `SymplecticGeometry.Floer.TrajectoryDomain.attachedIndex_of_parent_eq_some` and
  `SymplecticGeometry.Floer.TrajectoryDomain.attachmentPoint_of_parent_eq_some`: a component and
  its parent are attached to the same cylinder, at the same point; so are a component and each
  component below it
  (`SymplecticGeometry.Floer.TrajectoryDomain.attachedIndex_of_isAncestor`,
  `SymplecticGeometry.Floer.TrajectoryDomain.attachmentPoint_of_isAncestor`).
* `SymplecticGeometry.Floer.TrajectoryDomain.dist_of_parent_eq_some`: the parent is one step
  closer to the attached cylinder.
* `SymplecticGeometry.Floer.TrajectoryDomain.wellFounded_parent` and
  `SymplecticGeometry.Floer.TrajectoryDomain.iterate_bind_parent_eq_none`: the parent map has no
  cycles, and following it reaches `none` within `Nat.card` of the sphere components steps.
* `SymplecticGeometry.Floer.TrajectoryDomain.flagPoint_parentDart` and
  `SymplecticGeometry.Floer.TrajectoryDomain.flagPoint_rev_parentDart_of_parent_eq_some`: the two
  points of the node between a component and its parent are the flag points of each toward the
  other.
* `SymplecticGeometry.Floer.TrajectoryDomain.injective_of_apply_eq_flagPointToward`: points
  that a map sends to the attachment points of distinct children of one component are distinct;
  so are their readings in the affine and the inverted charts of the Riemann sphere, where these
  are defined
  (`SymplecticGeometry.Floer.TrajectoryDomain.injOn_affineChart_of_apply_eq_flagPointToward`,
  `SymplecticGeometry.Floer.TrajectoryDomain.injOn_invChart_of_apply_eq_flagPointToward`).
* `SymplecticGeometry.Floer.TrajectoryDomain.eq_parentDart_or_exists_parentDart_eq_rev`: a
  branch out of a component that is not a cylinder is its branch towards its attached cylinder, or
  the reverse of another component's branch towards its attached cylinder.
* `SymplecticGeometry.Floer.TrajectoryDomain.eq_parentDart_of_forall_parent_ne` and
  `SymplecticGeometry.Floer.TrajectoryDomain.degree_le_one_of_forall_parent_ne`: a component that
  is no component's parent has only the branch towards its attached cylinder, so its degree in the
  dual tree is at most one.
* `SymplecticGeometry.Floer.TrajectoryDomain.mem_marking_specialPoints_iff`: the special points of
  a component that is not a cylinder are its points at the nodes toward its parent and toward its
  children.
* `SymplecticGeometry.Floer.TrajectoryDomain.exists_parentDart_eq_of_mem_punctured` and
  `SymplecticGeometry.Floer.TrajectoryDomain.parentDart_ne_rev_parentDart`: each node of the
  punctured domain is, on exactly one of its two sides, the branch of a component towards its
  attached cylinder, since the dual graph is a tree; so `parentFlagEquiv` is a bijection.
  Hence no child is attached at the point of its parent toward the parent's own attached cylinder
  (`SymplecticGeometry.Floer.TrajectoryDomain.flagPoint_parentDart_ne_flagPointToward`). So the
  points of distinct children, read in the inverted chart through a map that sends `∞` to that
  point, are pairwise distinct and distinct from `0`
  (`SymplecticGeometry.Floer.TrajectoryDomain.injective_optionElim_invChart`).

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], §10, for the domains of Floer trajectories.
* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  Appendix D, for trees of spheres.
-/

public noncomputable section

open Set TauCeti NodalGluing SymplecticGeometry.StableCurve
open scoped OnePoint

namespace SymplecticGeometry.Floer

namespace TrajectoryDomain

variable (D : TrajectoryDomain)

/-! ### The branch towards the attached cylinder -/

/-- **The branch towards the attached cylinder.** For a component `v` that is not a cylinder, the
branch of the dual tree out of `v` that starts the path from `v` to the cylinder to which `v` is
attached, `StableCurve.TreeCurve.dartToward` (`src_parentDart`, `flagPoint_parentDart`). -/
def parentDart (v : {v // v ∉ range D.cylinders}) : (serreGraph D.data).E :=
  D.dartToward (D.ne_attachedCylinder v.property)

/-- The definition of the branch towards the attached cylinder. -/
theorem parentDart_def (v : {v // v ∉ range D.cylinders}) :
    D.parentDart v = D.dartToward (D.ne_attachedCylinder v.property) :=
  (rfl)

variable {D}

/-- The branch towards the attached cylinder leaves `v`. -/
theorem src_parentDart (v : {v // v ∉ range D.cylinders}) :
    (serreGraph D.data).src (D.parentDart v) = v.val := by
  rw [parentDart_def, TreeCurve.src_dartToward]

/-- The flag point of the branch towards the attached cylinder is the flag point on `v` toward
that cylinder. -/
theorem flagPoint_parentDart (v : {v // v ∉ range D.cylinders}) :
    (flagPoint D.data (D.parentDart v)).2 = D.flagPointToward v (D.attachedCylinder v) := by
  rw [parentDart_def, TreeCurve.flagPoint_dartToward]

/-- The target of the branch towards the attached cylinder is attached to the same cylinder. -/
theorem attachedCylinder_tgt_parentDart (v : {v // v ∉ range D.cylinders}) :
    D.attachedCylinder ((serreGraph D.data).tgt (D.parentDart v)) = D.attachedCylinder v := by
  have h := D.attachedCylinder_tgt (e := D.parentDart v) (by rw [src_parentDart]; exact v.property)
  rwa [src_parentDart] at h

/-- The target of the branch towards the attached cylinder is a cylinder exactly when it is the
cylinder to which `v` is attached. -/
theorem tgt_parentDart_mem_range_iff (v : {v // v ∉ range D.cylinders}) :
    (serreGraph D.data).tgt (D.parentDart v) ∈ range D.cylinders ↔
      (serreGraph D.data).tgt (D.parentDart v) = D.attachedCylinder v := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ D.attachedCylinder_mem_range v⟩
  rw [← attachedCylinder_tgt_parentDart v]
  exact (D.attachedCylinder_eq_self_iff.2 h).symm

/-- A branch from `v` to a component between `v` and its attached cylinder is
`D.parentDart v`. -/
theorem eq_parentDart_of_isBetween {v : {v // v ∉ range D.cylinders}} {e : (serreGraph D.data).E}
    (hs : (serreGraph D.data).src e = v.val)
    (ht : (serreGraph D.data).IsBetween v.val ((serreGraph D.data).tgt e) (D.attachedCylinder v)) :
    e = D.parentDart v := by
  rw [parentDart_def]
  exact TreeCurve.eq_dartToward _ hs
    (ht.crosses_of_crosses_left (hs ▸ SerreGraph.crosses_src_tgt (D.isTree.isAcyclic.src_ne_tgt e)))

/-! ### The parent map -/

variable (D) in
open Classical in
/-- **The parent of a sphere component.** For a component `v` that is not a cylinder, its
neighbour in the dual tree towards the cylinder to which it is attached, the target of
`D.parentDart v`, if that neighbour is not a cylinder; `none` if it is, that is when `v` is joined
by a node to its attached cylinder (`parent_eq_none_iff_exists`). -/
def parent (v : {v // v ∉ range D.cylinders}) : Option {v // v ∉ range D.cylinders} :=
  if h : (serreGraph D.data).tgt (D.parentDart v) ∈ range D.cylinders then none
  else some ⟨_, h⟩

variable (D) in
open Classical in
/-- The definition of the parent of a sphere component. -/
theorem parent_def (v : {v // v ∉ range D.cylinders}) : D.parent v =
    if h : (serreGraph D.data).tgt (D.parentDart v) ∈ range D.cylinders then none
    else some ⟨_, h⟩ :=
  (rfl)

/-- The parent of `v` is `u` exactly when `u` is the target of the branch out of `v` towards its
attached cylinder. -/
theorem parent_eq_some_iff {v u : {v // v ∉ range D.cylinders}} :
    D.parent v = some u ↔ (serreGraph D.data).tgt (D.parentDart v) = u.val := by
  rw [parent_def]
  split_ifs with h
  · exact ⟨nofun, fun hu ↦ (u.property (hu ▸ h)).elim⟩
  · rw [Option.some_inj, Subtype.ext_iff]

/-- A component has no parent exactly when the target of the branch out of it towards its attached
cylinder is that cylinder. -/
theorem parent_eq_none_iff {v : {v // v ∉ range D.cylinders}} :
    D.parent v = none ↔ (serreGraph D.data).tgt (D.parentDart v) = D.attachedCylinder v := by
  rw [parent_def, ← tgt_parentDart_mem_range_iff]
  split_ifs with h <;> simpa using h

/-- A component and its parent are joined by a node. -/
theorem exists_src_tgt_of_parent_eq_some {v u : {v // v ∉ range D.cylinders}}
    (h : D.parent v = some u) :
    ∃ e, (serreGraph D.data).src e = v.val ∧ (serreGraph D.data).tgt e = u.val :=
  ⟨D.parentDart v, src_parentDart v, parent_eq_some_iff.1 h⟩

/-- The parent of a component lies between it and its attached cylinder. -/
theorem isBetween_of_parent_eq_some {v u : {v // v ∉ range D.cylinders}}
    (h : D.parent v = some u) :
    (serreGraph D.data).IsBetween v.val u.val (D.attachedCylinder v) := by
  rw [← parent_eq_some_iff.1 h, parentDart_def]
  exact TreeCurve.isBetween_tgt_dartToward _

/-- **The parent of a sphere component.** The parent of `v` is `u` exactly when `u` is joined to
`v` by a node and lies between `v` and the cylinder to which `v` is attached. -/
theorem parent_eq_some_iff_exists {v u : {v // v ∉ range D.cylinders}} :
    D.parent v = some u ↔
      (∃ e, (serreGraph D.data).src e = v.val ∧ (serreGraph D.data).tgt e = u.val) ∧
        (serreGraph D.data).IsBetween v.val u.val (D.attachedCylinder v) := by
  refine ⟨fun h ↦ ⟨exists_src_tgt_of_parent_eq_some h, isBetween_of_parent_eq_some h⟩, ?_⟩
  rintro ⟨⟨e, hs, ht⟩, hb⟩
  rw [parent_eq_some_iff, ← eq_parentDart_of_isBetween hs (ht ▸ hb), ht]

/-- **The roots of the forest of sphere components.** A component that is not a cylinder has no
parent exactly when it is joined by a node to the cylinder to which it is attached. -/
theorem parent_eq_none_iff_exists {v : {v // v ∉ range D.cylinders}} :
    D.parent v = none ↔
      ∃ e, (serreGraph D.data).src e = v.val ∧
        (serreGraph D.data).tgt e = D.attachedCylinder v := by
  refine ⟨fun h ↦ ⟨D.parentDart v, src_parentDart v, parent_eq_none_iff.1 h⟩, ?_⟩
  rintro ⟨e, hs, ht⟩
  rw [parent_eq_none_iff, ← eq_parentDart_of_isBetween hs (ht ▸ SerreGraph.isBetween_right
    (D.isTree.nonempty_path _ _)), ht]

/-! ### A component and its parent are attached at the same place -/

/-- A component and its parent are attached to the same cylinder. -/
theorem attachedCylinder_of_parent_eq_some {v u : {v // v ∉ range D.cylinders}}
    (h : D.parent v = some u) : D.attachedCylinder u = D.attachedCylinder v :=
  parent_eq_some_iff.1 h ▸ attachedCylinder_tgt_parentDart v

/-- A component and its parent are attached to the cylinder of the same index. -/
theorem attachedIndex_of_parent_eq_some {v u : {v // v ∉ range D.cylinders}}
    (h : D.parent v = some u) : D.attachedIndex u = D.attachedIndex v := by
  rw [attachedIndex_eq_iff, cylinders_attachedIndex, attachedCylinder_of_parent_eq_some h]

/-- A component and its parent, which are not cylinders, are attached at the same point. -/
theorem attachmentPoint_of_parent_eq_some {v u : {v // v ∉ range D.cylinders}}
    (h : D.parent v = some u) : D.attachmentPoint u = D.attachmentPoint v := by
  have hu := D.attachmentPoint_tgt (e := D.parentDart v) (by rw [src_parentDart]; exact v.property)
    (by rw [parent_eq_some_iff.1 h]; exact u.property)
  rwa [parent_eq_some_iff.1 h, src_parentDart] at hu

/-- A component and each component below it in the forest of sphere components are attached to
the cylinder of the same index. -/
theorem attachedIndex_of_isAncestor {u v : {v // v ∉ range D.cylinders}}
    (h : IsAncestor D.parent u v) : D.attachedIndex u = D.attachedIndex v := by
  induction h using IsAncestor.tail_induction_on with
  | refl => rfl
  | tail _ hc ih => exact ih.trans (attachedIndex_of_parent_eq_some hc)

/-- A component and each component below it in the forest of sphere components are attached at
the same point. -/
theorem attachmentPoint_of_isAncestor {u v : {v // v ∉ range D.cylinders}}
    (h : IsAncestor D.parent u v) : D.attachmentPoint u = D.attachmentPoint v := by
  induction h using IsAncestor.tail_induction_on with
  | refl => rfl
  | tail _ hc ih => exact ih.trans (attachmentPoint_of_parent_eq_some hc)

/-- **The attachment point of a root.** If a component `v` has no parent, its attachment point is
the flag point, on its attached cylinder, of the node that joins `v` to that cylinder. -/
theorem attachmentPoint_of_parent_eq_none {v : {v // v ∉ range D.cylinders}}
    (h : D.parent v = none) :
    D.attachmentPoint v = (flagPoint D.data ((serreGraph D.data).rev (D.parentDart v))).2 := by
  have hv := D.attachmentPoint_tgt_of_src_mem_range (e := (serreGraph D.data).rev (D.parentDart v))
    (by rw [SerreGraph.src_rev, parent_eq_none_iff.1 h]; exact D.attachedCylinder_mem_range v)
    (by rw [SerreGraph.tgt_rev, src_parentDart]; exact v.property)
  rwa [SerreGraph.tgt_rev, src_parentDart] at hv

/-- **The point of a child on its parent.** If `u` is the parent of `v`, the flag point on `u` of
the node that joins it to `v` is the flag point on `u` toward `v`. -/
theorem flagPoint_rev_parentDart_of_parent_eq_some {v u : {v // v ∉ range D.cylinders}}
    (h : D.parent v = some u) :
    (flagPoint D.data ((serreGraph D.data).rev (D.parentDart v))).2 =
      D.flagPointToward u.val v.val := by
  have h' := D.flagPointToward_src_tgt ((serreGraph D.data).rev (D.parentDart v))
  rw [SerreGraph.src_rev, SerreGraph.tgt_rev, src_parentDart, parent_eq_some_iff.1 h] at h'
  exact h'.symm

/-! ### Distinct components are attached at distinct points -/

/-- Two components that are not cylinders, whose branches toward their attached cylinders end at
the same component, at the same point of it, are equal. -/
theorem eq_of_tgt_parentDart_eq_of_flagPoint_rev_eq {v₁ v₂ : {v // v ∉ range D.cylinders}}
    (ht : (serreGraph D.data).tgt (D.parentDart v₁) = (serreGraph D.data).tgt (D.parentDart v₂))
    (hf : (flagPoint D.data ((serreGraph D.data).rev (D.parentDart v₁))).2 =
      (flagPoint D.data ((serreGraph D.data).rev (D.parentDart v₂))).2) :
    v₁ = v₂ := by
  have h := flagPoint_injective D.data <| Sigma.ext ((serreGraph_src _).symm.trans <|
    (SerreGraph.src_rev _ _).trans <| ht.trans <| (SerreGraph.src_rev _ _).symm.trans <|
      serreGraph_src _) (heq_of_eq hf)
  have := congrArg (serreGraph D.data).src ((serreGraph D.data).rev_injective h)
  rw [src_parentDart, src_parentDart] at this
  exact Subtype.ext this

/-- **Distinct children are attached at distinct points.** Two children of one component `u`, at
the same point of `u`, are equal. -/
theorem eq_of_flagPointToward_eq_of_parent_eq_some {v₁ v₂ u : {v // v ∉ range D.cylinders}}
    (h₁ : D.parent v₁ = some u) (h₂ : D.parent v₂ = some u)
    (h : D.flagPointToward u.val v₁.val = D.flagPointToward u.val v₂.val) : v₁ = v₂ :=
  eq_of_tgt_parentDart_eq_of_flagPoint_rev_eq
    ((parent_eq_some_iff.1 h₁).trans (parent_eq_some_iff.1 h₂).symm)
    (by rw [flagPoint_rev_parentDart_of_parent_eq_some h₁,
      flagPoint_rev_parentDart_of_parent_eq_some h₂, h])

/-- **Points of distinct children are distinct.** Let `b k` be distinct children of one
component `a`, and `y k` points such that `g (y k)` is the point of `a` at which `b k` is attached,
for some map `g`. Then the points `y k` are distinct. -/
theorem injective_of_apply_eq_flagPointToward {κ X : Type*} {a : {v // v ∉ range D.cylinders}}
    {b : κ → {v // v ∉ range D.cylinders}} (hb : Function.Injective b)
    (ha : ∀ k, D.parent (b k) = some a) {g : X → OnePoint ℂ} {y : κ → X}
    (hy : ∀ k, g (y k) = D.flagPointToward a.val (b k).val) :
    Function.Injective y := fun k k' h ↦
  hb <| eq_of_flagPointToward_eq_of_parent_eq_some (ha k) (ha k') <| by rw [← hy, ← hy, h]

/-- **Points of distinct children, read in the affine chart.** In the setting of
`injective_of_apply_eq_flagPointToward`, the points `y k` other than `∞`, read in the affine chart
and in the coordinates `Complex.equivRealProdCLM`, are distinct. -/
theorem injOn_affineChart_of_apply_eq_flagPointToward {κ : Type*}
    {a : {v // v ∉ range D.cylinders}} {b : κ → {v // v ∉ range D.cylinders}}
    (hb : Function.Injective b) (ha : ∀ k, D.parent (b k) = some a)
    {g : OnePoint ℂ → OnePoint ℂ} {y : κ → OnePoint ℂ}
    (hy : ∀ k, g (y k) = D.flagPointToward a.val (b k).val) :
    InjOn (fun k ↦ Complex.equivRealProdCLM (OnePoint.affineChart (y k))) {k | y k ≠ ∞} :=
  fun _ hk _ hk' h ↦ injective_of_apply_eq_flagPointToward hb ha hy <|
    OnePoint.injOn_equivRealProdCLM_affineChart hk hk' h

/-- **Points of distinct children, read in the inverted chart.** In the setting of
`injective_of_apply_eq_flagPointToward`, the points `y k` other than `0`, read in the inverted
chart and in the coordinates `Complex.equivRealProdCLM`, are distinct. -/
theorem injOn_invChart_of_apply_eq_flagPointToward {κ : Type*}
    {a : {v // v ∉ range D.cylinders}} {b : κ → {v // v ∉ range D.cylinders}}
    (hb : Function.Injective b) (ha : ∀ k, D.parent (b k) = some a)
    {g : OnePoint ℂ → OnePoint ℂ} {y : κ → OnePoint ℂ}
    (hy : ∀ k, g (y k) = D.flagPointToward a.val (b k).val) :
    InjOn (fun k ↦ Complex.equivRealProdCLM (OnePoint.invChart (y k)))
      {k | y k ≠ ((0 : ℂ) : OnePoint ℂ)} :=
  fun _ hk _ hk' h ↦ injective_of_apply_eq_flagPointToward hb ha hy <|
    OnePoint.invChart.injOn (by simpa using hk) (by simpa using hk')
      (Complex.equivRealProdCLM.injective h)

/-- **Distinct roots are attached at distinct points.** Two components without parent, attached
to the cylinder of the same index at the same point, are equal. -/
theorem eq_of_attachmentPoint_eq_of_parent_eq_none {v₁ v₂ : {v // v ∉ range D.cylinders}}
    (h₁ : D.parent v₁ = none) (h₂ : D.parent v₂ = none)
    (hi : D.attachedIndex v₁ = D.attachedIndex v₂)
    (h : D.attachmentPoint v₁ = D.attachmentPoint v₂) : v₁ = v₂ := by
  refine eq_of_tgt_parentDart_eq_of_flagPoint_rev_eq ?_ ?_
  · rw [parent_eq_none_iff.1 h₁, parent_eq_none_iff.1 h₂, ← cylinders_attachedIndex,
      ← cylinders_attachedIndex, hi]
  · rw [← attachmentPoint_of_parent_eq_none h₁, ← attachmentPoint_of_parent_eq_none h₂, h]

/-! ### The parent map has no cycles -/

/-- **The parent is one step closer to the cylinder.** The distance in the dual tree from the
parent of `v` to its attached cylinder is one less than that from `v`. -/
theorem dist_of_parent_eq_some {v u : {v // v ∉ range D.cylinders}} (h : D.parent v = some u) :
    (serreGraph D.data).dist u.val (D.attachedCylinder u) + 1 =
      (serreGraph D.data).dist v.val (D.attachedCylinder v) := by
  rw [attachedCylinder_of_parent_eq_some h, ← parent_eq_some_iff.1 h, parentDart_def]
  exact TreeCurve.dist_tgt_dartToward _

/-- A component without parent is at distance one from its attached cylinder. -/
theorem dist_of_parent_eq_none {v : {v // v ∉ range D.cylinders}} (h : D.parent v = none) :
    (serreGraph D.data).dist v.val (D.attachedCylinder v) = 1 := by
  have h0 : (serreGraph D.data).dist (D.attachedCylinder v) (D.attachedCylinder v) = 0 :=
    SerreGraph.dist_self _
  rw [← TreeCurve.dist_tgt_dartToward (D.ne_attachedCylinder v.property), ← parentDart_def,
    parent_eq_none_iff.1 h]
  lia

variable (D) in
/-- **The parent map has no cycles.** The relation "`i` is a child of `j`" on the components that
are not cylinders is well founded. -/
theorem wellFounded_parent : WellFounded fun i j ↦ D.parent i = some j := by
  let r := fun i j : {v // v ∉ range D.cylinders} ↦
    (serreGraph D.data).dist j.val (D.attachedCylinder j) <
      (serreGraph D.data).dist i.val (D.attachedCylinder i)
  have : IsTrans _ r := ⟨fun _ _ _ h₁ h₂ ↦ h₂.trans h₁⟩
  have : Std.Irrefl r := ⟨fun _ ↦ lt_irrefl _⟩
  refine Subrelation.wf (fun h ↦ ?_) (Finite.wellFounded_of_trans_of_irrefl r)
  have := dist_of_parent_eq_some h
  simp only [r]
  lia

variable (D) in
/-- **Following the parent map reaches a root.** From any component `v` that is not a cylinder,
following the parent map for at least as many steps as there are such components gives
`none`. -/
theorem iterate_bind_parent_eq_none (v : {v // v ∉ range D.cylinders}) {n : ℕ}
    (hn : Nat.card {v // v ∉ range D.cylinders} ≤ n) :
    (fun o ↦ o.bind D.parent)^[n] (some v) = none :=
  SymplecticGeometry.iterate_bind_parent_eq_none (D.wellFounded_parent) v hn

/-! ### Leaves of the forest of sphere components -/

/-- **A branch out of a sphere component goes towards the cylinders, or comes from them.** A
branch `e` of the dual tree out of a component that is not a cylinder is either the branch from
its source towards its attached cylinder, or the reverse of the branch from some component
towards its attached cylinder. -/
theorem eq_parentDart_or_exists_parentDart_eq_rev {e : (serreGraph D.data).E}
    (hs : (serreGraph D.data).src e ∉ range D.cylinders) :
    e = D.parentDart ⟨_, hs⟩ ∨ ∃ v, D.parentDart v = (serreGraph D.data).rev e := by
  rcases D.isTree.crosses_src_or_crosses_tgt e
      (D.attachedCylinder ((serreGraph D.data).src e)) with h | h
  · exact .inl (eq_parentDart_of_isBetween rfl h.isBetween_tgt)
  -- Otherwise the source of `e` lies between its target and their common attached cylinder, so
  -- the target is not a cylinder, and the reverse of `e` is its branch towards the cylinders.
  have hb := h.isBetween_src.symm
  have hce := D.attachedCylinder_tgt hs
  have ht : (serreGraph D.data).tgt e ∉ range D.cylinders := fun ht ↦ by
    rw [D.attachedCylinder_eq_self_iff.2 ht] at hce
    rw [← hce, SerreGraph.isBetween_self_iff] at hb
    exact hs (hb ▸ ht)
  refine .inr ⟨⟨_, ht⟩, (eq_parentDart_of_isBetween (SerreGraph.src_rev _ _) ?_).symm⟩
  rw [SerreGraph.tgt_rev, hce]
  exact hb

/-- **The one branch out of a leaf.** If a component `w` that is not a cylinder is the parent of
no component, every branch of the dual tree out of `w` is the branch towards its attached
cylinder. -/
theorem eq_parentDart_of_forall_parent_ne {w : {v // v ∉ range D.cylinders}}
    (hw : ∀ u, D.parent u ≠ some w) {e : (serreGraph D.data).E}
    (he : (serreGraph D.data).src e = w.val) : e = D.parentDart w := by
  rcases eq_parentDart_or_exists_parentDart_eq_rev (he ▸ w.property) with h | ⟨v, hv⟩
  · exact h.trans (congrArg D.parentDart (Subtype.ext he))
  -- Otherwise the target of `e` is a sphere component whose parent is `w`.
  refine (hw v (parent_eq_some_iff.2 ?_)).elim
  rw [hv, SerreGraph.tgt_rev, he]

/-- **A leaf has degree at most one.** If a component `w` that is not a cylinder is the parent of
no component, its degree in the dual tree is at most one. -/
theorem degree_le_one_of_forall_parent_ne {w : {v // v ∉ range D.cylinders}}
    (hw : ∀ u, D.parent u ≠ some w) : (serreGraph D.data).degree w.val ≤ 1 :=
  SerreGraph.degree_le_one_iff.2 fun _ _ he hf ↦
    (eq_parentDart_of_forall_parent_ne hw he).trans (eq_parentDart_of_forall_parent_ne hw hf).symm

/-! ### The special points of a sphere component -/

/-- **The special points of a sphere component.** A point `z` of a component `v` that is not a
cylinder is a special point of `v` exactly when it is the point of `v` at the node toward its
parent, the flag point of `D.parentDart v`, or the point of `v` toward one of its children `w`.
No mark lies on `v`, since both marks lie on cylinders. -/
theorem mem_marking_specialPoints_iff {v : {v // v ∉ range D.cylinders}} {z : OnePoint ℂ} :
    z ∈ D.marking.specialPoints v.val ↔
      z = (flagPoint D.data (D.parentDart v)).2 ∨
        ∃ w, D.parent w = some v ∧ z = D.flagPointToward v.val w.val := by
  refine ⟨fun hz ↦ ?_, ?_⟩
  · rcases Marking.mem_specialPoints_iff.1 hz with hz | ⟨i, hi⟩
    · obtain ⟨e, hs, hz⟩ := mk_mem_flagPointSet_iff.1 hz
      rcases eq_parentDart_or_exists_parentDart_eq_rev (hs ▸ v.property) with h | ⟨w, hw⟩
      · refine .inl ?_
        rw [← hz, h]
        congr
      · have hwv : D.parent w = some v :=
          parent_eq_some_iff.2 (by rw [hw, SerreGraph.tgt_rev, hs])
        refine .inr ⟨w, hwv, ?_⟩
        rw [← hz, ← flagPoint_rev_parentDart_of_parent_eq_some hwv, hw, SerreGraph.rev_rev]
    · -- Both marks lie on cylinders.
      refine (v.property ?_).elim
      fin_cases i
      · exact ⟨0, congrArg Sigma.fst (marking_point_zero (D := D) ▸ hi)⟩
      · exact ⟨Fin.last _, congrArg Sigma.fst (marking_point_one (D := D) ▸ hi)⟩
  · rintro (rfl | ⟨w, hw, rfl⟩)
    · rw [flagPoint_parentDart]
      exact TreeCurve.flagPointToward_mem_specialPoints (D.ne_attachedCylinder v.property).symm
    · refine TreeCurve.flagPointToward_mem_specialPoints fun h ↦ ?_
      have := D.isTree.isAcyclic.src_ne_tgt (D.parentDart w)
      rw [src_parentDart, parent_eq_some_iff.1 hw] at this
      exact this h

/-! ### The nodes of the punctured domain -/

/-- **The branches towards the cylinders are not each other's reverses.** The branch from a
component towards its attached cylinder is never the reverse of the branch from another (or the
same) component: one step along it brings each one closer to its cylinder. -/
theorem parentDart_ne_rev_parentDart (v w : {v // v ∉ range D.cylinders}) :
    D.parentDart w ≠ (serreGraph D.data).rev (D.parentDart v) := by
  intro h
  have hv : D.parent v = some w := parent_eq_some_iff.2 (by
    rw [← SerreGraph.src_rev, ← h, src_parentDart])
  have hw : D.parent w = some v := parent_eq_some_iff.2 (by
    rw [h, SerreGraph.tgt_rev, src_parentDart])
  have := dist_of_parent_eq_some hv
  have := dist_of_parent_eq_some hw
  lia

/-- **A child is not attached at the node toward the parent.** If `u` is the parent of `v`, the
point of `u` at its node toward its attached cylinder, the flag point of `D.parentDart u`, is not
the point of `u` toward `v`. -/
theorem flagPoint_parentDart_ne_flagPointToward {v u : {v // v ∉ range D.cylinders}}
    (h : D.parent v = some u) :
    (flagPoint D.data (D.parentDart u)).2 ≠ D.flagPointToward u.val v.val := by
  rw [← flagPoint_rev_parentDart_of_parent_eq_some h]
  refine fun hf ↦ D.parentDart_ne_rev_parentDart v u (flagPoint_injective D.data <|
    Sigma.ext ((serreGraph_src _).symm.trans ?_) (heq_of_eq hf))
  rw [src_parentDart, ← serreGraph_src, SerreGraph.src_rev, parent_eq_some_iff.1 h]

/-- **Points of distinct children and the node toward the parent, read in the inverted chart.**
Let `b k` be distinct children of `a`, and `g` a map that sends `∞` to the point of `a` at its
node toward its attached cylinder and the points `y k`, none of them `0`, to the points of `a` at
which the `b k` are attached. Then the points `y k`, read in the inverted chart and in the
coordinates `Complex.equivRealProdCLM`, are pairwise distinct and distinct from `0`, the value
at `none`. -/
theorem injective_optionElim_invChart {κ : Type*} {a : {v // v ∉ range D.cylinders}}
    {b : κ → {v // v ∉ range D.cylinders}} (hb : Function.Injective b)
    (ha : ∀ k, D.parent (b k) = some a) {g : OnePoint ℂ → OnePoint ℂ}
    (hg : g ∞ = (flagPoint D.data (D.parentDart a)).2) {y : κ → OnePoint ℂ}
    (hy0 : ∀ k, y k ≠ ((0 : ℂ) : OnePoint ℂ))
    (hy : ∀ k, g (y k) = D.flagPointToward a.val (b k).val) :
    Function.Injective fun i : Option κ ↦
      i.elim (0 : ℝ × ℝ) fun k ↦ Complex.equivRealProdCLM (OnePoint.invChart (y k)) := by
  have hne (k : κ) : Complex.equivRealProdCLM (OnePoint.invChart (y k)) ≠ 0 := fun h0 ↦ by
    have hinf : y k ≠ ∞ := fun h ↦
      flagPoint_parentDart_ne_flagPointToward (ha k) (by rw [← hg, ← h]; exact hy k)
    exact OnePoint.invChart_ne_zero hinf (hy0 k)
      ((map_eq_zero_iff _ Complex.equivRealProdCLM.injective).1 h0)
  exact Option.injective_iff.2 ⟨fun k k' h ↦
    injOn_invChart_of_apply_eq_flagPointToward hb ha hy (hy0 k) (hy0 k') h,
    by rintro ⟨k, hk⟩; exact hne k hk⟩

/-- **A node of the punctured domain is a branch towards a cylinder.** If the class of the flag
point `p` lies in the punctured domain, then `p` or its reverse is `D.parentDart v` for some
component `v` that is not a cylinder: the branch from `v` towards its attached cylinder. -/
theorem exists_parentDart_eq_of_mem_punctured {p : D.Flag × Bool}
    (hp : Quotient.mk (gluedRelSetoid D.data) (flagPoint D.data p) ∈ D.punctured) :
    ∃ v, D.parentDart v = p ∨ D.parentDart v = (serreGraph D.data).rev p := by
  -- `p`, read as a branch of the dual graph, for the lemmas on Serre graphs.
  let q : (serreGraph D.data).E := p
  have hc : D.attachedCylinder ((serreGraph D.data).tgt p) =
      D.attachedCylinder ((serreGraph D.data).src p) := D.attachedCylinder_flagPoint_not hp
  -- A branch out of a component that is not a cylinder, or its reverse, is a branch towards the
  -- cylinders.
  have key : ∀ e : (serreGraph D.data).E, (serreGraph D.data).src e ∉ range D.cylinders →
      ∃ v, D.parentDart v = e ∨ D.parentDart v = (serreGraph D.data).rev e := fun e hs ↦
    (eq_parentDart_or_exists_parentDart_eq_rev hs).elim (fun h ↦ ⟨_, .inl h.symm⟩)
      fun ⟨v, hv⟩ ↦ ⟨v, .inr hv⟩
  by_cases hs : (serreGraph D.data).src p ∈ range D.cylinders
  · -- Then the other side is not a cylinder, and the reverse branch is the one to look at.
    have ht : (serreGraph D.data).tgt p ∉ range D.cylinders := fun ht ↦
      D.isTree.isAcyclic.src_ne_tgt p (by
        rw [← D.attachedCylinder_eq_self_iff.2 hs, ← D.attachedCylinder_eq_self_iff.2 ht, hc])
    obtain ⟨v, hv⟩ := key ((serreGraph D.data).rev p) (by rwa [SerreGraph.src_rev (e := q)])
    rw [SerreGraph.rev_rev (e := q)] at hv
    exact ⟨v, hv.symm⟩
  · exact key p hs

variable (D) in
/-- **The nodes of the punctured domain are the branches towards the cylinders.** Sending a
component that is not a cylinder to the flag pair of its branch towards its attached cylinder,
`D.parentDart v`, is a bijection onto the flag pairs whose node lies in the punctured domain
(`coe_parentFlagEquiv`): every such node has exactly one side farther from the cylinders, since
the dual graph is a tree. -/
def parentFlagEquiv : {v // v ∉ range D.cylinders} ≃
    {f : D.Flag // Quotient.mk (gluedRelSetoid D.data) (flagPoint D.data (f, false)) ∈
      D.punctured} :=
  Equiv.ofBijective (fun v ↦ ⟨(D.parentDart v).1, by
      have h := D.mk_mem_punctured_of_notMem_range
        (v := (flagPoint D.data (D.parentDart v)).1)
        (show (serreGraph D.data).src (D.parentDart v) ∉ _ by rw [src_parentDart]; exact v.property)
        (flagPoint D.data (D.parentDart v)).2
      have e : Quotient.mk (gluedRelSetoid D.data) (flagPoint D.data (D.parentDart v)) =
          nodeOfFlag D.data (D.parentDart v).1 := mk_flagPoint _ _
      rw [Sigma.eta, e] at h
      rwa [mk_flagPoint]⟩)
    ⟨fun v w h ↦ by
      rcases serreGraph_eq_or_eq_rev_of_fst_eq (congrArg Subtype.val h) with h | h
      · exact Subtype.ext ((src_parentDart v).symm.trans ((congrArg _ h).trans (src_parentDart w)))
      · exact (parentDart_ne_rev_parentDart w v h).elim,
    fun f ↦ by
      obtain ⟨v, hv⟩ := D.exists_parentDart_eq_of_mem_punctured f.property
      exact ⟨v, Subtype.ext (hv.elim (congrArg Prod.fst) (congrArg Prod.fst))⟩⟩

/-- The node of a component under `parentFlagEquiv` is that of its branch towards its attached
cylinder. -/
@[simp]
theorem coe_parentFlagEquiv (v : {v // v ∉ range D.cylinders}) :
    (D.parentFlagEquiv v : D.Flag) = (D.parentDart v).1 :=
  (rfl)

end TrajectoryDomain

end SymplecticGeometry.Floer

end
