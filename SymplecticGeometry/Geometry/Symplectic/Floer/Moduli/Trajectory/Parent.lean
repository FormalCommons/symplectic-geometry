/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Trajectory.Basic
import SymplecticGeometry.Combinatorics.Graph.Serre.Between
import SymplecticGeometry.Combinatorics.ParentForest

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
(`TauCeti.iterate_bind_parent_eq_none`).

## Main definitions

* `SymplecticGeometry.Floer.TrajectoryDomain.parentDart`: the branch of the dual tree out of a
  component that is not a cylinder towards the cylinder to which it is attached.
* `SymplecticGeometry.Floer.TrajectoryDomain.parent`: the parent of a component that is not a
  cylinder among such components, or `none` when its neighbour towards its cylinder is that
  cylinder.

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
  its parent are attached to the same cylinder, at the same point.
* `SymplecticGeometry.Floer.TrajectoryDomain.dist_of_parent_eq_some`: the parent is one step
  closer to the attached cylinder.
* `SymplecticGeometry.Floer.TrajectoryDomain.wellFounded_parent` and
  `SymplecticGeometry.Floer.TrajectoryDomain.iterate_bind_parent_eq_none`: the parent map has no
  cycles, and following it reaches `none` within `Nat.card` of the sphere components steps.
* `SymplecticGeometry.Floer.TrajectoryDomain.flagPoint_parentDart` and
  `SymplecticGeometry.Floer.TrajectoryDomain.flagPoint_rev_parentDart_of_parent_eq_some`: the two
  points of the node between a component and its parent are the flag points of each toward the
  other.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], §10, for the domains of Floer trajectories.
* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  Appendix D, for trees of spheres.
-/

public noncomputable section

open Set TauCeti NodalGluing SymplecticGeometry.StableCurve

namespace SymplecticGeometry.Floer

namespace TrajectoryDomain

variable (D : TrajectoryDomain)

/-! ### The branch towards the attached cylinder -/

/-- **The branch towards the attached cylinder.** For a component `v` that is not a cylinder, the
branch of the dual tree out of `v` that starts the path from `v` to the cylinder to which `v` is
attached (`src_parentDart`, `crosses_parentDart`); there is only one (`eq_parentDart`). -/
def parentDart (v : {v // v ∉ range D.cylinders}) : (serreGraph D.data).E :=
  (TreeCurve.exists_crosses_of_ne (D.ne_attachedCylinder v.property)).choose

/-- The definition of the branch towards the attached cylinder. -/
theorem parentDart_def (v : {v // v ∉ range D.cylinders}) :
    D.parentDart v = (TreeCurve.exists_crosses_of_ne (D.ne_attachedCylinder v.property)).choose :=
  (rfl)

variable {D}

/-- The branch towards the attached cylinder leaves `v`. -/
@[simp]
theorem src_parentDart (v : {v // v ∉ range D.cylinders}) :
    (serreGraph D.data).src (D.parentDart v) = v.val :=
  (TreeCurve.exists_crosses_of_ne (D.ne_attachedCylinder v.property)).choose_spec.1

/-- The branch towards the attached cylinder lies on the path from `v` to that cylinder. -/
theorem crosses_parentDart (v : {v // v ∉ range D.cylinders}) :
    (serreGraph D.data).Crosses v.val (D.attachedCylinder v) (D.parentDart v) :=
  (TreeCurve.exists_crosses_of_ne (D.ne_attachedCylinder v.property)).choose_spec.2

/-- A branch out of `v` on the path from `v` to its attached cylinder is `D.parentDart v`. -/
theorem eq_parentDart {v : {v // v ∉ range D.cylinders}} {e : (serreGraph D.data).E}
    (hs : (serreGraph D.data).src e = v.val)
    (he : (serreGraph D.data).Crosses v.val (D.attachedCylinder v) e) : e = D.parentDart v :=
  D.isTree.isAcyclic.eq_of_crosses_of_src_eq he (crosses_parentDart v)
    (hs.trans (src_parentDart v).symm)

/-- The flag point of the branch towards the attached cylinder is the flag point on `v` toward
that cylinder. -/
theorem flagPoint_parentDart (v : {v // v ∉ range D.cylinders}) :
    (flagPoint D.data (D.parentDart v)).2 = D.flagPointToward v (D.attachedCylinder v) :=
  (TreeCurve.flagPointToward_eq_flagPoint (src_parentDart v) (crosses_parentDart v)).symm

/-- The target of the branch towards the attached cylinder lies between `v` and that cylinder. -/
theorem isBetween_tgt_parentDart (v : {v // v ∉ range D.cylinders}) :
    (serreGraph D.data).IsBetween v.val ((serreGraph D.data).tgt (D.parentDart v))
      (D.attachedCylinder v) :=
  (crosses_parentDart v).isBetween_tgt

/-- The target of the branch towards the attached cylinder is one step closer to that cylinder. -/
theorem dist_tgt_parentDart (v : {v // v ∉ range D.cylinders}) :
    (serreGraph D.data).dist ((serreGraph D.data).tgt (D.parentDart v)) (D.attachedCylinder v) + 1
      = (serreGraph D.data).dist v.val (D.attachedCylinder v) := by
  have h := (crosses_parentDart v).dist_src_eq
  rw [src_parentDart] at h
  exact h.symm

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
  refine eq_parentDart hs (SerreGraph.crosses_iff.2 ⟨?_, ht, ?_⟩)
  · rw [hs]
    exact SerreGraph.isBetween_left (D.isTree.nonempty_path _ _)
  · have h1 := SerreGraph.dist_src_tgt_of_ne (D.isTree.isAcyclic.src_ne_tgt e)
    have h0 : (serreGraph D.data).dist v.val v.val = 0 := SerreGraph.dist_self _
    rw [hs] at h1 ⊢
    lia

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
    -- The two sides differ only in the type at which the equation is read, `D.V` or the vertices
    -- of the dual tree, which are the same.
    exact Iff.rfl

/-- A component has no parent exactly when the target of the branch out of it towards its attached
cylinder is that cylinder. -/
theorem parent_eq_none_iff {v : {v // v ∉ range D.cylinders}} :
    D.parent v = none ↔ (serreGraph D.data).tgt (D.parentDart v) = D.attachedCylinder v := by
  rw [parent_def, ← tgt_parentDart_mem_range_iff]
  split_ifs with h <;> simpa

/-- A component and its parent are joined by a node. -/
theorem exists_src_tgt_of_parent_eq_some {v u : {v // v ∉ range D.cylinders}}
    (h : D.parent v = some u) :
    ∃ e, (serreGraph D.data).src e = v.val ∧ (serreGraph D.data).tgt e = u.val :=
  ⟨D.parentDart v, src_parentDart v, parent_eq_some_iff.1 h⟩

/-- The parent of a component lies between it and its attached cylinder. -/
theorem isBetween_of_parent_eq_some {v u : {v // v ∉ range D.cylinders}}
    (h : D.parent v = some u) : (serreGraph D.data).IsBetween v.val u.val (D.attachedCylinder v) :=
  parent_eq_some_iff.1 h ▸ isBetween_tgt_parentDart v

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

/-! ### The parent map has no cycles -/

/-- **The parent is one step closer to the cylinder.** The distance in the dual tree from the
parent of `v` to its attached cylinder is one less than that from `v`. -/
theorem dist_of_parent_eq_some {v u : {v // v ∉ range D.cylinders}} (h : D.parent v = some u) :
    (serreGraph D.data).dist u.val (D.attachedCylinder u) + 1 =
      (serreGraph D.data).dist v.val (D.attachedCylinder v) := by
  rw [attachedCylinder_of_parent_eq_some h, ← parent_eq_some_iff.1 h]
  exact dist_tgt_parentDart v

/-- A component without parent is at distance one from its attached cylinder. -/
theorem dist_of_parent_eq_none {v : {v // v ∉ range D.cylinders}} (h : D.parent v = none) :
    (serreGraph D.data).dist v.val (D.attachedCylinder v) = 1 := by
  have h0 : (serreGraph D.data).dist (D.attachedCylinder v) (D.attachedCylinder v) = 0 :=
    SerreGraph.dist_self _
  rw [← dist_tgt_parentDart v, parent_eq_none_iff.1 h]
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
  TauCeti.iterate_bind_parent_eq_none (D.wellFounded_parent) v hn

end TrajectoryDomain

end SymplecticGeometry.Floer

end
