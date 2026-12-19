/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Data.Fin.Tuple.Embedding
public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Tree
import SymplecticGeometry.Combinatorics.Graph.Serre.Between

/-!
# The domains of Floer trajectories and their cylinders

A Floer trajectory is defined on a genus-zero nodal curve that carries two marks, `x⁻` and
`x⁺`. Here it is a tree of spheres `SymplecticGeometry.StableCurve.TreeCurve (Fin 2)`, the mark
of `0` being `x⁻` and the mark of `1` being `x⁺`, on which every component `v` lying between the
components of the two marks in the dual tree has `x⁻` in the direction of `0 ∈ OnePoint ℂ` and
`x⁺` in the direction of `∞` (through `SymplecticGeometry.StableCurve.TreeCurve.pointToward`).
These components are the cylinders of the domain: on a cylinder, the coordinates `(s, t)` given by
`z = e^{2π(s + i t)}` send `s → -∞` towards `x⁻` and `s → +∞` towards `x⁺`. The other components
form trees of spheres attached to the cylinders. Stability is not asked.

## Main definitions

* `SymplecticGeometry.Floer.TrajectoryDomain`: the domain of a Floer trajectory.
* `SymplecticGeometry.Floer.TrajectoryDomain.length`: the distance in the dual tree between the
  components of `x⁻` and `x⁺`, the number of nodes that join consecutive cylinders.
* `SymplecticGeometry.Floer.TrajectoryDomain.cylinders`: the cylinders in their order from `x⁻`
  to `x⁺`, indexed by `Fin (length + 1)`.
* `SymplecticGeometry.Floer.TrajectoryDomain.attachedCylinder` and
  `SymplecticGeometry.Floer.TrajectoryDomain.attachedIndex`: the cylinder to which a component is
  attached, and its index. It is the median in the dual tree of the component and of the
  components of `x⁻` and `x⁺` (Tau Ceti's `TauCeti.SerreGraph.IsTree.existsUnique_isBetween`).
* `SymplecticGeometry.Floer.TrajectoryDomain.attachmentPoint`: for a component that is not a
  cylinder, the point of its attached cylinder at which the branch of the dual tree leading to the
  component leaves that cylinder.
* `SymplecticGeometry.Floer.TrajectoryDomain.single`: the domain with one component, `x⁻` at `0`
  and `x⁺` at `∞`.

## Main results

* `SymplecticGeometry.Floer.TrajectoryDomain.mem_range_cylinders_iff`: the cylinders are the
  components between those of `x⁻` and `x⁺`.
* `SymplecticGeometry.Floer.TrajectoryDomain.cylinders_injective`,
  `SymplecticGeometry.Floer.TrajectoryDomain.cylinders_zero` and
  `SymplecticGeometry.Floer.TrajectoryDomain.cylinders_last`: the cylinders are distinct, the first
  carries `x⁻` and the last `x⁺`.
* `SymplecticGeometry.Floer.TrajectoryDomain.exists_node_cylinders`: consecutive cylinders are
  joined by a node, which glues the point `∞` of the one to the point `0` of the next.
* `SymplecticGeometry.Floer.TrajectoryDomain.zero_mem_specialPoints_cylinders` and
  `SymplecticGeometry.Floer.TrajectoryDomain.infty_mem_specialPoints_cylinders`: `0` and `∞` are
  special points of every cylinder.
* `SymplecticGeometry.Floer.TrajectoryDomain.marking_point_zero` and
  `SymplecticGeometry.Floer.TrajectoryDomain.marking_point_one`: `x⁻` is the point `0` of the first
  cylinder and `x⁺` the point `∞` of the last.
* `SymplecticGeometry.Floer.TrajectoryDomain.card_range_cylinders`: there are `length + 1`
  cylinders.
* `SymplecticGeometry.Floer.TrajectoryDomain.attachedCylinder_cylinders`: a cylinder is attached
  to itself.
* `SymplecticGeometry.Floer.TrajectoryDomain.attachedCylinder_tgt` and
  `SymplecticGeometry.Floer.TrajectoryDomain.attachmentPoint_tgt`: the two components joined by a
  node, the first not a cylinder, are attached to the same cylinder, and at the same point when
  neither is a cylinder.
* `SymplecticGeometry.Floer.TrajectoryDomain.attachedCylinder_tgt_of_src_mem_range` and
  `SymplecticGeometry.Floer.TrajectoryDomain.attachmentPoint_tgt_of_src_mem_range`: a component
  that is not a cylinder, joined by a node to a cylinder, is attached to that cylinder at the flag
  point of the node.
* `SymplecticGeometry.Floer.TrajectoryDomain.exists_attachmentPoint_eq_coe`: the point of
  attachment is a nonzero complex number.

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

/-- **The domain of a Floer trajectory.** A tree of spheres with two marks, `x⁻` the mark of `0`
and `x⁺` the mark of `1`, such that on every component between the components of `x⁻` and `x⁺`
in the dual tree, the mark `x⁻` lies in the direction of `0` and the mark `x⁺` in the direction of
`∞`. Stability is not asked. -/
structure TrajectoryDomain : Type 1 extends TreeCurve (Fin 2) where
  /-- On a component between the components of the marks, `x⁻` lies in the direction of `0`. -/
  pointToward_zero_of_isBetween : ∀ v, (serreGraph data).IsBetween (marking.point 0).1 v
    (marking.point 1).1 → toTreeCurve.pointToward v 0 = ((0 : ℂ) : OnePoint ℂ)
  /-- On a component between the components of the marks, `x⁺` lies in the direction of `∞`. -/
  pointToward_one_of_isBetween : ∀ v, (serreGraph data).IsBetween (marking.point 0).1 v
    (marking.point 1).1 → toTreeCurve.pointToward v 1 = ∞

namespace TrajectoryDomain

variable (D : TrajectoryDomain)

/-! ### The cylinders -/

/-- The distance in the dual tree between the components of the marks `x⁻` and `x⁺`: the number
of nodes that join consecutive cylinders, one less than the number of cylinders. -/
def length : ℕ :=
  (serreGraph D.data).dist (D.marking.point 0).1 (D.marking.point 1).1

/-- The definition of the number of nodes between the cylinders. -/
theorem length_def :
    D.length = (serreGraph D.data).dist (D.marking.point 0).1 (D.marking.point 1).1 :=
  (rfl)

/-- **The cylinders of a trajectory domain**, in their order from `x⁻` to `x⁺`: the `i`-th is the
component between the components of `x⁻` and `x⁺` at distance `i` from that of `x⁻`
(`isBetween_cylinders`, `dist_cylinders`). -/
def cylinders (i : Fin (D.length + 1)) : D.V :=
  (SerreGraph.exists_isBetween_and_dist_eq (D.isTree.nonempty_path _ _)
    (Nat.lt_succ_iff.1 i.isLt)).choose

/-- A cylinder lies between the components of `x⁻` and `x⁺`. -/
theorem isBetween_cylinders (i : Fin (D.length + 1)) :
    (serreGraph D.data).IsBetween (D.marking.point 0).1 (D.cylinders i) (D.marking.point 1).1 :=
  (SerreGraph.exists_isBetween_and_dist_eq (D.isTree.nonempty_path _ _)
    (Nat.lt_succ_iff.1 i.isLt)).choose_spec.1

/-- The `i`-th cylinder is at distance `i` from the component of `x⁻`. -/
@[simp]
theorem dist_cylinders (i : Fin (D.length + 1)) :
    (serreGraph D.data).dist (D.marking.point 0).1 (D.cylinders i) = i :=
  (SerreGraph.exists_isBetween_and_dist_eq (D.isTree.nonempty_path _ _)
    (Nat.lt_succ_iff.1 i.isLt)).choose_spec.2

/-- A component between the components of `x⁻` and `x⁺` is the cylinder indexed by its distance
from the component of `x⁻`. -/
theorem cylinders_eq_of_isBetween {v : D.V} {i : Fin (D.length + 1)}
    (hv : (serreGraph D.data).IsBetween (D.marking.point 0).1 v (D.marking.point 1).1)
    (hi : (serreGraph D.data).dist (D.marking.point 0).1 v = i) : D.cylinders i = v :=
  D.isTree.isAcyclic.eq_of_isBetween_of_dist_eq (D.isBetween_cylinders i) hv
    ((D.dist_cylinders i).trans hi.symm)

/-- **The cylinders are the components between the components of the marks.** -/
theorem mem_range_cylinders_iff {v : D.V} : v ∈ range D.cylinders ↔
    (serreGraph D.data).IsBetween (D.marking.point 0).1 v (D.marking.point 1).1 := by
  refine ⟨?_, fun hv ↦ ?_⟩
  · rintro ⟨i, rfl⟩
    exact D.isBetween_cylinders i
  · have hle : (serreGraph D.data).dist (D.marking.point 0).1 v < D.length + 1 := by
      have := hv.dist_add_dist
      rw [length_def]
      lia
    exact ⟨⟨_, hle⟩, D.cylinders_eq_of_isBetween hv rfl⟩

/-- Distinct indices give distinct cylinders. -/
theorem cylinders_injective : Function.Injective D.cylinders := fun i j h ↦
  Fin.ext <| by rw [← D.dist_cylinders i, ← D.dist_cylinders j, h]

/-- The first cylinder is the component of `x⁻`. -/
@[simp]
theorem cylinders_zero : D.cylinders 0 = (D.marking.point 0).1 :=
  D.cylinders_eq_of_isBetween (SerreGraph.isBetween_left (D.isTree.nonempty_path _ _))
    ((SerreGraph.dist_eq_zero_iff ⟨.nil⟩).2 rfl)

/-- The last cylinder is the component of `x⁺`. -/
@[simp]
theorem cylinders_last : D.cylinders (Fin.last D.length) = (D.marking.point 1).1 :=
  D.cylinders_eq_of_isBetween (SerreGraph.isBetween_right (D.isTree.nonempty_path _ _)) rfl

/-- On every cylinder, `x⁻` lies in the direction of `0`. -/
@[simp]
theorem pointToward_cylinders_zero (i : Fin (D.length + 1)) :
    D.pointToward (D.cylinders i) 0 = ((0 : ℂ) : OnePoint ℂ) :=
  D.pointToward_zero_of_isBetween _ (D.isBetween_cylinders i)

/-- On every cylinder, `x⁺` lies in the direction of `∞`. -/
@[simp]
theorem pointToward_cylinders_one (i : Fin (D.length + 1)) :
    D.pointToward (D.cylinders i) 1 = ∞ :=
  D.pointToward_one_of_isBetween _ (D.isBetween_cylinders i)

/-- **Consecutive cylinders are joined by a node.** For `i < length`, some branch `e` of the dual
tree, crossed on the way from the component of `x⁻` to that of `x⁺`, goes from the `i`-th
cylinder to the next; its node glues the point `∞` of the `i`-th cylinder to the point `0` of the
next. -/
theorem exists_node_cylinders (i : Fin D.length) :
    ∃ e : (serreGraph D.data).E,
      (serreGraph D.data).Crosses (D.marking.point 0).1 (D.marking.point 1).1 e ∧
      (serreGraph D.data).src e = D.cylinders i.castSucc ∧
      (serreGraph D.data).tgt e = D.cylinders i.succ ∧
      (flagPoint D.data e).2 = ∞ ∧
      (flagPoint D.data ((serreGraph D.data).rev e)).2 = ((0 : ℂ) : OnePoint ℂ) := by
  obtain ⟨e, he, hs, ht⟩ := D.isTree.isAcyclic.exists_crosses_of_dist_eq_succ
    (D.isBetween_cylinders i.castSucc) (D.isBetween_cylinders i.succ) (by simp)
  refine ⟨e, he, hs, ht, ?_, ?_⟩
  · rw [← D.pointToward_cylinders_one i.castSucc]
    exact (TreeCurve.pointToward_eq_flagPoint hs (hs ▸ he.crosses_src)).symm
  · rw [← D.pointToward_cylinders_zero i.succ]
    have hr := SerreGraph.crosses_rev.2 he
    have hrs : (serreGraph D.data).src ((serreGraph D.data).rev e) = D.cylinders i.succ := by
      rw [SerreGraph.src_rev, ht]
    exact (TreeCurve.pointToward_eq_flagPoint hrs (hrs ▸ hr.crosses_src)).symm

/-! ### Special points of the cylinders -/

/-- The point `0` is a special point of every cylinder. -/
theorem zero_mem_specialPoints_cylinders (i : Fin (D.length + 1)) :
    ((0 : ℂ) : OnePoint ℂ) ∈ D.marking.specialPoints (D.cylinders i) :=
  D.pointToward_cylinders_zero i ▸ D.pointToward_mem_specialPoints _ 0

/-- The point `∞` is a special point of every cylinder. -/
theorem infty_mem_specialPoints_cylinders (i : Fin (D.length + 1)) :
    ∞ ∈ D.marking.specialPoints (D.cylinders i) :=
  D.pointToward_cylinders_one i ▸ D.pointToward_mem_specialPoints _ 1

/-- The mark `x⁻` is the point `0` of its component. -/
@[simp]
theorem snd_marking_point_zero : (D.marking.point 0).2 = ((0 : ℂ) : OnePoint ℂ) := by
  rw [← TreeCurve.pointToward_fst, ← D.pointToward_cylinders_zero 0, cylinders_zero]

/-- The mark `x⁺` is the point `∞` of its component. -/
@[simp]
theorem snd_marking_point_one : (D.marking.point 1).2 = ∞ := by
  rw [← TreeCurve.pointToward_fst, ← D.pointToward_cylinders_one (Fin.last _), cylinders_last]

/-- The mark `x⁻` is the point `0` of the first cylinder. -/
theorem marking_point_zero : D.marking.point 0 = ⟨D.cylinders 0, ((0 : ℂ) : OnePoint ℂ)⟩ :=
  Sigma.ext D.cylinders_zero.symm (heq_of_eq D.snd_marking_point_zero)

/-- The mark `x⁺` is the point `∞` of the last cylinder. -/
theorem marking_point_one : D.marking.point 1 = ⟨D.cylinders (Fin.last D.length), ∞⟩ :=
  Sigma.ext D.cylinders_last.symm (heq_of_eq D.snd_marking_point_one)

/-- There are `length + 1` cylinders. -/
theorem card_range_cylinders : Nat.card (range D.cylinders) = D.length + 1 := by
  rw [Nat.card_range_of_injective D.cylinders_injective, Nat.card_eq_fintype_card,
    Fintype.card_fin]

/-! ### The cylinder and the point to which a component is attached -/

/-- **The cylinder to which a component is attached.** The median in the dual tree of the
components of `x⁻` and `x⁺` and of `v`: the cylinder that lies between `v` and the components of
both marks (`isBetween_attachedCylinder`, `isBetween_fst_marking_attachedCylinder`). It is `v`
itself exactly when `v` is a cylinder (`attachedCylinder_eq_self_iff`). -/
def attachedCylinder (v : D.V) : D.V :=
  (D.isTree.existsUnique_isBetween (D.marking.point 0).1 (D.marking.point 1).1 v).exists.choose

/-- The cylinder to which a component is attached lies between the components of `x⁻` and
`x⁺`. -/
theorem isBetween_attachedCylinder (v : D.V) : (serreGraph D.data).IsBetween
    (D.marking.point 0).1 (D.attachedCylinder v) (D.marking.point 1).1 :=
  (D.isTree.existsUnique_isBetween _ _ v).exists.choose_spec.1

/-- The cylinder to which a component `v` is attached lies between the component of either mark
and `v`. -/
theorem isBetween_fst_marking_attachedCylinder (v : D.V) (l : Fin 2) :
    (serreGraph D.data).IsBetween (D.marking.point l).1 (D.attachedCylinder v) v := by
  have h := (D.isTree.existsUnique_isBetween (D.marking.point 0).1 (D.marking.point 1).1 v).exists
    |>.choose_spec
  fin_cases l
  exacts [h.2.2, h.2.1]

/-- **The attached cylinder is the median.** A component between the components of `x⁻` and
`x⁺`, and between `v` and the component of either mark, is the cylinder to which `v` is
attached. -/
theorem attachedCylinder_eq_of_isBetween {v m : D.V}
    (h : (serreGraph D.data).IsBetween (D.marking.point 0).1 m (D.marking.point 1).1)
    (h₀ : (serreGraph D.data).IsBetween (D.marking.point 0).1 m v)
    (h₁ : (serreGraph D.data).IsBetween (D.marking.point 1).1 m v) : D.attachedCylinder v = m :=
  (D.isTree.existsUnique_isBetween _ _ v).unique
    (D.isTree.existsUnique_isBetween _ _ v).exists.choose_spec ⟨h, h₁, h₀⟩

/-- A component is attached to a cylinder. -/
theorem attachedCylinder_mem_range (v : D.V) : D.attachedCylinder v ∈ range D.cylinders :=
  D.mem_range_cylinders_iff.2 (D.isBetween_attachedCylinder v)

/-- A cylinder is attached to itself. -/
@[simp]
theorem attachedCylinder_cylinders (i : Fin (D.length + 1)) :
    D.attachedCylinder (D.cylinders i) = D.cylinders i :=
  D.attachedCylinder_eq_of_isBetween (D.isBetween_cylinders i)
    (SerreGraph.isBetween_right (D.isTree.nonempty_path _ _))
    (SerreGraph.isBetween_right (D.isTree.nonempty_path _ _))

/-- A component is attached to itself exactly when it is a cylinder. -/
theorem attachedCylinder_eq_self_iff {v : D.V} :
    D.attachedCylinder v = v ↔ v ∈ range D.cylinders := by
  refine ⟨fun h ↦ h ▸ D.attachedCylinder_mem_range v, ?_⟩
  rintro ⟨i, rfl⟩
  exact D.attachedCylinder_cylinders i

/-- The index of the cylinder to which a component is attached: its distance from the component
of `x⁻` (`cylinders_attachedIndex`). -/
def attachedIndex (v : D.V) : Fin (D.length + 1) :=
  ⟨(serreGraph D.data).dist (D.marking.point 0).1 (D.attachedCylinder v), by
    have := (D.isBetween_attachedCylinder v).dist_add_dist
    rw [length_def]
    lia⟩

/-- The index of the cylinder to which `v` is attached is its distance from the component of
`x⁻`. -/
theorem val_attachedIndex (v : D.V) : (D.attachedIndex v : ℕ) =
    (serreGraph D.data).dist (D.marking.point 0).1 (D.attachedCylinder v) :=
  (rfl)

/-- The cylinder of index `attachedIndex v` is the cylinder to which `v` is attached. -/
@[simp]
theorem cylinders_attachedIndex (v : D.V) :
    D.cylinders (D.attachedIndex v) = D.attachedCylinder v :=
  D.cylinders_eq_of_isBetween (D.isBetween_attachedCylinder v) (D.val_attachedIndex v).symm

/-- The index of the cylinder to which `v` is attached is `i` exactly when that cylinder is the
`i`-th. -/
theorem attachedIndex_eq_iff {v : D.V} {i : Fin (D.length + 1)} :
    D.attachedIndex v = i ↔ D.attachedCylinder v = D.cylinders i := by
  rw [← cylinders_attachedIndex, D.cylinders_injective.eq_iff]

/-- The `i`-th cylinder is attached to the cylinder of index `i`. -/
@[simp]
theorem attachedIndex_cylinders (i : Fin (D.length + 1)) : D.attachedIndex (D.cylinders i) = i :=
  D.attachedIndex_eq_iff.2 (D.attachedCylinder_cylinders i)

/-- Out of the cylinder to which a component `v` that is not a cylinder is attached, some branch of
the dual tree lies on the path toward `v`. -/
theorem exists_crosses_attachedCylinder {v : D.V} (hv : v ∉ range D.cylinders) :
    ∃ e, (serreGraph D.data).src e = D.attachedCylinder v ∧
      (serreGraph D.data).Crosses (D.attachedCylinder v) v e := by
  obtain ⟨e, he, hs⟩ := SerreGraph.exists_crosses_of_isBetween
    (SerreGraph.isBetween_left (D.isTree.nonempty_path (D.attachedCylinder v) v))
    (mt D.attachedCylinder_eq_self_iff.1 hv)
  exact ⟨e, hs, he⟩

open Classical in
/-- **The point of attachment of a component.** For a component `v` that is not a cylinder, the
flag point, on the cylinder to which `v` is attached, of the branch of the dual tree out of that
cylinder toward `v` (`attachmentPoint_eq_flagPoint`). On a cylinder its value `∞` carries no
meaning. -/
def attachmentPoint (v : D.V) : OnePoint ℂ :=
  if h : ∃ e, (serreGraph D.data).src e = D.attachedCylinder v ∧
      (serreGraph D.data).Crosses (D.attachedCylinder v) v e then (flagPoint D.data h.choose).2
  else ∞

open Classical in
/-- The definition of the point of attachment. -/
theorem attachmentPoint_def (v : D.V) : D.attachmentPoint v =
    if h : ∃ e, (serreGraph D.data).src e = D.attachedCylinder v ∧
      (serreGraph D.data).Crosses (D.attachedCylinder v) v e then (flagPoint D.data h.choose).2
    else ∞ :=
  (rfl)

/-- If a branch `e` out of the cylinder to which `v` is attached leads toward `v`, the point of
attachment of `v` is the flag point of `e`. -/
theorem attachmentPoint_eq_flagPoint {v : D.V} {e : (serreGraph D.data).E}
    (hs : (serreGraph D.data).src e = D.attachedCylinder v)
    (he : (serreGraph D.data).Crosses (D.attachedCylinder v) v e) :
    D.attachmentPoint v = (flagPoint D.data e).2 := by
  have h : ∃ e, (serreGraph D.data).src e = D.attachedCylinder v ∧
      (serreGraph D.data).Crosses (D.attachedCylinder v) v e := ⟨e, hs, he⟩
  have hc : h.choose = e :=
    D.isTree.isAcyclic.eq_of_crosses_of_src_eq h.choose_spec.2 he (h.choose_spec.1.trans hs.symm)
  rw [attachmentPoint_def, dite_eq_left_of_eq_true (eq_true h), hc]

/-- **The point of attachment differs from the projections of the marks.** On the cylinder to
which a component `v` that is not a cylinder is attached, the point of attachment of `v` is not
the projection of either mark. -/
theorem attachmentPoint_ne_pointToward {v : D.V} (hv : v ∉ range D.cylinders) (l : Fin 2) :
    D.attachmentPoint v ≠ D.pointToward (D.attachedCylinder v) l := by
  obtain ⟨e, hs, he⟩ := D.exists_crosses_attachedCylinder hv
  rw [D.attachmentPoint_eq_flagPoint hs he, ne_comm, Ne, TreeCurve.pointToward_eq_flagPoint_iff hs]
  intro hl
  -- The branch `e` would be crossed in both directions from the mark to `v`.
  have hm := D.isBetween_fst_marking_attachedCylinder v l
  exact (hm.crosses_of_crosses_right he).not_crosses_rev
    (hm.crosses_of_crosses_left (SerreGraph.crosses_rev.2 hl))

/-- The point of attachment of a component that is not a cylinder is not `0`. -/
theorem attachmentPoint_ne_zero {v : D.V} (hv : v ∉ range D.cylinders) :
    D.attachmentPoint v ≠ ((0 : ℂ) : OnePoint ℂ) := by
  simpa [← cylinders_attachedIndex] using D.attachmentPoint_ne_pointToward hv 0

/-- The point of attachment of a component that is not a cylinder is not `∞`. -/
theorem attachmentPoint_ne_infty {v : D.V} (hv : v ∉ range D.cylinders) :
    D.attachmentPoint v ≠ ∞ := by
  simpa [← cylinders_attachedIndex] using D.attachmentPoint_ne_pointToward hv 1

/-- **The point of attachment is a nonzero complex number.** -/
theorem exists_attachmentPoint_eq_coe {v : D.V} (hv : v ∉ range D.cylinders) :
    ∃ z : ℂ, z ≠ 0 ∧ D.attachmentPoint v = z := by
  obtain ⟨z, hz⟩ := OnePoint.ne_infty_iff_exists.1 (D.attachmentPoint_ne_infty hv)
  exact ⟨z, by rintro rfl; exact D.attachmentPoint_ne_zero hv hz.symm, hz.symm⟩

/-- **A component next to a cylinder is attached to it.** If a branch `e` of the dual tree goes
from a cylinder to a component that is not a cylinder, that component is attached to the source
of `e`. -/
theorem attachedCylinder_tgt_of_src_mem_range {e : (serreGraph D.data).E}
    (hs : (serreGraph D.data).src e ∈ range D.cylinders)
    (ht : (serreGraph D.data).tgt e ∉ range D.cylinders) :
    D.attachedCylinder ((serreGraph D.data).tgt e) = (serreGraph D.data).src e := by
  have hsb := D.mem_range_cylinders_iff.1 hs
  -- From the component of either mark, the path to the target of `e` goes through `e`.
  have hl (l : Fin 2) : (serreGraph D.data).IsBetween (D.marking.point l).1
      ((serreGraph D.data).src e) ((serreGraph D.data).tgt e) := by
    refine ((D.isTree.isAcyclic.crosses_or_crosses (D.isTree.isAcyclic.crosses_src_tgt e)
      (D.isTree.nonempty_path _ (D.marking.point l).1)).resolve_left fun h ↦ ht ?_).isBetween_src
    refine D.mem_range_cylinders_iff.2 ?_
    fin_cases l
    · exact hsb.trans_left h.isBetween_tgt.symm
    · exact (hsb.symm.trans_left h.isBetween_tgt.symm).symm
  exact D.attachedCylinder_eq_of_isBetween hsb (hl 0) (hl 1)

/-- **A component next to a cylinder is attached at the flag point of the node.** If a branch `e`
of the dual tree goes from a cylinder to a component that is not a cylinder, the point of
attachment of that component is the flag point of `e`, on the source of `e`. -/
theorem attachmentPoint_tgt_of_src_mem_range {e : (serreGraph D.data).E}
    (hs : (serreGraph D.data).src e ∈ range D.cylinders)
    (ht : (serreGraph D.data).tgt e ∉ range D.cylinders) :
    D.attachmentPoint ((serreGraph D.data).tgt e) = (flagPoint D.data e).2 := by
  have hc := D.attachedCylinder_tgt_of_src_mem_range hs ht
  exact D.attachmentPoint_eq_flagPoint hc.symm (hc ▸ D.isTree.isAcyclic.crosses_src_tgt e)

/-- A step of `attachedCylinder_tgt` and `attachmentPoint_tgt`: when the paths from the
components of both marks to the target of a branch `e` go through `e`, the two ends of `e` are
attached to the same cylinder, and at the same point if the source of `e` is not a cylinder. -/
private theorem attached_tgt_of_crosses {e : (serreGraph D.data).E}
    (h : ∀ l : Fin 2, (serreGraph D.data).Crosses (D.marking.point l).1
      ((serreGraph D.data).tgt e) e) :
    D.attachedCylinder ((serreGraph D.data).tgt e) = D.attachedCylinder ((serreGraph D.data).src e)
      ∧ ((serreGraph D.data).src e ∉ range D.cylinders →
        D.attachmentPoint ((serreGraph D.data).tgt e) =
          D.attachmentPoint ((serreGraph D.data).src e)) := by
  have hm (l : Fin 2) := (h l).isBetween_src.trans_left
    (D.isBetween_fst_marking_attachedCylinder ((serreGraph D.data).src e) l)
  have hc := D.attachedCylinder_eq_of_isBetween (D.isBetween_attachedCylinder _) (hm 0) (hm 1)
  refine ⟨hc, fun hv ↦ ?_⟩
  obtain ⟨f, hfs, hf⟩ := D.exists_crosses_attachedCylinder hv
  have hst := (h 0).isBetween_src.trans_left_right
    (D.isBetween_fst_marking_attachedCylinder ((serreGraph D.data).src e) 0)
  rw [D.attachmentPoint_eq_flagPoint hfs hf]
  exact D.attachmentPoint_eq_flagPoint (hfs.trans hc.symm) (hc ▸ hst.crosses_of_crosses_left hf)

/-- A step of `attachedCylinder_tgt` and `attachmentPoint_tgt`: the two ends of a branch out of a
component that is not a cylinder are attached to the same cylinder, and at the same point if
neither is a cylinder. -/
private theorem attached_tgt {e : (serreGraph D.data).E}
    (hs : (serreGraph D.data).src e ∉ range D.cylinders) :
    D.attachedCylinder ((serreGraph D.data).tgt e) = D.attachedCylinder ((serreGraph D.data).src e)
      ∧ ((serreGraph D.data).tgt e ∉ range D.cylinders →
        D.attachmentPoint ((serreGraph D.data).tgt e) =
          D.attachmentPoint ((serreGraph D.data).src e)) := by
  -- For each mark, the dart `e` leads toward the mark or away from it.
  have hor (l : Fin 2) := D.isTree.isAcyclic.crosses_or_crosses
    (D.isTree.isAcyclic.crosses_src_tgt e)
    (D.isTree.nonempty_path _ (D.marking.point l).1)
  -- It cannot lead toward one mark and away from the other, since its source is not a cylinder.
  have hmix (l l' : Fin 2) (hll' : l ≠ l')
      (h : (serreGraph D.data).Crosses (D.marking.point l).1 ((serreGraph D.data).tgt e) e)
      (h' : (serreGraph D.data).Crosses ((serreGraph D.data).src e) (D.marking.point l').1 e) :
      False := by
    rcases D.isTree.isAcyclic.crosses_or_crosses h (D.isTree.nonempty_path _
      (D.marking.point l').1) with h'' | h''
    · refine hs (D.mem_range_cylinders_iff.2 ?_)
      fin_cases l <;> fin_cases l'
      exacts [absurd rfl hll', h''.isBetween_src, h''.isBetween_src.symm, absurd rfl hll']
    · exact h''.not_crosses_rev (SerreGraph.crosses_rev.2 h')
  rcases hor 0 with h0 | h0 <;> rcases hor 1 with h1 | h1
  · -- The dart `e` leads toward both marks: apply the first step to its reverse.
    have h (l : Fin 2) : (serreGraph D.data).Crosses (D.marking.point l).1
        ((serreGraph D.data).tgt ((serreGraph D.data).rev e)) ((serreGraph D.data).rev e) := by
      rw [SerreGraph.tgt_rev]
      fin_cases l
      exacts [SerreGraph.crosses_rev.2 h0, SerreGraph.crosses_rev.2 h1]
    have := D.attached_tgt_of_crosses h
    rw [SerreGraph.tgt_rev, SerreGraph.src_rev] at this
    exact ⟨this.1.symm, fun ht ↦ (this.2 ht).symm⟩
  · exact (hmix 1 0 (by decide) h1 h0).elim
  · exact (hmix 0 1 (by decide) h0 h1).elim
  · exact (D.attached_tgt_of_crosses fun l ↦ by fin_cases l; exacts [h0, h1]).imp_right
      fun h _ ↦ h hs

/-- **Neighbouring components are attached to the same cylinder.** The two ends of a branch `e`
of the dual tree out of a component that is not a cylinder are attached to the same cylinder. -/
theorem attachedCylinder_tgt {e : (serreGraph D.data).E}
    (hs : (serreGraph D.data).src e ∉ range D.cylinders) :
    D.attachedCylinder ((serreGraph D.data).tgt e) =
      D.attachedCylinder ((serreGraph D.data).src e) :=
  (D.attached_tgt hs).1

/-- **Neighbouring components in a tree of spheres have the same point of attachment.** If
neither end of a branch `e` of the dual tree is a cylinder, both are attached at the same
point. -/
theorem attachmentPoint_tgt {e : (serreGraph D.data).E}
    (hs : (serreGraph D.data).src e ∉ range D.cylinders)
    (ht : (serreGraph D.data).tgt e ∉ range D.cylinders) :
    D.attachmentPoint ((serreGraph D.data).tgt e) =
      D.attachmentPoint ((serreGraph D.data).src e) :=
  (D.attached_tgt hs).2 ht

/-! ### The domain with one cylinder -/

/-- **The domain with one cylinder**: one component and no node, with `x⁻` at `0` and `x⁺` at
`∞`; its tree of spheres is that of the configuration
`Function.Embedding.embFinTwo (OnePoint.coe_ne_infty 0)` of the points `0` and `∞`. -/
def single : TrajectoryDomain where
  toTreeCurve := TreeCurve.ofConfig (Function.Embedding.embFinTwo (OnePoint.coe_ne_infty 0))
  pointToward_zero_of_isBetween v _ := TreeCurve.pointToward_ofConfig _ v 0
  pointToward_one_of_isBetween v _ := TreeCurve.pointToward_ofConfig _ v 1

/-- The tree of spheres of the domain with one cylinder is that of the configuration of the
points `0` and `∞`. -/
@[simp]
theorem toTreeCurve_single : single.toTreeCurve =
    TreeCurve.ofConfig (Function.Embedding.embFinTwo (OnePoint.coe_ne_infty (0 : ℂ))) :=
  (rfl)

/-- The domain with one cylinder has one component. -/
instance : Unique single.V :=
  inferInstanceAs
    (Unique (TreeCurve.ofConfig (Function.Embedding.embFinTwo (OnePoint.coe_ne_infty (0 : ℂ)))).V)

/-- The domain with one cylinder has no node. -/
instance : IsEmpty single.Flag :=
  inferInstanceAs (IsEmpty
    (TreeCurve.ofConfig (Function.Embedding.embFinTwo (OnePoint.coe_ne_infty (0 : ℂ)))).Flag)

/-- On the domain with one cylinder, the mark of `0` is the point `0` of its only component. -/
@[simp]
theorem marking_point_single_zero :
    single.marking.point 0 = ⟨default, ((0 : ℂ) : OnePoint ℂ)⟩ :=
  TreeCurve.marking_point_ofConfig _ 0

/-- On the domain with one cylinder, the mark of `1` is the point `∞` of its only component. -/
@[simp]
theorem marking_point_single_one : single.marking.point 1 = ⟨default, ∞⟩ :=
  TreeCurve.marking_point_ofConfig _ 1

/-- The domain with one cylinder has no node between cylinders. -/
@[simp]
theorem length_single : single.length = 0 := by
  rw [length_def]
  exact (SerreGraph.dist_eq_zero_iff (single.isTree.nonempty_path _ _)).2
    (Subsingleton.elim (α := single.V) _ _)

end TrajectoryDomain

end SymplecticGeometry.Floer

end
