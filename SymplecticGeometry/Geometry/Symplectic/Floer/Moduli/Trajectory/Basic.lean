/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Data.Fin.Tuple.Embedding
public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Tree.PointToward
import SymplecticGeometry.AlgebraicGeometry.Curves.NodalGluing.Basic
import SymplecticGeometry.AlgebraicGeometry.Curves.NodalGluing.SerreGraph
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
form trees of spheres attached to the cylinders. Stability is not asked. Removing the classes of
the points `0` and `∞` of the cylinders, that is the two marks and the nodes between consecutive
cylinders, leaves the punctured domain `C°`, an open subset of the glued curve.

## Main definitions

* `SymplecticGeometry.Floer.TrajectoryDomain`: the domain of a Floer trajectory.
* `SymplecticGeometry.Floer.TrajectoryDomain.length`: the distance in the dual tree between the
  components of `x⁻` and `x⁺`, the number of nodes that join consecutive cylinders.
* `SymplecticGeometry.Floer.TrajectoryDomain.cylinders`: the cylinders in their order from `x⁻`
  to `x⁺`, indexed by `Fin (length + 1)`.
* `SymplecticGeometry.Floer.TrajectoryDomain.punctured`: the punctured domain `C°`.
* `SymplecticGeometry.Floer.TrajectoryDomain.attachedCylinder` and
  `SymplecticGeometry.Floer.TrajectoryDomain.attachedIndex`: the cylinder to which a component is
  attached, and its index. It is the median in the dual tree of the component and of the
  components of `x⁻` and `x⁺` (Tau Ceti's `TauCeti.SerreGraph.IsTree.existsUnique_isBetween`).
* `SymplecticGeometry.Floer.TrajectoryDomain.attachmentPoint`: for a component that is not a
  cylinder, the point of its attached cylinder at which the branch of the dual tree leading to the
  component leaves that cylinder.
* `SymplecticGeometry.Floer.TrajectoryDomain.single`: the domain with one component, `x⁻` at `0`
  and `x⁺` at `∞`.
* `SymplecticGeometry.Floer.TrajectoryDomain.breakBranch` and
  `SymplecticGeometry.Floer.TrajectoryDomain.breakNode`: for consecutive cylinders, a chosen branch
  over the node that joins them, from the first to the second, and that node.

## Main results

* `SymplecticGeometry.Floer.TrajectoryDomain.mem_range_cylinders_iff`: the cylinders are the
  components between those of `x⁻` and `x⁺`.
* `SymplecticGeometry.Floer.TrajectoryDomain.isBetween_fst_marking_zero_cylinders_of_le`,
  `SymplecticGeometry.Floer.TrajectoryDomain.isBetween_cylinders_fst_marking_one_of_le` and
  `SymplecticGeometry.Floer.TrajectoryDomain.dist_cylinders_of_le`: for `i ≤ j`, the cylinder `i`
  is between the component of `x⁻` and the cylinder `j`, the cylinder `j` is between the cylinder
  `i` and the component of `x⁺`, and the two are at distance `j - i`.
* `SymplecticGeometry.Floer.TrajectoryDomain.exists_cylinders_eq_of_isBetween`: a component
  between two cylinders is a cylinder between them, so the cylinders form a convex set of the dual
  tree (`SymplecticGeometry.Floer.TrajectoryDomain.isConvex_range_cylinders`).
* `SymplecticGeometry.Floer.TrajectoryDomain.cylinders_injective`,
  `SymplecticGeometry.Floer.TrajectoryDomain.cylinders_zero` and
  `SymplecticGeometry.Floer.TrajectoryDomain.cylinders_last`: the cylinders are distinct, the first
  carries `x⁻` and the last `x⁺`.
* `SymplecticGeometry.Floer.TrajectoryDomain.exists_node_cylinders`: consecutive cylinders are
  joined by a node, which glues the point `∞` of the one to the point `0` of the next.
* `SymplecticGeometry.Floer.TrajectoryDomain.crosses_cylinders_iff`: the branches crossed between
  two cylinders are the branches of the breaks between them.
* `SymplecticGeometry.Floer.TrajectoryDomain.eq_breakBranch_of_src_tgt`: a branch from the
  cylinder `l` to the cylinder `l + 1` is the branch of the break `l`;
  `SymplecticGeometry.Floer.TrajectoryDomain.exists_breakNode_eq_of_attachedIndex_ne`: a node
  between components attached to cylinders of different indices is a break.
* `SymplecticGeometry.Floer.TrajectoryDomain.zero_mem_specialPoints_cylinders` and
  `SymplecticGeometry.Floer.TrajectoryDomain.infty_mem_specialPoints_cylinders`: `0` and `∞` are
  special points of every cylinder; when all components are cylinders, they are the only ones
  (`SymplecticGeometry.Floer.TrajectoryDomain.notMem_specialPoints_of_surjective_cylinders`,
  `SymplecticGeometry.Floer.TrajectoryDomain.specialPoints_of_surjective_cylinders`).
* `SymplecticGeometry.Floer.TrajectoryDomain.marking_point_zero` and
  `SymplecticGeometry.Floer.TrajectoryDomain.marking_point_one`: `x⁻` is the point `0` of the first
  cylinder and `x⁺` the point `∞` of the last. So a component that is not a cylinder carries no
  mark, and has at most as many special points as darts of the dual tree issuing from it
  (`SymplecticGeometry.Floer.TrajectoryDomain.encard_specialPoints_le_degree`).
* `SymplecticGeometry.Floer.TrajectoryDomain.card_range_cylinders`: there are `length + 1`
  cylinders.
* `SymplecticGeometry.Floer.TrajectoryDomain.mk_eq_mk_cylinders_zero_iff` and
  `SymplecticGeometry.Floer.TrajectoryDomain.mk_eq_mk_cylinders_infty_iff`: the only point glued
  to the point `0` (or `∞`) of a cylinder is the point `∞` of the cylinder before (or `0` of the
  next), if there is one; at the ends, where the point is a mark, no other point is glued to it.
* `SymplecticGeometry.Floer.TrajectoryDomain.mk_mem_punctured_iff`: the punctured domain, by
  representatives.
* `SymplecticGeometry.Floer.TrajectoryDomain.mem_nodeSet_or_eq_mk_marking_point_of_notMem_punctured`
  says that the points outside the punctured domain are nodes or the marks `x⁻` and `x⁺`; so a
  mark of any other marking that is neither of these lies in the punctured domain
  (`SymplecticGeometry.Floer.TrajectoryDomain.mk_point_mem_punctured`).
* `SymplecticGeometry.Floer.TrajectoryDomain.normalizationMap`: a map on the punctured domain,
  read on the normalization, with a given value at the points outside the punctured domain;
  `SymplecticGeometry.Floer.TrajectoryDomain.comp_normalizationMap` composes it with a map.
* `SymplecticGeometry.Floer.TrajectoryDomain.mk_mem_punctured_of_notMem_range` and
  `SymplecticGeometry.Floer.TrajectoryDomain.mk_coe_mem_punctured`: the components that are not
  cylinders, and the points of `ℂ \ {0}` of every component, lie in the punctured domain; so do
  the points that are not special
  (`SymplecticGeometry.Floer.TrajectoryDomain.mk_mem_punctured_of_notMem_specialPoints`).
* `SymplecticGeometry.Floer.TrajectoryDomain.attachedCylinder_cylinders`: a cylinder is attached
  to itself.
* `SymplecticGeometry.Floer.TrajectoryDomain.le_attachedIndex_iff` and
  `SymplecticGeometry.Floer.TrajectoryDomain.attachedIndex_le_iff`: a component is attached to a
  cylinder of index at least `i` (at most `j`) exactly when the cylinder `i` (`j`) lies between
  the component of `x⁻` (`x⁺`) and it.
* `SymplecticGeometry.Floer.TrajectoryDomain.attachedCylinder_tgt` and
  `SymplecticGeometry.Floer.TrajectoryDomain.attachmentPoint_tgt`: the two components joined by a
  node, the first not a cylinder, are attached to the same cylinder, and at the same point when
  neither is a cylinder.
* `SymplecticGeometry.Floer.TrajectoryDomain.attachedCylinder_tgt_of_src_mem_range` and
  `SymplecticGeometry.Floer.TrajectoryDomain.attachmentPoint_tgt_of_src_mem_range`: a component
  that is not a cylinder, joined by a node to a cylinder, is attached to that cylinder at the flag
  point of the node.
* `SymplecticGeometry.Floer.TrajectoryDomain.attachedCylinder_flagPoint_not`: the two sides of a
  node in the punctured domain are attached to the same cylinder.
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

/-- Two trajectory domains with the same tree of spheres are equal. -/
theorem toTreeCurve_injective : Function.Injective TrajectoryDomain.toTreeCurve := by
  rintro ⟨C, _, _⟩ ⟨C', _, _⟩ (rfl : C = C')
  rfl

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

/-- For `i ≤ j`, the cylinder `i` lies between the component of `x⁻` and the cylinder `j`. -/
theorem isBetween_fst_marking_zero_cylinders_of_le {i j : Fin (D.length + 1)} (hij : i ≤ j) :
    (serreGraph D.data).IsBetween (D.marking.point 0).1 (D.cylinders i) (D.cylinders j) := by
  obtain ⟨x, hx, hxi⟩ := SerreGraph.exists_isBetween_and_dist_eq (n := i)
    (D.isBetween_cylinders j).nonempty_path_left (by rw [dist_cylinders]; exact hij)
  rwa [D.cylinders_eq_of_isBetween ((D.isBetween_cylinders j).trans_left hx) hxi]

/-- For `i ≤ j`, the cylinder `j` lies between the cylinder `i` and the component of `x⁺`. -/
theorem isBetween_cylinders_fst_marking_one_of_le {i j : Fin (D.length + 1)} (hij : i ≤ j) :
    (serreGraph D.data).IsBetween (D.cylinders i) (D.cylinders j) (D.marking.point 1).1 :=
  (D.isBetween_cylinders j).trans_left_right (D.isBetween_fst_marking_zero_cylinders_of_le hij)

/-- For `i ≤ j ≤ k`, the cylinder `j` lies between the cylinders `i` and `k`. -/
theorem isBetween_cylinders_of_le {i j k : Fin (D.length + 1)} (hij : i ≤ j) (hjk : j ≤ k) :
    (serreGraph D.data).IsBetween (D.cylinders i) (D.cylinders j) (D.cylinders k) :=
  (D.isBetween_fst_marking_zero_cylinders_of_le hjk).trans_left_right
    (D.isBetween_fst_marking_zero_cylinders_of_le hij)

/-- For `i ≤ j`, the cylinders `i` and `j` are at distance `j - i`. -/
theorem dist_cylinders_of_le {i j : Fin (D.length + 1)} (hij : i ≤ j) :
    (serreGraph D.data).dist (D.cylinders i) (D.cylinders j) = j - i := by
  have := (D.isBetween_fst_marking_zero_cylinders_of_le hij).dist_add_dist
  rw [dist_cylinders, dist_cylinders] at this
  lia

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

/-- **A component between two cylinders is a cylinder.** For `i ≤ j`, a component `v` between the
cylinders `i` and `j` is the cylinder `k`, for some `i ≤ k ≤ j` at distance `k - i` from the
cylinder `i`. -/
theorem exists_cylinders_eq_of_isBetween {i j : Fin (D.length + 1)} (hij : i ≤ j) {v : D.V}
    (hv : (serreGraph D.data).IsBetween (D.cylinders i) v (D.cylinders j)) :
    ∃ k, i ≤ k ∧ k ≤ j ∧ (k : ℕ) = i + (serreGraph D.data).dist (D.cylinders i) v ∧
      D.cylinders k = v := by
  have h0 := (D.isBetween_fst_marking_zero_cylinders_of_le hij).trans_right hv
  obtain ⟨⟨k, hk⟩, hkv⟩ := D.mem_range_cylinders_iff.2 ((D.isBetween_cylinders j).trans_left h0)
  have hd := (D.isBetween_fst_marking_zero_cylinders_of_le hij).dist_add_dist
  have hd0 := h0.dist_add_dist
  have hdv := hv.dist_add_dist
  have hk' := D.dist_cylinders ⟨k, hk⟩
  rw [dist_cylinders, dist_cylinders] at hd
  rw [dist_cylinders] at hd0
  rw [hkv] at hk'
  refine ⟨⟨k, hk⟩, Fin.le_def.2 ?_, Fin.le_def.2 ?_, ?_, hkv⟩
  all_goals lia

/-- The cylinders of a trajectory domain form a convex set of its dual tree. -/
theorem isConvex_range_cylinders : (serreGraph D.data).IsConvex (range D.cylinders) := by
  refine D.isTree.isAcyclic.isConvex_iff_forall_isBetween.2 ?_
  rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ v hv
  rcases le_total i j with hij | hij
  · obtain ⟨k, -, -, -, hk⟩ := D.exists_cylinders_eq_of_isBetween hij hv
    exact ⟨k, hk⟩
  · obtain ⟨k, -, -, -, hk⟩ := D.exists_cylinders_eq_of_isBetween hij hv.symm
    exact ⟨k, hk⟩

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

/-! ### The breaks -/

/-- **The branch of a break.** A branch over the node between the cylinders `j` and `j + 1`, from
the cylinder `j` to the cylinder `j + 1`, whose flag points are `∞` on the first and `0` on the
second (`TrajectoryDomain.exists_node_cylinders`). -/
def breakBranch (j : Fin D.length) : (serreGraph D.data).E :=
  (D.exists_node_cylinders j).choose

/-- The properties of `TrajectoryDomain.exists_node_cylinders`, for the branch of the break `j`. -/
theorem breakBranch_spec (j : Fin D.length) :
    (serreGraph D.data).Crosses (D.marking.point 0).1 (D.marking.point 1).1 (D.breakBranch j) ∧
      (serreGraph D.data).src (D.breakBranch j) = D.cylinders j.castSucc ∧
      (serreGraph D.data).tgt (D.breakBranch j) = D.cylinders j.succ ∧
      (flagPoint D.data (D.breakBranch j)).2 = ∞ ∧
      (flagPoint D.data ((serreGraph D.data).rev (D.breakBranch j))).2 =
        ((0 : ℂ) : OnePoint ℂ) :=
  (D.exists_node_cylinders j).choose_spec

/-- **The node of a break.** The node between the cylinders `j` and `j + 1`. -/
def breakNode (j : Fin D.length) : D.Flag :=
  (D.breakBranch j).1

theorem breakNode_def (j : Fin D.length) : D.breakNode j = (D.breakBranch j).1 :=
  (rfl)

/-- The branch of the break `j` starts at the cylinder `j`. -/
theorem src_breakBranch (j : Fin D.length) :
    (serreGraph D.data).src (D.breakBranch j) = D.cylinders j.castSucc :=
  (D.breakBranch_spec j).2.1

/-- The branch of the break `j` ends at the cylinder `j + 1`. -/
theorem tgt_breakBranch (j : Fin D.length) :
    (serreGraph D.data).tgt (D.breakBranch j) = D.cylinders j.succ :=
  (D.breakBranch_spec j).2.2.1

/-- The flag point of the branch of the break `j` is the point `∞` of the cylinder `j`. -/
theorem flagPoint_breakBranch (j : Fin D.length) :
    flagPoint D.data (D.breakBranch j) = ⟨D.cylinders j.castSucc, ∞⟩ := by
  rw [flagPoint_eq_mk_of_serreGraph_src_eq (D.src_breakBranch j), (D.breakBranch_spec j).2.2.2.1]

/-- The flag point of the reverse of the branch of the break `j` is the point `0` of the cylinder
`j + 1`. -/
theorem flagPoint_rev_breakBranch (j : Fin D.length) :
    flagPoint D.data ((serreGraph D.data).rev (D.breakBranch j)) =
      ⟨D.cylinders j.succ, ((0 : ℂ) : OnePoint ℂ)⟩ := by
  have hs : (serreGraph D.data).src ((serreGraph D.data).rev (D.breakBranch j)) =
      D.cylinders j.succ := by
    rw [SerreGraph.src_rev, tgt_breakBranch]
  rw [flagPoint_eq_mk_of_serreGraph_src_eq hs, (D.breakBranch_spec j).2.2.2.2]

/-- Different breaks have different nodes. -/
theorem breakNode_injective : Function.Injective D.breakNode := by
  intro j k hjk
  rw [breakNode_def, breakNode_def] at hjk
  rcases serreGraph_eq_or_eq_rev_of_fst_eq hjk with h | h
  · have := congrArg (serreGraph D.data).src h
    rw [src_breakBranch, src_breakBranch] at this
    exact Fin.castSucc_injective _ (D.cylinders_injective this)
  · have h₁ := congrArg (serreGraph D.data).src h
    have h₂ := congrArg (serreGraph D.data).tgt h
    rw [SerreGraph.src_rev, src_breakBranch, tgt_breakBranch] at h₁
    rw [SerreGraph.tgt_rev, src_breakBranch, tgt_breakBranch] at h₂
    have h₁ := congrArg Fin.val (D.cylinders_injective h₁)
    have h₂ := congrArg Fin.val (D.cylinders_injective h₂)
    simp only [Fin.val_castSucc, Fin.val_succ] at h₁ h₂
    omega

/-- Different breaks have different branches. -/
theorem breakBranch_injective : Function.Injective D.breakBranch :=
  Function.Injective.of_comp (f := Prod.fst) fun _ _ hj ↦ D.breakNode_injective <| by
    rwa [breakNode_def, breakNode_def]

/-- **A break has only one branch from the component of `x⁻` to that of `x⁺`.** A branch crossed
from the component of `x⁻` to that of `x⁺` whose source is the cylinder `j` is the branch of the
break `j`. -/
theorem eq_breakBranch_of_crosses {j : Fin D.length} {e : (serreGraph D.data).E}
    (he : (serreGraph D.data).Crosses (D.marking.point 0).1 (D.marking.point 1).1 e)
    (hs : (serreGraph D.data).src e = D.cylinders j.castSucc) : e = D.breakBranch j :=
  D.isTree.isAcyclic.eq_of_crosses_of_src_eq he (D.breakBranch_spec j).1
    (hs.trans (D.src_breakBranch j).symm)

/-- **The branches between two cylinders.** For `i ≤ i'`, the branches crossed from the cylinder
`i` to the cylinder `i'` are the branches of the breaks `l` with `i ≤ l < i'`. -/
theorem crosses_cylinders_iff {i i' : Fin (D.length + 1)} (hii' : i ≤ i')
    {e : (serreGraph D.data).E} :
    (serreGraph D.data).Crosses (D.cylinders i) (D.cylinders i') e ↔
      ∃ l : Fin D.length, i ≤ l.castSucc ∧ l.castSucc < i' ∧ D.breakBranch l = e := by
  have hb {l : Fin D.length} (h1 : i ≤ l.castSucc) (h2 : l.castSucc < i') :
      (serreGraph D.data).Crosses (D.cylinders i) (D.cylinders i') (D.breakBranch l) := by
    refine SerreGraph.crosses_iff.2 ⟨?_, ?_, ?_⟩
    · rw [src_breakBranch]
      exact D.isBetween_cylinders_of_le h1 h2.le
    · rw [tgt_breakBranch]
      exact D.isBetween_cylinders_of_le (h1.trans (Fin.castSucc_le_succ l))
        (Fin.castSucc_lt_iff_succ_le.1 h2)
    · rw [src_breakBranch, tgt_breakBranch, D.dist_cylinders_of_le h1,
        D.dist_cylinders_of_le (h1.trans (Fin.castSucc_le_succ l))]
      simp only [Fin.le_def, Fin.val_castSucc] at h1
      simp only [Fin.val_succ, Fin.val_castSucc]
      omega
  refine ⟨fun he ↦ ?_, fun ⟨l, h1, h2, hl⟩ ↦ hl ▸ hb h1 h2⟩
  obtain ⟨k, hik, hki', hk, hks⟩ := D.exists_cylinders_eq_of_isBetween hii' he.isBetween_src
  have ht := he.dist_tgt
  have hd := he.isBetween_tgt.dist_add_dist
  rw [D.dist_cylinders_of_le hii'] at hd
  have hlt : (k : ℕ) < i' := by
    simp only [Fin.le_def] at hik hki'
    omega
  refine ⟨⟨k, by omega⟩, hik, Fin.lt_def.2 hlt, ?_⟩
  refine D.isTree.isAcyclic.eq_of_crosses_of_src_eq (hb hik (Fin.lt_def.2 hlt)) he ?_
  rw [src_breakBranch, ← hks]
  exact congrArg D.cylinders (Fin.ext (Fin.val_castSucc _))

/-- **The branch from a cylinder to the next is that of the break.** A branch of the dual tree
from the cylinder `l` to the cylinder `l + 1` is the branch of the break `l`. -/
theorem eq_breakBranch_of_src_tgt {l : Fin D.length} {e : (serreGraph D.data).E}
    (hs : (serreGraph D.data).src e = D.cylinders l.castSucc)
    (ht : (serreGraph D.data).tgt e = D.cylinders l.succ) : e = D.breakBranch l :=
  D.isTree.isAcyclic.eq_of_src_eq_of_tgt_eq (hs.trans (D.src_breakBranch l).symm)
    (ht.trans (D.tgt_breakBranch l).symm)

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

/-- **The special points of a sphere component are node points.** A component `v` that is not a
cylinder has at most as many special points as darts of the dual tree issuing from it, since the
marks lie on cylinders. -/
theorem encard_specialPoints_le_degree {v : D.V} (hv : v ∉ range D.cylinders) :
    (D.marking.specialPoints v).encard ≤ (serreGraph D.data).degree v :=
  Marking.encard_specialPoints_le_degree fun l h ↦ hv <| by
    match l with
    | 0 => exact ⟨0, by rw [← h, D.marking_point_zero]⟩
    | 1 => exact ⟨Fin.last _, by rw [← h, D.marking_point_one]⟩

/-- There are `length + 1` cylinders. -/
theorem card_range_cylinders : Nat.card (range D.cylinders) = D.length + 1 := by
  rw [Nat.card_range_of_injective D.cylinders_injective, Nat.card_eq_fintype_card,
    Fintype.card_fin]

/-! ### The punctured domain -/

/-- **The node between consecutive cylinders, by its flag points.** For `i < length`, some branch
`e` of a node has as flag point the point `∞` of the `i`-th cylinder, and the other branch
`(e.1, !e.2)` of the same node has the point `0` of the next cylinder. -/
theorem exists_flagPoint_eq_cylinders (i : Fin D.length) :
    ∃ e : D.Flag × Bool,
      flagPoint D.data e = ⟨D.cylinders i.castSucc, ∞⟩ ∧
      flagPoint D.data (e.1, !e.2) = ⟨D.cylinders i.succ, ((0 : ℂ) : OnePoint ℂ)⟩ := by
  obtain ⟨e, -, hs, ht, hinf, h0⟩ := D.exists_node_cylinders i
  exact ⟨e, Sigma.ext hs (heq_of_eq hinf), Sigma.ext ht (heq_of_eq h0)⟩

/-- **The points glued to the point `0` of a cylinder.** A point of the normalization has the
same class as the point `0` of the `i`-th cylinder exactly when it is that point, or when `i` is
not the first index and it is the point `∞` of the cylinder before. -/
theorem mk_eq_mk_cylinders_zero_iff {x : Σ _ : D.V, OnePoint ℂ} {i : Fin (D.length + 1)} :
    Quotient.mk (gluedRelSetoid D.data) x =
        Quotient.mk _ ⟨D.cylinders i, ((0 : ℂ) : OnePoint ℂ)⟩ ↔
      x = ⟨D.cylinders i, ((0 : ℂ) : OnePoint ℂ)⟩ ∨
        ∃ j : Fin D.length, j.succ = i ∧ x = ⟨D.cylinders j.castSucc, ∞⟩ := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · induction i using Fin.cases with
    | zero =>
      rw [← marking_point_zero] at h ⊢
      exact .inl ((D.marking.mk_eq_mk_point_iff _ _).1 h)
    | succ j =>
      obtain ⟨e, he, he'⟩ := D.exists_flagPoint_eq_cylinders j
      rw [← he'] at h ⊢
      refine (mk_eq_mk_flagPoint_iff.1 h).imp_right fun hx ↦ ⟨j, rfl, ?_⟩
      rw [hx, ← he, Bool.not_not]
  · rintro (rfl | ⟨j, rfl, rfl⟩)
    · rfl
    · obtain ⟨e, he, he'⟩ := D.exists_flagPoint_eq_cylinders j
      rw [← he', ← he, mk_eq_mk_flagPoint_iff, Bool.not_not]
      exact .inr rfl

/-- **The points glued to the point `∞` of a cylinder.** A point of the normalization has the
same class as the point `∞` of the `i`-th cylinder exactly when it is that point, or when `i` is
not the last index and it is the point `0` of the next cylinder. -/
theorem mk_eq_mk_cylinders_infty_iff {x : Σ _ : D.V, OnePoint ℂ} {i : Fin (D.length + 1)} :
    Quotient.mk (gluedRelSetoid D.data) x = Quotient.mk _ ⟨D.cylinders i, ∞⟩ ↔
      x = ⟨D.cylinders i, ∞⟩ ∨
        ∃ j : Fin D.length, j.castSucc = i ∧ x = ⟨D.cylinders j.succ, ((0 : ℂ) : OnePoint ℂ)⟩ := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · induction i using Fin.lastCases with
    | last =>
      rw [← marking_point_one] at h ⊢
      exact .inl ((D.marking.mk_eq_mk_point_iff _ _).1 h)
    | cast j =>
      obtain ⟨e, he, he'⟩ := D.exists_flagPoint_eq_cylinders j
      rw [← he] at h ⊢
      exact (mk_eq_mk_flagPoint_iff.1 h).imp_right fun hx ↦ ⟨j, rfl, hx.trans he'⟩
  · rintro (rfl | ⟨j, rfl, rfl⟩)
    · rfl
    · obtain ⟨e, he, he'⟩ := D.exists_flagPoint_eq_cylinders j
      rw [← he, ← he', mk_eq_mk_flagPoint_iff]
      exact .inr rfl

/-- **The punctured domain** `C°`: the glued curve without the classes of the points `0` and `∞`
of the cylinders. These are the marks `x⁻` and `x⁺` (`marking_point_zero`, `marking_point_one`)
and the nodes between consecutive cylinders (`exists_flagPoint_eq_cylinders`). It is open, since
finitely many points of a Hausdorff space are removed. -/
def punctured : TopologicalSpace.Opens (GluedCurve D.data) where
  carrier := (range (fun i ↦ Quotient.mk (gluedRelSetoid D.data)
      ⟨D.cylinders i, ((0 : ℂ) : OnePoint ℂ)⟩) ∪
    range (fun i ↦ Quotient.mk (gluedRelSetoid D.data) ⟨D.cylinders i, ∞⟩))ᶜ
  is_open' := ((finite_range _).union (finite_range _)).isClosed.isOpen_compl

/-- The punctured domain is the complement of the classes of the points `0` and `∞` of the
cylinders. -/
@[simp]
theorem coe_punctured : (D.punctured : Set (GluedCurve D.data)) =
    (range (fun i ↦ Quotient.mk (gluedRelSetoid D.data)
        ⟨D.cylinders i, ((0 : ℂ) : OnePoint ℂ)⟩) ∪
      range (fun i ↦ Quotient.mk (gluedRelSetoid D.data) ⟨D.cylinders i, ∞⟩))ᶜ :=
  (rfl)

/-- A point lies in the punctured domain exactly when it is neither the class of the point `0`
nor that of the point `∞` of a cylinder. -/
theorem mem_punctured_iff {x : GluedCurve D.data} : x ∈ D.punctured ↔
    ∀ i, x ≠ Quotient.mk _ ⟨D.cylinders i, ((0 : ℂ) : OnePoint ℂ)⟩ ∧
      x ≠ Quotient.mk _ ⟨D.cylinders i, ∞⟩ := by
  rw [← SetLike.mem_coe, coe_punctured]
  simp only [mem_compl_iff, mem_union, mem_range, not_or, not_exists, ← forall_and, ne_comm]

/-- **The punctured domain, by representatives.** The class of a point of the normalization lies
in the punctured domain exactly when that point is neither the point `0` nor the point `∞` of a
cylinder. -/
theorem mk_mem_punctured_iff {x : Σ _ : D.V, OnePoint ℂ} :
    Quotient.mk (gluedRelSetoid D.data) x ∈ D.punctured ↔
      ∀ i, x ≠ ⟨D.cylinders i, ((0 : ℂ) : OnePoint ℂ)⟩ ∧ x ≠ ⟨D.cylinders i, ∞⟩ := by
  rw [mem_punctured_iff]
  refine ⟨fun h i ↦ ⟨fun hx ↦ (h i).1 (hx ▸ rfl), fun hx ↦ (h i).2 (hx ▸ rfl)⟩,
    fun h i ↦ ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩⟩
  · obtain hx | ⟨j, -, hx⟩ := D.mk_eq_mk_cylinders_zero_iff.1 hx
    exacts [(h i).1 hx, (h _).2 hx]
  · obtain hx | ⟨j, -, hx⟩ := D.mk_eq_mk_cylinders_infty_iff.1 hx
    exacts [(h i).2 hx, (h _).1 hx]

/-- Only finitely many points of the glued curve lie outside the punctured domain. -/
theorem finite_compl_punctured : (D.punctured : Set (GluedCurve D.data))ᶜ.Finite := by
  rw [coe_punctured, compl_compl]
  exact (finite_range _).union (finite_range _)

/-- **The points outside the punctured domain** are nodes or the marks `x⁻` and `x⁺`: the point
`0` of the first cylinder is `x⁻`, the point `∞` of the last is `x⁺`, and the other points `0`
and `∞` of cylinders are the nodes between consecutive cylinders. -/
theorem mem_nodeSet_or_eq_mk_marking_point_of_notMem_punctured {x : GluedCurve D.data}
    (hx : x ∉ D.punctured) :
    x ∈ nodeSet D.data ∨ ∃ l, x = Quotient.mk _ (D.marking.point l) := by
  simp only [mem_punctured_iff, not_forall, not_and_or, not_not] at hx
  obtain ⟨i, rfl | rfl⟩ := hx
  · induction i using Fin.cases with
    | zero => exact .inr ⟨0, by rw [marking_point_zero]⟩
    | succ j =>
      obtain ⟨e, -, he⟩ := D.exists_flagPoint_eq_cylinders j
      rw [← he, mk_flagPoint]
      exact .inl ((mem_nodeSet _ _).2 ⟨_, rfl⟩)
  · induction i using Fin.lastCases with
    | last => exact .inr ⟨1, by rw [marking_point_one]⟩
    | cast j =>
      obtain ⟨e, he, -⟩ := D.exists_flagPoint_eq_cylinders j
      rw [← he, mk_flagPoint]
      exact .inl ((mem_nodeSet _ _).2 ⟨_, rfl⟩)

/-- **Other marks lie in the punctured domain.** For a marking `m` of the domain by any labels, a
mark of `m` that is neither of the marks `x⁻` and `x⁺` of the domain lies in the punctured
domain: the points outside it are nodes and these two marks
(`mem_nodeSet_or_eq_mk_marking_point_of_notMem_punctured`), and a mark of `m` is no flag point,
so it is glued to no other point. -/
theorem mk_point_mem_punctured {L : Type*} (m : Marking D.data L) {l : L}
    (hl : ∀ l', m.point l ≠ D.marking.point l') :
    Quotient.mk (gluedRelSetoid D.data) (m.point l) ∈ D.punctured := by
  by_contra h
  obtain h | ⟨l', h⟩ := D.mem_nodeSet_or_eq_mk_marking_point_of_notMem_punctured h
  · exact m.point_notMem_flagPointSet l (mk_mem_nodeSet_iff.1 h)
  · exact hl l' (eq_of_mk_eq_of_notMem_flagPointSet (m.point_notMem_flagPointSet l) h)

/-- The point `0` of a cylinder does not lie in the punctured domain. -/
@[simp]
theorem mk_cylinders_zero_notMem_punctured (i : Fin (D.length + 1)) :
    Quotient.mk (gluedRelSetoid D.data) ⟨D.cylinders i, ((0 : ℂ) : OnePoint ℂ)⟩ ∉
      D.punctured :=
  fun h ↦ (D.mem_punctured_iff.1 h i).1 rfl

/-- The point `∞` of a cylinder does not lie in the punctured domain. -/
@[simp]
theorem mk_cylinders_infty_notMem_punctured (i : Fin (D.length + 1)) :
    Quotient.mk (gluedRelSetoid D.data) ⟨D.cylinders i, ∞⟩ ∉ D.punctured :=
  fun h ↦ (D.mem_punctured_iff.1 h i).2 rfl

/-- The marks `x⁻` and `x⁺` do not lie in the punctured domain. -/
@[simp]
theorem mk_marking_point_notMem_punctured (l : Fin 2) :
    Quotient.mk (gluedRelSetoid D.data) (D.marking.point l) ∉ D.punctured := by
  match l with
  | 0 => rw [marking_point_zero]; exact D.mk_cylinders_zero_notMem_punctured 0
  | 1 => rw [marking_point_one]; exact D.mk_cylinders_infty_notMem_punctured (Fin.last _)

/-- The point `0` of the component of `x⁻` does not lie in the punctured domain. This is
`mk_cylinders_zero_notMem_punctured 0` in the form that `simp` reaches after `cylinders_zero`. -/
@[simp]
theorem mk_fst_marking_point_zero_notMem_punctured :
    Quotient.mk (gluedRelSetoid D.data) ⟨(D.marking.point 0).1, ((0 : ℂ) : OnePoint ℂ)⟩ ∉
      D.punctured := by
  simpa only [cylinders_zero] using D.mk_cylinders_zero_notMem_punctured 0

/-- The point `∞` of the component of `x⁺` does not lie in the punctured domain. This is
`mk_cylinders_infty_notMem_punctured (Fin.last _)` in the form that `simp` reaches after
`cylinders_last`. -/
@[simp]
theorem mk_fst_marking_point_one_notMem_punctured :
    Quotient.mk (gluedRelSetoid D.data) ⟨(D.marking.point 1).1, ∞⟩ ∉ D.punctured := by
  simpa only [cylinders_last] using D.mk_cylinders_infty_notMem_punctured (Fin.last _)

/-- **The trees of spheres lie in the punctured domain.** Every point of a component that is not a
cylinder lies in the punctured domain. -/
@[simp]
theorem mk_mem_punctured_of_notMem_range {v : D.V} (hv : v ∉ range D.cylinders)
    (z : OnePoint ℂ) : Quotient.mk (gluedRelSetoid D.data) ⟨v, z⟩ ∈ D.punctured :=
  D.mk_mem_punctured_iff.2 fun i ↦
    ⟨fun h ↦ hv ⟨i, (congrArg Sigma.fst h).symm⟩, fun h ↦ hv ⟨i, (congrArg Sigma.fst h).symm⟩⟩

/-- **The nodes off the breaks lie in the punctured domain.** The node of a flag `f` that is not
the node of a break is neither the point `0` nor the point `∞` of a cylinder: a flag point there
is a flag point of a break, and the other such points are the marks `x⁻` and `x⁺`. -/
theorem nodeOfFlag_mem_punctured {f : D.Flag} (hf : f ∉ range D.breakNode) :
    nodeOfFlag D.data f ∈ D.punctured := by
  have hb {j : Fin D.length} {e : (serreGraph D.data).E} (he : e.1 = D.breakNode j)
      (h : flagPoint D.data (f, false) = flagPoint D.data e) : False :=
    hf ⟨j, he.symm.trans (congrArg Prod.fst (flagPoint_injective _ h)).symm⟩
  have hrev (j : Fin D.length) : ((serreGraph D.data).rev (D.breakBranch j)).1 = D.breakNode j :=
    (serreGraph_rev_fst _).trans (D.breakNode_def j).symm
  have hm (l : Fin 2) (h : flagPoint D.data (f, false) = D.marking.point l) : False :=
    D.marking.point_ne_flagPoint l _ h.symm
  have hnode : nodeOfFlag D.data f = Quotient.mk _ (flagPoint D.data (f, false)) :=
    (mk_flagPoint D.data (f, false)).symm
  rw [hnode, mem_punctured_iff]
  intro i
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rcases D.mk_eq_mk_cylinders_zero_iff.1 h with h | ⟨j, -, h⟩
    · cases i using Fin.cases with
      | zero => exact hm 0 (h.trans D.marking_point_zero.symm)
      | succ j => exact hb (hrev j) (h.trans (D.flagPoint_rev_breakBranch j).symm)
    · exact hb (D.breakNode_def j).symm (h.trans (D.flagPoint_breakBranch j).symm)
  · rcases D.mk_eq_mk_cylinders_infty_iff.1 h with h | ⟨j, -, h⟩
    · cases i using Fin.lastCases with
      | last => exact hm 1 (h.trans D.marking_point_one.symm)
      | cast j => exact hb (D.breakNode_def j).symm (h.trans (D.flagPoint_breakBranch j).symm)
    · exact hb (hrev j) (h.trans (D.flagPoint_rev_breakBranch j).symm)

/-- **The cylinders without their ends lie in the punctured domain.** On every component, and so on
every cylinder, the class of a point `z ∈ ℂ` with `z ≠ 0` lies in the punctured domain. -/
@[simp]
theorem mk_coe_mem_punctured (v : D.V) {z : ℂ} (hz : z ≠ 0) :
    Quotient.mk (gluedRelSetoid D.data) ⟨v, (z : OnePoint ℂ)⟩ ∈ D.punctured :=
  D.mk_mem_punctured_iff.2 fun _ ↦
    ⟨fun h ↦ hz (OnePoint.coe_injective (eq_of_heq (Sigma.mk.inj h).2)),
      fun h ↦ OnePoint.coe_ne_infty z (eq_of_heq (Sigma.mk.inj h).2)⟩

/-- **The punctured domain, by a component and a point.** The class of the point `z` of the
component `v` lies in the punctured domain exactly when, if `v` is a cylinder, `z` is neither its
point `0` nor its point `∞`. -/
theorem mk_sigma_mem_punctured_iff {v : D.V} {z : OnePoint ℂ} :
    Quotient.mk (gluedRelSetoid D.data) ⟨v, z⟩ ∈ D.punctured ↔
      (v ∈ range D.cylinders → z ≠ ((0 : ℂ) : OnePoint ℂ) ∧ z ≠ ∞) := by
  rw [mk_mem_punctured_iff]
  refine ⟨?_, fun h i ↦ ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩⟩
  · rintro h ⟨i, rfl⟩
    exact ⟨fun hz ↦ (h i).1 (by rw [hz]), fun hz ↦ (h i).2 (by rw [hz])⟩
  · obtain ⟨hv, hz⟩ := Sigma.mk.inj_iff.1 hx
    exact (h ⟨i, hv.symm⟩).1 (eq_of_heq hz)
  · obtain ⟨hv, hz⟩ := Sigma.mk.inj_iff.1 hx
    exact (h ⟨i, hv.symm⟩).2 (eq_of_heq hz)

/-- **Points that are not special lie in the punctured domain.** The class of a point `z` of a
component `v` that is neither a node point nor a mark lies in the punctured domain, since the
points `0` and `∞` of every cylinder are special. -/
theorem mk_mem_punctured_of_notMem_specialPoints {v : D.V} {z : OnePoint ℂ}
    (hz : z ∉ D.marking.specialPoints v) :
    Quotient.mk (gluedRelSetoid D.data) ⟨v, z⟩ ∈ D.punctured :=
  D.mk_mem_punctured_iff.2 fun i ↦ by
    constructor <;> rintro ⟨⟩
    exacts [hz (D.zero_mem_specialPoints_cylinders i), hz (D.infty_mem_specialPoints_cylinders i)]

section normalizationMap

variable {Y : Type*}

open Classical in
/-- **A map on the punctured domain, on the normalization.** The map `u` on the punctured domain,
read at the points of the normalization whose classes lie in the punctured domain, and taking the
value `c` at the other points: the points `0` and `∞` of the cylinders. -/
def normalizationMap (u : D.punctured → Y) (c : Y) : (Σ _ : D.V, OnePoint ℂ) → Y := fun z ↦
  if h : Quotient.mk (gluedRelSetoid D.data) z ∈ D.punctured then u ⟨_, h⟩ else c

theorem normalizationMap_def (u : D.punctured → Y) (c : Y) :
    D.normalizationMap u c = fun z ↦
      open Classical in
      if h : Quotient.mk (gluedRelSetoid D.data) z ∈ D.punctured then u ⟨_, h⟩ else c :=
  (rfl)

/-- At a point whose class lies in the punctured domain, `normalizationMap u c` is `u` at that
class. -/
@[simp]
theorem normalizationMap_of_mem (u : D.punctured → Y) (c : Y) {z : Σ _ : D.V, OnePoint ℂ}
    (hz : Quotient.mk (gluedRelSetoid D.data) z ∈ D.punctured) :
    D.normalizationMap u c z = u ⟨_, hz⟩ := by
  simp [normalizationMap_def, hz]

/-- At a point whose class is not in the punctured domain, `normalizationMap u c` is `c`. -/
@[simp]
theorem normalizationMap_of_notMem (u : D.punctured → Y) (c : Y) {z : Σ _ : D.V, OnePoint ℂ}
    (hz : Quotient.mk (gluedRelSetoid D.data) z ∉ D.punctured) :
    D.normalizationMap u c z = c := by
  simp [normalizationMap_def, hz]

/-- At a point whose class is the point `p` of the punctured domain, `normalizationMap u c` is
`u p`. -/
theorem normalizationMap_eq_of_mk_eq (u : D.punctured → Y) (c : Y) {z : Σ _ : D.V, OnePoint ℂ}
    {p : D.punctured} (hp : Quotient.mk (gluedRelSetoid D.data) z = (p : GluedCurve D.data)) :
    D.normalizationMap u c z = u p := by
  rw [D.normalizationMap_of_mem u c (hp ▸ p.property)]
  exact congrArg u (Subtype.ext hp)

/-- `normalizationMap u c` takes the same value at two points of the normalization with the same
class in the glued curve. -/
theorem normalizationMap_eq_of_mk_eq_mk (u : D.punctured → Y) (c : Y)
    {z z' : Σ _ : D.V, OnePoint ℂ}
    (h : Quotient.mk (gluedRelSetoid D.data) z = Quotient.mk (gluedRelSetoid D.data) z') :
    D.normalizationMap u c z = D.normalizationMap u c z' := by
  by_cases hz : Quotient.mk (gluedRelSetoid D.data) z ∈ D.punctured
  · rw [D.normalizationMap_eq_of_mk_eq u c (p := ⟨_, hz⟩) rfl,
      D.normalizationMap_eq_of_mk_eq u c (p := ⟨_, hz⟩) h.symm]
  · rw [D.normalizationMap_of_notMem u c hz, D.normalizationMap_of_notMem u c (h ▸ hz)]

/-- **A map on the normalization, followed by a map `g`**, is the map on the normalization of
`g ∘ u`, with the value `g c`. -/
theorem comp_normalizationMap {Y' : Type*} (g : Y → Y') (u : D.punctured → Y) (c : Y) :
    g ∘ D.normalizationMap u c = D.normalizationMap (g ∘ u) (g c) := by
  ext z
  by_cases hz : Quotient.mk (gluedRelSetoid D.data) z ∈ D.punctured <;> simp [hz]

end normalizationMap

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

/-- A component that is not a cylinder is not the cylinder to which it is attached. -/
theorem ne_attachedCylinder {v : D.V} (hv : v ∉ range D.cylinders) : v ≠ D.attachedCylinder v :=
  fun h ↦ hv (D.attachedCylinder_eq_self_iff.1 h.symm)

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

/-- **The components attached at or after a cylinder.** A component is attached to a cylinder of
index at least `i` exactly when the cylinder `i` lies between the component of `x⁻` and it. -/
theorem le_attachedIndex_iff {i : Fin (D.length + 1)} {v : D.V} :
    i ≤ D.attachedIndex v ↔
      (serreGraph D.data).IsBetween (D.marking.point 0).1 (D.cylinders i) v := by
  have hk := D.isBetween_fst_marking_attachedCylinder v
  rw [← cylinders_attachedIndex] at hk
  refine ⟨fun h ↦ (hk 0).trans_left (D.isBetween_fst_marking_zero_cylinders_of_le h),
    fun h ↦ Fin.le_def.2 ?_⟩
  -- Otherwise the path from the component of `x⁺` to `v` through the cylinder `i` would be
  -- shorter than the distance between them.
  have h1 := h.dist_add_dist
  have h2 := (hk 0).dist_add_dist
  have h3 := (hk 1).dist_add_dist
  have h4 := (D.isBetween_cylinders (D.attachedIndex v)).dist_add_dist
  have h5 := (D.isBetween_cylinders i).dist_add_dist
  have h6 := SerreGraph.dist_triangle
    ⟨(D.isBetween_cylinders i).nonempty_path_right.some.reverse⟩ h.nonempty_path_right
  have c1 := (serreGraph D.data).dist_comm (D.marking.point 1).1 (D.cylinders (D.attachedIndex v))
  have c2 := (serreGraph D.data).dist_comm (D.marking.point 1).1 (D.cylinders i)
  rw [dist_cylinders] at h1 h2 h4 h5
  lia

/-- **The components attached at or before a cylinder.** A component is attached to a cylinder of
index at most `j` exactly when the cylinder `j` lies between the component of `x⁺` and it. -/
theorem attachedIndex_le_iff {j : Fin (D.length + 1)} {v : D.V} :
    D.attachedIndex v ≤ j ↔
      (serreGraph D.data).IsBetween (D.marking.point 1).1 (D.cylinders j) v := by
  have hk := D.isBetween_fst_marking_attachedCylinder v
  rw [← cylinders_attachedIndex] at hk
  refine ⟨fun h ↦ (hk 1).trans_left (D.isBetween_cylinders_fst_marking_one_of_le h).symm,
    fun h ↦ Fin.le_def.2 ?_⟩
  -- Otherwise the path from the component of `x⁻` to `v` through the cylinder `j` would be
  -- shorter than the distance between them.
  have h1 := h.dist_add_dist
  have h2 := (hk 0).dist_add_dist
  have h3 := (hk 1).dist_add_dist
  have h4 := (D.isBetween_cylinders (D.attachedIndex v)).dist_add_dist
  have h5 := (D.isBetween_cylinders j).dist_add_dist
  have h6 := SerreGraph.dist_triangle
    (D.isBetween_cylinders j).nonempty_path_left h.nonempty_path_right
  have c1 := (serreGraph D.data).dist_comm (D.marking.point 1).1 (D.cylinders (D.attachedIndex v))
  have c2 := (serreGraph D.data).dist_comm (D.marking.point 1).1 (D.cylinders j)
  rw [dist_cylinders] at h2 h4 h5 h6
  lia

/-- The `i`-th cylinder is attached to the cylinder of index `i`. -/
@[simp]
theorem attachedIndex_cylinders (i : Fin (D.length + 1)) : D.attachedIndex (D.cylinders i) = i :=
  D.attachedIndex_eq_iff.2 (D.attachedCylinder_cylinders i)

/-- **Components attached before a cylinder lie in the direction of `0`.** On the cylinder `i`,
the flag point toward a component attached to a cylinder of index less than `i` is `0`. -/
theorem flagPointToward_cylinders_of_attachedIndex_lt {i : Fin (D.length + 1)} {v : D.V}
    (h : D.attachedIndex v < i) :
    D.flagPointToward (D.cylinders i) v = ((0 : ℂ) : OnePoint ℂ) := by
  have h0 : (D.marking.point 0).1 ≠ D.cylinders i := by
    rw [← cylinders_zero]
    exact D.cylinders_injective.ne ((Fin.zero_le _).trans_lt h).ne
  have hv : D.cylinders i ≠ v := by
    rintro rfl
    exact (D.attachedIndex_cylinders i ▸ h).false
  have hb := (D.le_attachedIndex_iff (i := i) (v := v)).not.1 (not_le.2 h)
  rw [TreeCurve.isBetween_iff_flagPointToward_ne h0.symm hv, not_ne_iff] at hb
  rw [← hb, ← TreeCurve.pointToward_of_fst_ne h0, pointToward_cylinders_zero]

/-- **Components attached after a cylinder lie in the direction of `∞`.** On the cylinder `i`,
the flag point toward a component attached to a cylinder of index greater than `i` is `∞`. -/
theorem flagPointToward_cylinders_of_lt_attachedIndex {i : Fin (D.length + 1)} {v : D.V}
    (h : i < D.attachedIndex v) :
    D.flagPointToward (D.cylinders i) v = ∞ := by
  have h1 : (D.marking.point 1).1 ≠ D.cylinders i := by
    rw [← cylinders_last]
    exact D.cylinders_injective.ne (h.trans_le (Fin.le_last _)).ne'
  have hv : D.cylinders i ≠ v := by
    rintro rfl
    exact (D.attachedIndex_cylinders i ▸ h).false
  have hb := (D.attachedIndex_le_iff (j := i) (v := v)).not.1 (not_le.2 h)
  rw [TreeCurve.isBetween_iff_flagPointToward_ne h1.symm hv, not_ne_iff] at hb
  rw [← hb, ← TreeCurve.pointToward_of_fst_ne h1, pointToward_cylinders_one]

/-- **The point of attachment of a component.** For a component `v` that is not a cylinder, the
flag point, on the cylinder to which `v` is attached, of the branch of the dual tree out of that
cylinder toward `v` (`attachmentPoint_eq_flagPoint`). On a cylinder its value `∞` carries no
meaning. -/
def attachmentPoint (v : D.V) : OnePoint ℂ :=
  D.flagPointToward (D.attachedCylinder v) v

/-- The definition of the point of attachment. -/
theorem attachmentPoint_def (v : D.V) :
    D.attachmentPoint v = D.flagPointToward (D.attachedCylinder v) v :=
  (rfl)

/-- If a branch `e` out of the cylinder to which `v` is attached leads toward `v`, the point of
attachment of `v` is the flag point of `e`. -/
theorem attachmentPoint_eq_flagPoint {v : D.V} {e : (serreGraph D.data).E}
    (hs : (serreGraph D.data).src e = D.attachedCylinder v)
    (he : (serreGraph D.data).Crosses (D.attachedCylinder v) v e) :
    D.attachmentPoint v = (flagPoint D.data e).2 := by
  rw [attachmentPoint_def, TreeCurve.flagPointToward_eq_flagPoint hs he]

/-- **The point of attachment differs from the projections of the marks.** On the cylinder to
which a component `v` that is not a cylinder is attached, the point of attachment of `v` is not
the projection of either mark. -/
theorem attachmentPoint_ne_pointToward {v : D.V} (hv : v ∉ range D.cylinders) (l : Fin 2) :
    D.attachmentPoint v ≠ D.pointToward (D.attachedCylinder v) l := by
  have hne := (D.ne_attachedCylinder hv).symm
  rw [attachmentPoint_def, ← TreeCurve.flagPoint_dartToward hne, ne_comm, Ne,
    TreeCurve.pointToward_eq_flagPoint_iff (TreeCurve.src_dartToward hne)]
  intro hl
  -- The branch toward `v` would be crossed in both directions from the mark to `v`.
  have hm := D.isBetween_fst_marking_attachedCylinder v l
  exact (hm.crosses_of_crosses_right (TreeCurve.crosses_dartToward hne)).not_crosses_rev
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
    refine ((D.isTree.crosses_src_or_crosses_tgt e (D.marking.point l).1).resolve_left
      fun h ↦ ht ?_).isBetween_src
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
  exact (D.attachmentPoint_def _).trans (hc ▸ D.flagPointToward_src_tgt e)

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
  have hne := (D.ne_attachedCylinder hv).symm
  have hst := (h 0).isBetween_src.trans_left_right
    (D.isBetween_fst_marking_attachedCylinder ((serreGraph D.data).src e) 0)
  rw [attachmentPoint_def (v := (serreGraph D.data).src e),
    attachmentPoint_def (v := (serreGraph D.data).tgt e), hc]
  exact TreeCurve.flagPointToward_eq_of_isBetween hne hst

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
  have hor (l : Fin 2) := D.isTree.crosses_src_or_crosses_tgt e (D.marking.point l).1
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

/-- **The flag point of a node between two cylinders is `0` or `∞`.** If a branch `e` of the dual
tree goes from a cylinder to a cylinder, its flag point is the point `0` or the point `∞` of its
source. -/
theorem snd_flagPoint_eq_zero_or_eq_infty {e : (serreGraph D.data).E}
    (hs : (serreGraph D.data).src e ∈ range D.cylinders)
    (ht : (serreGraph D.data).tgt e ∈ range D.cylinders) :
    (flagPoint D.data e).2 = ((0 : ℂ) : OnePoint ℂ) ∨ (flagPoint D.data e).2 = ∞ := by
  obtain ⟨i, hi⟩ := hs
  have hor (l : Fin 2) := D.isTree.crosses_src_or_crosses_tgt e (D.marking.point l).1
  rcases hor 0 with h0 | h0
  · left
    rw [← D.pointToward_cylinders_zero i, hi]
    exact (TreeCurve.pointToward_eq_flagPoint rfl h0).symm
  rcases hor 1 with h1 | h1
  · right
    rw [← D.pointToward_cylinders_one i, hi]
    exact (TreeCurve.pointToward_eq_flagPoint rfl h1).symm
  -- Otherwise `e` would be crossed in both directions from `x⁻` to `x⁺`.
  have hb := D.mem_range_cylinders_iff.1 ht
  exact ((hb.crosses_of_crosses_left h0).not_crosses_rev
    (hb.crosses_of_crosses_right (SerreGraph.crosses_rev.2 h1))).elim

/-- **A domain all of whose components are cylinders has no other special points than `0` and
`∞`**: a point other than `0` and `∞` of a component is neither a node point nor a mark. -/
theorem notMem_specialPoints_of_surjective_cylinders (hD : Function.Surjective D.cylinders)
    {v : D.V} {z : OnePoint ℂ} (h0 : z ≠ ((0 : ℂ) : OnePoint ℂ)) (hinf : z ≠ ∞) :
    z ∉ D.marking.specialPoints v := by
  intro h
  rcases Marking.mem_specialPoints_iff.1 h with h | ⟨l, hl⟩
  · obtain ⟨e, -, he⟩ := mk_mem_flagPointSet_iff.1 h
    have h := D.snd_flagPoint_eq_zero_or_eq_infty (e := e) (hD _) (hD _)
    rw [he] at h
    exact h.elim h0 hinf
  · match l with
    | 0 => exact h0 (congrArg Sigma.snd ((D.marking_point_zero).symm.trans hl)).symm
    | 1 => exact hinf (congrArg Sigma.snd ((D.marking_point_one).symm.trans hl)).symm

/-- **The special points of a domain all of whose components are cylinders** are the points `0`
and `∞` of each component. -/
theorem specialPoints_of_surjective_cylinders (hD : Function.Surjective D.cylinders) (v : D.V) :
    D.marking.specialPoints v = {((0 : ℂ) : OnePoint ℂ), ∞} := by
  obtain ⟨i, rfl⟩ := hD v
  refine Subset.antisymm (fun z hz ↦ ?_) (insert_subset_iff.2
    ⟨D.zero_mem_specialPoints_cylinders i,
      singleton_subset_iff.2 (D.infty_mem_specialPoints_cylinders i)⟩)
  by_contra h
  simp only [mem_insert_iff, mem_singleton_iff, not_or] at h
  exact D.notMem_specialPoints_of_surjective_cylinders hD h.1 h.2 hz

/-- **The two sides of a node of the punctured domain are attached to the same cylinder.** If the
class of a flag point `p` lies in the punctured domain, the components of `p` and of the other flag
point `(p.1, !p.2)` of its node are attached to the same cylinder. Without the hypothesis this
fails at the nodes between consecutive cylinders, which join two different cylinders. -/
theorem attachedCylinder_flagPoint_not {p : D.Flag × Bool}
    (hp : Quotient.mk (gluedRelSetoid D.data) (flagPoint D.data p) ∈ D.punctured) :
    D.attachedCylinder (flagPoint D.data (p.1, !p.2)).1 =
      D.attachedCylinder (flagPoint D.data p).1 := by
  by_cases hs : (flagPoint D.data p).1 ∈ range D.cylinders
  · by_cases ht : (flagPoint D.data (p.1, !p.2)).1 ∈ range D.cylinders
    · -- A node between two cylinders sits at the point `0` or `∞` of a cylinder.
      obtain ⟨i, hi⟩ := hs
      rcases D.snd_flagPoint_eq_zero_or_eq_infty (e := p) (by rw [serreGraph_src]; exact ⟨i, hi⟩)
        (by rwa [serreGraph_tgt]) with h | h
      · have hq : flagPoint D.data p = ⟨D.cylinders i, ((0 : ℂ) : OnePoint ℂ)⟩ :=
          Sigma.ext hi.symm (heq_of_eq h)
        exact (D.mk_cylinders_zero_notMem_punctured i (hq ▸ hp)).elim
      · have hq : flagPoint D.data p = ⟨D.cylinders i, ∞⟩ := Sigma.ext hi.symm (heq_of_eq h)
        exact (D.mk_cylinders_infty_notMem_punctured i (hq ▸ hp)).elim
    · have h := D.attachedCylinder_tgt_of_src_mem_range (e := p) (by rwa [serreGraph_src])
        (by rwa [serreGraph_tgt])
      rw [serreGraph_tgt, serreGraph_src] at h
      rw [h, D.attachedCylinder_eq_self_iff.2 hs]
  · have h := D.attachedCylinder_tgt (e := p) (by rwa [serreGraph_src])
    rwa [serreGraph_tgt, serreGraph_src] at h

/-- The two sides of a node of the punctured domain are attached to the cylinder of the same
index. -/
theorem attachedIndex_flagPoint_not {p : D.Flag × Bool}
    (hp : Quotient.mk (gluedRelSetoid D.data) (flagPoint D.data p) ∈ D.punctured) :
    D.attachedIndex (flagPoint D.data (p.1, !p.2)).1 = D.attachedIndex (flagPoint D.data p).1 := by
  rw [attachedIndex_eq_iff, cylinders_attachedIndex, D.attachedCylinder_flagPoint_not hp]

/-- **A node between components attached to different cylinders is a break.** If the components
of a node `f` are attached to cylinders of different indices, then `f` is the node of a break `l`
and its components are the cylinders `l` and `l + 1`, in some order. -/
theorem exists_breakNode_eq_of_attachedIndex_ne {f : D.Flag}
    (hf : D.attachedIndex (D.data.fst f) ≠ D.attachedIndex (D.data.snd f)) :
    ∃ l, D.breakNode l = f ∧
      (D.data.fst f = D.cylinders l.castSucc ∧ D.data.snd f = D.cylinders l.succ ∨
        D.data.fst f = D.cylinders l.succ ∧ D.data.snd f = D.cylinders l.castSucc) := by
  have hs : (serreGraph D.data).src (f, false) = D.data.fst f := serreGraph_src_false f
  have ht : (serreGraph D.data).tgt (f, false) = D.data.snd f := serreGraph_tgt_false f
  have heq {v w : D.V} (h : D.attachedCylinder v = D.attachedCylinder w) :
      D.attachedIndex v = D.attachedIndex w := by
    rw [attachedIndex_eq_iff, cylinders_attachedIndex, h]
  -- Both components are cylinders: otherwise they are attached to the same cylinder.
  have hfst : D.data.fst f ∈ range D.cylinders := by
    by_contra h
    exact hf (heq (by rw [← hs, ← ht, D.attachedCylinder_tgt (by rwa [hs])])).symm
  have hsnd : D.data.snd f ∈ range D.cylinders := by
    by_contra h
    refine hf (heq ?_).symm
    rw [← hs, ← ht, D.attachedCylinder_tgt_of_src_mem_range (by rwa [hs]) (by rwa [ht]),
      D.attachedCylinder_eq_self_iff.2 (by rwa [hs])]
  obtain ⟨i, hi⟩ := hfst
  obtain ⟨i', hi'⟩ := hsnd
  have hii' : i ≠ i' := by
    rintro rfl
    exact hf (by rw [← hi, ← hi'])
  -- The two cylinders are adjacent in the dual tree, so their indices differ by one.
  have hd := SerreGraph.dist_src_tgt_of_ne (Γ := serreGraph D.data) (e := (f, false))
    (by rw [hs, ht, ← hi, ← hi']; exact D.cylinders_injective.ne hii')
  rw [hs, ht, ← hi, ← hi'] at hd
  rcases lt_or_gt_of_ne hii' with hlt | hlt
  · rw [D.dist_cylinders_of_le hlt.le] at hd
    have hl : (i : ℕ) < D.length := by have := i'.isLt; lia
    refine ⟨⟨i, hl⟩, ?_, .inl ⟨?_, ?_⟩⟩
    · rw [breakNode_def, ← D.eq_breakBranch_of_src_tgt (e := (f, false))]
      · rw [hs, ← hi]; rfl
      · rw [ht, ← hi']; congr 1; ext; simp only [Fin.val_succ]; lia
    · rw [← hi]; rfl
    · rw [← hi']; congr 1; ext; simp only [Fin.val_succ]; lia
  · rw [(serreGraph D.data).dist_comm, D.dist_cylinders_of_le hlt.le] at hd
    have hl : (i' : ℕ) < D.length := by have := i.isLt; lia
    have hs' : (serreGraph D.data).src (f, true) = D.data.snd f := serreGraph_src_true f
    have ht' : (serreGraph D.data).tgt (f, true) = D.data.fst f := serreGraph_tgt_true f
    refine ⟨⟨i', hl⟩, ?_, .inr ⟨?_, ?_⟩⟩
    · rw [breakNode_def, ← D.eq_breakBranch_of_src_tgt (e := (f, true))]
      · rw [hs', ← hi']; rfl
      · rw [ht', ← hi]; congr 1; ext; simp only [Fin.val_succ]; lia
    · rw [← hi]; congr 1; ext; simp only [Fin.val_succ]; lia
    · rw [← hi']; rfl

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
