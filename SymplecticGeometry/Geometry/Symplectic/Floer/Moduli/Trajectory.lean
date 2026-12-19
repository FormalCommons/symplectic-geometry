/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Data.Fin.Tuple.Embedding
public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Tree
public import SymplecticGeometry.Analysis.SpecialFunctions.Complex.CylinderCoord
import SymplecticGeometry.AlgebraicGeometry.Curves.NodalGluing.Basic
import SymplecticGeometry.AlgebraicGeometry.Curves.NodalGluing.SerreGraph
import SymplecticGeometry.Combinatorics.Graph.Serre.Between
import SymplecticGeometry.Geometry.Manifold.Instances.OnePoint.Dilation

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
* `SymplecticGeometry.Floer.TrajectoryDomain.cylinderCoord`: the coordinates `(s, t)` on the
  glued curve, meaningful on the punctured domain. On a cylinder they are the cylindrical
  coordinates `OnePoint.cylinderCoord`, so that `s → -∞` toward `x⁻` and `s → +∞` toward `x⁺`; on
  a component that is not a cylinder they are constant, equal to the coordinates of its point of
  attachment. They descend, through Tau Ceti's `NodalGluing.GluedCurve.lift`, from the map
  `SymplecticGeometry.Floer.TrajectoryDomain.sigmaCylinderCoord` on the disjoint union of the
  components.
* `SymplecticGeometry.Floer.TrajectoryDomain.cylinderPoint` and
  `SymplecticGeometry.Floer.TrajectoryDomain.spherePoint`: the point of a cylinder with given
  coordinates `(s, t)`, and a point of a component that is not a cylinder, in the punctured domain.
* `SymplecticGeometry.Floer.TrajectoryDomain.alongCylinders`: for one curve `c i : ℝ → X` per
  cylinder, the map on the glued curve that sends a point of the punctured domain to `c i s`, with
  `i` the index of its attached cylinder and `s` its first coordinate. It is the lift through
  `NodalGluing.GluedCurve.lift` of the same formula on the normalization,
  `SymplecticGeometry.Floer.TrajectoryDomain.sigmaAlongCylinders`, set to `c 0 0` off the
  punctured domain, where the nodes between consecutive cylinders join different indices.
* `SymplecticGeometry.Floer.TrajectoryDomain.puncturedHomeomorph`: the homeomorphism of punctured
  domains induced by an isomorphism of trajectory domains.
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
* `SymplecticGeometry.Floer.TrajectoryDomain.mk_eq_mk_cylinders_zero_iff` and
  `SymplecticGeometry.Floer.TrajectoryDomain.mk_eq_mk_cylinders_infty_iff`: the only point glued
  to the point `0` (or `∞`) of a cylinder is the point `∞` of the cylinder before (or `0` of the
  next), if there is one; at the ends, where the point is a mark, no other point is glued to it.
* `SymplecticGeometry.Floer.TrajectoryDomain.mk_mem_punctured_iff`: the punctured domain, by
  representatives.
* `SymplecticGeometry.Floer.TrajectoryDomain.mk_mem_punctured_of_notMem_range` and
  `SymplecticGeometry.Floer.TrajectoryDomain.mk_coe_mem_punctured`: the components that are not
  cylinders, and the points of `ℂ \ {0}` of every component, lie in the punctured domain.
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
* `SymplecticGeometry.Floer.TrajectoryDomain.sigmaCylinderCoord_flagPoint_not`: the coordinates
  take the same value at the two points of every node.
* `SymplecticGeometry.Floer.TrajectoryDomain.cylinderCoord_mk_cylinders` and
  `SymplecticGeometry.Floer.TrajectoryDomain.cylinderCoord_mk_of_notMem_range`: the coordinates on
  a cylinder, and on a component that is not a cylinder.
* `SymplecticGeometry.Floer.TrajectoryDomain.continuousOn_cylinderCoord`: the coordinates are
  continuous on the punctured domain.
* `SymplecticGeometry.Floer.TrajectoryDomain.cylinderCoord_cylinderPoint`: the point
  `cylinderPoint i (s, t)` has the coordinates `(s, t)`.
* `SymplecticGeometry.Floer.TrajectoryDomain.cylinderCoord_spherePoint`: a point of a tree of
  spheres has the coordinates of its point of attachment.
* `SymplecticGeometry.Floer.TrajectoryDomain.attachedCylinder_flagPoint_not`: the two sides of a
  node in the punctured domain are attached to the same cylinder.
* `SymplecticGeometry.Floer.TrajectoryDomain.alongCylinders_mk_eq`,
  `SymplecticGeometry.Floer.TrajectoryDomain.alongCylinders_mk_cylinders` and
  `SymplecticGeometry.Floer.TrajectoryDomain.alongCylinders_mk_of_notMem_range`: the values of a
  family of curves read along the cylinders on the punctured domain, on a cylinder, and on a tree
  of spheres.
* `SymplecticGeometry.Floer.TrajectoryDomain.alongCylinders_cylinderPoint` and
  `SymplecticGeometry.Floer.TrajectoryDomain.alongCylinders_spherePoint`: the same values at
  `cylinderPoint i (s, t)` and at `spherePoint`.
* `SymplecticGeometry.Floer.TrajectoryDomain.continuousOn_alongCylinders`: a family of continuous
  curves read along the cylinders is continuous on the punctured domain.
* `SymplecticGeometry.Floer.TrajectoryDomain.length_eq_of_iso` and
  `SymplecticGeometry.Floer.TrajectoryDomain.vertexEquiv_cylinders`: isomorphic domains have the
  same number of cylinders, and an isomorphism `e : D.toTreeCurve.Iso D'.toTreeCurve` sends the
  `i`-th cylinder of `D` to the `i`-th cylinder of `D'`. It keeps the marks, so its map of the dual
  trees fixes the components of `x⁻` and `x⁺` and preserves betweenness and distances.
* `SymplecticGeometry.Floer.TrajectoryDomain.vertexEquiv_attachedCylinder` and
  `SymplecticGeometry.Floer.TrajectoryDomain.attachedIndex_vertexEquiv`: an isomorphism carries the
  cylinder to which a component is attached to the cylinder to which its image is attached, with
  the same index.
* `SymplecticGeometry.Floer.TrajectoryDomain.componentDiffeomorph_cylinders_zero` and
  `SymplecticGeometry.Floer.TrajectoryDomain.componentDiffeomorph_cylinders_infty`: on each
  cylinder, an isomorphism fixes `0` and `∞`, since it keeps the directions of `x⁻` and `x⁺`
  (`SymplecticGeometry.StableCurve.TreeCurve.Iso.pointToward_vertexEquiv`).
* `SymplecticGeometry.Floer.TrajectoryDomain.componentDiffeomorph_cylinders_coe`: on the `i`-th
  cylinder, an isomorphism is the dilation `z ↦ a * z` by the unit
  `SymplecticGeometry.Floer.TrajectoryDomain.cylinderScaling e i`, as every biholomorphism of the
  Riemann sphere fixing `0` and `∞` is (`Diffeomorph.exists_apply_coe_eq_mul`).
* `SymplecticGeometry.Floer.TrajectoryDomain.cylinderCoord_componentDiffeomorph_cylinders`: in the
  coordinates `(s, t)` of a cylinder, an isomorphism translates `s` by `log ‖a‖ / (2π)` and
  rotates `t` by the class of `arg a / (2π)`, where `a` is its unit of dilation.
* `SymplecticGeometry.Floer.TrajectoryDomain.coe_cylinderScaling`: that unit is the image of the
  point `1` of the cylinder.
* `SymplecticGeometry.Floer.TrajectoryDomain.vertexEquiv_mem_range_cylinders_iff`: an isomorphism
  carries the components that are not cylinders to the components that are not cylinders.
* `SymplecticGeometry.Floer.TrajectoryDomain.gluedCurveHomeomorph_mem_punctured_iff`: the
  homeomorphism of glued curves induced by an isomorphism preserves the punctured domain.
* `SymplecticGeometry.Floer.TrajectoryDomain.attachmentPoint_vertexEquiv` and
  `SymplecticGeometry.Floer.TrajectoryDomain.cylinderCoord_attachmentPoint_vertexEquiv`: an
  isomorphism moves the point of attachment of a tree of spheres by the dilation of its cylinder,
  that is by a translation of `s` and a rotation of `t`.
* `SymplecticGeometry.Floer.TrajectoryDomain.cylinderCoord_gluedCurveHomeomorph_mk`: on the
  punctured domain, an isomorphism moves the coordinates `(s, t)` of the points of a cylinder and
  of the trees attached to it by the translation and rotation of that cylinder.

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

/-- **The cylinders without their ends lie in the punctured domain.** On every component, and so on
every cylinder, the class of a point `z ∈ ℂ` with `z ≠ 0` lies in the punctured domain. -/
@[simp]
theorem mk_coe_mem_punctured (v : D.V) {z : ℂ} (hz : z ≠ 0) :
    Quotient.mk (gluedRelSetoid D.data) ⟨v, (z : OnePoint ℂ)⟩ ∈ D.punctured :=
  D.mk_mem_punctured_iff.2 fun _ ↦
    ⟨fun h ↦ hz (OnePoint.coe_injective (eq_of_heq (Sigma.mk.inj h).2)),
      fun h ↦ OnePoint.coe_ne_infty z (eq_of_heq (Sigma.mk.inj h).2)⟩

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
      (serreGraph D.data).Crosses (D.attachedCylinder v) v e :=
  TreeCurve.exists_crosses_of_ne (mt D.attachedCylinder_eq_self_iff.1 hv)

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
    refine ((D.isTree.isAcyclic.crosses_or_crosses
      (SerreGraph.crosses_src_tgt (D.isTree.isAcyclic.src_ne_tgt e))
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
  exact D.attachmentPoint_eq_flagPoint hc.symm
    (hc ▸ SerreGraph.crosses_src_tgt (D.isTree.isAcyclic.src_ne_tgt e))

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
    (SerreGraph.crosses_src_tgt (D.isTree.isAcyclic.src_ne_tgt e))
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

/-! ### The coordinates `(s, t)` on the punctured domain -/

/-- **The flag point of a node between two cylinders is `0` or `∞`.** If a branch `e` of the dual
tree goes from a cylinder to a cylinder, its flag point is the point `0` or the point `∞` of its
source. -/
theorem snd_flagPoint_eq_zero_or_eq_infty {e : (serreGraph D.data).E}
    (hs : (serreGraph D.data).src e ∈ range D.cylinders)
    (ht : (serreGraph D.data).tgt e ∈ range D.cylinders) :
    (flagPoint D.data e).2 = ((0 : ℂ) : OnePoint ℂ) ∨ (flagPoint D.data e).2 = ∞ := by
  obtain ⟨i, hi⟩ := hs
  have hor (l : Fin 2) := D.isTree.isAcyclic.crosses_or_crosses
    (SerreGraph.crosses_src_tgt (D.isTree.isAcyclic.src_ne_tgt e))
    (D.isTree.nonempty_path _ (D.marking.point l).1)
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

open Classical in
/-- **The coordinates `(s, t)` on the normalization.** At a point `z` of a cylinder, the
cylindrical coordinates `OnePoint.cylinderCoord z`, given by `z = e^{2π(s + i t)}`; at a point of
a component `v` that is not a cylinder, the coordinates of the point of attachment of `v` on its
attached cylinder. At the points `0` and `∞` of a cylinder the value `(0, 0)` carries no
meaning. -/
def sigmaCylinderCoord (x : Σ _ : D.V, OnePoint ℂ) : ℝ × AddCircle (1 : ℝ) :=
  OnePoint.cylinderCoord (if x.1 ∈ range D.cylinders then x.2 else D.attachmentPoint x.1)

open Classical in
/-- The definition of the coordinates on the normalization. -/
theorem sigmaCylinderCoord_def (x : Σ _ : D.V, OnePoint ℂ) : D.sigmaCylinderCoord x =
    OnePoint.cylinderCoord (if x.1 ∈ range D.cylinders then x.2 else D.attachmentPoint x.1) :=
  (rfl)

/-- At a point of a cylinder, the coordinates on the normalization are the cylindrical
coordinates. -/
theorem sigmaCylinderCoord_of_mem_range {x : Σ _ : D.V, OnePoint ℂ}
    (hx : x.1 ∈ range D.cylinders) : D.sigmaCylinderCoord x = OnePoint.cylinderCoord x.2 := by
  simp [sigmaCylinderCoord_def, hx]

/-- At a point of a cylinder, the coordinates on the normalization are the cylindrical
coordinates; `sigmaCylinderCoord_of_mem_range` in the form that `simp` uses. -/
@[simp]
theorem sigmaCylinderCoord_cylinders (i : Fin (D.length + 1)) (z : OnePoint ℂ) :
    D.sigmaCylinderCoord ⟨D.cylinders i, z⟩ = OnePoint.cylinderCoord z :=
  D.sigmaCylinderCoord_of_mem_range ⟨i, rfl⟩

/-- At a point of a component that is not a cylinder, the coordinates on the normalization are
those of the point of attachment of the component. -/
theorem sigmaCylinderCoord_of_notMem_range {x : Σ _ : D.V, OnePoint ℂ}
    (hx : x.1 ∉ range D.cylinders) :
    D.sigmaCylinderCoord x = OnePoint.cylinderCoord (D.attachmentPoint x.1) := by
  simp [sigmaCylinderCoord_def, hx]

/-- A step of `sigmaCylinderCoord_flagPoint_not`: the case where the first flag point lies on a
cylinder. -/
private theorem sigmaCylinderCoord_flagPoint_not_of_mem_range {p : D.Flag × Bool}
    (hs : (flagPoint D.data p).1 ∈ range D.cylinders) :
    D.sigmaCylinderCoord (flagPoint D.data p) =
      D.sigmaCylinderCoord (flagPoint D.data (p.1, !p.2)) := by
  have hs' : (serreGraph D.data).src p ∈ range D.cylinders := by rwa [serreGraph_src]
  rw [D.sigmaCylinderCoord_of_mem_range hs]
  by_cases ht : (flagPoint D.data (p.1, !p.2)).1 ∈ range D.cylinders
  · -- A node between two cylinders: both flag points are `0` or `∞`.
    have ht' : (serreGraph D.data).tgt p ∈ range D.cylinders := by rwa [serreGraph_tgt]
    have hr := D.snd_flagPoint_eq_zero_or_eq_infty (e := (p.1, !p.2))
      (by rwa [serreGraph_src]) (by rwa [serreGraph_tgt, Bool.not_not])
    rw [D.sigmaCylinderCoord_of_mem_range ht]
    rcases D.snd_flagPoint_eq_zero_or_eq_infty hs' ht' with h | h <;> rcases hr with h' | h' <;>
      simp [h, h', Complex.cylinderCoord_zero]
  · -- A node between a cylinder and a tree: the point of attachment is the flag point.
    have ht' : (serreGraph D.data).tgt p ∉ range D.cylinders := by rwa [serreGraph_tgt]
    have h := D.attachmentPoint_tgt_of_src_mem_range hs' ht'
    rw [serreGraph_tgt] at h
    rw [D.sigmaCylinderCoord_of_notMem_range ht, h]

/-- **The coordinates agree on the two sides of every node.** The coordinates on the normalization
take the same value at the two flag points `p` and `(p.1, !p.2)` of a node: between two cylinders
both are `(0, 0)`, between a cylinder and a tree the point of attachment is the flag point on the
cylinder, and inside a tree both sides have the same point of attachment. -/
theorem sigmaCylinderCoord_flagPoint_not (p : D.Flag × Bool) :
    D.sigmaCylinderCoord (flagPoint D.data p) =
      D.sigmaCylinderCoord (flagPoint D.data (p.1, !p.2)) := by
  by_cases hs : (flagPoint D.data p).1 ∈ range D.cylinders
  · exact D.sigmaCylinderCoord_flagPoint_not_of_mem_range hs
  by_cases ht : (flagPoint D.data (p.1, !p.2)).1 ∈ range D.cylinders
  · simpa only [Bool.not_not] using (D.sigmaCylinderCoord_flagPoint_not_of_mem_range ht).symm
  · have h := D.attachmentPoint_tgt (e := p) (by rwa [serreGraph_src]) (by rwa [serreGraph_tgt])
    rw [serreGraph_tgt, serreGraph_src] at h
    rw [D.sigmaCylinderCoord_of_notMem_range hs, D.sigmaCylinderCoord_of_notMem_range ht, h]

/-- **The coordinates `(s, t)` on a trajectory domain.** The coordinates on the normalization
(`sigmaCylinderCoord`), descended to the glued curve (`sigmaCylinderCoord_flagPoint_not`). On a
cylinder they are the cylindrical coordinates given by `z = e^{2π(s + i t)}`, so that `s → -∞`
toward `x⁻` and `s → +∞` toward `x⁺`; on a tree of spheres they are constant, equal to the
coordinates of its point of attachment. They carry meaning on the punctured domain, where they are
continuous (`continuousOn_cylinderCoord`). -/
def cylinderCoord : GluedCurve D.data → ℝ × AddCircle (1 : ℝ) :=
  GluedCurve.lift D.data D.sigmaCylinderCoord fun f ↦ by
    simpa using D.sigmaCylinderCoord_flagPoint_not (f, false)

/-- The coordinates at the class of a point of the normalization. -/
@[simp]
theorem cylinderCoord_mk (x : Σ _ : D.V, OnePoint ℂ) :
    D.cylinderCoord (Quotient.mk _ x) = D.sigmaCylinderCoord x :=
  GluedCurve.lift_mk _ _ _ x

/-- **The coordinates on a cylinder.** At the class of a point `z ∈ ℂ` of a cylinder, the
coordinates are the cylindrical coordinates of `z`, given by `z = e^{2π(s + i t)}` for `z ≠ 0`. -/
theorem cylinderCoord_mk_cylinders (i : Fin (D.length + 1)) (z : ℂ) :
    D.cylinderCoord (Quotient.mk _ ⟨D.cylinders i, (z : OnePoint ℂ)⟩) =
      Complex.cylinderCoord z := by
  simp

/-- **The coordinates on a tree of spheres.** At every point of a component `v` that is not a
cylinder, the coordinates are those of the point of attachment of `v` on its attached cylinder. -/
theorem cylinderCoord_mk_of_notMem_range {v : D.V} (hv : v ∉ range D.cylinders)
    (z : OnePoint ℂ) :
    D.cylinderCoord (Quotient.mk _ ⟨v, z⟩) =
      D.cylinderCoord (Quotient.mk _ ⟨D.attachedCylinder v, D.attachmentPoint v⟩) := by
  rw [cylinderCoord_mk, cylinderCoord_mk, D.sigmaCylinderCoord_of_notMem_range hv,
    D.sigmaCylinderCoord_of_mem_range (D.attachedCylinder_mem_range v)]

/-- The coordinates on the normalization are continuous at every point whose class lies in the
punctured domain. -/
theorem continuousAt_sigmaCylinderCoord {x : Σ _ : D.V, OnePoint ℂ}
    (hx : Quotient.mk (gluedRelSetoid D.data) x ∈ D.punctured) :
    ContinuousAt D.sigmaCylinderCoord x := by
  obtain ⟨v, z⟩ := x
  rw [ContinuousAt, Sigma.nhds_mk, Filter.tendsto_map'_iff]
  by_cases hv : v ∈ range D.cylinders
  · obtain ⟨i, rfl⟩ := hv
    have hz := D.mk_mem_punctured_iff.1 hx i
    have hz' : z ∈ ({((0 : ℂ) : OnePoint ℂ), ∞} : Set (OnePoint ℂ))ᶜ := by
      simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or]
      exact ⟨fun h ↦ hz.1 (h ▸ rfl), fun h ↦ hz.2 (h ▸ rfl)⟩
    have h : (D.sigmaCylinderCoord ∘ Sigma.mk (D.cylinders i)) = OnePoint.cylinderCoord :=
      funext fun w ↦ D.sigmaCylinderCoord_of_mem_range (x := ⟨_, w⟩) ⟨i, rfl⟩
    rw [h, D.sigmaCylinderCoord_of_mem_range ⟨i, rfl⟩]
    exact OnePoint.continuousOn_cylinderCoord.continuousAt
      ((toFinite _).isClosed.isOpen_compl.mem_nhds hz')
  · have h : (D.sigmaCylinderCoord ∘ Sigma.mk v) =
        fun _ ↦ OnePoint.cylinderCoord (D.attachmentPoint v) :=
      funext fun w ↦ D.sigmaCylinderCoord_of_notMem_range (x := ⟨_, w⟩) hv
    rw [h, D.sigmaCylinderCoord_of_notMem_range hv]
    exact tendsto_const_nhds

/-- **The coordinates are continuous on the punctured domain.** -/
theorem continuousOn_cylinderCoord :
    ContinuousOn D.cylinderCoord (D.punctured : Set (GluedCurve D.data)) := by
  rw [isQuotientMap_quotient_mk'.continuousOn_isOpen_iff D.punctured.isOpen]
  -- `Quotient.mk'` is `Quotient.mk` with the setoid found as an instance; core Lean states
  -- no lemma for this, so `cylinderCoord_mk` is matched up to unfolding it.
  exact fun x hx ↦ (D.continuousAt_sigmaCylinderCoord hx).continuousWithinAt.congr
    (fun y _ ↦ D.cylinderCoord_mk y) (D.cylinderCoord_mk x)

/-! ### Points of the punctured domain on the cylinders and on the trees -/

/-- **The point of a cylinder with coordinates `(s, t)`**: the class of
`e^{2π(s + i t)} = Complex.cylinderExp (s, t)` on the cylinder `i`, a point of the punctured
domain (`mk_coe_mem_punctured`). It is `1`-periodic in `t` (`cylinderPoint_add_one`) and its
coordinates are `(s, t)` (`cylinderCoord_cylinderPoint`). -/
def cylinderPoint (i : Fin (D.length + 1)) (p : ℝ × ℝ) : D.punctured :=
  ⟨Quotient.mk _ ⟨D.cylinders i,
      ((Complex.cylinderExp (p.1, (p.2 : AddCircle (1 : ℝ))) : ℂ) : OnePoint ℂ)⟩,
    D.mk_coe_mem_punctured _ (Complex.cylinderExp_ne_zero _)⟩

theorem coe_cylinderPoint (i : Fin (D.length + 1)) (p : ℝ × ℝ) :
    (D.cylinderPoint i p : GluedCurve D.data) = Quotient.mk _ ⟨D.cylinders i,
      ((Complex.cylinderExp (p.1, (p.2 : AddCircle (1 : ℝ))) : ℂ) : OnePoint ℂ)⟩ :=
  (rfl)

/-- The point of a cylinder with coordinates `(s, t)` is `1`-periodic in `t`. -/
@[simp]
theorem cylinderPoint_add_one (i : Fin (D.length + 1)) (s t : ℝ) :
    D.cylinderPoint i (s, t + 1) = D.cylinderPoint i (s, t) := by
  ext1
  rw [coe_cylinderPoint, coe_cylinderPoint, AddCircle.coe_add_period]

/-- The points of a cylinder with coordinates `(s, 0)` and `(s, 1)` agree. -/
@[simp]
theorem cylinderPoint_one (i : Fin (D.length + 1)) (s : ℝ) :
    D.cylinderPoint i (s, 1) = D.cylinderPoint i (s, 0) := by
  simpa using D.cylinderPoint_add_one i s 0

/-- The point of a cylinder with coordinates `(s, t)` depends continuously on `(s, t)`. -/
@[fun_prop]
theorem continuous_cylinderPoint (i : Fin (D.length + 1)) : Continuous (D.cylinderPoint i) := by
  refine Continuous.subtype_mk ?_ _
  exact continuous_quot_mk.comp (continuous_sigmaMk.comp (OnePoint.continuous_coe.comp
    (Complex.continuous_cylinderExp.comp (continuous_fst.prodMk
      ((AddCircle.continuous_mk' 1).comp continuous_snd)))))

/-- The coordinates of the point of a cylinder with coordinates `(s, t)` are `(s, t)`. -/
@[simp]
theorem cylinderCoord_cylinderPoint (i : Fin (D.length + 1)) (p : ℝ × ℝ) :
    D.cylinderCoord (D.cylinderPoint i p) = (p.1, (p.2 : AddCircle (1 : ℝ))) := by
  rw [coe_cylinderPoint, cylinderCoord_mk_cylinders, Complex.cylinderCoord_cylinderExp]

/-- **The point `z` of a component `v` that is not a cylinder**, a point of the punctured domain
(`mk_mem_punctured_of_notMem_range`). -/
def spherePoint {v : D.V} (hv : v ∉ range D.cylinders) (z : OnePoint ℂ) : D.punctured :=
  ⟨Quotient.mk _ ⟨v, z⟩, D.mk_mem_punctured_of_notMem_range hv z⟩

theorem coe_spherePoint {v : D.V} (hv : v ∉ range D.cylinders) (z : OnePoint ℂ) :
    (D.spherePoint hv z : GluedCurve D.data) = Quotient.mk _ ⟨v, z⟩ :=
  (rfl)

/-- The coordinates at the point `z` of a component `v` that is not a cylinder are those of the
point of attachment of `v`. -/
@[simp]
theorem cylinderCoord_spherePoint {v : D.V} (hv : v ∉ range D.cylinders) (z : OnePoint ℂ) :
    D.cylinderCoord (D.spherePoint hv z) = OnePoint.cylinderCoord (D.attachmentPoint v) := by
  rw [coe_spherePoint, cylinderCoord_mk, D.sigmaCylinderCoord_of_notMem_range (x := ⟨v, z⟩) hv]

/-- The point `z` of a component that is not a cylinder depends continuously on `z`. -/
@[fun_prop]
theorem continuous_spherePoint {v : D.V} (hv : v ∉ range D.cylinders) :
    Continuous (D.spherePoint hv) :=
  (continuous_quot_mk.comp (continuous_sigmaMk (σ := fun _ : D.V ↦ OnePoint ℂ) (i := v))).subtype_mk
    fun z ↦ D.mk_mem_punctured_of_notMem_range hv z

/-! ### Curves read along the cylinders -/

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

variable {X : Type*}

/-- **A family of curves read along the cylinders, on the normalization.** Given one curve
`c i : ℝ → X` for each cylinder, the value at a point `x` is `c i s`, where `i` is the index of the
cylinder to which the component of `x` is attached and `s` is the first coordinate of
`sigmaCylinderCoord x`: on a cylinder, the coordinate `s` of `x`; on a tree of spheres, that of its
point of attachment. -/
def sigmaAlongCylinders (c : Fin (D.length + 1) → ℝ → X) (x : Σ _ : D.V, OnePoint ℂ) : X :=
  c (D.attachedIndex x.1) (D.sigmaCylinderCoord x).1

/-- The definition of a family of curves read along the cylinders, on the normalization. -/
theorem sigmaAlongCylinders_def (c : Fin (D.length + 1) → ℝ → X) (x : Σ _ : D.V, OnePoint ℂ) :
    D.sigmaAlongCylinders c x = c (D.attachedIndex x.1) (D.sigmaCylinderCoord x).1 :=
  (rfl)

/-- On the `i`-th cylinder, a family of curves read along the cylinders, on the normalization, is
the curve `c i` at the first cylindrical coordinate. -/
@[simp]
theorem sigmaAlongCylinders_cylinders (c : Fin (D.length + 1) → ℝ → X) (i : Fin (D.length + 1))
    (z : OnePoint ℂ) :
    D.sigmaAlongCylinders c ⟨D.cylinders i, z⟩ = c i (OnePoint.cylinderCoord z).1 := by
  rw [sigmaAlongCylinders_def, attachedIndex_cylinders, sigmaCylinderCoord_cylinders]

/-- On a component that is not a cylinder, a family of curves read along the cylinders, on the
normalization, is the curve of its attached cylinder at the first cylindrical coordinate of its
point of attachment. -/
theorem sigmaAlongCylinders_of_notMem_range (c : Fin (D.length + 1) → ℝ → X)
    {x : Σ _ : D.V, OnePoint ℂ} (hx : x.1 ∉ range D.cylinders) :
    D.sigmaAlongCylinders c x =
      c (D.attachedIndex x.1) (OnePoint.cylinderCoord (D.attachmentPoint x.1)).1 := by
  rw [sigmaAlongCylinders_def, D.sigmaCylinderCoord_of_notMem_range hx]

/-- A family of curves read along the cylinders takes the same value at the two flag points of a
node of the punctured domain. -/
theorem sigmaAlongCylinders_flagPoint_not (c : Fin (D.length + 1) → ℝ → X) {p : D.Flag × Bool}
    (hp : Quotient.mk (gluedRelSetoid D.data) (flagPoint D.data p) ∈ D.punctured) :
    D.sigmaAlongCylinders c (flagPoint D.data p) =
      D.sigmaAlongCylinders c (flagPoint D.data (p.1, !p.2)) := by
  rw [sigmaAlongCylinders_def, sigmaAlongCylinders_def, D.attachedIndex_flagPoint_not hp,
    D.sigmaCylinderCoord_flagPoint_not p]

open Classical in
/-- **A family of curves read along the cylinders.** Given one curve `c i : ℝ → X` for each
cylinder, the map on the glued curve whose value at a point of the punctured domain is `c i s`,
where `i` is the index of the cylinder on which the point lies or to which its tree of spheres is
attached, and `s` is the first coordinate of `cylinderCoord` there (`alongCylinders_mk_eq`). It is
continuous on the punctured domain when every `c i` is (`continuousOn_alongCylinders`). Off the
punctured domain, at the marks and at the nodes between consecutive cylinders, its value is
`c 0 0` (`alongCylinders_of_notMem_punctured`). -/
def alongCylinders (c : Fin (D.length + 1) → ℝ → X) : GluedCurve D.data → X :=
  GluedCurve.lift D.data
    (fun x ↦ if Quotient.mk (gluedRelSetoid D.data) x ∈ D.punctured then
      D.sigmaAlongCylinders c x else c 0 0) fun f ↦ by
    suffices h : ∀ p : D.Flag × Bool,
        (if Quotient.mk (gluedRelSetoid D.data) (flagPoint D.data p) ∈ D.punctured then
          D.sigmaAlongCylinders c (flagPoint D.data p) else c 0 0) =
        (if Quotient.mk (gluedRelSetoid D.data) (flagPoint D.data (p.1, !p.2)) ∈ D.punctured then
          D.sigmaAlongCylinders c (flagPoint D.data (p.1, !p.2)) else c 0 0) by
      simpa using h (f, false)
    intro p
    rw [mk_eq_mk_flagPoint_iff.2 (.inr rfl)]
    split_ifs with hp
    exacts [D.sigmaAlongCylinders_flagPoint_not c hp, rfl]

open Classical in
/-- A family of curves read along the cylinders, at the class of a point of the normalization. -/
theorem alongCylinders_mk (c : Fin (D.length + 1) → ℝ → X) (x : Σ _ : D.V, OnePoint ℂ) :
    D.alongCylinders c (Quotient.mk _ x) =
      if Quotient.mk (gluedRelSetoid D.data) x ∈ D.punctured then D.sigmaAlongCylinders c x
      else c 0 0 :=
  GluedCurve.lift_mk _ _ _ x

/-- On the punctured domain, a family of curves read along the cylinders is given by its value on
the normalization. -/
@[simp]
theorem alongCylinders_mk_of_mem_punctured (c : Fin (D.length + 1) → ℝ → X)
    {x : Σ _ : D.V, OnePoint ℂ} (hx : Quotient.mk (gluedRelSetoid D.data) x ∈ D.punctured) :
    D.alongCylinders c (Quotient.mk _ x) = D.sigmaAlongCylinders c x := by
  rw [alongCylinders_mk, ite_eq_left hx]

/-- **A family of curves read along the cylinders, on the punctured domain.** At the class of a
point `x` in the punctured domain, its value is `c i s`, with `i` the index of the cylinder to
which the component of `x` is attached and `s` the first coordinate of `cylinderCoord`. -/
theorem alongCylinders_mk_eq (c : Fin (D.length + 1) → ℝ → X) {x : Σ _ : D.V, OnePoint ℂ}
    (hx : Quotient.mk (gluedRelSetoid D.data) x ∈ D.punctured) :
    D.alongCylinders c (Quotient.mk _ x) =
      c (D.attachedIndex x.1) (D.cylinderCoord (Quotient.mk _ x)).1 := by
  rw [D.alongCylinders_mk_of_mem_punctured c hx, sigmaAlongCylinders_def, cylinderCoord_mk]

/-- Off the punctured domain, a family of curves read along the cylinders takes the value
`c 0 0`. -/
@[simp]
theorem alongCylinders_of_notMem_punctured (c : Fin (D.length + 1) → ℝ → X)
    {y : GluedCurve D.data} (hy : y ∉ D.punctured) : D.alongCylinders c y = c 0 0 := by
  induction y using Quotient.inductionOn with
  | h x => rw [alongCylinders_mk, ite_eq_right hy]

/-- **A family of curves read along the cylinders, on a cylinder.** At the class of a point
`z ≠ 0` of the `i`-th cylinder, its value is `c i s`, with `s` the first cylindrical coordinate of
`z`, given by `z = e^{2π(s + i t)}`. -/
theorem alongCylinders_mk_cylinders (c : Fin (D.length + 1) → ℝ → X) (i : Fin (D.length + 1))
    {z : ℂ} (hz : z ≠ 0) :
    D.alongCylinders c (Quotient.mk _ ⟨D.cylinders i, (z : OnePoint ℂ)⟩) =
      c i (Complex.cylinderCoord z).1 := by
  rw [D.alongCylinders_mk_eq c (D.mk_coe_mem_punctured _ hz), attachedIndex_cylinders,
    cylinderCoord_mk_cylinders]

/-- **A family of curves read along the cylinders, on a tree of spheres.** At every point of a
component `v` that is not a cylinder, its value is that at the point of attachment of `v` on its
attached cylinder. -/
theorem alongCylinders_mk_of_notMem_range (c : Fin (D.length + 1) → ℝ → X) {v : D.V}
    (hv : v ∉ range D.cylinders) (z : OnePoint ℂ) :
    D.alongCylinders c (Quotient.mk _ ⟨v, z⟩) =
      D.alongCylinders c (Quotient.mk _ ⟨D.attachedCylinder v, D.attachmentPoint v⟩) := by
  obtain ⟨w, hw, hwv⟩ := D.exists_attachmentPoint_eq_coe hv
  have hm := D.mk_coe_mem_punctured (D.attachedCylinder v) hw
  rw [← hwv] at hm
  rw [D.alongCylinders_mk_eq c (D.mk_mem_punctured_of_notMem_range hv z),
    D.alongCylinders_mk_eq c hm, D.cylinderCoord_mk_of_notMem_range hv,
    ← cylinders_attachedIndex, attachedIndex_cylinders]

/-- At the point with coordinates `(s, t)` of the cylinder `i`, a family of curves read along the
cylinders takes the value `c i s`. -/
@[simp]
theorem alongCylinders_cylinderPoint (c : Fin (D.length + 1) → ℝ → X) (i : Fin (D.length + 1))
    (p : ℝ × ℝ) : D.alongCylinders c (D.cylinderPoint i p) = c i p.1 := by
  rw [coe_cylinderPoint, D.alongCylinders_mk_cylinders c i (Complex.cylinderExp_ne_zero _),
    Complex.cylinderCoord_cylinderExp]

/-- At the point `z` of a component `v` that is not a cylinder, a family of curves read along the
cylinders takes the value of the curve of the cylinder to which `v` is attached, at the first
cylindrical coordinate of the point of attachment of `v`. -/
@[simp]
theorem alongCylinders_spherePoint (c : Fin (D.length + 1) → ℝ → X) {v : D.V}
    (hv : v ∉ range D.cylinders) (z : OnePoint ℂ) :
    D.alongCylinders c (D.spherePoint hv z) =
      c (D.attachedIndex v) (OnePoint.cylinderCoord (D.attachmentPoint v)).1 := by
  rw [coe_spherePoint, D.alongCylinders_mk_of_mem_punctured c
      (D.mk_mem_punctured_of_notMem_range hv z),
    D.sigmaAlongCylinders_of_notMem_range c (x := ⟨v, z⟩) hv]

/-- A family of continuous curves read along the cylinders is continuous, on the normalization, at
every point whose class lies in the punctured domain. -/
theorem continuousAt_sigmaAlongCylinders [TopologicalSpace X] {c : Fin (D.length + 1) → ℝ → X}
    (hc : ∀ i, Continuous (c i)) {x : Σ _ : D.V, OnePoint ℂ}
    (hx : Quotient.mk (gluedRelSetoid D.data) x ∈ D.punctured) :
    ContinuousAt (D.sigmaAlongCylinders c) x := by
  have h := D.continuousAt_sigmaCylinderCoord hx
  obtain ⟨v, z⟩ := x
  rw [ContinuousAt, Sigma.nhds_mk, Filter.tendsto_map'_iff] at h ⊢
  -- On the component `v`, the index of the attached cylinder is constant.
  have he : D.sigmaAlongCylinders c ∘ Sigma.mk v =
      c (D.attachedIndex v) ∘ Prod.fst ∘ (D.sigmaCylinderCoord ∘ Sigma.mk v) :=
    funext fun w ↦ D.sigmaAlongCylinders_def c ⟨v, w⟩
  rw [he]
  exact ((hc _).tendsto _).comp ((continuous_fst.tendsto _).comp h)

/-- **A family of continuous curves read along the cylinders is continuous on the punctured
domain.** -/
theorem continuousOn_alongCylinders [TopologicalSpace X] {c : Fin (D.length + 1) → ℝ → X}
    (hc : ∀ i, Continuous (c i)) :
    ContinuousOn (D.alongCylinders c) (D.punctured : Set (GluedCurve D.data)) := by
  rw [isQuotientMap_quotient_mk'.continuousOn_isOpen_iff D.punctured.isOpen]
  -- `Quotient.mk'` is `Quotient.mk` with the setoid found as an instance; core Lean states
  -- no lemma for this, so `alongCylinders_mk_of_mem_punctured` is matched up to unfolding it.
  exact fun x hx ↦ (D.continuousAt_sigmaAlongCylinders hc hx).continuousWithinAt.congr
    (fun y hy ↦ D.alongCylinders_mk_of_mem_punctured c hy)
    (D.alongCylinders_mk_of_mem_punctured c hx)

/-! ### Isomorphisms carry cylinders to cylinders -/

section Iso

variable {D} {D' : TrajectoryDomain}

/-- **Isomorphic trajectory domains have the same number of cylinders.** -/
theorem length_eq_of_iso (e : D.toTreeCurve.Iso D'.toTreeCurve) : D.length = D'.length := by
  rw [length_def, length_def, ← TreeCurve.Iso.vertexEquiv_fst_point e 0,
    ← TreeCurve.Iso.vertexEquiv_fst_point e 1, NodalGluing.Iso.dist_vertexEquiv]

/-- **An isomorphism of trajectory domains carries cylinders to cylinders, in order**: the `i`-th
cylinder of `D` to the `i`-th cylinder of `D'`. -/
@[simp]
theorem vertexEquiv_cylinders (e : D.toTreeCurve.Iso D'.toTreeCurve) (i : Fin (D.length + 1)) :
    e.toIso.vertexEquiv (D.cylinders i) =
      D'.cylinders (Fin.cast (congrArg (· + 1) (length_eq_of_iso e)) i) := by
  refine (D'.cylinders_eq_of_isBetween ?_ ?_).symm
  · simpa only [← TreeCurve.Iso.vertexEquiv_fst_point e, NodalGluing.Iso.isBetween_vertexEquiv_iff]
      using D.isBetween_cylinders i
  · simp only [← TreeCurve.Iso.vertexEquiv_fst_point e, NodalGluing.Iso.dist_vertexEquiv,
      dist_cylinders, Fin.val_cast]

/-- An isomorphism of trajectory domains carries the cylinder to which a component is attached to
the cylinder to which its image is attached. -/
@[simp]
theorem vertexEquiv_attachedCylinder (e : D.toTreeCurve.Iso D'.toTreeCurve) (v : D.V) :
    e.toIso.vertexEquiv (D.attachedCylinder v) = D'.attachedCylinder (e.toIso.vertexEquiv v) := by
  have h := (e.toIso.isBetween_vertexEquiv_iff).2 (D.isBetween_attachedCylinder v)
  have h₀ := (e.toIso.isBetween_vertexEquiv_iff).2 (D.isBetween_fst_marking_attachedCylinder v 0)
  have h₁ := (e.toIso.isBetween_vertexEquiv_iff).2 (D.isBetween_fst_marking_attachedCylinder v 1)
  simp only [TreeCurve.Iso.vertexEquiv_fst_point] at h h₀ h₁
  exact (D'.attachedCylinder_eq_of_isBetween h h₀ h₁).symm

/-- An isomorphism of trajectory domains preserves the index of the cylinder to which a component
is attached. -/
theorem attachedIndex_vertexEquiv (e : D.toTreeCurve.Iso D'.toTreeCurve) (v : D.V) :
    D'.attachedIndex (e.toIso.vertexEquiv v) =
      Fin.cast (congrArg (· + 1) (length_eq_of_iso e)) (D.attachedIndex v) := by
  rw [attachedIndex_eq_iff, ← vertexEquiv_attachedCylinder, ← cylinders_attachedIndex,
    vertexEquiv_cylinders]

/-- An isomorphism of trajectory domains carries the components that are cylinders exactly to the
components that are cylinders. -/
theorem vertexEquiv_mem_range_cylinders_iff (e : D.toTreeCurve.Iso D'.toTreeCurve) {v : D.V} :
    e.toIso.vertexEquiv v ∈ range D'.cylinders ↔ v ∈ range D.cylinders := by
  rw [← attachedCylinder_eq_self_iff, ← attachedCylinder_eq_self_iff,
    ← vertexEquiv_attachedCylinder, e.toIso.vertexEquiv.apply_eq_iff_eq]

/-! ### On a cylinder, an isomorphism is a dilation -/

/-- On every cylinder, an isomorphism of trajectory domains fixes the point `0`, the direction of
`x⁻`. -/
@[simp]
theorem componentDiffeomorph_cylinders_zero (e : D.toTreeCurve.Iso D'.toTreeCurve)
    (i : Fin (D.length + 1)) :
    e.toIso.componentDiffeomorph (D.cylinders i) ((0 : ℂ) : OnePoint ℂ) =
      ((0 : ℂ) : OnePoint ℂ) := by
  have h := TreeCurve.Iso.pointToward_vertexEquiv e (D.cylinders i) 0
  rw [vertexEquiv_cylinders, pointToward_cylinders_zero, pointToward_cylinders_zero] at h
  exact h.symm

/-- On every cylinder, an isomorphism of trajectory domains fixes the point `∞`, the direction of
`x⁺`. -/
@[simp]
theorem componentDiffeomorph_cylinders_infty (e : D.toTreeCurve.Iso D'.toTreeCurve)
    (i : Fin (D.length + 1)) :
    e.toIso.componentDiffeomorph (D.cylinders i) ∞ = ∞ := by
  have h := TreeCurve.Iso.pointToward_vertexEquiv e (D.cylinders i) 1
  rw [vertexEquiv_cylinders, pointToward_cylinders_one, pointToward_cylinders_one] at h
  exact h.symm

/-- The unit by which an isomorphism of trajectory domains dilates the `i`-th cylinder: on that
cylinder the isomorphism is `z ↦ cylinderScaling e i * z` (`componentDiffeomorph_cylinders_coe`).
-/
def cylinderScaling (e : D.toTreeCurve.Iso D'.toTreeCurve) (i : Fin (D.length + 1)) : ℂˣ :=
  ((e.toIso.componentDiffeomorph (D.cylinders i)).exists_apply_coe_eq_mul (by simp)
    (componentDiffeomorph_cylinders_zero e i) (componentDiffeomorph_cylinders_infty e i)).choose

/-- **On a cylinder, an isomorphism of trajectory domains is a dilation**: on the `i`-th cylinder
it is `z ↦ a * z` with `a = cylinderScaling e i`. -/
theorem componentDiffeomorph_cylinders_coe (e : D.toTreeCurve.Iso D'.toTreeCurve)
    (i : Fin (D.length + 1)) (z : ℂ) :
    e.toIso.componentDiffeomorph (D.cylinders i) z =
      ((cylinderScaling e i * z : ℂ) : OnePoint ℂ) :=
  ((e.toIso.componentDiffeomorph (D.cylinders i)).exists_apply_coe_eq_mul (by simp)
    (componentDiffeomorph_cylinders_zero e i)
    (componentDiffeomorph_cylinders_infty e i)).choose_spec z

/-- The unit of dilation of the `i`-th cylinder is the image of the point `1` of that cylinder;
in particular it does not depend on a choice. -/
theorem coe_cylinderScaling (e : D.toTreeCurve.Iso D'.toTreeCurve) (i : Fin (D.length + 1)) :
    (((cylinderScaling e i : ℂ) : ℂ) : OnePoint ℂ) =
      e.toIso.componentDiffeomorph (D.cylinders i) ((1 : ℂ) : OnePoint ℂ) := by
  rw [componentDiffeomorph_cylinders_coe, mul_one]

open Real in
/-- **On a cylinder, an isomorphism of trajectory domains is a translation in `s`**, together with
a rotation in `t`: in the coordinates `(s, t)` of the `i`-th cylinder it adds
`log ‖a‖ / (2π)` to `s` and the class of `arg a / (2π)` to `t`, where `a = cylinderScaling e i`
is its unit of dilation. -/
theorem cylinderCoord_componentDiffeomorph_cylinders (e : D.toTreeCurve.Iso D'.toTreeCurve)
    (i : Fin (D.length + 1)) {z : ℂ} (hz : z ≠ 0) :
    OnePoint.cylinderCoord (e.toIso.componentDiffeomorph (D.cylinders i) z) =
      OnePoint.cylinderCoord (z : OnePoint ℂ) +
        (Real.log ‖(cylinderScaling e i : ℂ)‖ / (2 * π),
          ((Complex.arg (cylinderScaling e i) / (2 * π) : ℝ) : AddCircle (1 : ℝ))) := by
  rw [componentDiffeomorph_cylinders_coe, OnePoint.cylinderCoord_coe_mul (Units.ne_zero _) hz]

/-! ### Isomorphisms carry the punctured domain and its coordinates along -/

/-- **An isomorphism of trajectory domains carries points of attachment along.** For a component
`v` that is not a cylinder, the point of attachment of its image is the image of the point of
attachment of `v` under the dilation by which the isomorphism acts on the cylinder to which `v` is
attached (`componentDiffeomorph_cylinders_coe`). -/
theorem attachmentPoint_vertexEquiv (e : D.toTreeCurve.Iso D'.toTreeCurve) {v : D.V}
    (hv : v ∉ range D.cylinders) :
    D'.attachmentPoint (e.toIso.vertexEquiv v) =
      e.toIso.componentDiffeomorph (D.cylinders (D.attachedIndex v)) (D.attachmentPoint v) := by
  have h : D.cylinders (D.attachedIndex v) ≠ v := by
    rw [cylinders_attachedIndex]
    exact mt D.attachedCylinder_eq_self_iff.1 hv
  rw [attachmentPoint_def, attachmentPoint_def, ← vertexEquiv_attachedCylinder,
    ← cylinders_attachedIndex, TreeCurve.Iso.flagPointToward_vertexEquiv e h]

open Real in
/-- **In coordinates, an isomorphism of trajectory domains moves points of attachment by a
translation and a rotation.** For a component `v` that is not a cylinder, the coordinates `(s, t)`
of the point of attachment of its image are those of the point of attachment of `v`, with
`log ‖a‖ / (2π)` added to `s` and the class of `arg a / (2π)` added to `t`, where `a` is the unit
by which the isomorphism dilates the cylinder to which `v` is attached. -/
theorem cylinderCoord_attachmentPoint_vertexEquiv (e : D.toTreeCurve.Iso D'.toTreeCurve)
    {v : D.V} (hv : v ∉ range D.cylinders) :
    OnePoint.cylinderCoord (D'.attachmentPoint (e.toIso.vertexEquiv v)) =
      OnePoint.cylinderCoord (D.attachmentPoint v) +
        (Real.log ‖(cylinderScaling e (D.attachedIndex v) : ℂ)‖ / (2 * π),
          ((Complex.arg (cylinderScaling e (D.attachedIndex v)) / (2 * π) : ℝ) :
            AddCircle (1 : ℝ))) := by
  obtain ⟨z, hz, h⟩ := D.exists_attachmentPoint_eq_coe hv
  rw [attachmentPoint_vertexEquiv e hv, h, cylinderCoord_componentDiffeomorph_cylinders e _ hz]

/-- An isomorphism of trajectory domains carries the point `0` of the `i`-th cylinder to the point
`0` of the `i`-th cylinder. -/
theorem gluedCurveHomeomorph_mk_cylinders_zero (e : D.toTreeCurve.Iso D'.toTreeCurve)
    (i : Fin (D.length + 1)) :
    e.toIso.gluedCurveHomeomorph (Quotient.mk _ ⟨D.cylinders i, ((0 : ℂ) : OnePoint ℂ)⟩) =
      Quotient.mk _ ⟨D'.cylinders (Fin.cast (congrArg (· + 1) (length_eq_of_iso e)) i),
        ((0 : ℂ) : OnePoint ℂ)⟩ := by
  rw [NodalGluing.Iso.gluedCurveHomeomorph_mk, ← NodalGluing.Iso.mk_componentDiffeomorph_apply,
    componentDiffeomorph_cylinders_zero, vertexEquiv_cylinders]

/-- An isomorphism of trajectory domains carries the point `∞` of the `i`-th cylinder to the point
`∞` of the `i`-th cylinder. -/
theorem gluedCurveHomeomorph_mk_cylinders_infty (e : D.toTreeCurve.Iso D'.toTreeCurve)
    (i : Fin (D.length + 1)) :
    e.toIso.gluedCurveHomeomorph (Quotient.mk _ ⟨D.cylinders i, ∞⟩) =
      Quotient.mk _ ⟨D'.cylinders (Fin.cast (congrArg (· + 1) (length_eq_of_iso e)) i), ∞⟩ := by
  rw [NodalGluing.Iso.gluedCurveHomeomorph_mk, ← NodalGluing.Iso.mk_componentDiffeomorph_apply,
    componentDiffeomorph_cylinders_infty, vertexEquiv_cylinders]

/-- A step of `gluedCurveHomeomorph_mem_punctured_iff`: an isomorphism of trajectory domains
carries the points outside the punctured domain to points outside the punctured domain. -/
private theorem gluedCurveHomeomorph_notMem_punctured (e : D.toTreeCurve.Iso D'.toTreeCurve)
    {x : GluedCurve D.data} (hx : x ∉ D.punctured) :
    e.toIso.gluedCurveHomeomorph x ∉ D'.punctured := by
  simp only [← SetLike.mem_coe, coe_punctured, mem_compl_iff, not_not, mem_union,
    mem_range] at hx ⊢
  rcases hx with ⟨i, rfl⟩ | ⟨i, rfl⟩
  · exact .inl ⟨_, (gluedCurveHomeomorph_mk_cylinders_zero e i).symm⟩
  · exact .inr ⟨_, (gluedCurveHomeomorph_mk_cylinders_infty e i).symm⟩

/-- **An isomorphism of trajectory domains preserves the punctured domain**: the homeomorphism of
glued curves that it induces sends a point into the punctured domain of `D'` exactly when the
point lies in the punctured domain of `D`. -/
@[simp]
theorem gluedCurveHomeomorph_mem_punctured_iff (e : D.toTreeCurve.Iso D'.toTreeCurve)
    {x : GluedCurve D.data} :
    e.toIso.gluedCurveHomeomorph x ∈ D'.punctured ↔ x ∈ D.punctured := by
  refine ⟨not_imp_not.1 (gluedCurveHomeomorph_notMem_punctured e), not_imp_not.1 fun h ↦ ?_⟩
  have h' := gluedCurveHomeomorph_notMem_punctured e.symm h
  rwa [AuxiliaryIso.toIso_symm, NodalGluing.Iso.gluedCurveHomeomorph_symm,
    Homeomorph.symm_apply_apply] at h'

/-- **The homeomorphism of punctured domains** induced by an isomorphism of trajectory domains: the
restriction of Tau Ceti's `NodalGluing.Iso.gluedCurveHomeomorph`
(`gluedCurveHomeomorph_mem_punctured_iff`). -/
def puncturedHomeomorph (e : D.toTreeCurve.Iso D'.toTreeCurve) : D.punctured ≃ₜ D'.punctured :=
  e.toIso.gluedCurveHomeomorph.subtype fun _ ↦ (gluedCurveHomeomorph_mem_punctured_iff e).symm

/-- The homeomorphism of punctured domains acts as the homeomorphism of glued curves. -/
@[simp]
theorem coe_puncturedHomeomorph_apply (e : D.toTreeCurve.Iso D'.toTreeCurve) (x : D.punctured) :
    (puncturedHomeomorph e x : GluedCurve D'.data) = e.toIso.gluedCurveHomeomorph x :=
  Homeomorph.subtype_apply_coe _ _ x

/-- The inverse of the homeomorphism of punctured domains acts as the inverse of the
homeomorphism of glued curves. -/
@[simp]
theorem coe_puncturedHomeomorph_symm_apply (e : D.toTreeCurve.Iso D'.toTreeCurve)
    (y : D'.punctured) :
    ((puncturedHomeomorph e).symm y : GluedCurve D.data) = e.toIso.gluedCurveHomeomorph.symm y :=
  Homeomorph.subtype_symm_apply_coe _ _ y

variable (D) in
/-- The homeomorphism of punctured domains induced by the identity is the identity. -/
@[simp]
theorem puncturedHomeomorph_refl :
    puncturedHomeomorph (AuxiliaryIso.refl _ _ D.toTreeCurve.markingSumEmpty) =
      Homeomorph.refl D.punctured :=
  Homeomorph.ext fun x ↦ Subtype.ext <| by
    rw [coe_puncturedHomeomorph_apply, AuxiliaryIso.toIso_refl,
      NodalGluing.Iso.gluedCurveHomeomorph_refl, Homeomorph.refl_apply, Homeomorph.refl_apply,
      id_eq, id_eq]

/-- The homeomorphism of punctured domains induced by the inverse is the inverse. -/
@[simp]
theorem puncturedHomeomorph_symm (e : D.toTreeCurve.Iso D'.toTreeCurve) :
    puncturedHomeomorph e.symm = (puncturedHomeomorph e).symm :=
  Homeomorph.ext fun x ↦ Subtype.ext <| by
    rw [coe_puncturedHomeomorph_apply, coe_puncturedHomeomorph_symm_apply,
      AuxiliaryIso.toIso_symm, NodalGluing.Iso.gluedCurveHomeomorph_symm]

/-- The homeomorphism of punctured domains induced by a composite is the composite. -/
@[simp]
theorem puncturedHomeomorph_trans {D'' : TrajectoryDomain} (e : D.toTreeCurve.Iso D'.toTreeCurve)
    (e' : D'.toTreeCurve.Iso D''.toTreeCurve) :
    puncturedHomeomorph (e.trans e') = (puncturedHomeomorph e).trans (puncturedHomeomorph e') :=
  Homeomorph.ext fun x ↦ Subtype.ext <| by
    rw [coe_puncturedHomeomorph_apply, Homeomorph.trans_apply, coe_puncturedHomeomorph_apply,
      coe_puncturedHomeomorph_apply, AuxiliaryIso.toIso_trans,
      NodalGluing.Iso.gluedCurveHomeomorph_trans, Homeomorph.trans_apply]

open Real in
/-- **An isomorphism of trajectory domains translates `s` and rotates `t`.** At a point
of the punctured domain lying on a component `v`, the coordinates `(s, t)` of its image are its
own coordinates with `log ‖a‖ / (2π)` added to `s` and the class of `arg a / (2π)` added to `t`,
where `a` is the unit by which the isomorphism dilates the cylinder to which `v` is attached: the
`i`-th cylinder itself when `v` is the `i`-th cylinder. -/
theorem cylinderCoord_gluedCurveHomeomorph_mk (e : D.toTreeCurve.Iso D'.toTreeCurve)
    {x : Σ _ : D.V, OnePoint ℂ} (hx : Quotient.mk (gluedRelSetoid D.data) x ∈ D.punctured) :
    D'.cylinderCoord (e.toIso.gluedCurveHomeomorph (Quotient.mk _ x)) =
      D.cylinderCoord (Quotient.mk _ x) +
        (Real.log ‖(cylinderScaling e (D.attachedIndex x.1) : ℂ)‖ / (2 * π),
          ((Complex.arg (cylinderScaling e (D.attachedIndex x.1)) / (2 * π) : ℝ) :
            AddCircle (1 : ℝ))) := by
  obtain ⟨v, z⟩ := x
  rw [NodalGluing.Iso.gluedCurveHomeomorph_mk, cylinderCoord_mk, cylinderCoord_mk,
    ← NodalGluing.Iso.mk_componentDiffeomorph_apply]
  by_cases hv : v ∈ range D.cylinders
  · obtain ⟨i, rfl⟩ := hv
    have hz := (D.mk_mem_punctured_iff.1 hx i)
    obtain ⟨z, rfl⟩ := OnePoint.ne_infty_iff_exists.1 fun h ↦ hz.2 (h ▸ rfl)
    have hz0 : z ≠ 0 := by
      rintro rfl
      exact hz.1 rfl
    rw [D'.sigmaCylinderCoord_of_mem_range ⟨_, (vertexEquiv_cylinders e i).symm⟩,
      sigmaCylinderCoord_cylinders, attachedIndex_cylinders,
      cylinderCoord_componentDiffeomorph_cylinders e i hz0]
  · rw [D'.sigmaCylinderCoord_of_notMem_range ((vertexEquiv_mem_range_cylinders_iff e).not.2 hv),
      D.sigmaCylinderCoord_of_notMem_range hv, cylinderCoord_attachmentPoint_vertexEquiv e hv]

end Iso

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
