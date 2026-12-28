/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Plumbing.Stratum
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Trajectory.Glue.Coord
import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Plumbing.Smoothing.PointToward
import TauCeti.Combinatorics.Graph.Serre.Between

/-!
# The glued trajectory domain

Let `D` be a trajectory domain, `a j ≥ 0` a real parameter at each break `j`, `t f` a complex
parameter at each node, and suppose that radii fit the necks of the gluing parameters
`D.glueParam a t` of `Glue/Param.lean` (`TreeCurve.NeckDiscs`). The glued trajectory domain
`TrajectoryDomain.glue D a t h ha` is built in two steps.

1. Smooth `D.toTreeCurve` by `TreeCurve.smoothing`, in the centred coordinates
   `TreeCurve.centeredCoord` and with the homogeneous coordinates `TreeCurve.specialVector` of the
   special points. Its components are the classes of components of `D` joined by nodes with
   nonzero gluing parameter, each read in the coordinate of its base component, and a surviving
   special point `p` of `D` sits on its class at `TreeCurve.smoothingPoint`.
2. Move each special point of the smoothed tree by the change of coordinate
   `TrajectoryDomain.glueCoord` of its class (`Glue/Coord.lean`), with
   `TreeCurve.moveSpecialPoints`: the special point `p` goes to `TrajectoryDomain.gluePoint`,
   the image of its position under `glueCoord`. A Möbius transformation is injective, so the
   moved special points of a class stay pairwise distinct
   (`TrajectoryDomain.eq_of_gluePoint_eq`).

The result is a trajectory domain. Its dual tree is that of the smoothed tree, and a class lies
between the classes of the marks there exactly when it contains a cylinder of `D`
(`TreeCurve.isBetween_serreGraph_smoothing_iff`). On such a class, the component nearest to the
mark `x⁻` (`TreeCurve.exists_forall_isBetween_and_specialPoint_eq_pointToward`) lies between a
cylinder of the class and `x⁻`, so it is itself a cylinder, and the projection of `x⁻` onto it
is its point `0`: the mark `x⁻` or the flag point of the break before it, which survives the
smoothing. The projection of `x⁻` onto the class of the smoothed tree is the position of that
point (`TreeCurve.pointToward_smoothing`), which the change of coordinate sends to `0`
(`TrajectoryDomain.glueCoord_smul_smoothingPoint_of_eq_zero`); moving the special points moves
the projection with them (`TreeCurve.pointToward_moveSpecialPoints`). The same holds for `x⁺`
and `∞`.

## Main definitions

* `SymplecticGeometry.Floer.TrajectoryDomain.gluePoint`: the position of a special point of the
  smoothed tree in the coordinate of the glued cylinder.
* `SymplecticGeometry.Floer.TrajectoryDomain.glue`: the glued trajectory domain.
* `SymplecticGeometry.Floer.TrajectoryDomain.glueComponentEquiv`: the components of the glued
  domain are the classes of components of `D`.
* `SymplecticGeometry.Floer.TrajectoryDomain.glueNodeEquiv`: the nodes of the glued domain are the
  nodes of `D` with vanishing gluing parameter.
* `SymplecticGeometry.Floer.TrajectoryDomain.glueSpecialPointIndex`: the special point of `D` that
  a branch or a label of the glued domain names.

## Main results

* `SymplecticGeometry.Floer.TrajectoryDomain.eq_of_gluePoint_eq`: the moved special points of a
  component of the smoothed tree are pairwise distinct.
* `SymplecticGeometry.Floer.TrajectoryDomain.specialPoint_glue`: the special points of the glued
  domain, on the classes of those of `D`.
* `SymplecticGeometry.Floer.TrajectoryDomain.crosses_serreGraph_glue_iff`,
  `SymplecticGeometry.Floer.TrajectoryDomain.isBetween_serreGraph_glue_iff` and
  `SymplecticGeometry.Floer.TrajectoryDomain.dist_serreGraph_glue`: crossings, betweenness and
  distances of classes in the dual tree of the glued domain, read in the dual tree of `D`.
* `SymplecticGeometry.Floer.TrajectoryDomain.attachedCylinder_glue`: the class of a component is
  attached to the class of its cylinder.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Appendix C, §C.1 and §C.3.
-/

public noncomputable section

open Set TauCeti NodalGluing SymplecticGeometry.StableCurve
open scoped OnePoint

namespace SymplecticGeometry.Floer

namespace TrajectoryDomain

variable {D : TrajectoryDomain} {a : Fin D.length → ℝ} {t : D.Flag → ℂ}
  (h : ∃ r, D.NeckDiscs D.centeredCoord D.specialVector (D.glueParam a t) r)

/-! ### The moved special points of the smoothed tree -/

/-- **The position of a special point on the glued domain.** For a special point `p` of the
tree `D.toTreeCurve` smoothed at the nodes with nonzero gluing parameter `D.glueParam a t`, the
image of its position `TreeCurve.smoothingPoint` on its class under the change of coordinate
`TrajectoryDomain.glueCoord` of the class. -/
def gluePoint
    (p : (D.toTreeCurve.smoothing (D.glueParam a t) h D.eq_of_det_specialVector_eq_zero).Flag ×
      Bool ⊕ Fin 2) : OnePoint ℂ :=
  let q := D.toTreeCurve.smoothingSpecialPointIndex (D.glueParam a t) h
    D.eq_of_det_specialVector_eq_zero p
  D.glueCoord a t (D.data.contractClass _ (D.marking.specialPoint q).1) •
    D.smoothingPoint D.centeredCoord D.specialVector (D.glueParam a t) q

theorem gluePoint_def
    (p : (D.toTreeCurve.smoothing (D.glueParam a t) h D.eq_of_det_specialVector_eq_zero).Flag ×
      Bool ⊕ Fin 2) :
    gluePoint h p =
      D.glueCoord a t (D.data.contractClass _ (D.marking.specialPoint
        (D.toTreeCurve.smoothingSpecialPointIndex (D.glueParam a t) h
          D.eq_of_det_specialVector_eq_zero p)).1) •
      D.smoothingPoint D.centeredCoord D.specialVector (D.glueParam a t)
        (D.toTreeCurve.smoothingSpecialPointIndex (D.glueParam a t) h
          D.eq_of_det_specialVector_eq_zero p) :=
  (rfl)

/-- **The moved special points stay distinct.** Two special points of one component of the
smoothed tree with the same position on the glued domain are equal: the change of coordinate of
the component is injective, and the special points of the smoothed tree are distinct. -/
theorem eq_of_gluePoint_eq
    (p q : (D.toTreeCurve.smoothing (D.glueParam a t) h D.eq_of_det_specialVector_eq_zero).Flag ×
      Bool ⊕ Fin 2)
    (h₁ : ((D.toTreeCurve.smoothing (D.glueParam a t) h
      D.eq_of_det_specialVector_eq_zero).marking.specialPoint p).1 =
        ((D.toTreeCurve.smoothing (D.glueParam a t) h
          D.eq_of_det_specialVector_eq_zero).marking.specialPoint q).1)
    (h₂ : gluePoint h p = gluePoint h q) : p = q := by
  refine (D.toTreeCurve.smoothing (D.glueParam a t) h
    D.eq_of_det_specialVector_eq_zero).marking.specialPoint_injective ?_
  rw [TreeCurve.specialPoint_smoothing, TreeCurve.specialPoint_smoothing] at h₁ ⊢
  have hc := (Equiv.injective _) h₁
  rw [gluePoint_def, gluePoint_def, hc] at h₂
  exact Sigma.ext h₁ (heq_of_eq (smul_left_cancel _ h₂))

/-! ### The glued domain -/

/-- On a class between the classes of the marks in the smoothed tree, the component nearest to
the mark of `l` is a cylinder of `D`, and the projection of the mark of `l` onto it is a special
point that survives the smoothing. -/
private theorem exists_cylinders_specialPoint_eq_pointToward
    {c : D.data.ContractClass {f | D.glueParam a t f ≠ 0}}
    (hc : (serreGraph (D.toTreeCurve.smoothing (D.glueParam a t) h
      D.eq_of_det_specialVector_eq_zero).data).IsBetween
        ((D.toTreeCurve.smoothing (D.glueParam a t) h
          D.eq_of_det_specialVector_eq_zero).marking.point 0).1
        ((D.toTreeCurve.smoothingComponentEquiv (D.glueParam a t) h
          D.eq_of_det_specialVector_eq_zero).symm c)
        ((D.toTreeCurve.smoothing (D.glueParam a t) h
          D.eq_of_det_specialVector_eq_zero).marking.point 1).1) (l : Fin 2) :
    ∃ i q, D.data.contractClass _ (D.cylinders i) = c ∧
      D.marking.specialPoint q = ⟨D.cylinders i, D.pointToward (D.cylinders i) l⟩ ∧
      ∀ e, q = .inl e → D.glueParam a t e.1 = 0 := by
  obtain ⟨v, rfl, hv, q, hq, hqτ⟩ :=
    TreeCurve.exists_forall_isBetween_and_specialPoint_eq_pointToward _ c l
  rw [TreeCurve.fst_marking_point_smoothing, TreeCurve.fst_marking_point_smoothing,
    TreeCurve.isBetween_serreGraph_smoothing_iff] at hc
  obtain ⟨v', hv', hb⟩ := hc
  have hb' : (serreGraph D.data).IsBetween (D.marking.point 0).1 v (D.marking.point 1).1 := by
    fin_cases l
    · exact hb.trans_left (hv v' hv')
    · exact (hb.symm.trans_left (hv v' hv')).symm
  obtain ⟨i, rfl⟩ := D.mem_range_cylinders_iff.2 hb'
  exact ⟨i, q, rfl, hq, fun e he ↦ not_not.1 (hqτ e he)⟩

/-- On a component between the components of the marks in the smoothed tree with moved special
points, the projection of the mark of `l` is the image, under the change of coordinate of the
class, of the position of the projection of the mark of `l` onto a cylinder of `D` in the
class. -/
private theorem exists_pointToward_moveSpecialPoints_gluePoint
    {c : (D.toTreeCurve.smoothing (D.glueParam a t) h D.eq_of_det_specialVector_eq_zero).V}
    (hc : (serreGraph ((D.toTreeCurve.smoothing (D.glueParam a t) h
      D.eq_of_det_specialVector_eq_zero).moveSpecialPoints (gluePoint h)
        (eq_of_gluePoint_eq h)).data).IsBetween
        (((D.toTreeCurve.smoothing (D.glueParam a t) h
          D.eq_of_det_specialVector_eq_zero).moveSpecialPoints (gluePoint h)
            (eq_of_gluePoint_eq h)).marking.point 0).1 c
        (((D.toTreeCurve.smoothing (D.glueParam a t) h
          D.eq_of_det_specialVector_eq_zero).moveSpecialPoints (gluePoint h)
            (eq_of_gluePoint_eq h)).marking.point 1).1) (l : Fin 2) :
    ∃ i q, D.marking.specialPoint q = ⟨D.cylinders i, D.pointToward (D.cylinders i) l⟩ ∧
      ((D.toTreeCurve.smoothing (D.glueParam a t) h
        D.eq_of_det_specialVector_eq_zero).moveSpecialPoints (gluePoint h)
          (eq_of_gluePoint_eq h)).pointToward c l =
        D.glueCoord a t (D.data.contractClass _ (D.marking.specialPoint q).1) •
          D.smoothingPoint D.centeredCoord D.specialVector (D.glueParam a t) q := by
  have hc' := (TreeCurve.isBetween_serreGraph_moveSpecialPoints_iff _).1 hc
  obtain ⟨c, rfl⟩ := (D.toTreeCurve.smoothingComponentEquiv _ h _).symm.surjective c
  obtain ⟨i, q, rfl, hq, hqτ⟩ := exists_cylinders_specialPoint_eq_pointToward h hc' l
  obtain ⟨q', rfl⟩ :=
    (D.toTreeCurve.mem_range_smoothingSpecialPointIndex_iff _ h D.eq_of_det_specialVector_eq_zero).2
      hqτ
  refine ⟨i, _, hq, ?_⟩
  rw [TreeCurve.pointToward_moveSpecialPoints _ (q := q'), gluePoint_def]
  rw [TreeCurve.specialPoint_smoothing, TreeCurve.pointToward_smoothing hq hqτ, hq]

variable (D a t) in
/-- **The glued trajectory domain.** For parameters `a ≥ 0` at the breaks and `t` at the nodes,
such that radii fit the necks of the gluing parameters `D.glueParam a t` (`TreeCurve.NeckDiscs`):
the tree of spheres `D.toTreeCurve` smoothed at the nodes with nonzero gluing parameter
(`TreeCurve.smoothing`), in the centred coordinates, with each special point moved by the change
of coordinate `TrajectoryDomain.glueCoord` of its class to `TrajectoryDomain.gluePoint`. The
cylinders of `D` joined by glued breaks form one cylinder, each shifted as in `Glue/Coord.lean`.

Its body is exposed, so that other files see that its components and nodes are those of the
smoothed tree. -/
@[expose]
def glue (h : ∃ r, D.NeckDiscs D.centeredCoord D.specialVector (D.glueParam a t) r)
    (ha : 0 ≤ a) : TrajectoryDomain where
  toTreeCurve := (D.toTreeCurve.smoothing (D.glueParam a t) h
    D.eq_of_det_specialVector_eq_zero).moveSpecialPoints (gluePoint h) (eq_of_gluePoint_eq h)
  pointToward_zero_of_isBetween c hc := by
    obtain ⟨i, q, hq, he⟩ := exists_pointToward_moveSpecialPoints_gluePoint h hc 0
    rw [D.pointToward_cylinders_zero] at hq
    exact he.trans (glueCoord_smul_smoothingPoint_of_eq_zero ha hq)
  pointToward_one_of_isBetween c hc := by
    obtain ⟨i, q, hq, he⟩ := exists_pointToward_moveSpecialPoints_gluePoint h hc 1
    rw [D.pointToward_cylinders_one] at hq
    exact he.trans (glueCoord_smul_smoothingPoint_of_eq_infty ha hq)

variable (ha : 0 ≤ a)

/-- The tree of spheres of the glued domain is the smoothed tree of `D` with its special points
moved to their positions `TrajectoryDomain.gluePoint`. -/
@[simp]
theorem toTreeCurve_glue :
    (D.glue a t h ha).toTreeCurve = (D.toTreeCurve.smoothing (D.glueParam a t) h
      D.eq_of_det_specialVector_eq_zero).moveSpecialPoints (gluePoint h) (eq_of_gluePoint_eq h) :=
  (rfl)

/-- **The components of the glued domain are the classes** of components of `D` joined by nodes
with nonzero gluing parameter: the inverse of `TreeCurve.smoothingComponentEquiv`, since the
glued domain has the components of the smoothed tree. -/
def glueComponentEquiv :
    D.data.ContractClass {f | D.glueParam a t f ≠ 0} ≃ (D.glue a t h ha).V :=
  (D.toTreeCurve.smoothingComponentEquiv (D.glueParam a t) h
    D.eq_of_det_specialVector_eq_zero).symm

theorem glueComponentEquiv_def (c : D.data.ContractClass {f | D.glueParam a t f ≠ 0}) :
    glueComponentEquiv h ha c =
      (D.toTreeCurve.smoothingComponentEquiv (D.glueParam a t) h
        D.eq_of_det_specialVector_eq_zero).symm c :=
  (rfl)

/-- **The nodes of the glued domain are the nodes of `D` with vanishing gluing parameter**: the
map `TreeCurve.smoothingNodeEquiv`, since the glued domain has the nodes of the smoothed tree. -/
def glueNodeEquiv : (D.glue a t h ha).Flag ≃ {f // D.glueParam a t f = 0} :=
  D.toTreeCurve.smoothingNodeEquiv (D.glueParam a t) h D.eq_of_det_specialVector_eq_zero

theorem glueNodeEquiv_def (f : (D.glue a t h ha).Flag) :
    glueNodeEquiv h ha f =
      D.toTreeCurve.smoothingNodeEquiv (D.glueParam a t) h D.eq_of_det_specialVector_eq_zero f :=
  (rfl)

/-- The first end of a node of the glued domain is the class of the first end in `D` of the
node that it names. -/
@[simp]
theorem glueComponentEquiv_symm_fst (f : (D.glue a t h ha).Flag) :
    (glueComponentEquiv h ha).symm ((D.glue a t h ha).data.fst f) =
      D.data.contractClass _ (D.data.fst (glueNodeEquiv h ha f)) :=
  D.toTreeCurve.smoothingComponentEquiv_fst _ h _ f

/-- The second end of a node of the glued domain is the class of the second end in `D` of the
node that it names. -/
@[simp]
theorem glueComponentEquiv_symm_snd (f : (D.glue a t h ha).Flag) :
    (glueComponentEquiv h ha).symm ((D.glue a t h ha).data.snd f) =
      D.data.contractClass _ (D.data.snd (glueNodeEquiv h ha f)) :=
  D.toTreeCurve.smoothingComponentEquiv_snd _ h _ f

/-- The special point of `D` that a branch or a label of the glued domain names: the same branch
of the node of `D` that its node names (`TrajectoryDomain.glueNodeEquiv`), or the same label. -/
def glueSpecialPointIndex : (D.glue a t h ha).Flag × Bool ⊕ Fin 2 → D.Flag × Bool ⊕ Fin 2 :=
  D.toTreeCurve.smoothingSpecialPointIndex (D.glueParam a t) h D.eq_of_det_specialVector_eq_zero

theorem glueSpecialPointIndex_def (p : (D.glue a t h ha).Flag × Bool ⊕ Fin 2) :
    glueSpecialPointIndex h ha p =
      D.toTreeCurve.smoothingSpecialPointIndex (D.glueParam a t) h
        D.eq_of_det_specialVector_eq_zero p :=
  (rfl)

@[simp]
theorem glueSpecialPointIndex_inl (e : (D.glue a t h ha).Flag × Bool) :
    glueSpecialPointIndex h ha (.inl e) = .inl ((glueNodeEquiv h ha e.1 : D.Flag), e.2) :=
  D.toTreeCurve.smoothingSpecialPointIndex_inl _ h _ e

@[simp]
theorem glueSpecialPointIndex_inr (l : Fin 2) : glueSpecialPointIndex h ha (.inr l) = .inr l :=
  D.toTreeCurve.smoothingSpecialPointIndex_inr _ h _ l

/-- The source of a branch of the glued domain is the class of the source of the same branch of
the node of `D` that it names. -/
theorem src_serreGraph_glue (e : (D.glue a t h ha).Flag × Bool) :
    (serreGraph (D.glue a t h ha).data).src e =
      glueComponentEquiv h ha (D.data.contractClass _
        ((serreGraph D.data).src ((glueNodeEquiv h ha e.1 : D.Flag), e.2))) :=
  -- The dual tree of the glued domain is that of the smoothed tree, through the exposed body of
  -- `TrajectoryDomain.glue`.
  (TreeCurve.src_serreGraph_moveSpecialPoints (eq_of_gluePoint_eq h) e).trans
    (TreeCurve.src_serreGraph_smoothing _ h _ e)

/-- **Crossings in the dual tree of the glued domain.** A branch of the glued domain is crossed
on the way from the class of `u` to the class of `w` exactly when the same branch of the node of
`D` that it names (`TrajectoryDomain.glueNodeEquiv`) is crossed on the way from `u` to `w` in the
dual tree of `D`. -/
theorem crosses_serreGraph_glue_iff {u w : D.V} {e : (D.glue a t h ha).Flag × Bool} :
    (serreGraph (D.glue a t h ha).data).Crosses
        (glueComponentEquiv h ha (D.data.contractClass _ u))
        (glueComponentEquiv h ha (D.data.contractClass _ w)) e ↔
      (serreGraph D.data).Crosses u w ((glueNodeEquiv h ha e.1 : D.Flag), e.2) := by
  simp only [glueComponentEquiv_def, glueNodeEquiv_def]
  -- The dual tree of the glued domain is that of the smoothed tree; `exact` sees this through
  -- the exposed body of `TrajectoryDomain.glue`.
  exact (TreeCurve.crosses_serreGraph_moveSpecialPoints_iff (eq_of_gluePoint_eq h)).trans
    TreeCurve.crosses_serreGraph_smoothing_iff

/-- **The special points of the glued domain.** The special point of a branch or a label of the
glued domain lies on the class of the special point `q` of `D` that it names
(`TrajectoryDomain.glueSpecialPointIndex`), at the image of the position of `q` on its class
under the change of coordinate of the class. -/
theorem specialPoint_glue (p : (D.glue a t h ha).Flag × Bool ⊕ Fin 2) :
    (D.glue a t h ha).marking.specialPoint p =
      ⟨glueComponentEquiv h ha (D.data.contractClass _
          (D.marking.specialPoint (glueSpecialPointIndex h ha p)).1),
        D.glueCoord a t (D.data.contractClass _
            (D.marking.specialPoint (glueSpecialPointIndex h ha p)).1) •
          D.smoothingPoint D.centeredCoord D.specialVector (D.glueParam a t)
            (glueSpecialPointIndex h ha p)⟩ := by
  rw [glueSpecialPointIndex_def]
  -- `p` is a branch or a label of the smoothed tree only through the exposed body of
  -- `TrajectoryDomain.glue`, which the `trans` steps below see through.
  exact (TreeCurve.specialPoint_moveSpecialPoints (eq_of_gluePoint_eq h) p).trans
    (Sigma.ext ((congrArg Sigma.fst (D.toTreeCurve.specialPoint_smoothing _ h _ p)).trans
      (glueComponentEquiv_def h ha _).symm) (heq_of_eq (gluePoint_def h p)))

/-- The component of a mark of the glued domain is the class of the component of the mark
in `D`. -/
theorem fst_marking_point_glue (l : Fin 2) :
    ((D.glue a t h ha).marking.point l).1 =
      glueComponentEquiv h ha (D.data.contractClass _ (D.marking.point l).1) := by
  rw [glueComponentEquiv_def]
  -- The marks of the glued domain are those of the smoothed tree; `exact` sees this through the
  -- exposed body of `TrajectoryDomain.glue`.
  exact (congrArg Sigma.fst
    (TreeCurve.marking_point_moveSpecialPoints (eq_of_gluePoint_eq h) l)).trans
      (D.toTreeCurve.fst_marking_point_smoothing _ h _ l)

/-- **Betweenness in the dual tree of the glued domain.** The class of `v` lies between the
classes of `u` and `w` exactly when some component of the class of `v` lies between `u` and `w`
in the dual tree of `D`. -/
theorem isBetween_serreGraph_glue_iff {u v w : D.V} :
    (serreGraph (D.glue a t h ha).data).IsBetween
        (glueComponentEquiv h ha (D.data.contractClass _ u))
        (glueComponentEquiv h ha (D.data.contractClass _ v))
        (glueComponentEquiv h ha (D.data.contractClass _ w)) ↔
      ∃ v', D.data.contractClass {f | D.glueParam a t f ≠ 0} v' = D.data.contractClass _ v ∧
        (serreGraph D.data).IsBetween u v' w := by
  simp only [glueComponentEquiv_def]
  -- The dual tree of the glued domain is that of the smoothed tree; `exact` sees this through
  -- the exposed body of `TrajectoryDomain.glue`.
  exact (TreeCurve.isBetween_serreGraph_moveSpecialPoints_iff (eq_of_gluePoint_eq h)).trans
    TreeCurve.isBetween_serreGraph_smoothing_iff

/-- **Distances in the dual tree of the glued domain.** The distance between the classes of `u`
and `w` is the number of branches crossed between `u` and `w` in the dual tree of `D` whose node
has vanishing gluing parameter. -/
theorem dist_serreGraph_glue (u w : D.V) :
    (serreGraph (D.glue a t h ha).data).dist
        (glueComponentEquiv h ha (D.data.contractClass _ u))
        (glueComponentEquiv h ha (D.data.contractClass _ w)) =
      {e : D.Flag × Bool | (serreGraph D.data).Crosses u w e ∧ D.glueParam a t e.1 = 0}.ncard := by
  simp only [glueComponentEquiv_def]
  -- The dual tree of the glued domain is that of the smoothed tree; `exact` sees this through
  -- the exposed body of `TrajectoryDomain.glue`.
  exact (TreeCurve.dist_serreGraph_moveSpecialPoints (eq_of_gluePoint_eq h) _ _).trans
    (TreeCurve.dist_serreGraph_smoothing u w)

/-- **The cylinder to which a class is attached.** In the glued domain, the class of a component
`v` of `D` is attached to the class of the cylinder to which `v` is attached. -/
theorem attachedCylinder_glue (v : D.V) :
    (D.glue a t h ha).attachedCylinder (glueComponentEquiv h ha (D.data.contractClass _ v)) =
      glueComponentEquiv h ha (D.data.contractClass _ (D.attachedCylinder v)) := by
  refine (D.glue a t h ha).attachedCylinder_eq_of_isBetween ?_ ?_ ?_
  · rw [fst_marking_point_glue, fst_marking_point_glue]
    exact (isBetween_serreGraph_glue_iff h ha).2 ⟨_, rfl, D.isBetween_attachedCylinder v⟩
  · rw [fst_marking_point_glue]
    exact (isBetween_serreGraph_glue_iff h ha).2
      ⟨_, rfl, D.isBetween_fst_marking_attachedCylinder v 0⟩
  · rw [fst_marking_point_glue]
    exact (isBetween_serreGraph_glue_iff h ha).2
      ⟨_, rfl, D.isBetween_fst_marking_attachedCylinder v 1⟩

end TrajectoryDomain

end SymplecticGeometry.Floer

end
