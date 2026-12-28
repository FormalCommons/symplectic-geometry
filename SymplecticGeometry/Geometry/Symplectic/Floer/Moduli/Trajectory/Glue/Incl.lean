/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Plumbing.Smoothing.Incl
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Trajectory.Coordinates
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Trajectory.Glue.Cylinders
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Trajectory.Glue.Zero
import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Plumbing.MoveMoebius
import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Plumbing.Smoothing.PointToward
import SymplecticGeometry.Topology.Maps.Open

/-!
# The points off the necks and their map into the glued trajectory domain

Let `D` be a trajectory domain, `a ≥ 0` parameters at the breaks and `t` at the nodes, such that
radii fit the necks of the gluing parameters `τ = D.glueParam a t`, and `D.glue a t h ha` the
glued trajectory domain of `Glue/Basic.lean`. The glued domain is the smoothed tree
`TreeCurve.smoothing` of `D` with the special points of each class `c` moved by the Möbius
transformation `TrajectoryDomain.glueCoord D a t c`. Moving them back is an isomorphism of trees of
spheres (`TreeCurve.moveSpecialPointsIsoOfSmul`); we call it `TrajectoryDomain.glueSmoothingIso`.

`TrajectoryDomain.glueIncl h ha` is the map `TreeCurve.smoothingIncl` of `Smoothing/Incl.lean`
from the normalization of `D` to the glued curve of the smoothed tree, followed by the
homeomorphism of glued curves of this isomorphism. It sends the point `z` of a component `u` to
the class of `u`, at the point `(glueCoord c * smoothingMoebius u) • z`
(`TrajectoryDomain.glueIncl_mk`). Hence:

* it is continuous (`TrajectoryDomain.continuous_glueIncl`), and on each component its
  restriction to the points off the necks that are not flag points of a node with `τ f = 0` is an
  open embedding (`TrajectoryDomain.isOpenEmbedding_domRestrict_glueIncl_mk`), so that its
  restriction to all of these points is an open map
  (`TrajectoryDomain.isOpenMap_domRestrict_glueIncl`). Neither holds with these flag points kept,
  where the other branch of the node meets every neighbourhood of the image, and the restriction
  to all points off the necks is no embedding: by the plumbing relation
  (`TreeCurve.NeckDiscs.smoothingIncl_eq_smoothingIncl_iff`) it identifies the points of the two
  annuli of a smoothed node;
* on the cylinder `i` of `D` it is the multiplication by `e^{-2π c_i}`, `c_i` the shift
  `TrajectoryDomain.glueShift` of `Glue/Coord.lean`, onto the cylinder
  `TrajectoryDomain.glueCylinderIndex h ha i` of the glued domain
  (`TrajectoryDomain.glueIncl_cylinders_coe`); in cylindrical coordinates it is the translation
  `(s, t) ↦ (s - c_i, t)` (`TrajectoryDomain.glueIncl_cylinders_cylinderExp`). With one glued
  break of parameter `a j = e^{-2R}` the shifts are `R` and `-R`, as in the pregluing
  `TauCeti.Floer.preglue` of Tau Ceti;
* it sends each special point of `D` that survives the smoothing to the corresponding special
  point of the glued domain (`TrajectoryDomain.glueIncl_specialPoint`): the marks `x⁻` and `x⁺`
  to the marks (`TrajectoryDomain.glueIncl_marking_point`), and the flag points of a node with
  `τ f = 0` to its node (`TrajectoryDomain.glueIncl_flagPoint_of_eq_zero`). The class of a
  component `v` is attached to the class of the cylinder of `v`
  (`TrajectoryDomain.attachedCylinder_glue`), and when the node by which the path from that
  cylinder to `v` leaves it has `τ f = 0`, the point of attachment of `v` goes to the point
  of attachment of its class (`TrajectoryDomain.glueIncl_attachmentPoint`);
* at zero parameters, followed by the isomorphism `TrajectoryDomain.glueZeroIso` from the glued
  domain to `D`, it is the quotient map of `D`
  (`TrajectoryDomain.gluedCurveHomeomorph_glueZeroIso_glueIncl`).

## Main definitions

* `SymplecticGeometry.Floer.TrajectoryDomain.glueSmoothingIso`: the isomorphism from the smoothed
  tree of `D` to the glued domain.
* `SymplecticGeometry.Floer.TrajectoryDomain.glueIncl`: the map from the normalization of `D` to
  the glued domain.

## Main results

* `SymplecticGeometry.Floer.TrajectoryDomain.isOpenEmbedding_domRestrict_glueIncl_mk`: on each
  component, the map off the necks and off the flag points of the nodes that stay is an open
  embedding.
* `SymplecticGeometry.Floer.TrajectoryDomain.glueIncl_cylinders_cylinderExp`: on the cylinders it
  is the translation by the shifts.
* `SymplecticGeometry.Floer.TrajectoryDomain.glueIncl_specialPoint`: it sends the surviving
  special points to the special points of the glued domain.
* `SymplecticGeometry.Floer.TrajectoryDomain.attachedCylinder_glue`: the class of a component is
  attached to the class of its cylinder.
* `SymplecticGeometry.Floer.TrajectoryDomain.glueIncl_attachmentPoint`: it sends the points of
  attachment to the points of attachment of the classes.
* `SymplecticGeometry.Floer.TrajectoryDomain.gluedCurveHomeomorph_glueZeroIso_glueIncl`: at zero
  parameters it is the quotient map of `D`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Appendix C, §C.1 and §C.3.
-/

public noncomputable section

open Set TauCeti NodalGluing SymplecticGeometry.StableCurve
open Topology
open scoped OnePoint

namespace SymplecticGeometry.Floer

namespace TrajectoryDomain

variable {D : TrajectoryDomain} {a : Fin D.length → ℝ} {t : D.Flag → ℂ}
  (h : ∃ r, D.NeckDiscs D.centeredCoord D.specialVector (D.glueParam a t) r) (ha : 0 ≤ a)

/-- **The smoothed tree is the glued domain.** The isomorphism from the tree `D.toTreeCurve`
smoothed at the nodes with nonzero gluing parameter to the glued domain, the identity on
components and nodes, that acts on each class `c` by the change of coordinate
`TrajectoryDomain.glueCoord D a t c` (`TreeCurve.moveSpecialPointsIsoOfSmul`). -/
def glueSmoothingIso :
    (D.toTreeCurve.smoothing (D.glueParam a t) h D.eq_of_det_specialVector_eq_zero).Iso
      (D.glue a t h ha).toTreeCurve :=
  TreeCurve.moveSpecialPointsIsoOfSmul (eq_of_gluePoint_eq h)
    (g := fun c ↦ D.glueCoord a t
      (D.toTreeCurve.smoothingComponentEquiv _ h D.eq_of_det_specialVector_eq_zero c))
    fun p ↦ by rw [gluePoint_def, TreeCurve.specialPoint_smoothing, Equiv.apply_symm_apply]

/-- The homeomorphism of glued curves of `TrajectoryDomain.glueSmoothingIso` sends the point `z`
of a class `c` to the point `glueCoord c • z` of `c`. -/
theorem gluedCurveHomeomorph_glueSmoothingIso_mk
    (c : (D.toTreeCurve.smoothing (D.glueParam a t) h D.eq_of_det_specialVector_eq_zero).V)
    (z : OnePoint ℂ) :
    (glueSmoothingIso h ha).toIso.gluedCurveHomeomorph (Quotient.mk _ ⟨c, z⟩) =
      Quotient.mk _ (⟨c, D.glueCoord a t
        (D.toTreeCurve.smoothingComponentEquiv _ h D.eq_of_det_specialVector_eq_zero c) • z⟩ :
          Σ _ : (D.glue a t h ha).V, OnePoint ℂ) :=
  TreeCurve.gluedCurveHomeomorph_moveSpecialPointsIsoOfSmul_mk _ _ c z

/-- **The map of the points off the necks into the glued domain.** The map
`TreeCurve.smoothingIncl` from the normalization of `D` to the glued curve of the smoothed tree,
followed by the homeomorphism of glued curves of `TrajectoryDomain.glueSmoothingIso`. It is
defined on the whole normalization; the gluing uses its restriction to the points off the necks
(`TreeCurve.offNecks`). -/
def glueIncl (p : Σ _ : D.V, OnePoint ℂ) : GluedCurve (D.glue a t h ha).data :=
  (glueSmoothingIso h ha).toIso.gluedCurveHomeomorph
    (D.toTreeCurve.smoothingIncl (D.glueParam a t) h D.eq_of_det_specialVector_eq_zero p)

theorem glueIncl_def (p : Σ _ : D.V, OnePoint ℂ) :
    glueIncl h ha p = (glueSmoothingIso h ha).toIso.gluedCurveHomeomorph
      (D.toTreeCurve.smoothingIncl (D.glueParam a t) h D.eq_of_det_specialVector_eq_zero p) :=
  (rfl)

/-- The map into the glued domain sends the point `z` of a component `u` of `D` to the class of
`u`, at the image of `z` under the Möbius transformation of `u` onto its class followed by the
change of coordinate of the class. -/
theorem glueIncl_mk (u : D.V) (z : OnePoint ℂ) :
    glueIncl h ha ⟨u, z⟩ = Quotient.mk _
      (⟨(D.toTreeCurve.smoothingComponentEquiv (D.glueParam a t) h
          D.eq_of_det_specialVector_eq_zero).symm (D.data.contractClass _ u),
        (D.glueCoord a t (D.data.contractClass _ u) *
          D.smoothingMoebius D.centeredCoord (D.glueParam a t) u) • z⟩ :
        Σ _ : (D.glue a t h ha).V, OnePoint ℂ) := by
  rw [glueIncl_def, TreeCurve.smoothingIncl_def, gluedCurveHomeomorph_glueSmoothingIso_mk,
    Equiv.apply_symm_apply, mul_smul]

/-- **The map into the glued domain is continuous.** -/
theorem continuous_glueIncl : Continuous (glueIncl h ha) :=
  (glueSmoothingIso h ha).toIso.gluedCurveHomeomorph.continuous.comp
    (TreeCurve.continuous_smoothingIncl _ _ _ _)

variable {h} in
/-- **On each component, the map off the necks is an open embedding.** If the radii `r` fit the
necks, then for each component `u` of `D`, the map into the glued domain, restricted to the
points of `u` off the necks that are not flag points of a node with vanishing gluing parameter,
is an open embedding. The flag points of such a node are left out, since the other branch of the
node meets every neighbourhood of their image. The statement is about one component at a time:
on the points off the necks of two components joined by a smoothed node, the map identifies
points of the two annuli of the node (`TreeCurve.NeckDiscs.smoothingIncl_eq_smoothingIncl_iff`). -/
theorem isOpenEmbedding_domRestrict_glueIncl_mk {r : D.Flag → ℝ}
    (hr : D.NeckDiscs D.centeredCoord D.specialVector (D.glueParam a t) r) (u : D.V) :
    IsOpenEmbedding ((Sigma.mk u ⁻¹' (D.offNecks D.centeredCoord (D.glueParam a t) r \
      D.zeroFlagPoints D.specialVector (D.glueParam a t))).domRestrict
        fun z ↦ glueIncl h ha ⟨u, z⟩) :=
  (glueSmoothingIso h ha).toIso.gluedCurveHomeomorph.isOpenEmbedding.comp
    (hr.isOpenEmbedding_domRestrict_smoothingIncl_mk
      (fun p ↦ by rw [TreeCurve.specialVector_def]; exact OnePoint.toHomogeneous_ne_zero _) u)

variable {h} in
/-- **The map off the necks is open.** If the radii `r` fit the necks, the map into the glued
domain, restricted to the points off the necks that are not flag points of a node with vanishing
gluing parameter, is an open map: its restriction to each component is an open embedding
(`TrajectoryDomain.isOpenEmbedding_domRestrict_glueIncl_mk`). -/
theorem isOpenMap_domRestrict_glueIncl {r : D.Flag → ℝ}
    (hr : D.NeckDiscs D.centeredCoord D.specialVector (D.glueParam a t) r) :
    IsOpenMap ((D.offNecks D.centeredCoord (D.glueParam a t) r \
      D.zeroFlagPoints D.specialVector (D.glueParam a t)).domRestrict (glueIncl h ha)) :=
  Set.isOpenMap_domRestrict_sigma.2 fun u ↦
    (isOpenEmbedding_domRestrict_glueIncl_mk ha hr u).isOpenMap

/-! ### The cylinders -/

/-- **On the cylinders, the map is the multiplication by the shifts.** The point `z ∈ ℂ` of the
cylinder `i` of `D` goes to the point `e^{-2π c_i} z` of the cylinder
`TrajectoryDomain.glueCylinderIndex h ha i` of the glued domain, `c_i` being the shift
`TrajectoryDomain.glueShift` of the cylinder `i` in its class. -/
theorem glueIncl_cylinders_coe (i : Fin (D.length + 1)) (z : ℂ) :
    glueIncl h ha ⟨D.cylinders i, z⟩ = Quotient.mk _
      ⟨(D.glue a t h ha).cylinders (glueCylinderIndex h ha i),
        ((Complex.exp (-(2 * Real.pi *
          D.glueShift a t (D.data.contractClass _ (D.cylinders i)) i)) * z : ℂ) :
            OnePoint ℂ)⟩ := by
  rw [glueIncl_mk, glueCoord_mul_smoothingMoebius_cylinders_smul_coe ha rfl, cylinders_glue]

/-- **On the cylinders, the map is the translation by the shifts.** In the cylindrical
coordinates `(s, t)` of `TrajectoryDomain.cylinderPoint`, the cylinder `i` of `D` goes to the
cylinder `TrajectoryDomain.glueCylinderIndex h ha i` of the glued domain by the translation
`(s, t) ↦ (s - c_i, t)`, `c_i` being the shift `TrajectoryDomain.glueShift` of the cylinder `i`
in its class. -/
theorem glueIncl_cylinders_cylinderExp (i : Fin (D.length + 1)) (s t' : ℝ) :
    glueIncl h ha ⟨D.cylinders i, (Complex.cylinderExp (s, (t' : AddCircle (1 : ℝ))) : ℂ)⟩ =
      (D.glue a t h ha).cylinderPoint (glueCylinderIndex h ha i)
        (s - D.glueShift a t (D.data.contractClass _ (D.cylinders i)) i, t') := by
  rw [glueIncl_cylinders_coe, coe_cylinderPoint, Complex.cylinderExp_mk,
    Complex.cylinderExp_mk, ← Complex.exp_add]
  congr 4
  push_cast
  ring

/-! ### The special points -/

/-- **The surviving special points go to the special points of the glued domain.** The special
point of `D` that a branch or a label of the glued domain names
(`TreeCurve.smoothingSpecialPointIndex`) goes to the special point of that branch or label. -/
theorem glueIncl_specialPoint
    (p : (D.toTreeCurve.smoothing (D.glueParam a t) h D.eq_of_det_specialVector_eq_zero).Flag ×
      Bool ⊕ Fin 2) :
    glueIncl h ha (D.marking.specialPoint (D.toTreeCurve.smoothingSpecialPointIndex
        (D.glueParam a t) h D.eq_of_det_specialVector_eq_zero p)) =
      Quotient.mk _ ((D.glue a t h ha).marking.specialPoint p) := by
  rw [specialPoint_glue, gluePoint_def,
    D.smoothingPoint_specialVector D.det_centeredCoord_ne_zero, smul_smul, ← glueIncl_mk]

/-- **The marks go to the marks.** The mark `x⁻` or `x⁺` of `D` goes to the same mark of the
glued domain. -/
theorem glueIncl_marking_point (l : Fin 2) :
    glueIncl h ha (D.marking.point l) = Quotient.mk _ ((D.glue a t h ha).marking.point l) := by
  have := glueIncl_specialPoint h ha (.inr l)
  rw [TreeCurve.smoothingSpecialPointIndex_inr, Marking.specialPoint_inr] at this
  -- The branches of the glued domain are those of the smoothed tree only up to unfolding, so
  -- `rw` cannot use `Marking.specialPoint_inr` here.
  exact this.trans (congrArg (Quotient.mk _) (Marking.specialPoint_inr _ l))

/-- **The nodes that stay go to their nodes.** For a node `f` of `D` with vanishing gluing
parameter, each of its flag points goes to the node of the glued domain that `f` gives
(`TreeCurve.smoothingNodeEquiv`). -/
theorem glueIncl_flagPoint_of_eq_zero {f : D.Flag} (hf : D.glueParam a t f = 0) (s : Bool) :
    glueIncl h ha (flagPoint D.data (f, s)) =
      nodeOfFlag (D.glue a t h ha).data
        ((D.toTreeCurve.smoothingNodeEquiv (D.glueParam a t) h
          D.eq_of_det_specialVector_eq_zero).symm ⟨f, hf⟩) := by
  have := glueIncl_specialPoint h ha
    (.inl ((D.toTreeCurve.smoothingNodeEquiv _ h _).symm ⟨f, hf⟩, s))
  rw [TreeCurve.smoothingSpecialPointIndex_inl, Equiv.apply_symm_apply,
    Marking.specialPoint_inl] at this
  -- The branches of the glued domain are those of the smoothed tree only up to unfolding, so
  -- `rw` cannot use `Marking.specialPoint_inl` here.
  exact this.trans ((congrArg (Quotient.mk _) (Marking.specialPoint_inl _ _)).trans
    (mk_flagPoint (D.glue a t h ha).data _))

/-! ### The points of attachment -/

/-- **Betweenness passes to the classes.** If `v` lies between `u` and `w` in the dual tree of
`D`, the class of `v` lies between the classes of `u` and `w` in the dual tree of the glued
domain. -/
theorem isBetween_serreGraph_glue {u v w : D.V}
    (huvw : (serreGraph D.data).IsBetween u v w) :
    (serreGraph (D.glue a t h ha).data).IsBetween
      ((D.toTreeCurve.smoothingComponentEquiv (D.glueParam a t) h
        D.eq_of_det_specialVector_eq_zero).symm (D.data.contractClass _ u))
      ((D.toTreeCurve.smoothingComponentEquiv (D.glueParam a t) h
        D.eq_of_det_specialVector_eq_zero).symm (D.data.contractClass _ v))
      ((D.toTreeCurve.smoothingComponentEquiv (D.glueParam a t) h
        D.eq_of_det_specialVector_eq_zero).symm (D.data.contractClass _ w)) :=
  -- The dual tree of the glued domain is that of the smoothed tree; `exact` sees this through
  -- the exposed body of `TrajectoryDomain.glue`.
  (TreeCurve.isBetween_serreGraph_moveSpecialPoints_iff (eq_of_gluePoint_eq h)).2
    (TreeCurve.isBetween_serreGraph_smoothing_iff.2 ⟨v, rfl, huvw⟩)

/-- **The cylinder to which a class is attached.** In the glued domain, the class of a component
`v` of `D` is attached to the class of the cylinder to which `v` is attached. -/
theorem attachedCylinder_glue (v : D.V) :
    (D.glue a t h ha).attachedCylinder
        ((D.toTreeCurve.smoothingComponentEquiv (D.glueParam a t) h
          D.eq_of_det_specialVector_eq_zero).symm (D.data.contractClass _ v)) =
      (D.toTreeCurve.smoothingComponentEquiv (D.glueParam a t) h
        D.eq_of_det_specialVector_eq_zero).symm
          (D.data.contractClass _ (D.attachedCylinder v)) := by
  refine (D.glue a t h ha).attachedCylinder_eq_of_isBetween ?_ ?_ ?_
  · rw [fst_marking_point_glue, fst_marking_point_glue]
    exact isBetween_serreGraph_glue h ha (D.isBetween_attachedCylinder v)
  · rw [fst_marking_point_glue]
    exact isBetween_serreGraph_glue h ha (D.isBetween_fst_marking_attachedCylinder v 0)
  · rw [fst_marking_point_glue]
    exact isBetween_serreGraph_glue h ha (D.isBetween_fst_marking_attachedCylinder v 1)

/-- **The points of attachment go to the points of attachment.** Let `v` be a component of `D`
that is not a cylinder, such that the node at which the path from its cylinder leaves that
cylinder toward `v` has vanishing gluing parameter. Then the point of attachment of `v`, on the
cylinder to which `v` is attached, goes to the point of attachment of the class of `v` in the
glued domain, on the cylinder to which that class is attached. -/
theorem glueIncl_attachmentPoint {v : D.V} (hv : v ∉ range D.cylinders)
    (hτ : D.glueParam a t (D.dartToward (D.ne_attachedCylinder hv).symm).1 = 0) :
    glueIncl h ha ⟨D.attachedCylinder v, D.attachmentPoint v⟩ = Quotient.mk _
      ⟨(D.glue a t h ha).attachedCylinder
          ((D.toTreeCurve.smoothingComponentEquiv (D.glueParam a t) h
            D.eq_of_det_specialVector_eq_zero).symm (D.data.contractClass _ v)),
        (D.glue a t h ha).attachmentPoint
          ((D.toTreeCurve.smoothingComponentEquiv (D.glueParam a t) h
            D.eq_of_det_specialVector_eq_zero).symm (D.data.contractClass _ v))⟩ := by
  set hne := (D.ne_attachedCylinder hv).symm
  set e := D.dartToward hne
  set g := (D.toTreeCurve.smoothingNodeEquiv (D.glueParam a t) h
    D.eq_of_det_specialVector_eq_zero).symm ⟨e.1, hτ⟩
  have hg : (D.toTreeCurve.smoothingNodeEquiv (D.glueParam a t) h
      D.eq_of_det_specialVector_eq_zero g : D.Flag) = e.1 := by
    rw [Equiv.apply_symm_apply]
  -- In the glued domain, the branch `(g, e.2)` leaves the class of the cylinder of `v` toward the
  -- class of `v`; the dual tree of the glued domain is that of the smoothed tree, which
  -- `refine` sees through the exposed body of `TrajectoryDomain.glue`.
  have hs : (serreGraph (D.glue a t h ha).data).src (g, e.2) =
      (D.glue a t h ha).attachedCylinder
        ((D.toTreeCurve.smoothingComponentEquiv (D.glueParam a t) h
          D.eq_of_det_specialVector_eq_zero).symm (D.data.contractClass _ v)) := by
    refine (TreeCurve.src_serreGraph_moveSpecialPoints (eq_of_gluePoint_eq h) (g, e.2)).trans ?_
    rw [TreeCurve.src_serreGraph_smoothing, attachedCylinder_glue, hg]
    exact congrArg _ (congrArg _ (TreeCurve.src_dartToward hne))
  have hc : (serreGraph (D.glue a t h ha).data).Crosses
      ((D.glue a t h ha).attachedCylinder
        ((D.toTreeCurve.smoothingComponentEquiv (D.glueParam a t) h
          D.eq_of_det_specialVector_eq_zero).symm (D.data.contractClass _ v)))
      ((D.toTreeCurve.smoothingComponentEquiv (D.glueParam a t) h
          D.eq_of_det_specialVector_eq_zero).symm (D.data.contractClass _ v)) (g, e.2) := by
    rw [attachedCylinder_glue]
    refine (TreeCurve.crosses_serreGraph_moveSpecialPoints_iff (eq_of_gluePoint_eq h)).2 ?_
    refine TreeCurve.crosses_serreGraph_smoothing_iff.2 ?_
    rw [hg]
    exact TreeCurve.crosses_dartToward hne
  rw [(D.glue a t h ha).attachmentPoint_eq_flagPoint hs hc,
    ← flagPoint_eq_mk_of_serreGraph_src_eq (d := (D.glue a t h ha).data) (p := (g, e.2)) hs,
    mk_flagPoint, attachmentPoint_def, ← TreeCurve.flagPoint_dartToward_eq_mk hne]
  exact glueIncl_flagPoint_of_eq_zero h ha hτ e.2

/-! ### Zero parameters -/

/-- **At zero parameters the map is the quotient map of `D`.** At the zero parameters, followed
by the homeomorphism of glued curves of the isomorphism `TrajectoryDomain.glueZeroIso` from the
glued domain to `D`, the map into the glued domain sends each point of the normalization of `D`
to its class in the glued curve of `D`. -/
theorem gluedCurveHomeomorph_glueZeroIso_glueIncl
    (h : ∃ r, D.NeckDiscs D.centeredCoord D.specialVector (D.glueParam 0 0) r)
    (p : Σ _ : D.V, OnePoint ℂ) :
    (glueZeroIso h).toIso.gluedCurveHomeomorph (glueIncl h le_rfl p) = Quotient.mk _ p := by
  obtain ⟨u, z⟩ := p
  rw [glueIncl_mk, glueCoord_zero, smoothingMoebius_glueParam_zero, mul_one, one_smul,
    NodalGluing.Iso.gluedCurveHomeomorph_mk, AuxiliaryIso.coe_toIso, glueZeroIso_mk]

end TrajectoryDomain

end SymplecticGeometry.Floer

end
