/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Clutch
public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.MarkAtPoint
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Trajectory.Coordinates

/-!
# Attaching a tree of spheres to a trajectory domain at a point

For a trajectory domain `D`, a point `z` of a component `v` that is neither a node point nor a
mark, and a tree of spheres `T : TreeCurve (Option Empty)` whose only mark is `none`,
`D.attachTree hz T` is the trajectory domain obtained by gluing the mark of `T` to the point `z`
of `v`. Its tree of spheres is the clutching
`SymplecticGeometry.StableCurve.TreeCurve.clutch` of `D` with the new mark `none` at `z`
(`SymplecticGeometry.StableCurve.TreeCurve.markAt`, which is `D.addMark` at the class of `z` by
`SymplecticGeometry.StableCurve.TreeCurve.addMark_mk_of_notMem`) and of `T`, at their marks
`none`, with the marks `Fin 2 ⊕ Empty` relabelled by `Fin 2`. Its components are those of `D`,
as `Sum.inl`, and those of `T`, as `Sum.inr`.

In the dual tree of a clutching, the components between two components of the first curve are
those of the first curve between them, at the same distances
(`SymplecticGeometry.StableCurve.TreeCurve.isBetween_serreGraph_clutch_inl_inl_iff`,
`SymplecticGeometry.StableCurve.TreeCurve.dist_serreGraph_clutch_inl_inl`). So the components
between the two marks of the new curve are those of `D` between them, at the same distances; on
them the marks project as in `D`
(`SymplecticGeometry.StableCurve.TreeCurve.pointToward_clutch_inl_inl`). So the new curve is a
trajectory domain with the cylinders of `D` and the same number of them. The path in the dual
tree from a component of `D` to a component of `T` runs through `v` and then the new node
(`SymplecticGeometry.StableCurve.TreeCurve.isBetween_serreGraph_clutch_inl_inr`), so
every component of `T` is attached to the cylinder to which `v` is attached: at the point `z`
when `v` is a cylinder, and at the point of attachment of `v` otherwise.

The glued curve of `D` maps into the new one by Tau Ceti's inclusion
`TauCeti.NodalGluing.inlClutchMap`, which is injective; it sends the punctured domain of `D` into
that of the new domain, and the points `cylinderPoint` and `spherePoint` of `D` to those of the
new domain.

The glued curve of `T` maps into the new one by Tau Ceti's inclusion
`TauCeti.NodalGluing.inrClutchMap`, and sends the mark of `T` to the image of the class of `z`.
Since the components of `T` are not cylinders, its whole image lies in the punctured domain. The
two glued curves cover the new one and meet only at the new node, by
`TauCeti.NodalGluing.range_inlClutchMap_union_range_inrClutchMap` and
`TauCeti.NodalGluing.inlClutchMap_eq_inrClutchMap_iff`, and their images meet exactly in the
image of the class of `z` by `TauCeti.NodalGluing.range_inlClutchMap_inter_range_inrClutchMap`.
So the punctured domain of `D` and the glued curve of `T` cover the new punctured domain, and
their images meet only at the image of the class of `z`, which follows from
`attachTreeInlMap_eq_attachTreeInrMap_iff`.

## Main definitions

* `SymplecticGeometry.Floer.TrajectoryDomain.attachTreeCurve`: the tree of spheres obtained by
  gluing `T` to `D` at the point `z` of `v`.
* `SymplecticGeometry.Floer.TrajectoryDomain.attachTree`: the same, as a trajectory domain.
* `SymplecticGeometry.Floer.TrajectoryDomain.attachTreeInlMap`: the inclusion of the glued curve of
  `D` into that of `D.attachTree hz T`, and
  `SymplecticGeometry.Floer.TrajectoryDomain.attachTreeInlPunctured`: its restriction to the
  punctured domains.
* `SymplecticGeometry.Floer.TrajectoryDomain.attachTreeInrMap`: the inclusion of the glued curve
  of `T` into that of `D.attachTree hz T`, and
  `SymplecticGeometry.Floer.TrajectoryDomain.attachTreeInrPunctured`: the same, as a map into
  the punctured domain.

## Main results

* `SymplecticGeometry.Floer.TrajectoryDomain.length_attachTree` and
  `SymplecticGeometry.Floer.TrajectoryDomain.cylinders_attachTree`: the new domain has as many
  cylinders as `D`, and they are those of `D`.
* `SymplecticGeometry.Floer.TrajectoryDomain.specialPoints_attachTreeCurve_inl`: a component of `D`
  keeps its special points, and gains the point `z` if it is `v`;
  `SymplecticGeometry.Floer.TrajectoryDomain.specialPoints_attachTreeCurve_inr`: a component of `T`
  keeps its special points.
* `SymplecticGeometry.Floer.TrajectoryDomain.attachedIndex_attachTree_inl`,
  `SymplecticGeometry.Floer.TrajectoryDomain.attachmentPoint_attachTree_inl`: the components of
  `D` keep the cylinder and the point to which they are attached.
* `SymplecticGeometry.Floer.TrajectoryDomain.inr_notMem_range_cylinders_attachTree`,
  `SymplecticGeometry.Floer.TrajectoryDomain.attachedIndex_attachTree_inr`,
  `SymplecticGeometry.Floer.TrajectoryDomain.attachmentPoint_attachTree_inr_of_mem_range` and
  `SymplecticGeometry.Floer.TrajectoryDomain.attachmentPoint_attachTree_inr_of_notMem_range`: the
  components of `T` are not cylinders, and are attached to the cylinder of `v`, at `z` if `v` is
  a cylinder and at the point of attachment of `v` otherwise.
* `SymplecticGeometry.Floer.TrajectoryDomain.attachTreeInlMap_mk_eq_mk_marking_point_none`: the
  point `z` of `v` is glued to the mark of `T`.
* `SymplecticGeometry.Floer.TrajectoryDomain.attachTreeInlPunctured_cylinderPoint` and
  `SymplecticGeometry.Floer.TrajectoryDomain.attachTreeInlPunctured_spherePoint`: the map of
  punctured domains is compatible with `cylinderPoint` and `spherePoint`.
* `SymplecticGeometry.Floer.TrajectoryDomain.attachTreeInrMap_mk_marking_point_none` and
  `SymplecticGeometry.Floer.TrajectoryDomain.attachTreeInrPunctured_mk`: the mark of `T` goes to
  the image of the class of `z`, and the map from the glued curve of `T` is compatible with
  `spherePoint`.
* `SymplecticGeometry.Floer.TrajectoryDomain.range_attachTreeInlMap_union_range_attachTreeInrMap`,
  `SymplecticGeometry.Floer.TrajectoryDomain.attachTreeInlMap_eq_attachTreeInrMap_iff` and the
  lemmas `range_attachTreeInlPunctured_union_range_attachTreeInrPunctured` and
  `range_attachTreeInlPunctured_inter_range_attachTreeInrPunctured` (in the same namespace): the two
  pieces cover the glued curve and the punctured domain of the new domain, and meet only at the
  image of the class of `z`.

## Implementation notes

In `simp` normal form, a point sent by `attachTreeInlPunctured` or `attachTreeInrPunctured`
and seen in the glued curve is its image under `attachTreeInlMap` or `attachTreeInrMap`:
`coe_attachTreeInlPunctured` and `coe_attachTreeInrPunctured` are simp lemmas, as are the
`coe_*` lemmas of the restricted maps of `Trajectory/Concat.lean`. The points `cylinderPoint`
and `spherePoint` stay as they are, since their API is stated on them (`coe_cylinderPoint` and
`coe_spherePoint` in `Trajectory/Coordinates.lean` are not simp lemmas). Likewise the simp lemma
`range_attachTreeInrPunctured` turns membership in the range of `attachTreeInrPunctured` into
membership of the underlying point in the range of `attachTreeInrMap`, and the simp lemma
`range_attachTreeInlPunctured` does the same for `attachTreeInlPunctured`, with the image of
`D.punctured` under `attachTreeInlMap`.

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

variable (D : TrajectoryDomain) {v : D.V} {z : OnePoint ℂ} (hz : z ∉ D.marking.specialPoints v)
  (T : TreeCurve (Option Empty))

/-! ### The tree of spheres -/

/-- **A tree of spheres attached to a trajectory domain at a point.** The clutching of `D`, with
the new mark `none` at the point `z` of the component `v`, and of `T`, at their marks `none`, with
the marks `.inl l` relabelled `l`. It is reducible so that its components are seen to be
`D.V ⊕ T.V`. -/
abbrev attachTreeCurve : TreeCurve (Fin 2) :=
  ((D.markAt v z hz).clutch T).withMarking
    (((D.markAt v z hz).clutch T).marking.reindex Function.Embedding.inl)

/-- The mark of `l` of the attached tree is the mark of `.inl l` of the clutching. -/
theorem marking_point_attachTreeCurve (l : Fin 2) :
    (D.attachTreeCurve hz T).marking.point l =
      ((D.markAt v z hz).clutch T).marking.point (.inl l) := by
  rw [TreeCurve.marking_withMarking, Marking.point_reindex, Function.Embedding.inl_apply]

/-- The mark of `l` of the attached tree lies on the component of the mark of `l` of `D`. -/
theorem fst_marking_point_attachTreeCurve (l : Fin 2) :
    ((D.attachTreeCurve hz T).marking.point l).1 = .inl (D.marking.point l).1 := by
  rw [marking_point_attachTreeCurve, TreeCurve.fst_marking_point_clutch_inl,
    TreeCurve.marking_point_markAt_some]

/-- The mark of `l` of the attached tree is at the position of the mark of `l` of `D`. -/
theorem snd_marking_point_attachTreeCurve (l : Fin 2) :
    ((D.attachTreeCurve hz T).marking.point l).2 = (D.marking.point l).2 := by
  rw [marking_point_attachTreeCurve, TreeCurve.snd_marking_point_clutch_inl,
    TreeCurve.marking_point_markAt_some]

/-- Onto a component of `D`, the marks of the attached tree project as in `D`. -/
theorem pointToward_attachTreeCurve_inl (u : D.V) (l : Fin 2) :
    (D.attachTreeCurve hz T).pointToward (.inl u) l = D.pointToward u l := by
  rw [TreeCurve.pointToward_withMarking_of_point_eq _ (D.marking_point_attachTreeCurve hz T l),
    TreeCurve.pointToward_clutch_inl_inl, TreeCurve.pointToward_markAt_some]

/-- **The special points of a component of `D` in the attached tree** are its special points in
`D` and, on `v`, the point `z`, which becomes a point of the new node. -/
theorem specialPoints_attachTreeCurve_inl (u : D.V) :
    (D.attachTreeCurve hz T).marking.specialPoints (.inl u) =
      D.marking.specialPoints u ∪ Sigma.mk (β := fun _ ↦ OnePoint ℂ) u ⁻¹' {⟨v, z⟩} := by
  rw [TreeCurve.marking_withMarking, Marking.specialPoints_reindex_of_forall_notMem_range,
    TreeCurve.specialPoints_clutch_inl, TreeCurve.specialPoints_markAt]
  rintro (l | l) hl
  exacts [(hl ⟨l, rfl⟩).elim, l.elim]

/-- **The special points of a component of `T` in the attached tree** are its special points in
`T`: the mark of `T` becomes a point of the new node. -/
theorem specialPoints_attachTreeCurve_inr (w : T.V) :
    (D.attachTreeCurve hz T).marking.specialPoints (.inr w) = T.marking.specialPoints w := by
  rw [TreeCurve.marking_withMarking, Marking.specialPoints_reindex_of_forall_notMem_range,
    TreeCurve.specialPoints_clutch_inr]
  rintro (l | l) hl
  exacts [(hl ⟨l, rfl⟩).elim, l.elim]

/-! ### The dual tree

This is the lemma on the dual tree of a clutching
`SymplecticGeometry.StableCurve.TreeCurve.isBetween_serreGraph_clutch_inl_inr`, for the attached
tree. -/

/-- **The path to a component of `T` runs through `v`.** From a component `a` of `D` to a
component `w` of `T`, the dual tree of the attached tree passes through the component `v` that
carries the point of attachment. -/
theorem isBetween_attachTreeCurve_inl_inr (a : D.V) (w : T.V) :
    (serreGraph (D.attachTreeCurve hz T).data).IsBetween (.inl a) (.inl v) (.inr w) := by
  have h := (D.markAt v z hz).isBetween_serreGraph_clutch_inl_inr T a w
  rwa [TreeCurve.marking_point_markAt_none] at h

/-! ### The trajectory domain -/

/-- **A tree of spheres attached to a trajectory domain at a point**, as a trajectory domain: the
tree `T`, with its only mark `none`, glued at that mark to the point `z` of the component `v` of
`D`, which is neither a node point nor a mark, so that its class lies in the punctured domain
(`mk_mem_punctured_of_notMem_specialPoints`). Its cylinders are those of `D`
(`cylinders_attachTree`). It is reducible so that its components are seen to be `D.V ⊕ T.V`. -/
abbrev attachTree : TrajectoryDomain where
  toTreeCurve := D.attachTreeCurve hz T
  pointToward_zero_of_isBetween w hw := by
    rw [fst_marking_point_attachTreeCurve, fst_marking_point_attachTreeCurve] at hw
    obtain ⟨u, hu, rfl⟩ := ((D.markAt v z hz).isBetween_serreGraph_clutch_inl_inl_iff T).1 hw
    exact (D.pointToward_attachTreeCurve_inl hz T u _).trans (D.pointToward_zero_of_isBetween u hu)
  pointToward_one_of_isBetween w hw := by
    rw [fst_marking_point_attachTreeCurve, fst_marking_point_attachTreeCurve] at hw
    obtain ⟨u, hu, rfl⟩ := ((D.markAt v z hz).isBetween_serreGraph_clutch_inl_inl_iff T).1 hw
    exact (D.pointToward_attachTreeCurve_inl hz T u _).trans (D.pointToward_one_of_isBetween u hu)

/-- The tree of spheres of the attached domain. -/
theorem toTreeCurve_attachTree : (D.attachTree hz T).toTreeCurve = D.attachTreeCurve hz T :=
  (rfl)

/-- **The attached domain has as many cylinders as `D`.** -/
@[simp]
theorem length_attachTree : (D.attachTree hz T).length = D.length := by
  rw [length_def, length_def, fst_marking_point_attachTreeCurve,
    fst_marking_point_attachTreeCurve, TreeCurve.dist_serreGraph_clutch_inl_inl]

/-- A component of `D` is a cylinder of the attached domain exactly when it is a cylinder of
`D`. -/
theorem inl_mem_range_cylinders_attachTree_iff {u : D.V} :
    (.inl u : (D.attachTree hz T).V) ∈ range (D.attachTree hz T).cylinders ↔
      u ∈ range D.cylinders := by
  rw [mem_range_cylinders_iff, mem_range_cylinders_iff, fst_marking_point_attachTreeCurve,
    fst_marking_point_attachTreeCurve, TreeCurve.isBetween_serreGraph_clutch_inl_inl_inl_iff]

/-- **The components of `T` are not cylinders** of the attached domain. -/
theorem inr_notMem_range_cylinders_attachTree (w : T.V) :
    (.inr w : (D.attachTree hz T).V) ∉ range (D.attachTree hz T).cylinders := by
  rw [mem_range_cylinders_iff, fst_marking_point_attachTreeCurve,
    fst_marking_point_attachTreeCurve]
  intro h
  obtain ⟨x, -, hx⟩ := ((D.markAt v z hz).isBetween_serreGraph_clutch_inl_inl_iff T).1 h
  exact Sum.inl_ne_inr hx

/-- **The cylinders of the attached domain are those of `D`.** -/
theorem cylinders_attachTree (i : Fin ((D.attachTree hz T).length + 1)) :
    (D.attachTree hz T).cylinders i =
      .inl (D.cylinders (Fin.cast (by rw [length_attachTree]) i)) := by
  refine cylinders_eq_of_isBetween _ ?_ ?_
  · rw [fst_marking_point_attachTreeCurve, fst_marking_point_attachTreeCurve,
      TreeCurve.isBetween_serreGraph_clutch_inl_inl_inl_iff]
    exact D.isBetween_cylinders _
  · rw [fst_marking_point_attachTreeCurve, TreeCurve.dist_serreGraph_clutch_inl_inl,
      dist_cylinders, Fin.val_cast]

/-! ### The cylinder and the point to which a component is attached

In the simp lemmas below, the component `.inl u` or `.inr w` is written with its type
`D.V ⊕ T.V`. Without it, its implicit type arguments would be the components
`(D.markAt v z hz).V` and `T.V` of the two trees. In the key that `simp` stores for the lemma,
`(D.markAt v z hz).V` stays a projection out of the structure that the reducible `markAt` unfolds
to, which does not match the key of the same term in a goal, and the lemma would never fire. With
`D.V ⊕ T.V` written out, the key matches, and it keeps `Sum.inl` or `Sum.inr`. -/

/-- The cylinder of the attached domain to which a component of `D` is attached is the cylinder of
`D` to which it is attached. -/
@[simp]
theorem attachedCylinder_attachTree_inl (u : D.V) :
    (D.attachTree hz T).attachedCylinder (.inl u : D.V ⊕ T.V) = .inl (D.attachedCylinder u) := by
  refine attachedCylinder_eq_of_isBetween _ ?_ ?_ ?_
  · rw [fst_marking_point_attachTreeCurve, fst_marking_point_attachTreeCurve,
      TreeCurve.isBetween_serreGraph_clutch_inl_inl_inl_iff]
    exact D.isBetween_attachedCylinder u
  · rw [fst_marking_point_attachTreeCurve, TreeCurve.isBetween_serreGraph_clutch_inl_inl_inl_iff]
    exact D.isBetween_fst_marking_attachedCylinder u 0
  · rw [fst_marking_point_attachTreeCurve, TreeCurve.isBetween_serreGraph_clutch_inl_inl_inl_iff]
    exact D.isBetween_fst_marking_attachedCylinder u 1

/-- **The components of `T` are attached to the cylinder to which `v` is attached.** -/
@[simp]
theorem attachedCylinder_attachTree_inr (w : T.V) :
    (D.attachTree hz T).attachedCylinder (.inr w : D.V ⊕ T.V) = .inl (D.attachedCylinder v) := by
  have h (l : Fin 2) : (serreGraph (D.attachTreeCurve hz T).data).IsBetween
      (.inl (D.marking.point l).1) (.inl (D.attachedCylinder v)) (.inr w) :=
    (D.isBetween_attachTreeCurve_inl_inr hz T _ w).trans_left
      (((D.markAt v z hz).isBetween_serreGraph_clutch_inl_inl_inl_iff T).2
        (D.isBetween_fst_marking_attachedCylinder v l))
  refine attachedCylinder_eq_of_isBetween _ ?_ ?_ ?_
  · rw [fst_marking_point_attachTreeCurve, fst_marking_point_attachTreeCurve,
      TreeCurve.isBetween_serreGraph_clutch_inl_inl_inl_iff]
    exact D.isBetween_attachedCylinder v
  · rw [fst_marking_point_attachTreeCurve]
    exact h 0
  · rw [fst_marking_point_attachTreeCurve]
    exact h 1

/-- The index of the cylinder of the attached domain to which a component of `D` is attached is
the index of its cylinder in `D`. -/
theorem val_attachedIndex_attachTree_inl (u : D.V) :
    ((D.attachTree hz T).attachedIndex (.inl u) : ℕ) = D.attachedIndex u := by
  rw [val_attachedIndex, val_attachedIndex, attachedCylinder_attachTree_inl,
    fst_marking_point_attachTreeCurve, TreeCurve.dist_serreGraph_clutch_inl_inl]

/-- **The components of `D` keep the index of the cylinder to which they are attached.** -/
@[simp]
theorem attachedIndex_attachTree_inl (u : D.V) :
    (D.attachTree hz T).attachedIndex (.inl u : D.V ⊕ T.V) =
      Fin.cast (by rw [length_attachTree]) (D.attachedIndex u) :=
  Fin.ext <| by rw [val_attachedIndex_attachTree_inl, Fin.val_cast]

/-- The index of the cylinder of the attached domain to which a component of `T` is attached is
the index of the cylinder of `D` to which `v` is attached. -/
theorem val_attachedIndex_attachTree_inr (w : T.V) :
    ((D.attachTree hz T).attachedIndex (.inr w) : ℕ) = D.attachedIndex v := by
  rw [val_attachedIndex, val_attachedIndex, attachedCylinder_attachTree_inr,
    fst_marking_point_attachTreeCurve, TreeCurve.dist_serreGraph_clutch_inl_inl]

/-- **The components of `T` are attached to the cylinder of `v`.** -/
@[simp]
theorem attachedIndex_attachTree_inr (w : T.V) :
    (D.attachTree hz T).attachedIndex (.inr w : D.V ⊕ T.V) =
      Fin.cast (by rw [length_attachTree]) (D.attachedIndex v) :=
  Fin.ext <| by rw [val_attachedIndex_attachTree_inr, Fin.val_cast]

/-- **The components of `D` keep their point of attachment.** The point of attachment of a
component of `D` in the attached domain is its point of attachment in `D`: the flag point of the
clutching between two components of `D` is that of `D`. -/
@[simp]
theorem attachmentPoint_attachTree_inl (u : D.V) :
    (D.attachTree hz T).attachmentPoint (.inl u : D.V ⊕ T.V) = D.attachmentPoint u := by
  rw [attachmentPoint_def, attachmentPoint_def, attachedCylinder_attachTree_inl,
    TreeCurve.flagPointToward_withMarking, TreeCurve.flagPointToward_clutch_inl_inl,
    TreeCurve.flagPointToward_withMarking]

/-- **A tree attached at a point of a cylinder is attached at that point.** If `v` is a cylinder,
the components of `T` are attached at `z`. -/
@[simp]
theorem attachmentPoint_attachTree_inr_of_mem_range (hv : v ∈ range D.cylinders) (w : T.V) :
    (D.attachTree hz T).attachmentPoint (.inr w : D.V ⊕ T.V) = z := by
  rw [attachmentPoint_def, attachedCylinder_attachTree_inr, D.attachedCylinder_eq_self_iff.2 hv,
    TreeCurve.flagPointToward_withMarking, TreeCurve.flagPointToward_clutch_inl_inr,
    TreeCurve.pointToward_markAt_none_self]

/-- **A tree attached at a point of a tree of spheres is attached where that tree is.** If `v` is
not a cylinder, the components of `T` are attached at the point of attachment of `v`. -/
@[simp]
theorem attachmentPoint_attachTree_inr_of_notMem_range (hv : v ∉ range D.cylinders) (w : T.V) :
    (D.attachTree hz T).attachmentPoint (.inr w : D.V ⊕ T.V) = D.attachmentPoint v := by
  rw [attachmentPoint_def, attachmentPoint_def, attachedCylinder_attachTree_inr,
    TreeCurve.flagPointToward_withMarking, TreeCurve.flagPointToward_clutch_inl_inr,
    TreeCurve.pointToward_markAt_none_of_ne _ _ _ _ (mt D.attachedCylinder_eq_self_iff.1 hv)]

/-! ### The glued curve of `D` in the attached domain -/

/-- **The glued curve of `D` in the attached domain**: Tau Ceti's inclusion
`TauCeti.NodalGluing.inlClutchMap` of the first curve into a clutching, which sends the class of
a point of a component `u` of `D` to the class of the same point of `.inl u`
(`attachTreeInlMap_mk`). -/
def attachTreeInlMap : GluedCurve D.data → GluedCurve (D.attachTree hz T).data :=
  inlClutchMap (X := fun _ ↦ OnePoint ℂ) T.data (D.markAt v z hz).marking T.marking

theorem attachTreeInlMap_def : D.attachTreeInlMap hz T =
    inlClutchMap (X := fun _ ↦ OnePoint ℂ) T.data (D.markAt v z hz).marking T.marking :=
  (rfl)

/-- The inclusion of the glued curve of `D` sends the class of the point `y` of `u` to the class
of the point `y` of `.inl u`. -/
@[simp]
theorem attachTreeInlMap_mk (u : D.V) (y : OnePoint ℂ) :
    D.attachTreeInlMap hz T (Quotient.mk _ ⟨u, y⟩) =
      Quotient.mk _ ⟨(.inl u : (D.attachTree hz T).V), y⟩ := by
  rw [attachTreeInlMap_def, inlClutchMap_mk]
  -- The two sides agree once `Sigma.map` is unfolded.
  rfl

/-- The inclusion of the glued curve of `D` into that of the attached domain is injective. -/
theorem attachTreeInlMap_injective : Function.Injective (D.attachTreeInlMap hz T) :=
  inlClutchMap_injective

/-- The inclusion of the glued curve of `D` into that of the attached domain is a topological
embedding. -/
theorem isEmbedding_attachTreeInlMap : Topology.IsEmbedding (D.attachTreeInlMap hz T) :=
  isEmbedding_inlClutchMap

/-- The inclusion of the glued curve of `D` into that of the attached domain is continuous. -/
@[continuity, fun_prop]
theorem continuous_attachTreeInlMap : Continuous (D.attachTreeInlMap hz T) :=
  continuous_inlClutchMap

example : Continuous (D.attachTreeInlMap hz T) := by
  fun_prop

/-- **The tree is glued at the point `z` of `v`.** The image of the class of `z` is the class of
the mark of `T`. -/
theorem attachTreeInlMap_mk_eq_mk_marking_point_none :
    D.attachTreeInlMap hz T (Quotient.mk _ ⟨v, z⟩) =
      Quotient.mk _ ⟨(.inr (T.marking.point none).1 : (D.attachTree hz T).V),
        (T.marking.point none).2⟩ := by
  have h := inlClutchMap_mk_point_none (X := fun _ ↦ OnePoint ℂ) (d₂ := T.data)
    (m₁ := (D.markAt v z hz).marking) (m₂ := T.marking)
  rw [TreeCurve.marking_point_markAt_none] at h
  rw [attachTreeInlMap_def, h, ← mk_sigmaMap_inr_point_none_clutch]
  -- The two sides agree once `Sigma.map` is unfolded.
  rfl

/-- **The punctured domain of `D` is the part of the punctured domain of the attached domain in
the image of `D`.** A point of the glued curve of `D` lies in the punctured domain of `D` exactly
when its image lies in that of the attached domain. -/
-- The two implicit type arguments of `Membership.mem` are `no_index`, as in
-- `attachTreeInrMap_mem_punctured` below.
@[simp]
theorem attachTreeInlMap_mem_punctured_iff {y : GluedCurve D.data} :
    @Membership.mem (no_index _) (no_index _) _ (D.attachTree hz T).punctured
      (D.attachTreeInlMap hz T y) ↔ y ∈ D.punctured := by
  have hl : (D.attachTree hz T).length + 1 = D.length + 1 := by rw [length_attachTree]
  rw [mem_punctured_iff, mem_punctured_iff]
  refine ⟨fun h j ↦ ?_, fun h i ↦ ?_⟩
  · have hj := h (Fin.cast hl.symm j)
    rwa [cylinders_attachTree, Fin.cast_cast, Fin.cast_eq_self, ← attachTreeInlMap_mk,
      ← attachTreeInlMap_mk, (D.attachTreeInlMap_injective hz T).ne_iff,
      (D.attachTreeInlMap_injective hz T).ne_iff] at hj
  · rw [cylinders_attachTree, ← attachTreeInlMap_mk, ← attachTreeInlMap_mk,
      (D.attachTreeInlMap_injective hz T).ne_iff, (D.attachTreeInlMap_injective hz T).ne_iff]
    exact h _

example {y : GluedCurve D.data} (hy : y ∈ D.punctured) :
    D.attachTreeInlMap hz T y ∈ (D.attachTree hz T).punctured := by
  simpa using hy

/-- **The punctured domain of `D` in that of the attached domain**, the restriction of
`attachTreeInlMap` (`attachTreeInlMap_mem_punctured_iff`). -/
def attachTreeInlPunctured : D.punctured → (D.attachTree hz T).punctured :=
  MapsTo.restrict (D.attachTreeInlMap hz T) _ _ fun _ ↦
    (D.attachTreeInlMap_mem_punctured_iff hz T).2

/-- The map of punctured domains acts as `attachTreeInlMap`. -/
@[simp]
theorem coe_attachTreeInlPunctured (y : D.punctured) :
    (D.attachTreeInlPunctured hz T y : GluedCurve (D.attachTree hz T).data) =
      D.attachTreeInlMap hz T y :=
  (rfl)

/-- The map of punctured domains is a topological embedding. -/
theorem isEmbedding_attachTreeInlPunctured :
    Topology.IsEmbedding (D.attachTreeInlPunctured hz T) :=
  (D.isEmbedding_attachTreeInlMap hz T).restrict _

/-- The map of punctured domains is injective. -/
theorem attachTreeInlPunctured_injective : Function.Injective (D.attachTreeInlPunctured hz T) :=
  (D.isEmbedding_attachTreeInlPunctured hz T).injective

/-- The map of punctured domains is continuous. -/
@[continuity, fun_prop]
theorem continuous_attachTreeInlPunctured : Continuous (D.attachTreeInlPunctured hz T) :=
  (D.isEmbedding_attachTreeInlPunctured hz T).continuous

/-- The image of the punctured domain of `D` in that of the attached domain is the preimage of
the image of `D.punctured` under `attachTreeInlMap`. -/
-- The two implicit type arguments of `range` are `no_index`, as in
-- `attachTreeInrMap_mem_punctured` below.
@[simp]
theorem range_attachTreeInlPunctured :
    @range (no_index _) (no_index _) (D.attachTreeInlPunctured hz T) =
      Subtype.val ⁻¹' (D.attachTreeInlMap hz T '' D.punctured) :=
  MapsTo.range_restrict _ _ _ _

example (x : (D.attachTree hz T).punctured) :
    x ∈ range (D.attachTreeInlPunctured hz T) ↔ x.val ∈ D.attachTreeInlMap hz T '' D.punctured := by
  simp only [range_attachTreeInlPunctured, mem_preimage]

/-- **The map of punctured domains is compatible with `cylinderPoint`.** The point of the
cylinder `i` of `D` with coordinates `(s, t)` goes to the point of the cylinder `i` of the
attached domain with the same coordinates. -/
@[simp]
theorem attachTreeInlPunctured_cylinderPoint (i : Fin (D.length + 1)) (p : ℝ × ℝ) :
    D.attachTreeInlPunctured hz T (D.cylinderPoint i p) =
      (D.attachTree hz T).cylinderPoint (Fin.cast (by rw [length_attachTree]) i) p := by
  ext1
  rw [coe_attachTreeInlPunctured, coe_cylinderPoint, coe_cylinderPoint, attachTreeInlMap_mk,
    cylinders_attachTree, Fin.cast_cast, Fin.cast_eq_self]

/-- **The map of punctured domains is compatible with `spherePoint`.** The point `y` of a
component `u` of `D` that is not a cylinder goes to the point `y` of `.inl u`. -/
@[simp]
theorem attachTreeInlPunctured_spherePoint {u : D.V} (hu : u ∉ range D.cylinders)
    (y : OnePoint ℂ) :
    D.attachTreeInlPunctured hz T (D.spherePoint hu y) =
      (D.attachTree hz T).spherePoint
        (mt (D.inl_mem_range_cylinders_attachTree_iff hz T).1 hu) y := by
  ext1
  rw [coe_attachTreeInlPunctured, coe_spherePoint, coe_spherePoint, attachTreeInlMap_mk]

/-! ### The glued curve of `T` in the attached domain -/

/-- **The glued curve of `T` in the attached domain**: Tau Ceti's inclusion
`TauCeti.NodalGluing.inrClutchMap` of the second curve into a clutching, which sends the class of
a point of a component `w` of `T` to the class of the same point of `.inr w`
(`attachTreeInrMap_mk`). -/
def attachTreeInrMap : GluedCurve T.data → GluedCurve (D.attachTree hz T).data :=
  inrClutchMap (X := fun _ ↦ OnePoint ℂ) (D.markAt v z hz).data (D.markAt v z hz).marking
    T.marking

theorem attachTreeInrMap_def : D.attachTreeInrMap hz T =
    inrClutchMap (X := fun _ ↦ OnePoint ℂ) (D.markAt v z hz).data (D.markAt v z hz).marking
      T.marking :=
  (rfl)

/-- The inclusion of the glued curve of `T` sends the class of the point `y` of `w` to the class
of the point `y` of `.inr w`. -/
@[simp]
theorem attachTreeInrMap_mk (w : T.V) (y : OnePoint ℂ) :
    D.attachTreeInrMap hz T (Quotient.mk _ ⟨w, y⟩) =
      Quotient.mk _ ⟨(.inr w : (D.attachTree hz T).V), y⟩ := by
  rw [attachTreeInrMap_def, inrClutchMap_mk, Sigma.map_mk, id_eq]

/-- The inclusion of the glued curve of `T` into that of the attached domain is injective. -/
theorem attachTreeInrMap_injective : Function.Injective (D.attachTreeInrMap hz T) :=
  inrClutchMap_injective

/-- The inclusion of the glued curve of `T` into that of the attached domain is a topological
embedding. -/
theorem isEmbedding_attachTreeInrMap : Topology.IsEmbedding (D.attachTreeInrMap hz T) :=
  isEmbedding_inrClutchMap

/-- The inclusion of the glued curve of `T` into that of the attached domain is continuous. -/
@[continuity, fun_prop]
theorem continuous_attachTreeInrMap : Continuous (D.attachTreeInrMap hz T) :=
  continuous_inrClutchMap

/-- **The mark of `T` is glued to the point `z` of `v`.** The inclusion of the glued curve of `T`
sends the class of its mark to the image of the class of `z` under the inclusion of `D`. -/
theorem attachTreeInrMap_mk_marking_point_none :
    D.attachTreeInrMap hz T (Quotient.mk _ (T.marking.point none)) =
      D.attachTreeInlMap hz T (Quotient.mk _ ⟨v, z⟩) := by
  rw [attachTreeInlMap_mk_eq_mk_marking_point_none, ← attachTreeInrMap_mk]

/-- **The glued curve of the attached domain** is covered by those of `D` and of `T`. -/
theorem range_attachTreeInlMap_union_range_attachTreeInrMap :
    range (D.attachTreeInlMap hz T) ∪ range (D.attachTreeInrMap hz T) = univ :=
  range_inlClutchMap_union_range_inrClutchMap

/-- **The glued curves of `D` and of `T` meet only at the new node**: a point of `D` and a point
of `T` have the same image in the attached domain exactly when they are the point `z` of `v` and
the mark of `T`. -/
theorem attachTreeInlMap_eq_attachTreeInrMap_iff (a : GluedCurve D.data) (b : GluedCurve T.data) :
    D.attachTreeInlMap hz T a = D.attachTreeInrMap hz T b ↔
      a = Quotient.mk _ ⟨v, z⟩ ∧ b = Quotient.mk _ (T.marking.point none) := by
  have h := inlClutchMap_eq_inrClutchMap_iff (X := fun _ ↦ OnePoint ℂ)
    (m₁ := (D.markAt v z hz).marking) (m₂ := T.marking) a b
  rwa [TreeCurve.marking_point_markAt_none] at h

/-- **The glued curves of `D` and of `T` meet exactly at the image of the class of `z`.** -/
theorem range_attachTreeInlMap_inter_range_attachTreeInrMap :
    range (D.attachTreeInlMap hz T) ∩ range (D.attachTreeInrMap hz T) =
      {D.attachTreeInlMap hz T (Quotient.mk _ ⟨v, z⟩)} := by
  rw [← attachTreeInrMap_mk_marking_point_none, attachTreeInrMap_def, inrClutchMap_mk_point_none]
  exact range_inlClutchMap_inter_range_inrClutchMap

/-- **The glued curve of `T` lies in the punctured domain of the attached domain**, since the
components of `T` are not cylinders (`inr_notMem_range_cylinders_attachTree`). -/
-- The two implicit type arguments of `Membership.mem` are `no_index`: `simp` would index them
-- down to projections out of the reducible `attachTree` and `markAt`, which do not match a goal,
-- where those projections reduce further. The set and the point still index the lemma.
@[simp]
theorem attachTreeInrMap_mem_punctured (b : GluedCurve T.data) :
    @Membership.mem (no_index _) (no_index _) _ (D.attachTree hz T).punctured
      (D.attachTreeInrMap hz T b) := by
  induction b using Quotient.inductionOn with | _ x => ?_
  rw [attachTreeInrMap_mk, mk_sigma_mem_punctured_iff]
  exact fun h ↦ (D.inr_notMem_range_cylinders_attachTree hz T x.1 h).elim

example (b : GluedCurve T.data) :
    D.attachTreeInrMap hz T b ∈ (D.attachTree hz T).punctured := by
  simp

/-- **The glued curve of `T` in the punctured domain of the attached domain**, the corestriction
of `attachTreeInrMap` (`attachTreeInrMap_mem_punctured`). -/
def attachTreeInrPunctured : GluedCurve T.data → (D.attachTree hz T).punctured :=
  codRestrict (D.attachTreeInrMap hz T) _ (D.attachTreeInrMap_mem_punctured hz T)

/-- The map from the glued curve of `T` to the punctured domain acts as `attachTreeInrMap`. -/
@[simp]
theorem coe_attachTreeInrPunctured (b : GluedCurve T.data) :
    (D.attachTreeInrPunctured hz T b : GluedCurve (D.attachTree hz T).data) =
      D.attachTreeInrMap hz T b :=
  (rfl)

/-- The map from the glued curve of `T` to the punctured domain is injective. -/
theorem attachTreeInrPunctured_injective : Function.Injective (D.attachTreeInrPunctured hz T) :=
  (D.attachTreeInrMap_injective hz T).codRestrict _

/-- The image of the glued curve of `T` in the punctured domain is the preimage of the image of
`attachTreeInrMap`. -/
-- The two implicit type arguments of `range` are `no_index`, as in
-- `attachTreeInrMap_mem_punctured`.
@[simp]
theorem range_attachTreeInrPunctured :
    @range (no_index _) (no_index _) (D.attachTreeInrPunctured hz T) =
      Subtype.val ⁻¹' range (D.attachTreeInrMap hz T) :=
  range_codRestrict _

example (x : (D.attachTree hz T).punctured) :
    x ∈ range (D.attachTreeInrPunctured hz T) ↔ x.val ∈ range (D.attachTreeInrMap hz T) := by
  simp only [range_attachTreeInrPunctured, mem_preimage]

/-- The map from the glued curve of `T` to the punctured domain is a topological embedding. -/
theorem isEmbedding_attachTreeInrPunctured :
    Topology.IsEmbedding (D.attachTreeInrPunctured hz T) :=
  (D.isEmbedding_attachTreeInrMap hz T).codRestrict _ (D.attachTreeInrMap_mem_punctured hz T)

/-- The map from the glued curve of `T` to the punctured domain is continuous. -/
@[continuity, fun_prop]
theorem continuous_attachTreeInrPunctured : Continuous (D.attachTreeInrPunctured hz T) :=
  (D.continuous_attachTreeInrMap hz T).codRestrict _

/-- **The map from the glued curve of `T` is compatible with `spherePoint`.** The point `y` of a
component `w` of `T` goes to the point `y` of `.inr w`, which is not a cylinder. -/
@[simp]
theorem attachTreeInrPunctured_mk (w : T.V) (y : OnePoint ℂ) :
    D.attachTreeInrPunctured hz T (Quotient.mk _ ⟨w, y⟩) =
      (D.attachTree hz T).spherePoint (D.inr_notMem_range_cylinders_attachTree hz T w) y := by
  ext1
  rw [coe_attachTreeInrPunctured, coe_spherePoint, attachTreeInrMap_mk]

/-- **The punctured domain of the attached domain** is covered by the punctured domain of `D` and
the glued curve of `T`. -/
theorem range_attachTreeInlPunctured_union_range_attachTreeInrPunctured :
    range (D.attachTreeInlPunctured hz T) ∪ range (D.attachTreeInrPunctured hz T) = univ := by
  rw [range_attachTreeInlPunctured, range_attachTreeInrPunctured, ← preimage_union]
  refine preimage_val_eq_univ_of_subset fun x hx ↦ ?_
  obtain ⟨a, rfl⟩ | h :=
    (D.range_attachTreeInlMap_union_range_attachTreeInrMap hz T).ge (mem_univ x)
  exacts [.inl ⟨a, (D.attachTreeInlMap_mem_punctured_iff hz T).1 hx, rfl⟩, .inr h]

/-- **The punctured domain of `D` and the glued curve of `T` meet exactly at the image of the
class of `z`** in the punctured domain of the attached domain. -/
theorem range_attachTreeInlPunctured_inter_range_attachTreeInrPunctured :
    range (D.attachTreeInlPunctured hz T) ∩ range (D.attachTreeInrPunctured hz T) =
      {D.attachTreeInlPunctured hz T ⟨_, D.mk_mem_punctured_of_notMem_specialPoints hz⟩} := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨⟨⟨a, ha⟩, rfl⟩, b, hb⟩
    obtain ⟨rfl, -⟩ := (D.attachTreeInlMap_eq_attachTreeInrMap_iff hz T a b).1
      (congrArg Subtype.val hb).symm
    exact mem_singleton _
  · rintro _ rfl
    exact ⟨mem_range_self _, _, Subtype.ext (D.attachTreeInrMap_mk_marking_point_none hz T)⟩

end TrajectoryDomain

end SymplecticGeometry.Floer

end
