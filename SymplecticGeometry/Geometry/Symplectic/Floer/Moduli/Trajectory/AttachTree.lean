/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Clutch
public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.MarkAtPoint
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Trajectory.Coordinates
import SymplecticGeometry.AlgebraicGeometry.Curves.NodalGluing.Clutching
import SymplecticGeometry.Combinatorics.Graph.Serre.Between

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

A map injective on darts from a tree into an acyclic graph keeps distances and betweenness
(`TauCeti.SerreGraph.Hom.dist_mapV`, `TauCeti.SerreGraph.Hom.isBetween_mapV_iff`), and a vertex
between two images is an image (`TauCeti.SerreGraph.Hom.exists_mapV_eq_of_isBetween`). Applied to
the inclusion of the dual tree of `D` into that of the clutching
(`TauCeti.NodalGluing.serreGraphInlClutch`), this shows that the components between the two marks
are those of `D` between them, at the same distances; on them the marks project as in `D`
(`SymplecticGeometry.StableCurve.TreeCurve.pointToward_clutch_inl_inl`). So the new curve is a
trajectory domain with the cylinders of `D` and the same number of them. The path in the dual
tree from a component of `D` to a component of `T` runs through `v` and then the new node, so
every component of `T` is attached to the cylinder to which `v` is attached: at the point `z`
when `v` is a cylinder, and at the point of attachment of `v` otherwise.

The glued curve of `D` maps into the new one by Tau Ceti's inclusion
`TauCeti.NodalGluing.inlClutchMap`, which is injective; it sends the punctured domain of `D` into
that of the new domain, and the points `cylinderPoint` and `spherePoint` of `D` to those of the
new domain.

## Main definitions

* `SymplecticGeometry.Floer.TrajectoryDomain.attachTreeCurve`: the tree of spheres obtained by
  gluing `T` to `D` at the point `z` of `v`.
* `SymplecticGeometry.Floer.TrajectoryDomain.attachTree`: the same, as a trajectory domain.
* `SymplecticGeometry.Floer.TrajectoryDomain.attachTreeMap`: the inclusion of the glued curve of
  `D` into that of `D.attachTree hz T`, and
  `SymplecticGeometry.Floer.TrajectoryDomain.attachTreePunctured`: its restriction to the
  punctured domains.

## Main results

* `SymplecticGeometry.Floer.TrajectoryDomain.length_attachTree` and
  `SymplecticGeometry.Floer.TrajectoryDomain.cylinders_attachTree`: the new domain has as many
  cylinders as `D`, and they are those of `D`.
* `SymplecticGeometry.Floer.TrajectoryDomain.attachedIndex_attachTree_inl`,
  `SymplecticGeometry.Floer.TrajectoryDomain.attachmentPoint_attachTree_inl`: the components of
  `D` keep the cylinder and the point to which they are attached.
* `SymplecticGeometry.Floer.TrajectoryDomain.inr_notMem_range_cylinders_attachTree`,
  `SymplecticGeometry.Floer.TrajectoryDomain.attachedIndex_attachTree_inr`,
  `SymplecticGeometry.Floer.TrajectoryDomain.attachmentPoint_attachTree_inr_of_mem_range` and
  `SymplecticGeometry.Floer.TrajectoryDomain.attachmentPoint_attachTree_inr_of_notMem_range`: the
  components of `T` are not cylinders, and are attached to the cylinder of `v`, at `z` if `v` is
  a cylinder and at the point of attachment of `v` otherwise.
* `SymplecticGeometry.Floer.TrajectoryDomain.attachTreeMap_mk_eq_mk_marking_point_none`: the
  point `z` of `v` is glued to the mark of `T`.
* `SymplecticGeometry.Floer.TrajectoryDomain.attachTreePunctured_cylinderPoint` and
  `SymplecticGeometry.Floer.TrajectoryDomain.attachTreePunctured_spherePoint`: the map of
  punctured domains is compatible with `cylinderPoint` and `spherePoint`.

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
@[simp]
theorem pointToward_attachTreeCurve_inl (u : D.V) (l : Fin 2) :
    (D.attachTreeCurve hz T).pointToward (.inl u) l = D.pointToward u l := by
  rw [TreeCurve.pointToward_withMarking_of_point_eq _ (D.marking_point_attachTreeCurve hz T l),
    TreeCurve.pointToward_clutch_inl_inl, TreeCurve.pointToward_markAt_some]

/-! ### The dual tree -/

/-- **Betweenness among components of `D`** is the same in the attached tree as in `D`. -/
@[simp]
theorem isBetween_attachTreeCurve_inl_iff {a x b : D.V} :
    (serreGraph (D.attachTreeCurve hz T).data).IsBetween (.inl a) (.inl x) (.inl b) ↔
      (serreGraph D.data).IsBetween a x b := by
  have h := (serreGraphInlClutch (X := fun _ ↦ OnePoint ℂ) T.data (D.markAt v z hz).marking
    T.marking).isBetween_mapV_iff (serreGraphInlClutch_mapE_injective _ _) D.isTree
      (D.attachTreeCurve hz T).isTree.isAcyclic (u := a) (x := x) (w := b)
  rwa [serreGraphInlClutch_mapV, serreGraphInlClutch_mapV, serreGraphInlClutch_mapV] at h

/-- **Distances between components of `D`** are the same in the attached tree as in `D`. -/
@[simp]
theorem dist_attachTreeCurve_inl (a b : D.V) :
    (serreGraph (D.attachTreeCurve hz T).data).dist (.inl a) (.inl b) =
      (serreGraph D.data).dist a b := by
  have h := (serreGraphInlClutch (X := fun _ ↦ OnePoint ℂ) T.data (D.markAt v z hz).marking
    T.marking).dist_mapV (serreGraphInlClutch_mapE_injective _ _) D.isTree
      (D.attachTreeCurve hz T).isTree.isAcyclic a b
  rwa [serreGraphInlClutch_mapV, serreGraphInlClutch_mapV] at h

/-- **Between two components of `D` lie only components of `D`.** -/
theorem exists_inl_eq_of_isBetween_attachTreeCurve {a b : D.V} {y : (D.attachTreeCurve hz T).V}
    (h : (serreGraph (D.attachTreeCurve hz T).data).IsBetween (.inl a) y (.inl b)) :
    ∃ x : D.V, (serreGraph D.data).IsBetween a x b ∧ .inl x = y := by
  have hm := serreGraphInlClutch_mapV (X := fun _ ↦ OnePoint ℂ) (d₂ := T.data)
    (D.markAt v z hz).marking T.marking
  rw [← hm a, ← hm b] at h
  obtain ⟨x, hx, rfl⟩ := (serreGraphInlClutch (X := fun _ ↦ OnePoint ℂ) T.data
    (D.markAt v z hz).marking T.marking).exists_mapV_eq_of_isBetween
      (serreGraphInlClutch_mapE_injective _ _) D.isTree (D.attachTreeCurve hz T).isTree.isAcyclic h
  exact ⟨x, hx, (hm x).symm⟩

/-- No component of `T` lies between two components of `D`. -/
theorem not_isBetween_attachTreeCurve_inr (a b : D.V) (w : T.V) :
    ¬ (serreGraph (D.attachTreeCurve hz T).data).IsBetween (.inl a) (.inr w) (.inl b) := fun h ↦ by
  obtain ⟨x, -, hx⟩ := D.exists_inl_eq_of_isBetween_attachTreeCurve hz T h
  exact Sum.inl_ne_inr hx

/-- **The path to a component of `T` runs through `v`.** From a component `a` of `D` to a
component `w` of `T`, the dual tree of the attached tree passes through the component `v` that
carries the point of attachment. -/
theorem isBetween_attachTreeCurve_inl_inr (a : D.V) (w : T.V) :
    (serreGraph (D.attachTreeCurve hz T).data).IsBetween (.inl a) (.inl v) (.inr w) := by
  have h := crosses_serreGraph_clutch_inl_inr_none (X := fun _ ↦ OnePoint ℂ)
    (m₁ := (D.markAt v z hz).marking) (m₂ := T.marking) D.isTree T.isTree a w
  have hs := h.isBetween_src
  rwa [serreGraph_src_clutch_none_false, TreeCurve.marking_point_markAt_none] at hs

/-! ### The trajectory domain -/

/-- **A tree of spheres attached to a trajectory domain at a point**, as a trajectory domain: the
tree `T`, with its only mark `none`, glued at that mark to the point `z` of the component `v` of
`D`, which is neither a node point nor a mark. Its cylinders are those of `D`
(`cylinders_attachTree`). It is reducible so that its components are seen to be `D.V ⊕ T.V`. -/
abbrev attachTree : TrajectoryDomain where
  toTreeCurve := D.attachTreeCurve hz T
  pointToward_zero_of_isBetween w hw := by
    rw [fst_marking_point_attachTreeCurve, fst_marking_point_attachTreeCurve] at hw
    obtain ⟨u, hu, rfl⟩ := D.exists_inl_eq_of_isBetween_attachTreeCurve hz T hw
    exact (D.pointToward_attachTreeCurve_inl hz T u _).trans (D.pointToward_zero_of_isBetween u hu)
  pointToward_one_of_isBetween w hw := by
    rw [fst_marking_point_attachTreeCurve, fst_marking_point_attachTreeCurve] at hw
    obtain ⟨u, hu, rfl⟩ := D.exists_inl_eq_of_isBetween_attachTreeCurve hz T hw
    exact (D.pointToward_attachTreeCurve_inl hz T u _).trans (D.pointToward_one_of_isBetween u hu)

/-- The tree of spheres of the attached domain. -/
theorem toTreeCurve_attachTree : (D.attachTree hz T).toTreeCurve = D.attachTreeCurve hz T :=
  (rfl)

/-- **The attached domain has as many cylinders as `D`.** -/
@[simp]
theorem length_attachTree : (D.attachTree hz T).length = D.length := by
  rw [length_def, length_def, fst_marking_point_attachTreeCurve,
    fst_marking_point_attachTreeCurve, dist_attachTreeCurve_inl]

/-- A component of `D` is a cylinder of the attached domain exactly when it is a cylinder of
`D`. -/
@[simp]
theorem inl_mem_range_cylinders_attachTree_iff {u : D.V} :
    (.inl u : (D.attachTree hz T).V) ∈ range (D.attachTree hz T).cylinders ↔
      u ∈ range D.cylinders := by
  rw [mem_range_cylinders_iff, mem_range_cylinders_iff, fst_marking_point_attachTreeCurve,
    fst_marking_point_attachTreeCurve, isBetween_attachTreeCurve_inl_iff]

/-- **The components of `T` are not cylinders** of the attached domain. -/
theorem inr_notMem_range_cylinders_attachTree (w : T.V) :
    (.inr w : (D.attachTree hz T).V) ∉ range (D.attachTree hz T).cylinders := by
  rw [mem_range_cylinders_iff, fst_marking_point_attachTreeCurve,
    fst_marking_point_attachTreeCurve]
  exact D.not_isBetween_attachTreeCurve_inr hz T _ _ w

/-- **The cylinders of the attached domain are those of `D`.** -/
theorem cylinders_attachTree (i : Fin ((D.attachTree hz T).length + 1)) :
    (D.attachTree hz T).cylinders i =
      .inl (D.cylinders (Fin.cast (by rw [length_attachTree]) i)) := by
  refine cylinders_eq_of_isBetween _ ?_ ?_
  · rw [fst_marking_point_attachTreeCurve, fst_marking_point_attachTreeCurve,
      isBetween_attachTreeCurve_inl_iff]
    exact D.isBetween_cylinders _
  · rw [fst_marking_point_attachTreeCurve, dist_attachTreeCurve_inl, dist_cylinders,
      Fin.val_cast]

/-- The cylinder of the attached domain to which a component of `D` is attached is the cylinder of
`D` to which it is attached. -/
@[simp]
theorem attachedCylinder_attachTree_inl (u : D.V) :
    (D.attachTree hz T).attachedCylinder (.inl u) = .inl (D.attachedCylinder u) := by
  refine attachedCylinder_eq_of_isBetween _ ?_ ?_ ?_ <;>
    rw [fst_marking_point_attachTreeCurve] <;>
    try rw [fst_marking_point_attachTreeCurve]
  all_goals rw [isBetween_attachTreeCurve_inl_iff]
  exacts [D.isBetween_attachedCylinder u, D.isBetween_fst_marking_attachedCylinder u 0,
    D.isBetween_fst_marking_attachedCylinder u 1]

/-- **The components of `T` are attached to the cylinder to which `v` is attached.** -/
@[simp]
theorem attachedCylinder_attachTree_inr (w : T.V) :
    (D.attachTree hz T).attachedCylinder (.inr w) = .inl (D.attachedCylinder v) := by
  have h (l : Fin 2) : (serreGraph (D.attachTreeCurve hz T).data).IsBetween
      (.inl (D.marking.point l).1) (.inl (D.attachedCylinder v)) (.inr w) :=
    (D.isBetween_attachTreeCurve_inl_inr hz T _ w).trans_left
      ((D.isBetween_attachTreeCurve_inl_iff hz T).2 (D.isBetween_fst_marking_attachedCylinder v l))
  refine attachedCylinder_eq_of_isBetween _ ?_ ?_ ?_
  · rw [fst_marking_point_attachTreeCurve, fst_marking_point_attachTreeCurve,
      isBetween_attachTreeCurve_inl_iff]
    exact D.isBetween_attachedCylinder v
  · rw [fst_marking_point_attachTreeCurve]
    exact h 0
  · rw [fst_marking_point_attachTreeCurve]
    exact h 1

/-- The index of the cylinder of the attached domain to which a component of `D` is attached is
the index of its cylinder in `D`. -/
@[simp]
theorem val_attachedIndex_attachTree_inl (u : D.V) :
    ((D.attachTree hz T).attachedIndex (.inl u) : ℕ) = D.attachedIndex u := by
  rw [val_attachedIndex, val_attachedIndex, attachedCylinder_attachTree_inl,
    fst_marking_point_attachTreeCurve, dist_attachTreeCurve_inl]

/-- **The components of `D` keep the index of the cylinder to which they are attached.** -/
theorem attachedIndex_attachTree_inl (u : D.V) :
    (D.attachTree hz T).attachedIndex (.inl u) =
      Fin.cast (by rw [length_attachTree]) (D.attachedIndex u) :=
  Fin.ext <| by rw [val_attachedIndex_attachTree_inl, Fin.val_cast]

/-- The index of the cylinder of the attached domain to which a component of `T` is attached is
the index of the cylinder of `D` to which `v` is attached. -/
@[simp]
theorem val_attachedIndex_attachTree_inr (w : T.V) :
    ((D.attachTree hz T).attachedIndex (.inr w) : ℕ) = D.attachedIndex v := by
  rw [val_attachedIndex, val_attachedIndex, attachedCylinder_attachTree_inr,
    fst_marking_point_attachTreeCurve, dist_attachTreeCurve_inl]

/-- **The components of `T` are attached to the cylinder of `v`.** -/
theorem attachedIndex_attachTree_inr (w : T.V) :
    (D.attachTree hz T).attachedIndex (.inr w) =
      Fin.cast (by rw [length_attachTree]) (D.attachedIndex v) :=
  Fin.ext <| by rw [val_attachedIndex_attachTree_inr, Fin.val_cast]

/-- **The components of `D` keep their point of attachment.** A component of `D` that is not a
cylinder is attached at the point at which it is attached in `D`. -/
theorem attachmentPoint_attachTree_inl {u : D.V} (hu : u ∉ range D.cylinders) :
    (D.attachTree hz T).attachmentPoint (.inl u) = D.attachmentPoint u := by
  obtain ⟨⟨f, b⟩, hs, he⟩ := D.exists_crosses_attachedCylinder hu
  rw [D.attachmentPoint_eq_flagPoint hs he]
  have hs' : (serreGraph (D.attachTreeCurve hz T).data).src (some (.inl f), b) =
      .inl (D.attachedCylinder u) :=
    (serreGraph_src_clutch_some_inl (X := fun _ ↦ OnePoint ℂ) (d₂ := T.data)
      (D.markAt v z hz).marking T.marking (f, b)).trans (congrArg Sum.inl hs)
  have he' : (serreGraph (D.attachTreeCurve hz T).data).Crosses (.inl (D.attachedCylinder u))
      (.inl u) (some (.inl f), b) :=
    (crosses_serreGraph_clutch_inl_inl_iff (X := fun _ ↦ OnePoint ℂ) D.isTree
      T.isTree.isAcyclic).2 he
  rw [← attachedCylinder_attachTree_inl D hz T] at hs' he'
  rw [attachmentPoint_eq_flagPoint _ hs' he', TreeCurve.flagPoint_clutch_some_inl]

/-- **A tree attached at a point of a cylinder is attached at that point.** If `v` is a cylinder,
the components of `T` are attached at `z`. -/
theorem attachmentPoint_attachTree_inr_of_mem_range (hv : v ∈ range D.cylinders) (w : T.V) :
    (D.attachTree hz T).attachmentPoint (.inr w) = z := by
  have hc : D.attachedCylinder v = v := D.attachedCylinder_eq_self_iff.2 hv
  have hs : (serreGraph (D.attachTreeCurve hz T).data).src (none, false) =
      (D.attachTree hz T).attachedCylinder (.inr w) := by
    rw [attachedCylinder_attachTree_inr, hc, serreGraph_src_clutch_none_false,
      TreeCurve.marking_point_markAt_none]
  have he : (serreGraph (D.attachTreeCurve hz T).data).Crosses
      ((D.attachTree hz T).attachedCylinder (.inr w)) (.inr w) (none, false) := by
    rw [attachedCylinder_attachTree_inr, hc]
    exact crosses_serreGraph_clutch_inl_inr_none (X := fun _ ↦ OnePoint ℂ) D.isTree T.isTree v w
  rw [attachmentPoint_eq_flagPoint _ hs he, TreeCurve.flagPoint_clutch_none_false,
    TreeCurve.marking_point_markAt_none]

/-- **A tree attached at a point of a tree of spheres is attached where that tree is.** If `v` is
not a cylinder, the components of `T` are attached at the point of attachment of `v`. -/
theorem attachmentPoint_attachTree_inr_of_notMem_range (hv : v ∉ range D.cylinders) (w : T.V) :
    (D.attachTree hz T).attachmentPoint (.inr w) = D.attachmentPoint v := by
  obtain ⟨⟨f, b⟩, hs, he⟩ := D.exists_crosses_attachedCylinder hv
  rw [D.attachmentPoint_eq_flagPoint hs he]
  have hs' : (serreGraph (D.attachTreeCurve hz T).data).src (some (.inl f), b) =
      (D.attachTree hz T).attachedCylinder (.inr w) := by
    rw [attachedCylinder_attachTree_inr]
    exact (serreGraph_src_clutch_some_inl (X := fun _ ↦ OnePoint ℂ) (d₂ := T.data)
      (D.markAt v z hz).marking T.marking (f, b)).trans (congrArg Sum.inl hs)
  have he' : (serreGraph (D.attachTreeCurve hz T).data).Crosses
      ((D.attachTree hz T).attachedCylinder (.inr w)) (.inr w) (some (.inl f), b) := by
    rw [attachedCylinder_attachTree_inr]
    exact (D.isBetween_attachTreeCurve_inl_inr hz T _ w).crosses_of_crosses_left
      ((crosses_serreGraph_clutch_inl_inl_iff (X := fun _ ↦ OnePoint ℂ) D.isTree
        T.isTree.isAcyclic).2 he)
  rw [attachmentPoint_eq_flagPoint _ hs' he', TreeCurve.flagPoint_clutch_some_inl]

/-! ### The glued curve of `D` in the attached domain -/

/-- **The glued curve of `D` in the attached domain**: Tau Ceti's inclusion
`TauCeti.NodalGluing.inlClutchMap` of the first curve into a clutching, which sends the class of
a point of a component `u` of `D` to the class of the same point of `.inl u`
(`attachTreeMap_mk`). -/
def attachTreeMap : GluedCurve D.data → GluedCurve (D.attachTree hz T).data :=
  inlClutchMap (X := fun _ ↦ OnePoint ℂ) T.data (D.markAt v z hz).marking T.marking

theorem attachTreeMap_def : D.attachTreeMap hz T =
    inlClutchMap (X := fun _ ↦ OnePoint ℂ) T.data (D.markAt v z hz).marking T.marking :=
  (rfl)

/-- The inclusion of the glued curve of `D` sends the class of the point `y` of `u` to the class
of the point `y` of `.inl u`. -/
@[simp]
theorem attachTreeMap_mk (u : D.V) (y : OnePoint ℂ) :
    D.attachTreeMap hz T (Quotient.mk _ ⟨u, y⟩) =
      Quotient.mk _ ⟨(.inl u : (D.attachTree hz T).V), y⟩ := by
  rw [attachTreeMap_def, inlClutchMap_mk]
  -- The two sides agree once `Sigma.map` is unfolded.
  rfl

/-- The inclusion of the glued curve of `D` into that of the attached domain is injective. -/
theorem attachTreeMap_injective : Function.Injective (D.attachTreeMap hz T) :=
  inlClutchMap_injective

/-- The inclusion of the glued curve of `D` into that of the attached domain is a topological
embedding. -/
theorem isEmbedding_attachTreeMap : Topology.IsEmbedding (D.attachTreeMap hz T) :=
  isEmbedding_inlClutchMap

/-- **The tree is glued at the point `z` of `v`.** The image of the class of `z` is the class of
the mark of `T`. -/
theorem attachTreeMap_mk_eq_mk_marking_point_none :
    D.attachTreeMap hz T (Quotient.mk _ ⟨v, z⟩) =
      Quotient.mk _ ⟨(.inr (T.marking.point none).1 : (D.attachTree hz T).V),
        (T.marking.point none).2⟩ := by
  have h := inlClutchMap_mk_point_none (X := fun _ ↦ OnePoint ℂ) (d₂ := T.data)
    (m₁ := (D.markAt v z hz).marking) (m₂ := T.marking)
  rw [TreeCurve.marking_point_markAt_none] at h
  rw [attachTreeMap_def, h, ← mk_sigmaMap_inr_point_none_clutch]
  -- The two sides agree once `Sigma.map` is unfolded.
  rfl

/-- **The punctured domain of `D` is the part of the punctured domain of the attached domain in
the image of `D`.** A point of the glued curve of `D` lies in the punctured domain of `D` exactly
when its image lies in that of the attached domain. -/
@[simp]
theorem attachTreeMap_mem_punctured_iff {y : GluedCurve D.data} :
    D.attachTreeMap hz T y ∈ (D.attachTree hz T).punctured ↔ y ∈ D.punctured := by
  have hl : (D.attachTree hz T).length + 1 = D.length + 1 := by rw [length_attachTree]
  rw [mem_punctured_iff, mem_punctured_iff]
  refine ⟨fun h j ↦ ?_, fun h i ↦ ?_⟩
  · have hj := h (Fin.cast hl.symm j)
    rwa [cylinders_attachTree, Fin.cast_cast, Fin.cast_eq_self, ← attachTreeMap_mk,
      ← attachTreeMap_mk, (D.attachTreeMap_injective hz T).ne_iff,
      (D.attachTreeMap_injective hz T).ne_iff] at hj
  · rw [cylinders_attachTree, ← attachTreeMap_mk, ← attachTreeMap_mk,
      (D.attachTreeMap_injective hz T).ne_iff, (D.attachTreeMap_injective hz T).ne_iff]
    exact h _

/-- **The punctured domain of `D` in that of the attached domain**, the restriction of
`attachTreeMap`. -/
def attachTreePunctured (y : D.punctured) : (D.attachTree hz T).punctured :=
  ⟨D.attachTreeMap hz T y, (D.attachTreeMap_mem_punctured_iff hz T).2 y.property⟩

theorem coe_attachTreePunctured (y : D.punctured) :
    (D.attachTreePunctured hz T y : GluedCurve (D.attachTree hz T).data) =
      D.attachTreeMap hz T y :=
  (rfl)

/-- The map of punctured domains is injective. -/
theorem attachTreePunctured_injective : Function.Injective (D.attachTreePunctured hz T) :=
  fun _ _ h ↦ Subtype.ext (D.attachTreeMap_injective hz T (congrArg Subtype.val h))

/-- The map of punctured domains is continuous. -/
@[fun_prop]
theorem continuous_attachTreePunctured : Continuous (D.attachTreePunctured hz T) :=
  ((D.isEmbedding_attachTreeMap hz T).continuous.comp continuous_subtypeVal).subtype_mk _

/-- **The map of punctured domains is compatible with `cylinderPoint`.** The point of the
cylinder `i` of `D` with coordinates `(s, t)` goes to the point of the cylinder `i` of the
attached domain with the same coordinates. -/
@[simp]
theorem attachTreePunctured_cylinderPoint (i : Fin (D.length + 1)) (p : ℝ × ℝ) :
    D.attachTreePunctured hz T (D.cylinderPoint i p) =
      (D.attachTree hz T).cylinderPoint (Fin.cast (by rw [length_attachTree]) i) p := by
  ext1
  rw [coe_attachTreePunctured, coe_cylinderPoint, coe_cylinderPoint, attachTreeMap_mk,
    cylinders_attachTree, Fin.cast_cast, Fin.cast_eq_self]

/-- **The map of punctured domains is compatible with `spherePoint`.** The point `y` of a
component `u` of `D` that is not a cylinder goes to the point `y` of `.inl u`. -/
@[simp]
theorem attachTreePunctured_spherePoint {u : D.V} (hu : u ∉ range D.cylinders) (y : OnePoint ℂ) :
    D.attachTreePunctured hz T (D.spherePoint hu y) =
      (D.attachTree hz T).spherePoint
        (mt (D.inl_mem_range_cylinders_attachTree_iff hz T).1 hu) y := by
  ext1
  rw [coe_attachTreePunctured, coe_spherePoint, coe_spherePoint, attachTreeMap_mk]

end TrajectoryDomain

end SymplecticGeometry.Floer

end
