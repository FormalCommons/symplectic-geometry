/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicGeometry.Curves.NodalGluing.AuxiliaryMarks
public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Plumbing.Stratum
public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.UniversalCurve
public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.NodeLocus
public import SymplecticGeometry.Data.Subtype
import Mathlib.Analysis.Complex.Polynomial.Basic
import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Compactness
import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Reconstruction
import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.StableTree
import SymplecticGeometry.Data.Fin.Tuple.Injective
import SymplecticGeometry.Geometry.Manifold.Instances.OnePoint.Quadruple.AffineChart
import SymplecticGeometry.Geometry.Manifold.Instances.OnePoint.Quadruple.Cluster
import SymplecticGeometry.Topology.Separation.Hausdorff

/-!
# Moving marks along the universal curve

The labels are `K ⊕ M`: the marks `inl k` stay where they are and the marks `inr j` move. A
*position* (`SymplecticGeometry.StableCurve.remarkPositions`) is a pair `(b, y)` of a point
`b : Moduli (K ⊕ M)` and an injective family `y` of points of the smooth locus of the universal
curve, all in the fibre of `proj` over `b`, none of them on the section of a mark `inl k`. At a
position, `remarkBase (b, y)` is the point of `Moduli (K ⊕ M)` obtained from `b` by putting the
mark `inr j` at `y j`, and `remarkMove (b, y)` sends a point `x` of the fibre over `b` to the
point of `Moduli (Option (K ⊕ M))` obtained in the same way, with `x` as the extra mark `none`.

Both are computed on a stable tree of spheres `C` that represents `b`. The fibre over `b` is the
glued curve of `C` (`SymplecticGeometry.StableCurve.TreeCurve.fiberHomeomorph`), and a point of the
smooth locus is not a node of it, so it has a single lift to the normalization, which is not a
flag point. The tree `C.moveMarks` keeps the components, nodes and marks `inl k` of `C` and puts
the mark `inr j` at the lift of the given point. It need not be stable, since moving marks off a
component can leave it with fewer than three special points; its stabilization is stable, and
`remarkBase (b, y)` is its point. For `remarkMove`, the extra mark is added by
`SymplecticGeometry.StableCurve.TreeCurve.addMark` before stabilizing. Stabilization keeps the
cross ratios (`SymplecticGeometry.StableCurve.TreeCurve.crossRatios_stabilize`), so these points
are read off the cross ratios of the trees before stabilizing.

An isomorphism of trees carries the moved marks of one tree to those of the other
(`SymplecticGeometry.StableCurve.TreeCurve.Iso.moveMarks`), so the two maps can be computed on any
stable tree that represents `b` (`remarkBase_eq`, `remarkMove_eq`), and not only on the one that
the definitions choose. Forgetting the extra mark gives back the tree with the moved marks, so
`proj` sends `remarkMove (b, y) x` to `remarkBase (b, y)` (`proj_remarkMove`).

The values at `b` of the sections of the marks `inr j` are a position over `b`. Moving the marks
there moves nothing: the lift of each such point is the mark `inr j` itself, so the tree with moved
marks is isomorphic to the tree itself by the identity (`TreeCurve.Iso.moveMarksOfEq`). Hence
`remarkBase` gives back `b` and `remarkMove` is the identity on the fibre over `b`, hence
everywhere, since off that fibre it is the identity by definition.

Conversely, points `x j` of the glued curve of a stable tree `C` at which `C.moveMarks` can put
the marks `inr j` give, through `fiberHomeomorph`, points `TreeCurve.fiberSmoothPoints` of the
smooth locus that form a position over the point of `C`
(`mem_remarkPositions_fiberSmoothPoints`). Their points `fiberPoints` are the `x j` again
(`TreeCurve.fiberPoints_fiberSmoothPoints`), so the cross ratios of `remarkBase` there are those of
`C.moveMarks x` (`coe_remarkBase_fiberSmoothPoints`).

Moving the marks `inr j` within their components can also be done as in
`Smooth/Plumbing/Stratum.lean`, by `TreeCurve.moveSpecialPoints`. When the new positions `x p`
leave the flag points and the marks `inl k` in place, the new positions of the marks `inr j` are
points of the glued curve of `C` at which `C.moveMarks` can put them, and both trees have the same
projections of the marks onto each component, hence the same cross ratios
(`TreeCurve.crossRatios_moveSpecialPoints_eq_moveMarks`).

Where the tree `C'` with the moved marks is already stable, no stabilization happens: on the
fibre over `b`, `remarkMove (b, y)` is the inverse of `fiberHomeomorph` of `C` followed by
`fiberHomeomorph` of `C'`, which has the same glued curve (`remarkMove_eq_fiberHomeomorph`). It is
then a homeomorphism onto the fibre over `remarkBase (b, y)` (`remarkFiberHomeomorph`), and it
keeps the node locus (`remarkMove_mem_nodeLocus_iff`).

This holds near the marks of any base point `b₀`. Choose for each `j` a triple of labels `t j`
whose product chart `fibreCoordChart` contains the point of the fibre at the mark `inr j` of `b₀`
(`exists_mem_fibreCoordChart_source`). The set `remarkChartSet h t` consists of the pairs `(b, y)`
such that, for every `j`, the mark `inr j` of `b` and the point `y j` both lie in the source of the
chart for `t j`; it is open, and it imposes none of the conditions of a position. In a fibre, the
points of that source lie on the one component where the marks of `t j` project to distinct points
(`TreeCurve.injective_pointToward_of_mem_fibreCoordChart_source`), so at the positions in
`remarkChartSet h t` each mark moves within its own component, every component keeps its number
of special points, and the tree with moved marks is stable (`TreeCurve.isStable_moveMarks_iff`,
`isStable_remarkTree_of_mem_remarkChartSet`).

At a position, the cross ratios of `remarkBase` are cross ratios of coordinates that need no
tree. For three labels `s`, `remarkCoords s (b, y)` gives a mark `inl k` its normalized coordinate
in `b` with respect to `s`, and a mark `inr j` the fibre coordinate of `y j` for `s`. On a
component `v` of a stable tree `C` that represents `b`, onto which the marks of `s` project apart,
the Möbius map that sends these three projections to `0`, `1`, `∞` sends the projection onto `v`
of each mark of the tree with moved marks to its coordinate
(`exists_pgl_smul_pointToward_remarkTree`); for a mark `inr j` this is
`TreeCurve.crossRatios_addMark_snocNone`. Since Möbius maps keep cross ratios, the cross ratio of
`remarkBase (b, y)` at a quadruple is that of the coordinates of its labels as soon as the first
three of them are distinct (`coe_remarkBase_apply_eq_crossRatio_remarkCoords`), and every
quadruple has such an `s` (`exists_remarkCoords_pairwise_ne`), since every component of `C` has
three labels whose marks project apart onto it.

These coordinates are smooth functions of the pair (`contMDiff_remarkCoords`): normalized
coordinates of the base point and of the points of the smooth locus, whose inclusion into
`Moduli (Option (K ⊕ M))` is smooth. Near a position, the first three coordinates of a quadruple
stay distinct for the same `s`, so each cross ratio of `remarkBase` is there the cross ratio of
four smooth maps, continuous, and smooth in the affine chart where it is finite. Hence
`remarkBase` is smooth on the positions (`contMDiffOn_remarkBase`), with no condition of
stability.

The same holds for `remarkMove`, with one more coordinate: for a point `w` over the base point,
`remarkMoveCoords s p w` gives the extra mark `none` the fibre coordinate of `w` for `s`, and the
cross ratio of `remarkMove h p w` at a quadruple of `Option (K ⊕ M)` is that of the coordinates of
its labels as soon as the first three are distinct
(`coe_remarkMove_apply_eq_crossRatio_remarkMoveCoords`). Read on the smooth locus,
`remarkMoveLift h p x` is `remarkMove h p x` where that is off the node locus, which holds at the
positions in `remarkChartSet h τ` (`coe_remarkMoveLift`). There it is smooth in the pair and the
point (`contMDiffOn_remarkMoveLift`). In the product chart for the triple `t` of the image of a
point, the first coordinate is that of `remarkBase` (`proj_remarkMove`), and the normalized
coordinates of the image with respect to the marks of `t` are, nearby, cross ratios of the smooth
coordinates `remarkMoveCoords s` for an `s` in which the marks of `t` have distinct coordinates.
These cross ratios keep the image in the source of that chart nearby, which gives continuity, and
read off its fibre coordinate there, which gives smoothness.

Through the nodes, `remarkMove` is continuous at every position, in the pair and the point of the
fibre (`continuousOn_remarkMove`). Where the point `w` is a node or a mark, its coordinate meets
that of another label, so the first three coordinates of a quadruple need not be distinct for any
`s`. But for every quadruple there are `s` and a position `k` such that the four coordinates are
injective away from `k` (`exists_injOn_remarkMoveCoords`): `k` is the position of the extra mark
if the quadruple has it, and the three other labels lie apart on a component of the tree with
moved marks (`TreeCurve.exists_injOn_compl_pointTowardPoint`). The cross ratio of `remarkMove` at
the quadruple is then the extended cross ratio `OnePoint.crossRatioExtend` of the coordinates
(`coe_remarkMove_apply_eq_crossRatioExtend`, from `TreeCurve.crossRatios_addMark`), which is
continuous at such a quadruple (`OnePoint.continuousAt_crossRatioExtend`). The coordinates are
continuous on all of `Moduli (Option (K ⊕ M))`, nodes included (`continuous_remarkMoveCoords`).

## Main definitions

* `SymplecticGeometry.StableCurve.TreeCurve.moveMarks`: a tree of spheres with its marks `inr j`
  moved to given points of its glued curve.
* `SymplecticGeometry.StableCurve.remarkPositions`: the positions.
* `SymplecticGeometry.StableCurve.TreeCurve.fiberSmoothPoints`: the points of the smooth locus of
  the universal curve at given points of the glued curve of a stable tree.
* `SymplecticGeometry.StableCurve.remarkBase`, `SymplecticGeometry.StableCurve.remarkMove`: the
  base point and the fibre point with the marks `inr j` moved.
* `SymplecticGeometry.StableCurve.remarkFiberHomeomorph`: where the tree with moved marks is
  stable, `remarkMove` as a homeomorphism between the two fibres.
* `SymplecticGeometry.StableCurve.remarkChartSet`: an open set of pairs `(b, y)`, containing the
  marks of a base point for suitable triples of labels, such that the tree with moved marks is
  stable at the positions in it.
* `SymplecticGeometry.StableCurve.remarkCoords`: normalized coordinates of the marks at a pair
  `(b, y)`, which do not depend on a tree.
* `SymplecticGeometry.StableCurve.remarkMoveCoords`: the same coordinates, with that of a point of
  the fibre for the extra mark.
* `SymplecticGeometry.StableCurve.remarkMoveLift`: `remarkMove` read on the smooth locus of the
  universal curve.

## Main results

* `SymplecticGeometry.StableCurve.remarkBase_eq`, `SymplecticGeometry.StableCurve.remarkMove_eq`:
  both maps computed on any stable tree that represents the base point.
* `SymplecticGeometry.StableCurve.proj_remarkMove`: `remarkMove` maps the fibre over `b` to the
  fibre over `remarkBase (b, y)`.
* `SymplecticGeometry.StableCurve.mem_remarkPositions_fiberSmoothPoints`,
  `SymplecticGeometry.StableCurve.coe_remarkBase_fiberSmoothPoints`: points of the glued curve at
  which the marks can be moved give a position, at which `remarkBase` has the cross ratios of the
  tree with the marks moved there.
* `SymplecticGeometry.StableCurve.TreeCurve.crossRatios_moveSpecialPoints_eq_moveMarks`: moving
  only the marks `inr j` as special points gives the cross ratios of the tree with moved marks.
* `SymplecticGeometry.StableCurve.mem_remarkPositions_markSection`,
  `SymplecticGeometry.StableCurve.remarkBase_markSection`,
  `SymplecticGeometry.StableCurve.remarkMove_markSection`: at the marks of the base point itself,
  `remarkBase` gives back the base point and `remarkMove` is the identity.
* `SymplecticGeometry.StableCurve.remarkMove_eq_fiberHomeomorph`,
  `SymplecticGeometry.StableCurve.remarkMove_mem_nodeLocus_iff`: where the tree with moved marks
  is stable, `remarkMove` through the fibre homeomorphisms, and it keeps the node locus.
* `SymplecticGeometry.StableCurve.isOpen_remarkChartSet`,
  `SymplecticGeometry.StableCurve.exists_mem_remarkChartSet_markSection`,
  `SymplecticGeometry.StableCurve.isStable_remarkTree_of_mem_remarkChartSet`: `remarkChartSet` is
  open, contains the marks of a base point, and needs no stabilization at the positions in it.
* `SymplecticGeometry.StableCurve.coe_remarkBase_apply_eq_crossRatio_remarkCoords`,
  `SymplecticGeometry.StableCurve.exists_remarkCoords_pairwise_ne`: at a position, each cross
  ratio of `remarkBase` is the cross ratio of the coordinates `remarkCoords s` of its labels, for
  every `s` in which the first three are distinct, and such an `s` exists.
* `SymplecticGeometry.StableCurve.contMDiffOn_remarkBase`: `remarkBase` is smooth on the
  positions.
* `SymplecticGeometry.StableCurve.coe_remarkMove_apply_eq_crossRatio_remarkMoveCoords`: at a
  position, each cross ratio of `remarkMove` is a cross ratio of the coordinates
  `remarkMoveCoords s`.
* `SymplecticGeometry.StableCurve.coe_remarkMoveLift`,
  `SymplecticGeometry.StableCurve.contMDiffOn_remarkMoveLift`: at the positions in
  `remarkChartSet h τ`, the lift is `remarkMove`, and it is smooth in the pair and the point.
* `SymplecticGeometry.StableCurve.exists_isOpen_contMDiffOn_remark`: an open set around a base
  point with its own marks, at whose positions the tree with moved marks is stable, `remarkBase`
  is smooth, and the lift is `remarkMove` and smooth.
* `SymplecticGeometry.StableCurve.coe_remarkMove_apply_eq_crossRatioExtend`,
  `SymplecticGeometry.StableCurve.exists_injOn_remarkMoveCoords`: at a position and a point of the
  fibre, nodes allowed, each cross ratio of `remarkMove` is the extended cross ratio of coordinates
  `remarkMoveCoords s` that are injective away from one position, and such `s` exist.
* `SymplecticGeometry.StableCurve.continuousOn_remarkMove`: `remarkMove` is continuous in the
  position and the point of the fibre, nodes included.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  Appendix D.
-/

public noncomputable section

open Set TauCeti NodalGluing

namespace SymplecticGeometry.StableCurve

namespace TreeCurve

/-! ### Moving marks of a tree of spheres -/

section MoveMarks

variable {K M : Type*} (C : TreeCurve (K ⊕ M)) (x : M → GluedCurve C.data)
  (hx : Function.Injective x) (hn : ∀ j, x j ∉ nodeSet C.data)
  (hm : ∀ j k, x j ≠ Quotient.mk _ (C.marking.point (.inl k)))

/-- **A tree of spheres with its marks `inr j` moved.** For pairwise distinct points `x j` of the
glued curve of `C`, none of them a node or a mark `inl k`, the tree of spheres with the
components, nodes and marks `inl k` of `C`, and the mark `inr j` at the lift of `x j` to the
normalization (`TauCeti.NodalGluing.Marking.withAuxiliary`). It is reducible so that its
components and nodes are seen to be those of `C`, also by instances. -/
abbrev moveMarks : TreeCurve (K ⊕ M) :=
  C.withMarking (C.marking.withAuxiliary _ (Marking.out_mem_auxiliaryPositions hx hn hm))

/-- The tree with moved marks has the gluing data of `C`. -/
theorem data_moveMarks : (C.moveMarks x hx hn hm).data = C.data :=
  (rfl)

/-- The mark `inl k` of the tree with moved marks is the mark `inl k` of `C`. -/
theorem marking_point_moveMarks_inl (k : K) :
    (C.moveMarks x hx hn hm).marking.point (.inl k) = C.marking.point (.inl k) := by
  rw [marking_withMarking, Marking.point_withAuxiliary_inl]

/-- The mark `inr j` of the tree with moved marks is the lift of `x j` to the normalization. -/
theorem marking_point_moveMarks_inr (j : M) :
    (C.moveMarks x hx hn hm).marking.point (.inr j) = (x j).out := by
  rw [marking_withMarking, Marking.point_withAuxiliary_inr]

/-- The mark `inr j` of the tree with moved marks is at the point `x j` of the glued curve. -/
theorem mk_marking_point_moveMarks_inr (j : M) :
    Quotient.mk _ ((C.moveMarks x hx hn hm).marking.point (.inr j)) = x j := by
  rw [marking_point_moveMarks_inr, Quotient.out_eq]

variable {C x} in
/-- **The marks of the tree with moved marks, by their positions.** If `y` gives the marks `inl k`
their positions in `C`, and each point `x j` is the point `y (inr j)` of the component of the mark
`inr j` of `C`, then the mark `l` of the tree with moved marks lies on the component of the mark
`l` of `C`, at the position `y l`. -/
theorem marking_point_moveMarks_eq {y : K ⊕ M → OnePoint ℂ}
    (hy : ∀ k, y (.inl k) = (C.marking.point (.inl k)).2)
    (hxy : ∀ j, x j = Quotient.mk _ ⟨(C.marking.point (.inr j)).1, y (.inr j)⟩) (l : K ⊕ M) :
    (C.moveMarks x hx hn hm).marking.point l = ⟨(C.marking.point l).1, y l⟩ := by
  rcases l with k | j
  · rw [marking_point_moveMarks_inl, hy]
  · have hj := hn j
    rw [hxy, mk_mem_nodeSet_iff] at hj
    rw [marking_point_moveMarks_inr, hxy, out_mk_of_notMem_flagPointSet hj]

/-- **The special points of the tree with moved marks.** A point `z` of the component `v` is
special in the tree with moved marks exactly when it is a flag point of `C`, or the mark `inl k`
of `C` for some `k`, or the lift of some point `x j` to the normalization. -/
theorem mem_specialPoints_moveMarks_iff {v : C.V} {z : OnePoint ℂ} :
    z ∈ (C.moveMarks x hx hn hm).marking.specialPoints v ↔
      (⟨v, z⟩ : Σ _ : C.V, OnePoint ℂ) ∈ flagPointSet C.data ∨
        (∃ k, C.marking.point (.inl k) = ⟨v, z⟩) ∨ ∃ j, (x j).out = ⟨v, z⟩ := by
  rw [Marking.mem_specialPoints_iff, Sum.exists]
  simp only [Marking.point_withAuxiliary_inl, Marking.point_withAuxiliary_inr]

/-- The projection onto a component of the mark `inl k` of the tree with moved marks is that of
the mark `inl k` of `C`. -/
@[simp]
theorem pointToward_moveMarks_inl (v : C.V) (k : K) :
    (C.moveMarks x hx hn hm).pointToward v (.inl k) = C.pointToward v (.inl k) :=
  pointToward_withMarking_of_point_eq C (C.marking_point_moveMarks_inl x hx hn hm k) v

/-- The projection onto a component of the mark `inr j` of the tree with moved marks is the
projection of the point `x j`. -/
@[simp]
theorem pointToward_moveMarks_inr (v : C.V) (j : M) :
    (C.moveMarks x hx hn hm).pointToward v (.inr j) = C.pointTowardPoint v (x j) :=
  -- The point `x j` is taken for the gluing data of the tree with moved marks, which is that of
  -- `C` by `rfl`, so a rewrite with `mk_marking_point_moveMarks_inr` does not apply.
  (pointTowardPoint_mk_marking_point (C.moveMarks x hx hn hm) v (.inr j)).symm.trans
    ((congrArg (C.pointTowardPoint v) (C.mk_marking_point_moveMarks_inr x hx hn hm j)).symm.trans
      (pointTowardPoint_withMarking C _ v _).symm).symm

variable {C x hx hn hm} in
/-- **Moving marks within their components keeps stability.** If each point `x j` lifts to the
component of the mark `inr j` of `C`, the tree with moved marks is stable exactly when `C` is:
every component keeps its nodes and its number of marks, so the two trees have the same dual
graph. -/
theorem isStable_moveMarks_iff [Fintype K] [Fintype M]
    (hc : ∀ j, (x j).out.1 = (C.marking.point (.inr j)).1) :
    (C.moveMarks x hx hn hm).IsStable ↔ C.IsStable := by
  have hp : ∀ l, ((C.marking.withAuxiliary _ (Marking.out_mem_auxiliaryPositions hx hn hm)).point
      l).1 = (C.marking.point l).1
    | .inl k => by rw [Marking.point_withAuxiliary_inl]
    | .inr j => by rw [Marking.point_withAuxiliary_inr, hc]
  rw [isStable_def, isStable_def]
  have : dualGraph (fun _ ↦ 0) (C.moveMarks x hx hn hm).marking =
      dualGraph (fun _ ↦ 0) C.marking := by
    simp only [dualGraph, hp]
  rw [this]

variable {C x hx hn hm} {C' : TreeCurve (K ⊕ M)} {x' : M → GluedCurve C'.data}
  {hx' : Function.Injective x'} {hn' : ∀ j, x' j ∉ nodeSet C'.data}
  {hm' : ∀ j k, x' j ≠ Quotient.mk _ (C'.marking.point (.inl k))}

/-- **Isomorphisms carry moved marks to moved marks.** An isomorphism `e : C.Iso C'` that sends
each point `x j` of the glued curve of `C` to the point `x' j` of the glued curve of `C'` is an
isomorphism between the trees with the marks `inr j` moved to these points. -/
def Iso.moveMarks (e : C.Iso C') (he : ∀ j, e.toIso.gluedCurveHomeomorph (x j) = x' j) :
    (C.moveMarks x hx hn hm).Iso (C'.moveMarks x' hx' hn' hm') :=
  Iso.mk' e.toIso fun
    | .inl k => by
      rw [marking_point_moveMarks_inl, marking_point_moveMarks_inl, AuxiliaryIso.coe_toIso,
        Iso.apply_point]
    | .inr j => by
      refine (eq_of_mk_eq_of_notMem_flagPointSet (d := C'.data) ?_ ?_).symm
      · rw [marking_point_moveMarks_inr]
        exact out_notMem_flagPointSet (hn' j)
      · rw [mk_marking_point_moveMarks_inr, ← NodalGluing.Iso.gluedCurveHomeomorph_mk,
          mk_marking_point_moveMarks_inr, he]

/-- The isomorphism between the trees with moved marks acts as `e`. -/
@[simp]
theorem Iso.toIso_moveMarks (e : C.Iso C')
    (he : ∀ j, e.toIso.gluedCurveHomeomorph (x j) = x' j) :
    (e.moveMarks (hx := hx) (hn := hn) (hm := hm) (hx' := hx') (hn' := hn') (hm' := hm')
      he).toIso = e.toIso :=
  Iso.toIso_mk' ..

/-- **Marks moved to where they are.** If each point `x j` is the point of the glued curve at the
mark `inr j` of `C`, the identity of the normalization is an isomorphism from the tree with the
marks `inr j` moved to these points to `C`. -/
def Iso.moveMarksOfEq (hxm : ∀ j, x j = Quotient.mk _ (C.marking.point (.inr j))) :
    (C.moveMarks x hx hn hm).Iso C :=
  Iso.mk' (NodalGluing.Iso.refl _ _ C.data) fun
    | .inl k => by rw [NodalGluing.Iso.refl_apply, marking_point_moveMarks_inl]
    | .inr j => by
      rw [NodalGluing.Iso.refl_apply]
      refine eq_of_mk_eq_of_notMem_flagPointSet (d := C.data) ?_ ?_
      · rw [marking_point_moveMarks_inr]
        exact out_notMem_flagPointSet (hn j)
      · rw [mk_marking_point_moveMarks_inr, hxm]

/-- The isomorphism from the tree with the marks moved to where they are to `C` is the
identity. -/
@[simp]
theorem Iso.toIso_moveMarksOfEq (hxm : ∀ j, x j = Quotient.mk _ (C.marking.point (.inr j))) :
    (Iso.moveMarksOfEq (hx := hx) (hn := hn) (hm := hm) hxm).toIso =
      NodalGluing.Iso.refl _ _ C.data :=
  Iso.toIso_mk' ..

end MoveMarks

/-! ### Moving the marks `inr j` as special points -/

section MoveSpecialPoints

variable {K M : Type*} {C : TreeCurve (K ⊕ M)} {x : C.Flag × Bool ⊕ (K ⊕ M) → OnePoint ℂ}
  (hx : ∀ p q, (C.marking.specialPoint p).1 = (C.marking.specialPoint q).1 → x p = x q → p = q)
  (hf : ∀ e, x (.inl e) = (flagPoint C.data e).2)
  (hk : ∀ k, x (.inr (.inl k)) = (C.marking.point (.inl k)).2)

include hx hf

/-- The new positions of the marks `inr j`, on their components, are pairwise distinct points of
the glued curve of `C`, when the flag points stay. -/
theorem injective_mk_moveSpecialPoints_inr :
    Function.Injective fun j : M ↦
      (Quotient.mk _ ⟨(C.marking.point (.inr j)).1, x (.inr (.inr j))⟩ :
      GluedCurve C.data) := fun j j' h ↦ by
  have h' := eq_of_mk_eq_of_notMem_flagPointSet
    (notMem_flagPointSet_of_moveSpecialPoints hx hf (.inr j)) h
  refine Sum.inr_injective (Sum.inr_injective (hx _ _ ?_ (eq_of_heq (Sigma.ext_iff.1 h').2)))
  rw [Marking.specialPoint_inr, Marking.specialPoint_inr]
  exact (Sigma.ext_iff.1 h').1

/-- The new position of a mark `inr j`, on its component, is not a node of `C`, when the flag
points stay. -/
theorem mk_moveSpecialPoints_inr_notMem_nodeSet (j : M) :
    (Quotient.mk _ ⟨(C.marking.point (.inr j)).1, x (.inr (.inr j))⟩ : GluedCurve C.data) ∉
      nodeSet C.data := by
  rw [mk_mem_nodeSet_iff]
  exact notMem_flagPointSet_of_moveSpecialPoints hx hf (.inr j)

include hk in
/-- The new position of a mark `inr j`, on its component, is not at a mark `inl k` of `C`, when
the flag points and the marks `inl k` stay. -/
theorem mk_moveSpecialPoints_inr_ne_mk_inl (j : M) (k : K) :
    (Quotient.mk _ ⟨(C.marking.point (.inr j)).1, x (.inr (.inr j))⟩ : GluedCurve C.data) ≠
      Quotient.mk _ (C.marking.point (.inl k)) := fun h ↦ by
  have h' := eq_of_mk_eq_of_notMem_flagPointSet
    (notMem_flagPointSet_of_moveSpecialPoints hx hf (.inr j)) h
  refine Sum.inr_ne_inl (Sum.inr_injective (hx (.inr (.inr j)) (.inr (.inl k)) ?_ ?_))
  · rw [Marking.specialPoint_inr, Marking.specialPoint_inr]
    exact (Sigma.ext_iff.1 h').1
  · rw [hk]
    exact eq_of_heq (Sigma.ext_iff.1 h').2

include hk in
/-- **Moving the marks `inr j` as special points or as marks.** If the special points of `C` are
moved to new positions `x p` that leave the flag points and the marks `inl k` in place, the tree
with moved special points has the cross ratios of the tree in which the marks `inr j` are moved
(`TreeCurve.moveMarks`) to the points of the glued curve of `C` at the new positions `x (inr j)`
on their components. -/
theorem crossRatios_moveSpecialPoints_eq_moveMarks :
    (C.moveSpecialPoints x hx).crossRatios =
      (C.moveMarks (fun j ↦ Quotient.mk _ ⟨(C.marking.point (.inr j)).1, x (.inr (.inr j))⟩)
        (injective_mk_moveSpecialPoints_inr hx hf)
        (mk_moveSpecialPoints_inr_notMem_nodeSet hx hf)
        (mk_moveSpecialPoints_inr_ne_mk_inl hx hf hk)).crossRatios := by
  ext q
  refine crossRatios_eq_of_pointToward_eq (C := C.moveMarks _ _ _ _)
    (C' := C.moveSpecialPoints x hx) (fun v : C.V ↦ v) fun (v : C.V) m ↦ ?_
  rw [pointToward_moveSpecialPoints_of_flagPoint hx hf]
  generalize q m = l
  rcases l with k | j
  · rw [pointToward_moveMarks_inl, pointToward_def, hk]
  · rw [pointToward_moveMarks_inr, pointTowardPoint_mk]

end MoveSpecialPoints

/-! ### Moving marks to points of the fibre -/

section Remark

variable {K M : Type*} [Fintype K] [Fintype M] [DecidableEq K] [DecidableEq M]
  {h : 3 ≤ Fintype.card (K ⊕ M)}
  {C : TreeCurve (K ⊕ M)} (hC : C.IsStable) {b : Moduli (K ⊕ M)} (hb : C.toModuli hC = b)
  {y : M → curveSmoothLocus (K ⊕ M)}

/-- The points of the glued curve of a stable tree `C` that `fiberHomeomorph` sends to the points
`y j` of the fibre over the point of `C`. -/
def fiberPoints (hy : ∀ j, proj h (y j) = b) (j : M) : GluedCurve C.data :=
  (fiberHomeomorph hC).symm ⟨y j, by rw [mem_preimage, mem_singleton_iff, hb]; exact hy j⟩

/-- `fiberHomeomorph` sends the points `fiberPoints` to the points `y j`. -/
@[simp]
theorem coe_fiberHomeomorph_fiberPoints (hy : ∀ j, proj h (y j) = b) (j : M) :
    (fiberHomeomorph hC (fiberPoints hC hb hy j) : Moduli (Option (K ⊕ M))) = y j := by
  rw [fiberPoints, Homeomorph.apply_symm_apply]

/-- Distinct points of the fibre come from distinct points of the glued curve. -/
theorem fiberPoints_injective (hy : ∀ j, proj h (y j) = b) (hinj : Function.Injective y) :
    Function.Injective (fiberPoints hC hb hy) := fun i j hij ↦
  hinj (Subtype.ext (by
    rw [← coe_fiberHomeomorph_fiberPoints hC hb hy i, hij, coe_fiberHomeomorph_fiberPoints]))

/-- A point of the smooth locus comes from a point of the glued curve that is not a node. -/
theorem fiberPoints_notMem_nodeSet (hy : ∀ j, proj h (y j) = b) (j : M) :
    fiberPoints hC hb hy j ∉ nodeSet C.data := by
  rw [← coe_fiberHomeomorph_mem_nodeLocus_iff hC, coe_fiberHomeomorph_fiberPoints]
  exact (y j).property

/-- A point of the fibre off the section of the mark `inl k` comes from a point of the glued
curve other than that mark. -/
theorem fiberPoints_ne_mark (hy : ∀ j, proj h (y j) = b)
    (hm : ∀ j k, (y j : Moduli (Option (K ⊕ M))) ≠ markSection (.inl k) b) (j : M) (k : K) :
    fiberPoints hC hb hy j ≠ Quotient.mk _ (C.marking.point (.inl k)) := by
  rw [Ne, ← coe_fiberHomeomorph_eq_markSection_iff hC, coe_fiberHomeomorph_fiberPoints, hb]
  exact hm j k

/-- **The fibre points at the mark sections.** If `y j` is the value at `b` of the section of the
mark `inr j`, the point `fiberPoints` of `j` is the mark `inr j` of `C`. -/
theorem fiberPoints_eq_mark (hy : ∀ j, proj h (y j) = b) {j : M}
    (hyj : (y j : Moduli (Option (K ⊕ M))) = markSection (.inr j) b) :
    fiberPoints hC hb hy j = Quotient.mk _ (C.marking.point (.inr j)) := by
  rw [← coe_fiberHomeomorph_eq_markSection_iff hC, coe_fiberHomeomorph_fiberPoints, hb]
  exact hyj

/-- **The fibre points under an isomorphism.** For an isomorphism `e` between stable trees `C`
and `C'` that both represent `b`, the points `fiberPoints` of `C'` are the images under `e` of
those of `C`. -/
theorem gluedCurveHomeomorph_fiberPoints {C' : TreeCurve (K ⊕ M)} (hC' : C'.IsStable)
    (hb' : C'.toModuli hC' = b) (e : C.Iso C') (hy : ∀ j, proj h (y j) = b) (j : M) :
    e.toIso.gluedCurveHomeomorph (fiberPoints hC hb hy j) = fiberPoints hC' hb' hy j := by
  rw [fiberPoints, fiberPoints]
  exact gluedCurveHomeomorph_fiberHomeomorph_symm e hC hC' ..

/-- **The points of the fibre at points of the glued curve.** For a stable tree `C` and points
`x j` of its glued curve that are not nodes, the points `fiberHomeomorph hC (x j)` of the fibre of
`proj` over the point of `C`, as points of the smooth locus of the universal curve. The points
`fiberPoints` of this family are the `x j` (`fiberPoints_fiberSmoothPoints`). -/
def fiberSmoothPoints {x : M → GluedCurve C.data} (hn : ∀ j, x j ∉ nodeSet C.data) (j : M) :
    curveSmoothLocus (K ⊕ M) :=
  ⟨fiberHomeomorph hC (x j), by
    rw [mem_compl_iff, coe_fiberHomeomorph_mem_nodeLocus_iff]
    exact hn j⟩

@[simp]
theorem coe_fiberSmoothPoints {x : M → GluedCurve C.data} (hn : ∀ j, x j ∉ nodeSet C.data)
    (j : M) :
    (fiberSmoothPoints hC hn j : Moduli (Option (K ⊕ M))) = fiberHomeomorph hC (x j) :=
  (rfl)

/-- The points `fiberSmoothPoints` lie over the point of `C`. -/
theorem proj_fiberSmoothPoints {x : M → GluedCurve C.data} (hn : ∀ j, x j ∉ nodeSet C.data)
    (j : M) : proj h (fiberSmoothPoints hC hn j) = C.toModuli hC := by
  rw [coe_fiberSmoothPoints]
  exact proj_fiberHomeomorph hC (x j)

/-- **`fiberPoints` inverts `fiberSmoothPoints`.** The points of the glued curve that
`fiberHomeomorph` sends to the points `fiberSmoothPoints hC hn j` are the `x j`. -/
@[simp]
theorem fiberPoints_fiberSmoothPoints {x : M → GluedCurve C.data}
    (hn : ∀ j, x j ∉ nodeSet C.data) (hy : ∀ j, proj h (fiberSmoothPoints hC hn j) = b) :
    fiberPoints hC hb hy = x :=
  funext fun j ↦ (fiberHomeomorph hC).injective (Subtype.ext (by
    rw [coe_fiberHomeomorph_fiberPoints, coe_fiberSmoothPoints]))

end Remark

end TreeCurve

/-! ### Positions, `remarkBase` and `remarkMove` -/

section Remark

open TreeCurve

variable {K M : Type*} [Fintype K] [Fintype M]
  (h : 3 ≤ Fintype.card (K ⊕ M))

/-- **The positions of the moved marks.** The pairs `(b, y)` of a point `b` of `Moduli (K ⊕ M)`
and a family `y` of points of the smooth locus of the universal curve such that every `y j` lies
in the fibre of `proj` over `b`, the `y j` are pairwise distinct, and no `y j` is the point of the
fibre at a mark `inl k`. -/
def remarkPositions : Set (Moduli (K ⊕ M) × (M → curveSmoothLocus (K ⊕ M))) :=
  {p | (∀ j, proj h (p.2 j) = p.1) ∧ Function.Injective p.2 ∧
    ∀ j k, (p.2 j : Moduli (Option (K ⊕ M))) ≠ markSection (.inl k) p.1}

/-- Membership in the positions, unfolded. -/
theorem mem_remarkPositions_iff {p : Moduli (K ⊕ M) × (M → curveSmoothLocus (K ⊕ M))} :
    p ∈ remarkPositions h ↔ (∀ j, proj h (p.2 j) = p.1) ∧ Function.Injective p.2 ∧
      ∀ j k, (p.2 j : Moduli (Option (K ⊕ M))) ≠ markSection (.inl k) p.1 :=
  Iff.rfl

variable {h}

/-- At a position, every point `p.2 j` lies over `p.1`. -/
theorem proj_eq_of_mem_remarkPositions {p : Moduli (K ⊕ M) × (M → curveSmoothLocus (K ⊕ M))}
    (hp : p ∈ remarkPositions h) (j : M) : proj h (p.2 j) = p.1 :=
  hp.1 j

/-- At a position, the points `p.2 j` are pairwise distinct. -/
theorem injective_of_mem_remarkPositions
    {p : Moduli (K ⊕ M) × (M → curveSmoothLocus (K ⊕ M))} (hp : p ∈ remarkPositions h) :
    Function.Injective p.2 :=
  hp.2.1

/-- At a position, no point `p.2 j` is the point of the fibre at a mark `inl k`. -/
theorem ne_markSection_of_mem_remarkPositions
    {p : Moduli (K ⊕ M) × (M → curveSmoothLocus (K ⊕ M))} (hp : p ∈ remarkPositions h) (j : M)
    (k : K) : (p.2 j : Moduli (Option (K ⊕ M))) ≠ markSection (.inl k) p.1 :=
  hp.2.2 j k

variable (h) in
/-- **The marks to move of a point are a position.** For `b : Moduli (K ⊕ M)`, the values at `b`
of the sections of the marks `inr j`, as points of the smooth locus of the universal curve
(`markSectionSmoothLocus`), form a position over `b`. -/
theorem mem_remarkPositions_markSection (b : Moduli (K ⊕ M)) :
    (b, fun j ↦ markSectionSmoothLocus (.inr j) b) ∈ remarkPositions h := by
  refine ⟨fun j ↦ ?_, fun i j hij ↦ ?_, fun j k hjk ↦ ?_⟩
  · rw [coe_markSectionSmoothLocus, proj_markSection]
  · by_contra hne
    refine disjoint_left.1 (disjoint_range_markSection (Sum.inr_injective.ne hne)) ⟨b, rfl⟩
      ⟨b, ?_⟩
    simpa only [coe_markSectionSmoothLocus] using congrArg Subtype.val hij.symm
  · rw [coe_markSectionSmoothLocus] at hjk
    exact disjoint_left.1 (disjoint_range_markSection Sum.inr_ne_inl) ⟨b, rfl⟩ ⟨b, hjk.symm⟩

variable [DecidableEq K] [DecidableEq M]

/-- **The tree with the marks moved to a position.** For a position `p` and a stable tree `C`
that represents `p.1`, the tree `C` with each mark `inr j` moved to the point of its glued curve
that `fiberHomeomorph` sends to `p.2 j`. -/
abbrev TreeCurve.remarkTree {C : TreeCurve (K ⊕ M)} (hC : C.IsStable)
    {p : Moduli (K ⊕ M) × (M → curveSmoothLocus (K ⊕ M))} (hp : p ∈ remarkPositions h)
    (hb : C.toModuli hC = p.1) : TreeCurve (K ⊕ M) :=
  C.moveMarks (fiberPoints hC hb (proj_eq_of_mem_remarkPositions hp))
    (fiberPoints_injective hC hb _ (injective_of_mem_remarkPositions hp))
    (fiberPoints_notMem_nodeSet hC hb _)
    (fiberPoints_ne_mark hC hb _ (ne_markSection_of_mem_remarkPositions hp))

/-- **Trees with marks moved to a position are isomorphic.** For two stable trees that represent
`p.1`, the trees with the marks moved to `p` are isomorphic, by the isomorphism between the two
trees (`Iso.moveMarks`). -/
def TreeCurve.remarkTreeIso {C C' : TreeCurve (K ⊕ M)} (hC : C.IsStable) (hC' : C'.IsStable)
    {p : Moduli (K ⊕ M) × (M → curveSmoothLocus (K ⊕ M))} (hp : p ∈ remarkPositions h)
    (hb : C.toModuli hC = p.1) (hb' : C'.toModuli hC' = p.1) (e : C.Iso C') :
    (remarkTree hC hp hb).Iso (remarkTree hC' hp hb') :=
  e.moveMarks
    (gluedCurveHomeomorph_fiberPoints hC hb hC' hb' e (proj_eq_of_mem_remarkPositions hp))

/-- The isomorphism between trees with marks moved to a position acts as the isomorphism between
the trees. -/
@[simp]
theorem TreeCurve.toIso_remarkTreeIso {C C' : TreeCurve (K ⊕ M)} (hC : C.IsStable)
    (hC' : C'.IsStable) {p : Moduli (K ⊕ M) × (M → curveSmoothLocus (K ⊕ M))}
    (hp : p ∈ remarkPositions h) (hb : C.toModuli hC = p.1) (hb' : C'.toModuli hC' = p.1)
    (e : C.Iso C') : (remarkTreeIso hC hC' hp hb hb' e).toIso = e.toIso :=
  Iso.toIso_moveMarks ..

variable (h) in
open Classical in
/-- **The base point with moved marks.** At a position `p = (b, y)`, the point of
`Moduli (K ⊕ M)` of the stabilization of a stable tree that represents `b` with each mark `inr j`
moved to the point `y j` of its glued curve (`remarkBase_eq`). Off the positions it is `p.1`. -/
def remarkBase (p : Moduli (K ⊕ M) × (M → curveSmoothLocus (K ⊕ M))) : Moduli (K ⊕ M) :=
  if hp : p ∈ remarkPositions h then
    (remarkTree (isStable_reprTree p.1) hp (toModuli_reprTree p.1)).stabilize.toModuli
      (isStable_stabilize h _)
  else p.1

/-- **`remarkBase` on any representing tree.** At a position `p`, `remarkBase h p` is the point of
the stabilization of `C` with the marks moved to `p`, for every stable tree `C` that represents
`p.1`. -/
theorem remarkBase_eq {p : Moduli (K ⊕ M) × (M → curveSmoothLocus (K ⊕ M))}
    (hp : p ∈ remarkPositions h) {C : TreeCurve (K ⊕ M)} (hC : C.IsStable)
    (hb : C.toModuli hC = p.1) :
    remarkBase h p = (remarkTree hC hp hb).stabilize.toModuli (isStable_stabilize h _) := by
  rw [remarkBase, dite_eq_left_of_eq_true (eq_true hp)]
  obtain ⟨e⟩ := (nonempty_iso_iff_toModuli_eq (isStable_reprTree p.1) hC).2
    ((toModuli_reprTree p.1).trans hb.symm)
  ext q
  rw [coe_toModuli, coe_toModuli, crossRatios_stabilize, crossRatios_stabilize,
    crossRatios_eq_of_iso (remarkTreeIso _ hC hp _ hb e)]

/-- The coordinates of `remarkBase` at a position are the cross ratios of a representing stable
tree with the marks moved. -/
theorem coe_remarkBase {p : Moduli (K ⊕ M) × (M → curveSmoothLocus (K ⊕ M))}
    (hp : p ∈ remarkPositions h) {C : TreeCurve (K ⊕ M)} (hC : C.IsStable)
    (hb : C.toModuli hC = p.1) :
    (remarkBase h p : (Fin 4 ↪ K ⊕ M) → OnePoint ℂ) = (remarkTree hC hp hb).crossRatios := by
  rw [remarkBase_eq hp hC hb, coe_toModuli]
  exact funext (crossRatios_stabilize _)

/-- Off the positions, `remarkBase` is the first projection. -/
theorem remarkBase_of_notMem {p : Moduli (K ⊕ M) × (M → curveSmoothLocus (K ⊕ M))}
    (hp : p ∉ remarkPositions h) : remarkBase h p = p.1 := by
  rw [remarkBase, dite_eq_right_of_eq_false (eq_false hp)]

section FiberSmoothPoints

variable {C : TreeCurve (K ⊕ M)} (hC : C.IsStable) {x : M → GluedCurve C.data}
  (hx : Function.Injective x) (hn : ∀ j, x j ∉ nodeSet C.data)
  (hm : ∀ j k, x j ≠ Quotient.mk _ (C.marking.point (.inl k)))

include hx hm in
variable (h) in
/-- **Points of the glued curve give a position.** For a stable tree `C` and pairwise distinct
points `x j` of its glued curve, none of them a node or a mark `inl k`, the points
`fiberSmoothPoints hC hn` form a position over the point of `C`. -/
theorem mem_remarkPositions_fiberSmoothPoints :
    (C.toModuli hC, fiberSmoothPoints hC hn) ∈ remarkPositions h :=
  (mem_remarkPositions_iff h).2 ⟨proj_fiberSmoothPoints hC hn,
    fun i j hij ↦ hx ((fiberHomeomorph hC).injective (Subtype.ext (by
      rw [← coe_fiberSmoothPoints hC hn, ← coe_fiberSmoothPoints hC hn]
      exact congrArg Subtype.val hij))),
    fun j k hjk ↦ hm j k ((coe_fiberHomeomorph_eq_markSection_iff hC _ _).1 hjk)⟩

/-- **`remarkBase` at the points of the glued curve.** For a stable tree `C` and points `x j` as
in `TreeCurve.moveMarks`, the cross ratios of `remarkBase` at the position
`(C.toModuli hC, fiberSmoothPoints hC hn)` are those of `C.moveMarks x`. -/
theorem coe_remarkBase_fiberSmoothPoints :
    (remarkBase h (C.toModuli hC, fiberSmoothPoints hC hn) : (Fin 4 ↪ K ⊕ M) → OnePoint ℂ) =
      (C.moveMarks x hx hn hm).crossRatios := by
  rw [coe_remarkBase (mem_remarkPositions_fiberSmoothPoints h hC hx hn hm) hC rfl]
  -- The marks of both trees are at the same points, by `fiberPoints_fiberSmoothPoints`; the proofs
  -- that `moveMarks` takes differ, so the equality goes through a general `f`.
  have key : ∀ f : M → GluedCurve C.data, f = x → ∀ h₁ h₂ h₃,
      (C.moveMarks f h₁ h₂ h₃).crossRatios = (C.moveMarks x hx hn hm).crossRatios := by
    rintro f rfl _ _ _
    rfl
  exact key _ (fiberPoints_fiberSmoothPoints hC rfl hn _) _ _ _

end FiberSmoothPoints

variable (h) in
open Classical in
/-- **The fibre point with moved marks.** At a position `p = (b, y)` and a point `w` of the fibre
of `proj` over `b`, nodes allowed, the point of `Moduli (Option (K ⊕ M))` of the stabilization of
the tree of `remarkBase h p`, before stabilizing, with the extra mark `none` at the point of its
glued curve that `fiberHomeomorph` sends to `w` (`remarkMove_eq`). Elsewhere it is the
identity. -/
def remarkMove (p : Moduli (K ⊕ M) × (M → curveSmoothLocus (K ⊕ M)))
    (w : Moduli (Option (K ⊕ M))) : Moduli (Option (K ⊕ M)) :=
  if hp : p ∈ remarkPositions h ∧ proj h w = p.1 then
    ((remarkTree (isStable_reprTree p.1) hp.1 (toModuli_reprTree p.1)).addMark
      ((fiberHomeomorph (isStable_reprTree p.1)).symm
        ⟨w, hp.2.trans (toModuli_reprTree p.1).symm⟩)).stabilize.toModuli
      (isStable_stabilize (Fintype.le_card_option_of_le_card h) _)
  else w

/-- **`remarkMove` on any representing tree.** At a position `p` and a point `w` of the fibre over
`p.1`, `remarkMove h p w` is the point of the stabilization of the tree `C` with the marks moved to
`p` and the extra mark `none` at the point of the glued curve of `C` that `fiberHomeomorph` sends
to `w`, for every stable tree `C` that represents `p.1`. -/
theorem remarkMove_eq {p : Moduli (K ⊕ M) × (M → curveSmoothLocus (K ⊕ M))}
    (hp : p ∈ remarkPositions h) {C : TreeCurve (K ⊕ M)} (hC : C.IsStable)
    (hb : C.toModuli hC = p.1) {w : Moduli (Option (K ⊕ M))} (hw : proj h w = p.1) :
    remarkMove h p w = ((remarkTree hC hp hb).addMark
      ((fiberHomeomorph hC).symm ⟨w, hw.trans hb.symm⟩)).stabilize.toModuli
      (isStable_stabilize (Fintype.le_card_option_of_le_card h) _) := by
  rw [remarkMove, dite_eq_left_of_eq_true (eq_true ⟨hp, hw⟩)]
  obtain ⟨e⟩ := (nonempty_iso_iff_toModuli_eq (isStable_reprTree p.1) hC).2
    ((toModuli_reprTree p.1).trans hb.symm)
  ext q
  rw [coe_toModuli, coe_toModuli, crossRatios_stabilize, crossRatios_stabilize,
    ← gluedCurveHomeomorph_fiberHomeomorph_symm e (isStable_reprTree p.1) hC
      (hw.trans (toModuli_reprTree p.1).symm) (hw.trans hb.symm),
    ← toIso_remarkTreeIso _ hC hp _ hb e, crossRatios_addMark_gluedCurveHomeomorph]

/-- Off the positions, and off the fibre over the base point, `remarkMove` is the identity. -/
theorem remarkMove_of_not {p : Moduli (K ⊕ M) × (M → curveSmoothLocus (K ⊕ M))}
    {w : Moduli (Option (K ⊕ M))} (hpw : ¬ (p ∈ remarkPositions h ∧ proj h w = p.1)) :
    remarkMove h p w = w := by
  rw [remarkMove, dite_eq_right_of_eq_false (eq_false hpw)]

/-- **`remarkMove` maps fibres to fibres.** At a position `p` and a point `w` of the fibre over
`p.1`, the point `remarkMove h p w` lies in the fibre of `proj` over `remarkBase h p`: forgetting
the extra mark gives back the tree with the marks moved. -/
theorem proj_remarkMove {p : Moduli (K ⊕ M) × (M → curveSmoothLocus (K ⊕ M))}
    (hp : p ∈ remarkPositions h) {w : Moduli (Option (K ⊕ M))} (hw : proj h w = p.1) :
    proj h (remarkMove h p w) = remarkBase h p := by
  obtain ⟨C, hC, hb⟩ := exists_toModuli_eq p.1
  rw [remarkMove_eq hp hC hb hw, proj_toModuli_stabilize_addMark, remarkBase_eq hp hC hb]

/-- **`remarkBase` at the marks of the base point.** Moving the marks `inr j` of
`b : Moduli (K ⊕ M)` to the values at `b` of their own sections gives back `b`. -/
theorem remarkBase_markSection (b : Moduli (K ⊕ M)) :
    remarkBase h (b, fun j ↦ markSectionSmoothLocus (.inr j) b) = b := by
  obtain ⟨C, hC, hb⟩ := exists_toModuli_eq b
  have hp := mem_remarkPositions_markSection h b
  rw [remarkBase_eq hp hC hb]
  ext q
  rw [coe_toModuli, crossRatios_stabilize,
    crossRatios_eq_of_iso (Iso.moveMarksOfEq fun j ↦ fiberPoints_eq_mark hC hb _
      (coe_markSectionSmoothLocus _ b)),
    ← coe_toModuli C hC, hb]

/-- **`remarkMove` at the marks of the base point.** If the marks `inr j` of `b : Moduli (K ⊕ M)`
are moved to the values at `b` of their own sections, `remarkMove` is the identity. -/
theorem remarkMove_markSection (b : Moduli (K ⊕ M)) (w : Moduli (Option (K ⊕ M))) :
    remarkMove h (b, fun j ↦ markSectionSmoothLocus (.inr j) b) w = w := by
  by_cases hw : proj h w = b
  swap
  · exact remarkMove_of_not fun hpw ↦ hw hpw.2
  obtain ⟨C, hC, hb⟩ := exists_toModuli_eq b
  have hp := mem_remarkPositions_markSection h b
  rw [remarkMove_eq hp hC hb hw]
  ext q
  rw [coe_toModuli, crossRatios_stabilize,
    ← crossRatios_addMark_gluedCurveHomeomorph (Iso.moveMarksOfEq fun j ↦
      fiberPoints_eq_mark hC hb _ (coe_markSectionSmoothLocus _ b)),
    Iso.toIso_moveMarksOfEq, NodalGluing.Iso.gluedCurveHomeomorph_refl, Homeomorph.refl_apply,
    id_eq, ← coe_toModuli _ (hC.addMark _), ← coe_toFiber hC, ← fiberHomeomorph_apply,
    Homeomorph.apply_symm_apply]

end Remark

/-! ### `remarkMove` where the tree with moved marks is stable -/

section StableRemark

open TreeCurve

variable {K M : Type*} [Fintype K] [Fintype M] [DecidableEq K] [DecidableEq M]
  {h : 3 ≤ Fintype.card (K ⊕ M)} {p : Moduli (K ⊕ M) × (M → curveSmoothLocus (K ⊕ M))}
  (hp : p ∈ remarkPositions h) {C : TreeCurve (K ⊕ M)} (hC : C.IsStable)
  (hb : C.toModuli hC = p.1) (hC' : (remarkTree hC hp hb).IsStable)

/-- Where the tree with the marks moved to a position is stable, its point is `remarkBase`. -/
theorem toModuli_remarkTree : (remarkTree hC hp hb).toModuli hC' = remarkBase h p :=
  Subtype.ext ((coe_toModuli _ hC').trans (coe_remarkBase hp hC hb).symm)

/-- **`remarkMove` through the fibre homeomorphisms.** Where the tree `C'` with the marks moved to
a position `p` is stable, `remarkMove h p` sends a point `w` of the fibre over `p.1` to the image
under `fiberHomeomorph` of `C'` of the point of the glued curve of `C` that `fiberHomeomorph` of
`C` sends to `w`; the two trees have the same glued curve. -/
theorem remarkMove_eq_fiberHomeomorph {w : Moduli (Option (K ⊕ M))} (hw : proj h w = p.1) :
    remarkMove h p w = fiberHomeomorph hC' ((fiberHomeomorph hC).symm ⟨w, hw.trans hb.symm⟩) := by
  rw [remarkMove_eq hp hC hb hw, fiberHomeomorph_apply, coe_toFiber]
  ext q
  rw [coe_toModuli, coe_toModuli, crossRatios_stabilize]

/-- **`remarkMove` as a homeomorphism of fibres.** Where the tree with the marks moved to a
position `p` is stable, `remarkMove h p` restricts to a homeomorphism from the fibre of `proj`
over `p.1` onto the fibre over `remarkBase h p` (`coe_remarkFiberHomeomorph_apply`). -/
def remarkFiberHomeomorph : proj h ⁻¹' {p.1} ≃ₜ proj h ⁻¹' {remarkBase h p} :=
  ((Homeomorph.setCongr (by rw [hb])).trans (fiberHomeomorph hC).symm).trans
    ((fiberHomeomorph hC').trans (Homeomorph.setCongr (by rw [toModuli_remarkTree])))

/-- The homeomorphism of fibres acts as `remarkMove`. -/
@[simp]
theorem coe_remarkFiberHomeomorph_apply (w : proj h ⁻¹' {p.1}) :
    (remarkFiberHomeomorph hp hC hb hC' w : Moduli (Option (K ⊕ M))) = remarkMove h p w :=
  (remarkMove_eq_fiberHomeomorph hp hC hb hC' w.property).symm

include hp hC hb hC' in
/-- **`remarkMove` keeps the node locus.** Where the tree with the marks moved to a position `p`
is stable, a point `w` of the fibre over `p.1` and its image under `remarkMove h p` are both in
`nodeLocus` or both off it. -/
theorem remarkMove_mem_nodeLocus_iff {w : Moduli (Option (K ⊕ M))} (hw : proj h w = p.1) :
    remarkMove h p w ∈ nodeLocus (K ⊕ M) ↔ w ∈ nodeLocus (K ⊕ M) := by
  rw [remarkMove_eq_fiberHomeomorph hp hC hb hC' hw, coe_fiberHomeomorph_mem_nodeLocus_iff]
  -- The tree with moved marks has the gluing data of `C` (`data_moveMarks`, by `rfl`); a rewrite
  -- with that lemma fails, since the point of the glued curve depends on the data.
  exact fiberHomeomorph_symm_mem_nodeSet_iff hC _

end StableRemark

/-! ### An open set of pairs on whose positions no stabilization is needed -/

section RemarkChartSet

open TreeCurve

variable {K M : Type*} [Fintype K] [Fintype M]

variable (h : 3 ≤ Fintype.card (K ⊕ M)) in
/-- **Pairs that keep each moved mark in the chart of its mark.** For a triple of labels
`t j` for each `j`, the pairs `(b, y)` such that, for every `j`, both the value at `b` of the
section of the mark `inr j` and the point `y j` lie in the source of the product chart
`fibreCoordChart h (t j)`. It is open (`isOpen_remarkChartSet`), it contains the marks of a base
point for suitable triples (`exists_mem_remarkChartSet_markSection`), and at the positions in it
(the members of `remarkPositions h` that it contains) the tree with moved marks is stable
(`isStable_remarkTree_of_mem_remarkChartSet`). It is not contained in `remarkPositions h`. -/
def remarkChartSet (t : M → Fin 3 ↪ K ⊕ M) :
    Set (Moduli (K ⊕ M) × (M → curveSmoothLocus (K ⊕ M))) :=
  {p | ∀ j, markSection (.inr j) p.1 ∈ (fibreCoordChart h (t j)).source ∧
    (p.2 j : Moduli (Option (K ⊕ M))) ∈ (fibreCoordChart h (t j)).source}

variable {h : 3 ≤ Fintype.card (K ⊕ M)}

/-- Membership in `remarkChartSet`, unfolded. -/
theorem mem_remarkChartSet_iff {t : M → Fin 3 ↪ K ⊕ M}
    {p : Moduli (K ⊕ M) × (M → curveSmoothLocus (K ⊕ M))} :
    p ∈ remarkChartSet h t ↔ ∀ j, markSection (.inr j) p.1 ∈ (fibreCoordChart h (t j)).source ∧
      (p.2 j : Moduli (Option (K ⊕ M))) ∈ (fibreCoordChart h (t j)).source :=
  Iff.rfl

/-- `remarkChartSet` is open: the sources of the product charts are open, and the sections of the
marks are continuous. -/
theorem isOpen_remarkChartSet (t : M → Fin 3 ↪ K ⊕ M) : IsOpen (remarkChartSet h t) := by
  simp only [remarkChartSet, ofPred_forall, ofPred_and]
  exact isOpen_iInter_of_finite fun j ↦
    ((fibreCoordChart h (t j)).open_source.preimage
      ((continuous_markSection _).comp continuous_fst)).inter
    ((fibreCoordChart h (t j)).open_source.preimage
      (continuous_subtypeVal.comp ((continuous_apply j).comp continuous_snd)))

variable (h) in
/-- **The marks of a base point lie in `remarkChartSet`.** For `b : Moduli (K ⊕ M)` there are
triples `t` such that `remarkChartSet h t` contains `b` with the values at `b` of the sections of
the marks `inr j` (the position of `mem_remarkPositions_markSection`). -/
theorem exists_mem_remarkChartSet_markSection (b : Moduli (K ⊕ M)) :
    ∃ t : M → Fin 3 ↪ K ⊕ M,
      (b, fun j ↦ markSectionSmoothLocus (.inr j) b) ∈ remarkChartSet h t := by
  choose t ht using fun j : M ↦ exists_mem_fibreCoordChart_source h
    (markSection_notMem_nodeLocus (.inr j) b)
  exact ⟨t, fun j ↦ ⟨ht j, by rw [coe_markSectionSmoothLocus]; exact ht j⟩⟩

variable [DecidableEq K] [DecidableEq M]

/-- **No stabilization on `remarkChartSet`.** At a position `p` in `remarkChartSet h t`, for every
stable tree `C` that represents `p.1`, the tree with the marks moved to `p` is stable. So
`remarkMove_eq_fiberHomeomorph`, `remarkFiberHomeomorph` and `remarkMove_mem_nodeLocus_iff` apply
at `p`. -/
theorem isStable_remarkTree_of_mem_remarkChartSet {t : M → Fin 3 ↪ K ⊕ M}
    {p : Moduli (K ⊕ M) × (M → curveSmoothLocus (K ⊕ M))} (hp : p ∈ remarkPositions h)
    (ht : p ∈ remarkChartSet h t) {C : TreeCurve (K ⊕ M)} (hC : C.IsStable)
    (hb : C.toModuli hC = p.1) : (remarkTree hC hp hb).IsStable := by
  refine (isStable_moveMarks_iff fun j ↦ ?_).2 hC
  -- The lift of `p.2 j` and the mark `inr j` both lie on the component of `C` where the marks of
  -- `t j` project to distinct points, which is unique.
  have hx := fiberPoints_notMem_nodeSet hC hb (proj_eq_of_mem_remarkPositions hp) j
  refine eq_of_injective_pointToward
    (injective_pointToward_of_mem_fibreCoordChart_source h (t j) hC
      (out_notMem_flagPointSet hx) ?_)
    (injective_pointToward_of_mem_fibreCoordChart_source h (t j) hC
      (C.marking.point_notMem_flagPointSet _) ?_)
  · rw [Quotient.out_eq, ← coe_toFiber hC, ← fiberHomeomorph_apply,
      coe_fiberHomeomorph_fiberPoints]
    exact (ht j).2
  · rw [← coe_toFiber hC, ← fiberHomeomorph_apply, fiberHomeomorph_mark, hb]
    exact (ht j).1

end RemarkChartSet

/-! ### The cross ratios of `remarkBase` in normalized coordinates -/

section RemarkCoords

open TreeCurve OnePoint
open scoped MatrixGroups

variable {K M : Type*} [Fintype K] [Fintype M]

/-- **Normalized coordinates of the marks at a pair.** For three distinct labels `s` and a pair
`p = (b, y)`, the coordinate of a mark `inl k` is its normalized coordinate
`normalizedCoords b s (inl k)` in `b`, and the coordinate of a mark `inr j` is the fibre coordinate
of `y j` for `s`: the normalized coordinate of the extra mark `none` of `y j` with respect to the
marks `some (s 0)`, `some (s 1)`, `some (s 2)`. At a position, the cross ratios of `remarkBase`
are the cross ratios of these coordinates (`coe_remarkBase_apply_eq_crossRatio_remarkCoords`). -/
def remarkCoords (s : Fin 3 ↪ K ⊕ M) (p : Moduli (K ⊕ M) × (M → curveSmoothLocus (K ⊕ M))) :
    K ⊕ M → OnePoint ℂ :=
  Sum.elim (fun k ↦ normalizedCoords (p.1 : (Fin 4 ↪ K ⊕ M) → OnePoint ℂ) s (.inl k))
    fun j ↦ normalizedCoords ((p.2 j : Moduli (Option (K ⊕ M))) : (Fin 4 ↪ Option (K ⊕ M)) →
      OnePoint ℂ) (s.trans .some) none

/-- The coordinate of a mark `inl k` is its normalized coordinate in the base point. -/
@[simp]
theorem remarkCoords_inl (s : Fin 3 ↪ K ⊕ M)
    (p : Moduli (K ⊕ M) × (M → curveSmoothLocus (K ⊕ M))) (k : K) :
    remarkCoords s p (.inl k) =
      normalizedCoords (p.1 : (Fin 4 ↪ K ⊕ M) → OnePoint ℂ) s (.inl k) :=
  (rfl)

/-- The coordinate of a mark `inr j` is the fibre coordinate of the point `p.2 j`. -/
@[simp]
theorem remarkCoords_inr (s : Fin 3 ↪ K ⊕ M)
    (p : Moduli (K ⊕ M) × (M → curveSmoothLocus (K ⊕ M))) (j : M) :
    remarkCoords s p (.inr j) =
      normalizedCoords ((p.2 j : Moduli (Option (K ⊕ M))) : (Fin 4 ↪ Option (K ⊕ M)) →
        OnePoint ℂ) (s.trans .some) none :=
  (rfl)

/-- **Normalized coordinates of the marks at a pair and a point of the fibre.** For three distinct
labels `s`, a pair `p` and a point `w` of `Moduli (Option (K ⊕ M))`, the coordinate of a mark
`some l` is `remarkCoords s p l`, and the coordinate of the extra mark `none` is the fibre
coordinate of `w` for `s`, the normalized coordinate of its mark `none` with respect to the marks
`some (s 0)`, `some (s 1)`, `some (s 2)`. At a position and a point `w` over its base point, the
cross ratios of `remarkMove` are the cross ratios of these coordinates
(`coe_remarkMove_apply_eq_crossRatio_remarkMoveCoords`). -/
def remarkMoveCoords (s : Fin 3 ↪ K ⊕ M) (p : Moduli (K ⊕ M) × (M → curveSmoothLocus (K ⊕ M)))
    (w : Moduli (Option (K ⊕ M))) : Option (K ⊕ M) → OnePoint ℂ :=
  fun l ↦ l.elim (normalizedCoords (w : (Fin 4 ↪ Option (K ⊕ M)) → OnePoint ℂ) (s.trans .some)
    none) (remarkCoords s p)

/-- The coordinate of the extra mark is the fibre coordinate of the point. -/
@[simp]
theorem remarkMoveCoords_none (s : Fin 3 ↪ K ⊕ M)
    (p : Moduli (K ⊕ M) × (M → curveSmoothLocus (K ⊕ M))) (w : Moduli (Option (K ⊕ M))) :
    remarkMoveCoords s p w none =
      normalizedCoords (w : (Fin 4 ↪ Option (K ⊕ M)) → OnePoint ℂ) (s.trans .some) none :=
  (rfl)

/-- The coordinate of a mark `some l` is `remarkCoords s p l`. -/
@[simp]
theorem remarkMoveCoords_some (s : Fin 3 ↪ K ⊕ M)
    (p : Moduli (K ⊕ M) × (M → curveSmoothLocus (K ⊕ M))) (w : Moduli (Option (K ⊕ M)))
    (l : K ⊕ M) : remarkMoveCoords s p w (Option.some l) = remarkCoords s p l :=
  (rfl)

variable [DecidableEq K] [DecidableEq M] {h : 3 ≤ Fintype.card (K ⊕ M)}
  {p : Moduli (K ⊕ M) × (M → curveSmoothLocus (K ⊕ M))}

/-- **The coordinates of the marks as cross ratios on a component.** Let `C` be a stable tree that
represents `p.1`, and `v` a component onto which the marks of `s` in `C` project to pairwise
distinct points. The coordinate `remarkCoords s p l` is the cross ratio of these three projections
with the projection onto `v` of the mark `l` of the tree with the marks moved to `p`. -/
theorem remarkCoords_eq_crossRatio_pointToward (hp : p ∈ remarkPositions h)
    {C : TreeCurve (K ⊕ M)} (hC : C.IsStable) (hb : C.toModuli hC = p.1) {s : Fin 3 ↪ K ⊕ M}
    {v : C.V} (hv : Function.Injective fun k ↦ C.pointToward v (s k)) (l : K ⊕ M) :
    remarkCoords s p l = crossRatio (C.pointToward v (s 0)) (C.pointToward v (s 1))
      (C.pointToward v (s 2)) ((remarkTree hC hp hb).pointToward v l) := by
  rcases l with k | j
  · rw [remarkCoords_inl, ← hb, coe_toModuli, normalizedCoords_crossRatios_eq_crossRatio hv,
      pointToward_moveMarks_inl]
  · rw [remarkCoords_inr, ← coe_fiberHomeomorph_fiberPoints hC hb
        (proj_eq_of_mem_remarkPositions hp) j, normalizedCoords_fiberHomeomorph_none hC hv,
      pointToward_moveMarks_inr]

/-- **The coordinates of the marks through a component.** Let `C` be a stable tree that represents
`p.1`, and `v` a component onto which the marks of `s` in `C` project to pairwise distinct points.
There is a Möbius map that sends the projection onto `v` of every mark of the tree with the marks
moved to `p` to its coordinate `remarkCoords s p`. -/
theorem exists_pgl_smul_pointToward_remarkTree (hp : p ∈ remarkPositions h)
    {C : TreeCurve (K ⊕ M)} (hC : C.IsStable) (hb : C.toModuli hC = p.1) {s : Fin 3 ↪ K ⊕ M}
    {v : C.V} (hv : Function.Injective fun k ↦ C.pointToward v (s k)) :
    ∃ g : PGL(2, ℂ), ∀ l, remarkCoords s p l = g • (remarkTree hC hp hb).pointToward v l := by
  obtain ⟨h01, h02, h12⟩ := Fin.injective_three_iff.1 hv
  obtain ⟨g, h0, h1, h2⟩ := exists_pgl_smul_eq_zero_one_infty h01 h02 h12
  exact ⟨g, fun l ↦ by
    rw [remarkCoords_eq_crossRatio_pointToward hp hC hb hv, crossRatio_eq_smul _ h0 h1 h2]⟩

/-- **The cross ratios of `remarkBase` in normalized coordinates.** At a position `p`, for a
quadruple `q` and three labels `s` such that the coordinates `remarkCoords s p` of `q 0`, `q 1`,
`q 2` are pairwise distinct, the cross ratio of `remarkBase h p` at `q` is the cross ratio of the
coordinates of `q 0`, `q 1`, `q 2`, `q 3`. Such an `s` exists for every `q`
(`exists_remarkCoords_pairwise_ne`). -/
theorem coe_remarkBase_apply_eq_crossRatio_remarkCoords (hp : p ∈ remarkPositions h)
    (q : Fin 4 ↪ K ⊕ M) {s : Fin 3 ↪ K ⊕ M}
    (h01 : remarkCoords s p (q 0) ≠ remarkCoords s p (q 1))
    (h02 : remarkCoords s p (q 0) ≠ remarkCoords s p (q 2))
    (h12 : remarkCoords s p (q 1) ≠ remarkCoords s p (q 2)) :
    (remarkBase h p : (Fin 4 ↪ K ⊕ M) → OnePoint ℂ) q =
      crossRatio (remarkCoords s p (q 0)) (remarkCoords s p (q 1)) (remarkCoords s p (q 2))
        (remarkCoords s p (q 3)) := by
  obtain ⟨C, hC, hb⟩ := exists_toModuli_eq p.1
  obtain ⟨v, hv⟩ := C.exists_injective_pointToward s
  obtain ⟨g, hg⟩ := exists_pgl_smul_pointToward_remarkTree hp hC hb hv
  simp only [hg, ne_eq, smul_left_cancel_iff] at h01 h02 h12 ⊢
  rw [crossRatio_smul, coe_remarkBase hp hC hb, crossRatios_eq_crossRatio h01 h02 h12]

omit [DecidableEq K] [DecidableEq M] in
/-- **Three labels in which a triple has distinct coordinates.** At a position `p`, for every
triple of labels `t` there are three labels `s` such that the coordinates `remarkCoords s p` of
`t 0`, `t 1`, `t 2` are pairwise distinct. -/
theorem exists_injective_remarkCoords (hp : p ∈ remarkPositions h) (t : Fin 3 ↪ K ⊕ M) :
    ∃ s : Fin 3 ↪ K ⊕ M, Function.Injective fun k ↦ remarkCoords s p (t k) := by
  classical
  obtain ⟨C, hC, hb⟩ := exists_toModuli_eq p.1
  -- A component on which the marks of `t` lie apart in the tree with moved marks, and three
  -- labels whose marks in `C` lie apart on it.
  obtain ⟨v, hv⟩ := (remarkTree hC hp hb).exists_injective_pointToward t
  obtain ⟨s, hs⟩ := exists_embedding_injective_pointToward hC v
  obtain ⟨g, hg⟩ := exists_pgl_smul_pointToward_remarkTree hp hC hb hs
  exact ⟨s, fun i j hij ↦ hv (by simpa only [hg, smul_left_cancel_iff] using hij)⟩

omit [DecidableEq K] [DecidableEq M] in
/-- **Three labels in which a quadruple has distinct coordinates.** At a position `p`, for every
quadruple `q` there are three labels `s` such that the coordinates `remarkCoords s p` of `q 0`,
`q 1`, `q 2` are pairwise distinct, so that `coe_remarkBase_apply_eq_crossRatio_remarkCoords`
applies. -/
theorem exists_remarkCoords_pairwise_ne (hp : p ∈ remarkPositions h) (q : Fin 4 ↪ K ⊕ M) :
    ∃ s : Fin 3 ↪ K ⊕ M, remarkCoords s p (q 0) ≠ remarkCoords s p (q 1) ∧
      remarkCoords s p (q 0) ≠ remarkCoords s p (q 2) ∧
      remarkCoords s p (q 1) ≠ remarkCoords s p (q 2) := by
  obtain ⟨s, hs⟩ := exists_injective_remarkCoords hp (Fin.castSuccEmb.trans q)
  exact ⟨s, by simpa using Fin.injective_three_iff.1 hs⟩

/-- **The coordinates of the marks and of a point through a component.** Let `C` be a stable tree
that represents `p.1`, `v` a component onto which the marks of `s` in `C` project to pairwise
distinct points, and `w` a point of the fibre over `p.1`, nodes allowed. There is a Möbius map that
sends the projection onto `v` of every mark of the tree with the marks moved to `p` to its
coordinate `remarkMoveCoords s p w`, and the projection onto `v` of the point of the glued curve
that `fiberHomeomorph` sends to `w` to the coordinate of the extra mark `none`. -/
theorem exists_pgl_smul_remarkMoveCoords (hp : p ∈ remarkPositions h) {C : TreeCurve (K ⊕ M)}
    (hC : C.IsStable) (hb : C.toModuli hC = p.1) {s : Fin 3 ↪ K ⊕ M} {v : C.V}
    (hv : Function.Injective fun k ↦ C.pointToward v (s k)) {w : Moduli (Option (K ⊕ M))}
    (hw : proj h w = p.1) :
    ∃ g : PGL(2, ℂ), ∀ l, remarkMoveCoords s p w l =
      g • l.elim ((remarkTree hC hp hb).pointTowardPoint v
        ((fiberHomeomorph hC).symm ⟨w, hw.trans hb.symm⟩))
        ((remarkTree hC hp hb).pointToward v) := by
  obtain ⟨g0, g1, g2⟩ := Fin.injective_three_iff.1 hv
  obtain ⟨g, h0, h1, h2⟩ := exists_pgl_smul_eq_zero_one_infty g0 g1 g2
  obtain ⟨z, hz⟩ : ∃ z, (fiberHomeomorph hC).symm ⟨w, hw.trans hb.symm⟩ = z := ⟨_, rfl⟩
  refine ⟨g, fun l ↦ ?_⟩
  rw [hz]
  rcases l with _ | l
  · have hwz : w = (fiberHomeomorph hC z : Moduli (Option (K ⊕ M))) := by
      rw [← hz, Homeomorph.apply_symm_apply]
    rw [Option.elim_none, ← crossRatio_eq_smul _ h0 h1 h2, remarkMoveCoords_none, hwz,
      normalizedCoords_fiberHomeomorph_none hC hv]
    exact congrArg _ (pointTowardPoint_withMarking C _ v z).symm
  · rw [Option.elim_some, ← crossRatio_eq_smul _ h0 h1 h2, remarkMoveCoords_some,
      remarkCoords_eq_crossRatio_pointToward hp hC hb hv]

/-- **The cross ratios of `remarkMove` as extended cross ratios.** At a position `p` and a point
`w` of the fibre over `p.1`, nodes allowed, for a quadruple `q` of `Option (K ⊕ M)` and three
labels `s` such that the coordinates `remarkMoveCoords s p w` of the labels of `q` are injective
away from one position `k`, the cross ratio of `remarkMove h p w` at `q` is the extended cross ratio
`OnePoint.crossRatioExtend` of these four coordinates. Such `s` and `k` exist for every `q`
(`exists_injOn_remarkMoveCoords`). -/
theorem coe_remarkMove_apply_eq_crossRatioExtend (hp : p ∈ remarkPositions h)
    {w : Moduli (Option (K ⊕ M))} (hw : proj h w = p.1) (q : Fin 4 ↪ Option (K ⊕ M))
    {s : Fin 3 ↪ K ⊕ M} {k : Fin 4}
    (hinj : InjOn (fun m ↦ remarkMoveCoords s p w (q m)) {k}ᶜ) :
    (remarkMove h p w : (Fin 4 ↪ Option (K ⊕ M)) → OnePoint ℂ) q =
      OnePoint.crossRatioExtend fun m ↦ remarkMoveCoords s p w (q m) := by
  obtain ⟨C, hC, hb⟩ := exists_toModuli_eq p.1
  obtain ⟨v, hv⟩ := C.exists_injective_pointToward s
  obtain ⟨g, hg⟩ := exists_pgl_smul_remarkMoveCoords hp hC hb hv hw
  simp only [hg] at hinj ⊢
  rw [OnePoint.crossRatioExtend_smul, remarkMove_eq hp hC hb hw, coe_toModuli,
    crossRatios_stabilize,
    crossRatios_addMark (remarkTree hC hp hb) _ (v := v) fun a ha b hb' hab ↦
      hinj ha hb' (congrArg (g • ·) hab)]

/-- **The cross ratios of `remarkMove` in normalized coordinates.** At a position `p` and a point
`w` of the fibre over `p.1`, nodes allowed, for a quadruple `q` of `Option (K ⊕ M)` and three
labels `s` such that the coordinates `remarkMoveCoords s p w` of `q 0`, `q 1`, `q 2` are pairwise
distinct, the cross ratio of `remarkMove h p w` at `q` is the cross ratio of the coordinates of
`q 0`, `q 1`, `q 2`, `q 3`. -/
theorem coe_remarkMove_apply_eq_crossRatio_remarkMoveCoords (hp : p ∈ remarkPositions h)
    {w : Moduli (Option (K ⊕ M))} (hw : proj h w = p.1) (q : Fin 4 ↪ Option (K ⊕ M))
    {s : Fin 3 ↪ K ⊕ M}
    (h01 : remarkMoveCoords s p w (q 0) ≠ remarkMoveCoords s p w (q 1))
    (h02 : remarkMoveCoords s p w (q 0) ≠ remarkMoveCoords s p w (q 2))
    (h12 : remarkMoveCoords s p w (q 1) ≠ remarkMoveCoords s p w (q 2)) :
    (remarkMove h p w : (Fin 4 ↪ Option (K ⊕ M)) → OnePoint ℂ) q =
      crossRatio (remarkMoveCoords s p w (q 0)) (remarkMoveCoords s p w (q 1))
        (remarkMoveCoords s p w (q 2)) (remarkMoveCoords s p w (q 3)) := by
  rw [coe_remarkMove_apply_eq_crossRatioExtend hp hw q
      (Fin.injOn_compl_singleton_three_iff.2 ⟨h01, h02, h12⟩),
    OnePoint.crossRatioExtend_of_pairwise_ne h01 h02 h12]

omit [DecidableEq K] [DecidableEq M] in
/-- **Three labels in which a quadruple has coordinates injective away from one position.** At a
position `p` and a point `w` of the fibre over `p.1`, nodes allowed, for every quadruple `q` of
`Option (K ⊕ M)` there are three labels `s` and a position `k` such that the coordinates
`remarkMoveCoords s p w` of the labels of `q` are injective away from `k`, so that
`coe_remarkMove_apply_eq_crossRatioExtend` applies. The first three coordinates need not be
distinct for any `s`, since the point `w` may be a node or a mark, where the coordinate of `none`
meets that of another label. -/
theorem exists_injOn_remarkMoveCoords (hp : p ∈ remarkPositions h) {w : Moduli (Option (K ⊕ M))}
    (hw : proj h w = p.1) (q : Fin 4 ↪ Option (K ⊕ M)) :
    ∃ (s : Fin 3 ↪ K ⊕ M) (k : Fin 4), InjOn (fun m ↦ remarkMoveCoords s p w (q m)) {k}ᶜ := by
  classical
  by_cases hq : ∃ k, q k = none
  · obtain ⟨k, hk⟩ := hq
    obtain ⟨C, hC, hb⟩ := exists_toModuli_eq p.1
    -- A component on which the three other marks of the tree with moved marks lie apart, and
    -- three labels whose marks in `C` lie apart on it.
    obtain ⟨v, hv⟩ := (remarkTree hC hp hb).exists_injOn_compl_pointTowardPoint hk
    obtain ⟨s, hs⟩ := exists_embedding_injective_pointToward hC v
    obtain ⟨g, hg⟩ := exists_pgl_smul_remarkMoveCoords hp hC hb hs hw
    exact ⟨s, k, fun a ha b hb' hab ↦ hv _ ha hb'
      (smul_left_cancel g ((hg (q a)).symm.trans (hab.trans (hg (q b)))))⟩
  · push Not at hq
    obtain ⟨q', rfl⟩ := q.exists_eq_trans_some_of_ne_none hq
    obtain ⟨s, h01, h02, h12⟩ := exists_remarkCoords_pairwise_ne hp q'
    refine ⟨s, 3, Fin.injOn_compl_singleton_three_iff.2 ?_⟩
    simpa only [Function.Embedding.trans_apply, Function.Embedding.some_apply,
      remarkMoveCoords_some] using And.intro h01 (And.intro h02 h12)

end RemarkCoords

/-! ### Smoothness of `remarkBase` -/

section SmoothRemark

open TreeCurve Filter Topology
open scoped Manifold ContDiff Moduli

variable {K M : Type*} [Fintype K] [Fintype M] [Fact (3 ≤ Fintype.card (K ⊕ M))]

/-- **The coordinates `remarkCoords` are smooth.** For three labels `s` and a label `l`, the
coordinate `remarkCoords s p l` is a smooth function of the pair `p`, with values in `OnePoint ℂ`
modelled on `𝓘(ℝ, ℂ)`: for a mark `inl k` it is a normalized coordinate of the base point
(`Moduli.contMDiff_normalizedCoords`), and for a mark `inr j` a normalized coordinate of the point
`p.2 j` of the smooth locus, whose inclusion into `Moduli (Option (K ⊕ M))` is smooth
(`contMDiff_subtypeVal_curveSmoothLocus`). -/
theorem contMDiff_remarkCoords (s : Fin 3 ↪ K ⊕ M) (l : K ⊕ M) :
    ContMDiff (𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * Fintype.card (K ⊕ M) - 6))).prod
        (ModelWithCorners.pi fun _ : M ↦
          𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * Fintype.card (K ⊕ M) - 6))).prod 𝓘(ℝ, ℂ)))
      𝓘(ℝ, ℂ) ∞ fun p ↦ remarkCoords s p l := by
  rcases l with k | j
  · exact (Moduli.contMDiff_normalizedCoords s (.inl k)).comp contMDiff_fst
  · exact (Moduli.contMDiff_normalizedCoords (s.trans .some) none).comp
      ((contMDiff_subtypeVal_curveSmoothLocus (K ⊕ M)).comp
        ((contMDiff_apply (i := j)).comp contMDiff_snd))

/-- **The coordinates `remarkMoveCoords` are smooth.** For three labels `s` and a label `l` of
`Option (K ⊕ M)`, the coordinate `remarkMoveCoords s p x l` is a smooth function of the pair `p`
and the point `x` of the smooth locus of the universal curve: for the extra mark `none` it is a
normalized coordinate of `x`, and for a mark `some l` it is `remarkCoords s p l`
(`contMDiff_remarkCoords`). -/
theorem contMDiff_remarkMoveCoords (s : Fin 3 ↪ K ⊕ M) (l : Option (K ⊕ M)) :
    ContMDiff ((𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * Fintype.card (K ⊕ M) - 6))).prod
        (ModelWithCorners.pi fun _ : M ↦
          𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * Fintype.card (K ⊕ M) - 6))).prod 𝓘(ℝ, ℂ))).prod
          (𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * Fintype.card (K ⊕ M) - 6))).prod 𝓘(ℝ, ℂ)))
      𝓘(ℝ, ℂ) ∞ fun z : (Moduli (K ⊕ M) × (M → curveSmoothLocus (K ⊕ M))) ×
        curveSmoothLocus (K ⊕ M) ↦ remarkMoveCoords s z.1 (z.2 : Moduli (Option (K ⊕ M))) l := by
  rcases l with _ | l
  · exact (Moduli.contMDiff_normalizedCoords (s.trans .some) none).comp
      ((contMDiff_subtypeVal_curveSmoothLocus (K ⊕ M)).comp contMDiff_snd)
  · exact (contMDiff_remarkCoords s l).comp contMDiff_fst

variable [DecidableEq K] [DecidableEq M] {h : 3 ≤ Fintype.card (K ⊕ M)}

/-- Near a position `p₀`, within the positions, a cross ratio of `remarkBase` is the cross ratio
of the coordinates `remarkCoords s` for an `s` in which the first three are distinct at `p₀`. -/
private theorem exists_eventuallyEq_remarkBase_apply
    {p₀ : Moduli (K ⊕ M) × (M → curveSmoothLocus (K ⊕ M))} (hp₀ : p₀ ∈ remarkPositions h)
    (q : Fin 4 ↪ K ⊕ M) :
    ∃ s : Fin 3 ↪ K ⊕ M, (remarkCoords s p₀ (q 0) ≠ remarkCoords s p₀ (q 1) ∧
      remarkCoords s p₀ (q 0) ≠ remarkCoords s p₀ (q 2) ∧
      remarkCoords s p₀ (q 1) ≠ remarkCoords s p₀ (q 2)) ∧
      (fun p ↦ (remarkBase h p : (Fin 4 ↪ K ⊕ M) → OnePoint ℂ) q) =ᶠ[𝓝[remarkPositions h] p₀]
        fun p ↦ OnePoint.crossRatio (remarkCoords s p (q 0)) (remarkCoords s p (q 1))
          (remarkCoords s p (q 2)) (remarkCoords s p (q 3)) := by
  obtain ⟨s, hs⟩ := exists_remarkCoords_pairwise_ne hp₀ q
  have hc (l : K ⊕ M) : Continuous fun p ↦ remarkCoords s p l :=
    (contMDiff_remarkCoords s l).continuous
  have hne : ∀ᶠ p in 𝓝 p₀, remarkCoords s p (q 0) ≠ remarkCoords s p (q 1) ∧
      remarkCoords s p (q 0) ≠ remarkCoords s p (q 2) ∧
      remarkCoords s p (q 1) ≠ remarkCoords s p (q 2) :=
    ((isOpen_ne_fun (hc _) (hc _)).inter ((isOpen_ne_fun (hc _) (hc _)).inter
      (isOpen_ne_fun (hc _) (hc _)))).mem_nhds hs
  refine ⟨s, hs, ?_⟩
  filter_upwards [nhdsWithin_le_nhds hne, self_mem_nhdsWithin] with p hp hpos
  exact coe_remarkBase_apply_eq_crossRatio_remarkCoords hpos q hp.1 hp.2.1 hp.2.2

/-- **`remarkBase` is smooth on the positions.** The map `remarkBase h` is smooth on
`remarkPositions h`, from the product of the model of `Moduli (K ⊕ M)` with the product model of
the families of points of the smooth locus of the universal curve, to the model of
`Moduli (K ⊕ M)`. Near a position, each cross ratio of `remarkBase` is the cross ratio of four
smooth coordinates `remarkCoords s` (`coe_remarkBase_apply_eq_crossRatio_remarkCoords`), the
first three of them distinct, so it is continuous, and smooth in the affine chart where it is
finite; this is enough by `Moduli.contMDiffWithinAt_iff_affineChart`. No stability of the tree
with moved marks is needed, so this holds on every subset of the positions, such as their
intersection with `remarkChartSet h t`. -/
theorem contMDiffOn_remarkBase :
    ContMDiffOn (𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * Fintype.card (K ⊕ M) - 6))).prod
        (ModelWithCorners.pi fun _ : M ↦
          𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * Fintype.card (K ⊕ M) - 6))).prod 𝓘(ℝ, ℂ)))
      𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * Fintype.card (K ⊕ M) - 6))) ∞ (remarkBase h)
      (remarkPositions h) := by
  intro p₀ hp₀
  have hc (s : Fin 3 ↪ K ⊕ M) (l : K ⊕ M) : Continuous fun p ↦ remarkCoords s p l :=
    (contMDiff_remarkCoords s l).continuous
  refine Moduli.contMDiffWithinAt_iff_affineChart.2 ⟨?_, fun q hq ↦ ?_⟩
  · refine Topology.IsInducing.subtypeVal.continuousWithinAt_iff.2
      (continuousWithinAt_pi.2 fun q ↦ ?_)
    obtain ⟨s, ⟨h01, h02, h12⟩, hs⟩ := exists_eventuallyEq_remarkBase_apply hp₀ q
    exact ((hc s _).continuousAt.crossRatio (hc s _).continuousAt (hc s _).continuousAt
      (hc s _).continuousAt h01 h02 h12).continuousWithinAt.congr_of_eventuallyEq hs
      (hs.self_of_nhdsWithin hp₀)
  · obtain ⟨s, -, hs⟩ := exists_eventuallyEq_remarkBase_apply hp₀ q
    have h₀ : (remarkBase h p₀ : (Fin 4 ↪ K ⊕ M) → OnePoint ℂ) q = _ :=
      hs.self_of_nhdsWithin hp₀
    rw [h₀] at hq
    exact (OnePoint.contMDiffAt_affineChart_crossRatio hq (contMDiff_remarkCoords s _).contMDiffAt
      (contMDiff_remarkCoords s _).contMDiffAt (contMDiff_remarkCoords s _).contMDiffAt
      (contMDiff_remarkCoords s _).contMDiffAt).contMDiffWithinAt.congr_of_eventuallyEq
      (hs.fun_comp OnePoint.affineChart) (congrArg OnePoint.affineChart h₀)

end SmoothRemark

/-! ### `remarkMove` on the smooth locus and its smoothness -/

section SmoothRemarkMove

open TreeCurve Filter Topology
open scoped Manifold ContDiff Moduli

variable {K M : Type*} [Fintype K] [Fintype M] [DecidableEq K] [DecidableEq M]

variable (h : 3 ≤ Fintype.card (K ⊕ M)) in
/-- **`remarkMove` on the smooth locus.** The map `remarkMove h p`, read on the smooth locus of the
universal curve: a point `x` goes to `remarkMove h p x` where that is off `nodeLocus`, and stays
where it is otherwise. At a position in `remarkChartSet h τ` and a point over its base point, it is
`remarkMove` (`coe_remarkMoveLift`). -/
def remarkMoveLift (p : Moduli (K ⊕ M) × (M → curveSmoothLocus (K ⊕ M)))
    (x : curveSmoothLocus (K ⊕ M)) : curveSmoothLocus (K ⊕ M) :=
  Subtype.mkD (remarkMove h p x) x

variable (h : 3 ≤ Fintype.card (K ⊕ M)) in
/-- The definition of `remarkMoveLift`. -/
theorem remarkMoveLift_def (p : Moduli (K ⊕ M) × (M → curveSmoothLocus (K ⊕ M)))
    (x : curveSmoothLocus (K ⊕ M)) : remarkMoveLift h p x = Subtype.mkD (remarkMove h p x) x :=
  (rfl)

variable {h : 3 ≤ Fintype.card (K ⊕ M)}

/-- **The lift is `remarkMove` near the marks.** At a position `p` in `remarkChartSet h τ` and a
point `x` of the smooth locus over `p.1`, the lift `remarkMoveLift h p x` is `remarkMove h p x`:
there the tree with moved marks is stable, so `remarkMove h p` keeps the smooth locus. -/
theorem coe_remarkMoveLift {τ : M → Fin 3 ↪ K ⊕ M}
    {p : Moduli (K ⊕ M) × (M → curveSmoothLocus (K ⊕ M))}
    (hp : p ∈ remarkChartSet h τ ∩ remarkPositions h) {x : curveSmoothLocus (K ⊕ M)}
    (hx : proj h x = p.1) :
    (remarkMoveLift h p x : Moduli (Option (K ⊕ M))) = remarkMove h p x := by
  obtain ⟨C, hC, hb⟩ := exists_toModuli_eq p.1
  rw [remarkMoveLift_def]
  exact Subtype.coe_mkD_of_pos (Set.mem_compl ((remarkMove_mem_nodeLocus_iff hp.2 hC hb
    (isStable_remarkTree_of_mem_remarkChartSet hp.2 hp.1 hC hb) hx).not.2 x.property)) x

/-- **`remarkMove` is smooth off the nodes.** The map `((p, x) ↦ remarkMoveLift h p x)` is smooth
on the pairs of a position `p` in `remarkChartSet h τ` and a point `x` of the smooth locus over
`p.1`, from the product of the model of the pairs (that of `contMDiffOn_remarkBase`) with the model
of the smooth locus, to the model of the smooth locus. In the product chart at the image of a
point, the first coordinate is that of `remarkBase h p` (`proj_remarkMove`), smooth by
`contMDiffOn_remarkBase`, and the fibre coordinate is, nearby, a cross ratio of the smooth
coordinates `remarkMoveCoords s` (`coe_remarkMove_apply_eq_crossRatio_remarkMoveCoords`), for
three labels `s` in which the marks of the chart have distinct coordinates. The same cross ratios
show that the image stays in the source of the chart, so that
`contMDiffWithinAt_curveSmoothLocus_of_fibreCoordChart` applies. -/
theorem contMDiffOn_remarkMoveLift [Fact (3 ≤ Fintype.card (K ⊕ M))]
    (τ : M → Fin 3 ↪ K ⊕ M) :
    ContMDiffOn ((𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * Fintype.card (K ⊕ M) - 6))).prod
        (ModelWithCorners.pi fun _ : M ↦
          𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * Fintype.card (K ⊕ M) - 6))).prod 𝓘(ℝ, ℂ))).prod
          (𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * Fintype.card (K ⊕ M) - 6))).prod 𝓘(ℝ, ℂ)))
      (𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * Fintype.card (K ⊕ M) - 6))).prod 𝓘(ℝ, ℂ)) ∞
      (fun z : (Moduli (K ⊕ M) × (M → curveSmoothLocus (K ⊕ M))) × curveSmoothLocus (K ⊕ M) ↦
        remarkMoveLift h z.1 z.2)
      {z | z.1 ∈ remarkChartSet h τ ∩ remarkPositions h ∧ proj h z.2 = z.1.1} := by
  intro z₀ hz₀
  set S := {z : (Moduli (K ⊕ M) × (M → curveSmoothLocus (K ⊕ M))) × curveSmoothLocus (K ⊕ M) |
    z.1 ∈ remarkChartSet h τ ∩ remarkPositions h ∧ proj h z.2 = z.1.1}
  set f := fun z : (Moduli (K ⊕ M) × (M → curveSmoothLocus (K ⊕ M))) ×
    curveSmoothLocus (K ⊕ M) ↦ remarkMoveLift h z.1 z.2
  have hfS (z) (hz : z ∈ S) : (f z : Moduli (Option (K ⊕ M))) = remarkMove h z.1 z.2 :=
    coe_remarkMoveLift hz.1 hz.2
  set t := curveSmoothLocusTriple (f z₀)
  have hsrc := mem_fibreCoordChart_curveSmoothLocusTriple_source (f z₀)
  -- Three labels `s` in which the marks of `t` have distinct coordinates at `z₀`.
  obtain ⟨s, hs⟩ := exists_injective_remarkCoords hz₀.1.2 t
  -- The coordinates and the cross ratios with the marks of `t`.
  set c := fun z : (Moduli (K ⊕ M) × (M → curveSmoothLocus (K ⊕ M))) ×
    curveSmoothLocus (K ⊕ M) ↦ remarkMoveCoords s z.1 (z.2 : Moduli (Option (K ⊕ M)))
  have hc := contMDiff_remarkMoveCoords s
  set G := fun z l ↦ OnePoint.crossRatio (c z (some (t 0))) (c z (some (t 1)))
    (c z (some (t 2))) (c z l)
  obtain ⟨hs01, hs02, hs12⟩ := Fin.injective_three_iff.1 hs
  have hG (l : Option (K ⊕ M)) : ContinuousAt (fun z ↦ G z l) z₀ :=
    (hc _).continuous.continuousAt.crossRatio (hc _).continuous.continuousAt
      (hc _).continuous.continuousAt (hc _).continuous.continuousAt hs01 hs02 hs12
  have hne : ∀ᶠ z in 𝓝 z₀, Function.Injective fun k ↦ c z (some (t k)) := by
    have hcc (l : Option (K ⊕ M)) : Continuous fun z ↦ c z l := (hc l).continuous
    filter_upwards [((isOpen_ne_fun (hcc (some (t 0))) (hcc (some (t 1)))).inter
      ((isOpen_ne_fun (hcc (some (t 0))) (hcc (some (t 2)))).inter
        (isOpen_ne_fun (hcc (some (t 1))) (hcc (some (t 2)))))).mem_nhds (x := z₀)
        ⟨hs01, hs02, hs12⟩] with z hz
    exact Fin.injective_three_iff.2 hz
  -- Near `z₀`, within `S`, the normalized coordinates of the image are the cross ratios `G`.
  have hnc : ∀ᶠ z in 𝓝[S] z₀, ∀ l, normalizedCoords
      ((f z : Moduli (Option (K ⊕ M))) : (Fin 4 ↪ Option (K ⊕ M)) → OnePoint ℂ)
        (t.trans .some) l = G z l := by
    filter_upwards [nhdsWithin_le_nhds hne, self_mem_nhdsWithin] with z hz hzS l
    rw [hfS z hzS]
    refine normalizedCoords_eq_crossRatio (f := c z) (t := t.trans .some) hz (fun i hi ↦ ?_) l
    exact coe_remarkMove_apply_eq_crossRatio_remarkMoveCoords hzS.1.2 hzS.2 _
      (hz.ne (by decide : (0 : Fin 3) ≠ 1)) (hz.ne (by decide : (0 : Fin 3) ≠ 2))
      (hz.ne (by decide : (1 : Fin 3) ≠ 2))
  have hnc₀ := hnc.self_of_nhdsWithin hz₀
  obtain ⟨huniq, hfin⟩ := (mem_fibreCoordChart_source_iff h t).1 hsrc
  rw [(normalizedCoords_trans_some_none _ t).symm.trans (hnc₀ none)] at hfin
  rw [uniqueCoordLocus_def, mem_ofPred_eq] at huniq
  simp only [hnc₀] at huniq
  have hsub : ∀ᶠ z in 𝓝 z₀, ∀ i : K ⊕ M, G z₀ (some i) ≠ G z₀ none →
      G z (some i) ≠ G z none :=
    eventually_all.2 fun i ↦ by
      by_cases hi : G z₀ (some i) = G z₀ none
      · exact Eventually.of_forall fun _ h ↦ absurd hi h
      · filter_upwards [((hG (some i)).prodMk (hG none)).eventually
          ((isOpen_ne_fun continuous_fst continuous_snd).mem_nhds hi)] with z hz
        exact fun _ ↦ hz
  -- Near `z₀`, within `S`, the image lies in the source of the chart for `t`, where the chart
  -- reads it as `remarkBase` and the cross ratio `G` of the extra mark.
  have hmem : ∀ᶠ z in 𝓝[S] z₀, (f z : Moduli (Option (K ⊕ M))) ∈ (fibreCoordChart h t).source := by
    filter_upwards [hnc, nhdsWithin_le_nhds hsub,
      nhdsWithin_le_nhds ((hG none).eventually_ne hfin)] with z hz hz1 hz2
    refine (mem_fibreCoordChart_source_iff h t).2
      ⟨?_, by rwa [(normalizedCoords_trans_some_none _ t).symm.trans (hz none)]⟩
    rw [uniqueCoordLocus_def, mem_ofPred_eq]
    simp only [hz]
    exact huniq.anti fun i hi ↦ by_contra fun hne ↦ hz1 i hne hi
  have hchart : ∀ᶠ z in 𝓝[S] z₀, fibreCoordChart h t (f z) =
      (remarkBase h z.1, OnePoint.affineChart (G z none)) := by
    filter_upwards [hnc, self_mem_nhdsWithin] with z hz hzS
    rw [fibreCoordChart_apply, (normalizedCoords_trans_some_none _ t).symm.trans (hz none),
      hfS z hzS, proj_remarkMove hzS.1.2 hzS.2]
  have hB : ContMDiffWithinAt ((𝓘(ℝ, EuclideanSpace ℝ
      (Fin (2 * Fintype.card (K ⊕ M) - 6))).prod (ModelWithCorners.pi fun _ : M ↦
        𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * Fintype.card (K ⊕ M) - 6))).prod 𝓘(ℝ, ℂ))).prod
          (𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * Fintype.card (K ⊕ M) - 6))).prod 𝓘(ℝ, ℂ)))
      𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * Fintype.card (K ⊕ M) - 6))) ∞
      (fun z ↦ remarkBase h z.1) S z₀ :=
    (contMDiffOn_remarkBase.comp contMDiff_fst.contMDiffOn fun z (hz : z ∈ S) ↦ hz.1.2) z₀ hz₀
  have hA := OnePoint.contMDiffAt_affineChart_crossRatio hfin (hc _).contMDiffAt
    (hc _).contMDiffAt (hc _).contMDiffAt (hc _).contMDiffAt
  -- In the chart for `t`, the image reads as the smooth pair of `remarkBase` and `G`.
  have hchart₀ := hchart.self_of_nhdsWithin hz₀
  exact contMDiffWithinAt_curveSmoothLocus_of_fibreCoordChart hmem
    (hB.congr_of_eventuallyEq
      (hchart.mono fun z hz ↦ by dsimp only; rw [← fst_fibreCoordChart h t, hz])
      (by rw [← fst_fibreCoordChart h t, hchart₀]))
    (hA.contMDiffWithinAt.congr_of_eventuallyEq (hchart.mono fun z hz ↦ by dsimp only; rw [hz])
      (by rw [hchart₀]))

variable (h) in
/-- **Moving the marks near a base point is smooth off the nodes.** For every
`b₀ : Moduli (K ⊕ M)` there is an open set `U` of pairs `(b, y)` that contains `b₀` with the
values at `b₀` of the sections of the marks `inr j`, such that, at the positions in `U`:
* for every stable tree `C` that represents `b`, the tree with the marks moved to `(b, y)` is
  stable, so `remarkMove_eq_fiberHomeomorph`, `remarkFiberHomeomorph` and
  `remarkMove_mem_nodeLocus_iff` apply there;
* `remarkBase h` is smooth on them;
* for `x` in the smooth locus over `b`, `remarkMoveLift h (b, y) x` is `remarkMove h (b, y) x`;
* `((b, y), x) ↦ remarkMoveLift h (b, y) x` is smooth on the pairs with `x` over `b`.

The set is `remarkChartSet h t` for triples `t` given by
`exists_mem_remarkChartSet_markSection`. -/
theorem exists_isOpen_contMDiffOn_remark [Fact (3 ≤ Fintype.card (K ⊕ M))]
    (b₀ : Moduli (K ⊕ M)) :
    ∃ U : Set (Moduli (K ⊕ M) × (M → curveSmoothLocus (K ⊕ M))), IsOpen U ∧
      (b₀, fun j ↦ markSectionSmoothLocus (.inr j) b₀) ∈ U ∧
      (∀ p (hp : p ∈ U ∩ remarkPositions h) {C : TreeCurve (K ⊕ M)} (hC : C.IsStable)
        (hb : C.toModuli hC = p.1), (remarkTree hC hp.2 hb).IsStable) ∧
      ContMDiffOn (𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * Fintype.card (K ⊕ M) - 6))).prod
          (ModelWithCorners.pi fun _ : M ↦
            𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * Fintype.card (K ⊕ M) - 6))).prod 𝓘(ℝ, ℂ)))
        𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * Fintype.card (K ⊕ M) - 6))) ∞ (remarkBase h)
        (U ∩ remarkPositions h) ∧
      (∀ p ∈ U ∩ remarkPositions h, ∀ x : curveSmoothLocus (K ⊕ M), proj h x = p.1 →
        (remarkMoveLift h p x : Moduli (Option (K ⊕ M))) = remarkMove h p x) ∧
      ContMDiffOn ((𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * Fintype.card (K ⊕ M) - 6))).prod
          (ModelWithCorners.pi fun _ : M ↦
            𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * Fintype.card (K ⊕ M) - 6))).prod 𝓘(ℝ, ℂ))).prod
            (𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * Fintype.card (K ⊕ M) - 6))).prod 𝓘(ℝ, ℂ)))
        (𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * Fintype.card (K ⊕ M) - 6))).prod 𝓘(ℝ, ℂ)) ∞
        (fun z : (Moduli (K ⊕ M) × (M → curveSmoothLocus (K ⊕ M))) × curveSmoothLocus (K ⊕ M) ↦
          remarkMoveLift h z.1 z.2)
        {z | z.1 ∈ U ∩ remarkPositions h ∧ proj h z.2 = z.1.1} := by
  obtain ⟨t, ht⟩ := exists_mem_remarkChartSet_markSection h b₀
  exact ⟨remarkChartSet h t, isOpen_remarkChartSet t, ht,
    fun _ hp _ hC hb ↦ isStable_remarkTree_of_mem_remarkChartSet hp.2 hp.1 hC hb,
    contMDiffOn_remarkBase.mono Set.inter_subset_right, fun _ hp _ hx ↦ coe_remarkMoveLift hp hx,
    contMDiffOn_remarkMoveLift t⟩

end SmoothRemarkMove

/-! ### Continuity of `remarkMove` through the nodes -/

section ContinuousRemarkMove

open TreeCurve Filter Topology

variable {K M : Type*} [Fintype K] [Fintype M]

/-- **The coordinates `remarkMoveCoords` are continuous.** For three labels `s` and a label `l` of
`Option (K ⊕ M)`, the coordinate `remarkMoveCoords s p w l` is a continuous function of the pair
`p` and of the point `w` of `Moduli (Option (K ⊕ M))`, nodes included: each is a normalized
coordinate (`Moduli.continuous_normalizedCoords_apply`) of `w`, of the base point `p.1` or of a
point `p.2 j`. -/
theorem continuous_remarkMoveCoords (s : Fin 3 ↪ K ⊕ M) (l : Option (K ⊕ M)) :
    Continuous fun z : (Moduli (K ⊕ M) × (M → curveSmoothLocus (K ⊕ M))) ×
      Moduli (Option (K ⊕ M)) ↦ remarkMoveCoords s z.1 z.2 l := by
  rcases l with _ | k | j
  · exact (Moduli.continuous_normalizedCoords_apply (s.trans .some) none).comp continuous_snd
  · exact (Moduli.continuous_normalizedCoords_apply s (.inl k)).comp
      (continuous_fst.comp continuous_fst)
  · refine (Moduli.continuous_normalizedCoords_apply (s.trans .some) none).comp
      (f := fun z : (Moduli (K ⊕ M) × (M → curveSmoothLocus (K ⊕ M))) ×
        Moduli (Option (K ⊕ M)) ↦
          ((z.1.2 j : curveSmoothLocus (K ⊕ M)) : Moduli (Option (K ⊕ M)))) ?_
    fun_prop

variable [DecidableEq K] [DecidableEq M] {h : 3 ≤ Fintype.card (K ⊕ M)}

/-- **`remarkMove` is continuous through the nodes.** The map `((p, w) ↦ remarkMove h p w)` is
continuous on the pairs of a position `p` and a point `w` of `Moduli (Option (K ⊕ M))` over
`p.1`, nodes of the fibre included. Each cross ratio of `remarkMove h p w` is, near such a pair,
the extended cross ratio of four coordinates `remarkMoveCoords s` that are continuous in `(p, w)`
(`coe_remarkMove_apply_eq_crossRatioExtend`, `continuous_remarkMoveCoords`), injective away from
one position (`exists_injOn_remarkMoveCoords`); the extended cross ratio is continuous at such a
quadruple (`OnePoint.continuousAt_crossRatioExtend`), also where the extra mark sits at a node
or a mark. No stability of the tree with moved marks is needed. -/
theorem continuousOn_remarkMove :
    ContinuousOn (fun z : (Moduli (K ⊕ M) × (M → curveSmoothLocus (K ⊕ M))) ×
        Moduli (Option (K ⊕ M)) ↦ remarkMove h z.1 z.2)
      {z | z.1 ∈ remarkPositions h ∧ proj h z.2 = z.1.1} := by
  intro z₀ hz₀
  refine Topology.IsInducing.subtypeVal.continuousWithinAt_iff.2
    (continuousWithinAt_pi.2 fun q ↦ ?_)
  obtain ⟨s, k, hinj⟩ := exists_injOn_remarkMoveCoords hz₀.1 hz₀.2 q
  have hF : Continuous fun z : (Moduli (K ⊕ M) × (M → curveSmoothLocus (K ⊕ M))) ×
      Moduli (Option (K ⊕ M)) ↦ fun m ↦ remarkMoveCoords s z.1 z.2 (q m) :=
    continuous_pi fun m ↦ continuous_remarkMoveCoords s (q m)
  -- Near `z₀`, the coordinates stay injective away from `k`, and the cross ratio of
  -- `remarkMove` at `q` is their extended cross ratio.
  have heq : (fun z ↦ OnePoint.crossRatioExtend fun m ↦ remarkMoveCoords s z.1 z.2 (q m)) =ᶠ[
      𝓝[{z | z.1 ∈ remarkPositions h ∧ proj h z.2 = z.1.1}] z₀]
      fun z ↦ (remarkMove h z.1 z.2 : (Fin 4 ↪ Option (K ⊕ M)) → OnePoint ℂ) q := by
    filter_upwards [nhdsWithin_le_nhds (hF.continuousAt.eventually
      (hinj.eventually_injOn (toFinite _))), self_mem_nhdsWithin] with z hz hzS
    exact (coe_remarkMove_apply_eq_crossRatioExtend hzS.1 hzS.2 q hz).symm
  exact ((OnePoint.continuousAt_crossRatioExtend hinj).comp
    hF.continuousAt).continuousWithinAt.congr_of_eventuallyEq heq.symm
    (coe_remarkMove_apply_eq_crossRatioExtend hz₀.1 hz₀.2 q hinj)

end ContinuousRemarkMove

end SymplecticGeometry.StableCurve

end
