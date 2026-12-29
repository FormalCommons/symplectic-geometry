/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicGeometry.Curves.NodalGluing.AuxiliaryMarks
public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Plumbing.Stratum
public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.UniversalCurve.Basic
public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.NodeLocus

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
`C.moveMarks x` (`coe_remarkBase_fiberSmoothPoints`), and `remarkMove` there sends the point of
the fibre at a point `P` of the glued curve to the stabilization of `C.moveMarks x` with the extra
mark at `P` (`remarkMove_fiberSmoothPoints`), which is the point of that tree where it is stable
(`remarkMove_fiberSmoothPoints_of_isStable`).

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

The open set of pairs on whose positions the tree with moved marks is stable, and the cross ratios
of both maps in coordinates, are in `Smooth/Remark/Coords.lean`; the smoothness and continuity of
both maps are in `Smooth/Remark/Smooth.lean`.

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

## Main results

* `SymplecticGeometry.StableCurve.remarkBase_eq`, `SymplecticGeometry.StableCurve.remarkMove_eq`:
  both maps computed on any stable tree that represents the base point.
* `SymplecticGeometry.StableCurve.proj_remarkMove`: `remarkMove` maps the fibre over `b` to the
  fibre over `remarkBase (b, y)`.
* `SymplecticGeometry.StableCurve.mem_remarkPositions_fiberSmoothPoints`,
  `SymplecticGeometry.StableCurve.coe_remarkBase_fiberSmoothPoints`,
  `SymplecticGeometry.StableCurve.remarkMove_fiberSmoothPoints`,
  `SymplecticGeometry.StableCurve.remarkMove_fiberSmoothPoints_of_isStable`: points of the glued
  curve at which the marks can be moved give a position, at which `remarkBase` and `remarkMove`
  are given by the tree with the marks moved there.
* `SymplecticGeometry.StableCurve.TreeCurve.crossRatios_moveSpecialPoints_eq_moveMarks`: moving
  only the marks `inr j` as special points gives the cross ratios of the tree with moved marks.
* `SymplecticGeometry.StableCurve.mem_remarkPositions_markSection`,
  `SymplecticGeometry.StableCurve.remarkBase_markSection`,
  `SymplecticGeometry.StableCurve.remarkMove_markSection`: at the marks of the base point itself,
  `remarkBase` gives back the base point and `remarkMove` is the identity.
* `SymplecticGeometry.StableCurve.remarkMove_eq_fiberHomeomorph`,
  `SymplecticGeometry.StableCurve.remarkMove_mem_nodeLocus_iff`: where the tree with moved marks
  is stable, `remarkMove` through the fibre homeomorphisms, and it keeps the node locus.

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

variable {x hx hn hm} in
/-- **Equal points give equal trees with moved marks**, whatever the proofs that `moveMarks`
takes. -/
theorem moveMarks_congr {y : M → GluedCurve C.data} (hxy : x = y) (hy : Function.Injective y)
    (hn' : ∀ j, y j ∉ nodeSet C.data)
    (hm' : ∀ j k, y j ≠ Quotient.mk _ (C.marking.point (.inl k))) :
    C.moveMarks x hx hn hm = C.moveMarks y hy hn' hm' := by
  subst hxy
  rfl

variable {x hx hn hm} [DecidableEq K] [DecidableEq M] in
/-- **Equal points give equal trees with moved marks and an extra mark**: the form of
`moveMarks_congr` where the extra mark of `addMark`, a point of the glued curve of `C`, also
changes. -/
theorem addMark_moveMarks_congr {y : M → GluedCurve C.data} (hxy : x = y)
    (hy : Function.Injective y) (hn' : ∀ j, y j ∉ nodeSet C.data)
    (hm' : ∀ j k, y j ≠ Quotient.mk _ (C.marking.point (.inl k))) {P Q : GluedCurve C.data}
    (hPQ : P = Q) :
    (C.moveMarks x hx hn hm).addMark P = (C.moveMarks y hy hn' hm').addMark Q := by
  subst hxy hPQ
  rfl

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
  -- The marks of both trees are at the same points, by `fiberPoints_fiberSmoothPoints`.
  exact congrArg TreeCurve.crossRatios
    (moveMarks_congr C (fiberPoints_fiberSmoothPoints hC rfl hn _) hx hn hm)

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

/-- **`remarkMove` at the points of the glued curve.** For a stable tree `C` and points `x j` as
in `TreeCurve.moveMarks`, `remarkMove` at the position `(C.toModuli hC, fiberSmoothPoints hC hn)`
sends the point of the fibre at a point `P` of the glued curve of `C` to the stabilization of
`C.moveMarks x` with the extra mark at `P`. -/
theorem remarkMove_fiberSmoothPoints {C : TreeCurve (K ⊕ M)} (hC : C.IsStable)
    {x : M → GluedCurve C.data} (hx : Function.Injective x) (hn : ∀ j, x j ∉ nodeSet C.data)
    (hm : ∀ j k, x j ≠ Quotient.mk _ (C.marking.point (.inl k))) (P : GluedCurve C.data) :
    remarkMove h (C.toModuli hC, fiberSmoothPoints hC hn) (fiberHomeomorph hC P) =
      ((C.moveMarks x hx hn hm).addMark P).stabilize.toModuli
        (isStable_stabilize (Fintype.le_card_option_of_le_card h) _) := by
  rw [remarkMove_eq (mem_remarkPositions_fiberSmoothPoints h hC hx hn hm) hC rfl
    (proj_fiberHomeomorph hC _)]
  -- The marks of both trees are at the same points, by `fiberPoints_fiberSmoothPoints`.
  ext q
  rw [coe_toModuli, coe_toModuli, crossRatios_stabilize, crossRatios_stabilize]
  exact congrFun (congrArg TreeCurve.crossRatios (addMark_moveMarks_congr C
    (fiberPoints_fiberSmoothPoints hC rfl hn _) hx hn hm
      ((fiberHomeomorph hC).symm_apply_apply _))) q

/-- **`remarkMove` at the points of the glued curve, where the new tree is stable.** For a stable
tree `C` and points `x j` as in `TreeCurve.moveMarks`, if the tree `C.moveMarks x` with the extra
mark at a point `P` of the glued curve of `C` is stable, then `remarkMove` at the position
`(C.toModuli hC, fiberSmoothPoints hC hn)` sends the point of the fibre at `P` to the point of
that tree. -/
theorem remarkMove_fiberSmoothPoints_of_isStable {C : TreeCurve (K ⊕ M)} (hC : C.IsStable)
    {x : M → GluedCurve C.data} (hx : Function.Injective x) (hn : ∀ j, x j ∉ nodeSet C.data)
    (hm : ∀ j k, x j ≠ Quotient.mk _ (C.marking.point (.inl k))) {P : GluedCurve C.data}
    (hst : ((C.moveMarks x hx hn hm).addMark P).IsStable) :
    remarkMove h (C.toModuli hC, fiberSmoothPoints hC hn) (fiberHomeomorph hC P) =
      ((C.moveMarks x hx hn hm).addMark P).toModuli hst := by
  rw [remarkMove_fiberSmoothPoints hC hx hn hm, toModuli_stabilize hst]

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
  rw [remarkMove_eq hp hC hb hw, fiberHomeomorph_apply, coe_toFiber, toModuli_stabilize]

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

end SymplecticGeometry.StableCurve

end
