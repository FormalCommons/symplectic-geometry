/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Trajectory.Glue.Segment.Param
public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Plumbing.Smoothing.Restrict

/-!
# The smoothing of the segment of a trajectory domain

Let `D` be a trajectory domain with gluing parameters `D.glueParam a t`, and let `k < k'` be
punctures of `D` that survive the gluing (`TrajectoryDomain.PunctureSurvives`). The segment
`D.segment k k' hk` is the restriction of `D` to the set `D.segmentSet k k'`, and between surviving
punctures that set is a union of classes of the nodes with nonzero gluing parameter
(`TrajectoryDomain.fst_mem_segmentSet_iff_of_glueParam_ne_zero`). So smoothing commutes with
restricting to it (`TreeCurve.smoothingRestrictIso`): the smoothing of the segment, at its own
gluing parameters (`Glue/Segment/Param.lean`), is isomorphic to the restriction of the smoothing
of `D` to the classes of the components of the segment (`TrajectoryDomain.segmentSmoothingIso`).

The smoothing of the segment is not literally the smoothing of the restriction that
`TreeCurve.smoothingRestrictIso` takes: the coordinates centred at the flag points of the
restriction, and its gluing parameters, are only propositionally those of `D` read on the
restriction (`TreeCurve.centeredCoord_restrict`, `TrajectoryDomain.glueParam_segment`). Smoothings
of one tree at equal coordinates and equal gluing parameters are isomorphic by the identity on each
class (`TreeCurve.smoothingIsoOfEq`, in `Smooth/Plumbing/Smoothing/Restrict.lean`), and the
isomorphism of the segment goes through it.

## Main definitions

* `SymplecticGeometry.Floer.TrajectoryDomain.segmentSmoothingIso`: the isomorphism from the
  smoothing of the segment to the restriction of the smoothing of `D` to the classes of the
  segment.

## Main results

* `SymplecticGeometry.Floer.TrajectoryDomain.restrictIncl_segmentSmoothingIso_mk`: on the class
  of a component of the segment, the isomorphism is the change of coordinate
  `TreeCurve.smoothingRestrictMoebius` of that class.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Appendix C, §C.1.
-/

public noncomputable section

open Set TauCeti NodalGluing SymplecticGeometry.StableCurve
open scoped OnePoint Manifold ContDiff

namespace SymplecticGeometry.Floer

namespace TrajectoryDomain

variable {D : TrajectoryDomain} {k k' : Fin (D.length + 2)} {a : Fin D.length → ℝ}
  {t : D.Flag → ℂ} (h : ∃ r, D.NeckDiscs D.centeredCoord D.specialVector (D.glueParam a t) r)
  (hk : k < k') (hks : PunctureSurvives a k) (hks' : PunctureSurvives a k')
  [DecidablePred (· ∈ (D.toTreeCurve.smoothingComponentEquiv _ h
    D.eq_of_det_specialVector_eq_zero).symm ''
      (D.data.contractClass {f | D.glueParam a t f ≠ 0} '' D.segmentSet k k'))]
  (m' : Marking ((D.toTreeCurve.smoothing (D.glueParam a t) h
    D.eq_of_det_specialVector_eq_zero).data.restrict
      ((D.toTreeCurve.smoothingComponentEquiv _ h D.eq_of_det_specialVector_eq_zero).symm ''
        (D.data.contractClass {f | D.glueParam a t f ≠ 0} '' D.segmentSet k k'))) (Fin 2))
  (hm' : ∀ l, (D.toTreeCurve.smoothing (D.glueParam a t) h
      D.eq_of_det_specialVector_eq_zero).restrictIncl _ (m'.point l) =
    ⟨(D.toTreeCurve.smoothingComponentEquiv _ h D.eq_of_det_specialVector_eq_zero).symm
        (D.data.contractClass _ ((D.segmentMarking hk).point l).1.val),
      D.toTreeCurve.smoothingMoebius D.centeredCoord (D.glueParam a t)
          ((D.segmentMarking hk).point l).1.val •
        OnePoint.ofHomogeneous ((D.segment k k' hk).specialVector (.inr l))⟩)

/-- **The smoothing of the segment is the restriction of the smoothing of `D`.** Let `k < k'` be
punctures of `D` that survive the gluing at the break parameters `a`, and let `m'` be marks on the
restriction of the tree `D.toTreeCurve` smoothed at the gluing parameters `D.glueParam a t` to the
classes of the components of the segment between `k` and `k'`, each at the image under the Möbius
transformation of `D` of the point of the mark of the same label of the segment. Then the segment,
smoothed at its own gluing parameters, of the parameters `segmentParam` of its breaks and `t` at
its nodes, is isomorphic to that restriction with the marks `m'`. On each class, the isomorphism
is the change of coordinate `TreeCurve.smoothingRestrictMoebius`
(`TrajectoryDomain.restrictIncl_segmentSmoothingIso_mk`). -/
def segmentSmoothingIso :
    ((D.segment k k' hk).toTreeCurve.smoothing
        ((D.segment k k' hk).glueParam (D.segmentParam k k' hk a) (t ∘ Subtype.val))
        (exists_neckDiscs_segment hk h) (D.segment k k' hk).eq_of_det_specialVector_eq_zero).Iso
      ((D.toTreeCurve.smoothing (D.glueParam a t) h D.eq_of_det_specialVector_eq_zero).restrict _
        (TreeCurve.isConvex_serreGraph_smoothing_image _ h _ (D.isConvex_segmentSet hk))
        ((Set.Nonempty.image _ ⟨_, D.cylinders_castPred_mem_segmentSet hk⟩).image _) m') :=
  (TreeCurve.smoothingIsoOfEq (TreeCurve.centeredCoord_restrict ..) (glueParam_segment hk a t) _
      (TreeCurve.exists_neckDiscs_restrict h (specialVector_segment_inl hk)
        (exists_restrictIncl_segmentMarking_point_eq_specialPoint hk)) _).trans
    (TreeCurve.smoothingRestrictIso (D.isConvex_segmentSet hk)
      ⟨_, D.cylinders_castPred_mem_segmentSet hk⟩ h D.eq_of_det_specialVector_eq_zero
      (fun _ ↦ fst_mem_segmentSet_iff_of_glueParam_ne_zero hks hks')
      (specialVector_segment_inl hk) (exists_restrictIncl_segmentMarking_point_eq_specialPoint hk)
      D.specialVector_ne_zero m' hm')

/-- **The isomorphism of the segment on each class.** `TrajectoryDomain.segmentSmoothingIso` sends
the point `z` of the class of a component `u` of the segment, in the smoothing of the segment, to
the point of the class of `u` in the smoothing of `D` (read there by `TreeCurve.restrictIncl`), at
the image of `z` under the change of coordinate `TreeCurve.smoothingRestrictMoebius` of the
class. -/
theorem restrictIncl_segmentSmoothingIso_mk (u : D.segmentSet k k') (z : OnePoint ℂ) :
    (D.toTreeCurve.smoothing (D.glueParam a t) h D.eq_of_det_specialVector_eq_zero).restrictIncl _
        (segmentSmoothingIso h hk hks hks' m' hm'
          ⟨((D.segment k k' hk).toTreeCurve.smoothingComponentEquiv _
              (exists_neckDiscs_segment hk h)
              (D.segment k k' hk).eq_of_det_specialVector_eq_zero).symm
            ((D.data.restrict (D.segmentSet k k')).contractClass _ u), z⟩) =
      ⟨(D.toTreeCurve.smoothingComponentEquiv _ h D.eq_of_det_specialVector_eq_zero).symm
          (D.data.contractClass _ u.val),
        TreeCurve.smoothingRestrictMoebius D.centeredCoord (D.glueParam a t)
          ((D.data.restrict (D.segmentSet k k')).contractClass _ u) • z⟩ :=
  -- `rw` cannot rewrite with `AuxiliaryIso.trans_apply` or `TreeCurve.smoothingIsoOfEq_mk`
  -- here: the class of `u` has its type only up to unfolding the segment into the restriction.
  (congrArg _ ((AuxiliaryIso.trans_apply _ _ _).trans
    (congrArg _ (TreeCurve.smoothingIsoOfEq_mk _ _ _ _ _ u z)))).trans
    (TreeCurve.restrictIncl_smoothingRestrictIso_mk ..)

end TrajectoryDomain

end SymplecticGeometry.Floer

end
