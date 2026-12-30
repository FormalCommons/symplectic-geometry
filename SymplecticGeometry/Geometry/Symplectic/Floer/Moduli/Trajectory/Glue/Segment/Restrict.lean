/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Plumbing.Smoothing.Restrict
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Trajectory.Glue.Incl
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Trajectory.Glue.Segment.Set
import SymplecticGeometry.AlgebraicGeometry.Curves.NodalGluing.Iso.Restrict

/-!
# The isomorphism from the smoothed tree to the glued domain, on the classes of a segment

Let `D` be a trajectory domain, `a ≥ 0` parameters at the breaks and `t` at the nodes, with radii
`h` that fit the necks of the gluing parameters, and let `k < k'` be punctures of `D` that survive
the gluing (`TrajectoryDomain.PunctureSurvives`). The glued domain `D.glue a t h ha` is the tree
`D.toTreeCurve` smoothed at the nodes with nonzero gluing parameter, with the special points of
each class moved by its change of coordinate `TrajectoryDomain.glueCoord`; the isomorphism
`TrajectoryDomain.glueSmoothingIso` from the smoothed tree to the glued domain is the identity on
components and acts on each class by that change of coordinate.

The classes of the components of the segment `D.segmentSet k k'` form a convex set of the
smoothed tree (`TreeCurve.isConvex_serreGraph_smoothing_image`), and they are the components of
the segment of the glued domain between the punctures `gluePunctureIndex h ha k` and
`gluePunctureIndex h ha k'` (`TrajectoryDomain.segmentSet_glue`). So `glueSmoothingIso` restricts
(`TauCeti.NodalGluing.Iso.restrict`) to an isomorphism from the restriction of the smoothed tree
to these classes, with marks `m'`, to the segment of the glued domain, provided `glueSmoothingIso`
sends the marks of `m'` to those of that segment. The construction follows
`TrajectoryDomain.segmentIso` of `Trajectory/Segment.lean`, which restricts an isomorphism of
trajectory domains to a segment.

The marks carried back from the segment of the glued domain along the restricted isomorphism of
nodal curves (`TauCeti.NodalGluing.Marking.map`) are such marks
(`TrajectoryDomain.glueSmoothingSegmentMarking`).

## Main definitions

* `SymplecticGeometry.Floer.TrajectoryDomain.glueSmoothingSegmentIso`: the restriction of
  `glueSmoothingIso` to the classes of the segment, onto the segment of the glued domain.
* `SymplecticGeometry.Floer.TrajectoryDomain.glueSmoothingSegmentMarking`: marks on the
  restriction of the smoothed tree for which it is defined.

## Main results

* `SymplecticGeometry.Floer.TrajectoryDomain.segmentIncl_glueSmoothingSegmentIso_apply`: read
  through the maps of normalizations, it acts as `glueSmoothingIso`;
  `SymplecticGeometry.Floer.TrajectoryDomain.segmentIncl_glueSmoothingSegmentIso_mk`: it sends the
  point `z` of a class `c` to the point `glueCoord c • z` of `c`.
* `SymplecticGeometry.Floer.TrajectoryDomain.coe_vertexEquiv_glueSmoothingSegmentIso_apply`: it
  acts on components as `glueSmoothingIso` does.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Appendix C, §C.1.
-/

public noncomputable section

open TauCeti NodalGluing SymplecticGeometry.StableCurve
open scoped Manifold

namespace SymplecticGeometry.Floer

namespace TrajectoryDomain

variable {D : TrajectoryDomain} {a : Fin D.length → ℝ} {t : D.Flag → ℂ}
  (h : ∃ r, D.NeckDiscs D.centeredCoord D.specialVector (D.glueParam a t) r) (ha : 0 ≤ a)
  {k k' : Fin (D.length + 2)} (hks : PunctureSurvives a k) (hks' : PunctureSurvives a k')
  (hk : k < k')

/-- The isomorphism of nodal curves of `glueSmoothingIso`, restricted to the classes of the
segment of `D` between `k` and `k'` and to the segment of the glued domain between the punctures
that `k` and `k'` become (`TauCeti.NodalGluing.Iso.restrict`). A step of
`glueSmoothingSegmentMarking` and `glueSmoothingSegmentIso`. -/
private def glueSmoothingSegmentNodalIso :
    NodalGluing.Iso 𝓘(ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞)
      ((D.toTreeCurve.smoothing (D.glueParam a t) h
        D.eq_of_det_specialVector_eq_zero).data.restrict
          ((D.toTreeCurve.smoothingComponentEquiv _ h D.eq_of_det_specialVector_eq_zero).symm ''
            (D.data.contractClass {f | D.glueParam a t f ≠ 0} '' D.segmentSet k k')))
      ((D.glue a t h ha).segment (gluePunctureIndex h ha k) (gluePunctureIndex h ha k')
        (gluePunctureIndex_lt_gluePunctureIndex h ha hks hks' hk)).data :=
  (glueSmoothingIso h ha).toIso.restrict _ _ fun c ↦ by
    rw [vertexEquiv_glueSmoothingIso, segmentSet_glue h ha hks hks',
      funext (glueComponentEquiv_def h ha)]
    -- The components of the glued domain are those of the smoothed tree.
    exact Iff.rfl

/-- `glueSmoothingSegmentNodalIso` agrees with `glueSmoothingIso` through the maps of
normalizations of the restriction and of the segment. -/
private theorem segmentIncl_glueSmoothingSegmentNodalIso_apply
    (x : Σ _ : ((D.toTreeCurve.smoothingComponentEquiv _ h
      D.eq_of_det_specialVector_eq_zero).symm ''
        (D.data.contractClass {f | D.glueParam a t f ≠ 0} '' D.segmentSet k k')), OnePoint ℂ) :
    (D.glue a t h ha).segmentIncl _ _ (gluePunctureIndex_lt_gluePunctureIndex h ha hks hks' hk)
        (glueSmoothingSegmentNodalIso h ha hks hks' hk x) =
      glueSmoothingIso h ha ((D.toTreeCurve.smoothing (D.glueParam a t) h
        D.eq_of_det_specialVector_eq_zero).restrictIncl _ x) := by
  rw [segmentIncl_def, TreeCurve.restrictIncl_def, TreeCurve.restrictIncl_def,
    ← AuxiliaryIso.coe_toIso]
  -- The source and target of `glueSmoothingSegmentNodalIso` are the restricted data only up to
  -- unfolding (`toTreeCurve_segment`), so the lemma is applied as a term.
  exact (glueSmoothingIso h ha).toIso.sigmaMap_restrict_apply _ _ _ x

/-! ### Marks carried back from the segment of the glued domain -/

/-- **Marks for the restriction of `glueSmoothingIso` to a segment.** The marks of the segment of
the glued domain between the punctures `gluePunctureIndex h ha k` and
`gluePunctureIndex h ha k'`, carried back to the restriction of the smoothed tree to the classes
of the segment of `D` along the inverse of the restricted isomorphism of nodal curves. -/
def glueSmoothingSegmentMarking :
    Marking ((D.toTreeCurve.smoothing (D.glueParam a t) h
      D.eq_of_det_specialVector_eq_zero).data.restrict
        ((D.toTreeCurve.smoothingComponentEquiv _ h D.eq_of_det_specialVector_eq_zero).symm ''
          (D.data.contractClass {f | D.glueParam a t f ≠ 0} '' D.segmentSet k k'))) (Fin 2) :=
  ((D.glue a t h ha).segment _ _
    (gluePunctureIndex_lt_gluePunctureIndex h ha hks hks' hk)).marking.map
      (glueSmoothingSegmentNodalIso h ha hks hks' hk).symm

/-- `glueSmoothingIso` sends the marks `glueSmoothingSegmentMarking`, read through the map of
normalizations of the restriction, to the marks of the same labels of the segment of the glued
domain, read through its map of normalizations. -/
theorem glueSmoothingIso_restrictIncl_glueSmoothingSegmentMarking_point (l : Fin 2) :
    glueSmoothingIso h ha ((D.toTreeCurve.smoothing (D.glueParam a t) h
        D.eq_of_det_specialVector_eq_zero).restrictIncl _
          ((glueSmoothingSegmentMarking h ha hks hks' hk).point l)) =
      (D.glue a t h ha).segmentIncl _ _ (gluePunctureIndex_lt_gluePunctureIndex h ha hks hks' hk)
        (((D.glue a t h ha).segment _ _
          (gluePunctureIndex_lt_gluePunctureIndex h ha hks hks' hk)).marking.point l) := by
  rw [← segmentIncl_glueSmoothingSegmentNodalIso_apply h ha hks hks' hk,
    glueSmoothingSegmentMarking,
    Marking.point_map, NodalGluing.Iso.apply_symm_apply]

variable [DecidablePred (· ∈ (D.toTreeCurve.smoothingComponentEquiv (D.glueParam a t) h
  D.eq_of_det_specialVector_eq_zero).symm ''
    (D.data.contractClass {f | D.glueParam a t f ≠ 0} '' D.segmentSet k k'))]

/-- **The restriction of `glueSmoothingIso` to the classes of a segment.** Let `k < k'` be
punctures of `D` that survive the gluing, and `m'` marks on the restriction of the smoothed tree
to the classes of the components of the segment of `D` between `k` and `k'`, which
`glueSmoothingIso` sends to the marks of the same labels of the segment of the glued domain
between the punctures `gluePunctureIndex h ha k` and `gluePunctureIndex h ha k'`. Then
`glueSmoothingIso` restricts to an isomorphism of trees of spheres from that restriction to that
segment: the classes of the segment of `D` are the components of the segment of the glued domain
(`TrajectoryDomain.segmentSet_glue`). -/
def glueSmoothingSegmentIso
    (m' : Marking ((D.toTreeCurve.smoothing (D.glueParam a t) h
      D.eq_of_det_specialVector_eq_zero).data.restrict
        ((D.toTreeCurve.smoothingComponentEquiv _ h D.eq_of_det_specialVector_eq_zero).symm ''
          (D.data.contractClass {f | D.glueParam a t f ≠ 0} '' D.segmentSet k k'))) (Fin 2))
    (hm' : ∀ l, glueSmoothingIso h ha ((D.toTreeCurve.smoothing (D.glueParam a t) h
        D.eq_of_det_specialVector_eq_zero).restrictIncl _ (m'.point l)) =
      (D.glue a t h ha).segmentIncl _ _ (gluePunctureIndex_lt_gluePunctureIndex h ha hks hks' hk)
        (((D.glue a t h ha).segment _ _
          (gluePunctureIndex_lt_gluePunctureIndex h ha hks hks' hk)).marking.point l)) :
    ((D.toTreeCurve.smoothing (D.glueParam a t) h D.eq_of_det_specialVector_eq_zero).restrict _
        (TreeCurve.isConvex_serreGraph_smoothing_image _ h _ (D.isConvex_segmentSet hk))
        (.image _ (.image _ ⟨_, D.cylinders_castPred_mem_segmentSet hk⟩)) m').Iso
      ((D.glue a t h ha).segment (gluePunctureIndex h ha k) (gluePunctureIndex h ha k')
        (gluePunctureIndex_lt_gluePunctureIndex h ha hks hks' hk)).toTreeCurve :=
  TreeCurve.Iso.mk' (glueSmoothingSegmentNodalIso h ha hks hks' hk) fun l ↦
    (D.glue a t h ha).injective_segmentIncl _ <| by
      rw [segmentIncl_glueSmoothingSegmentNodalIso_apply h ha hks hks' hk]
      exact hm' l

/-- **The restriction of `glueSmoothingIso` to a segment agrees with `glueSmoothingIso`**, through
the maps of normalizations of the restriction of the smoothed tree and of the segment of the
glued domain. -/
theorem segmentIncl_glueSmoothingSegmentIso_apply
    (m' : Marking ((D.toTreeCurve.smoothing (D.glueParam a t) h
      D.eq_of_det_specialVector_eq_zero).data.restrict
        ((D.toTreeCurve.smoothingComponentEquiv _ h D.eq_of_det_specialVector_eq_zero).symm ''
          (D.data.contractClass {f | D.glueParam a t f ≠ 0} '' D.segmentSet k k'))) (Fin 2))
    (hm' : ∀ l, glueSmoothingIso h ha ((D.toTreeCurve.smoothing (D.glueParam a t) h
        D.eq_of_det_specialVector_eq_zero).restrictIncl _ (m'.point l)) =
      (D.glue a t h ha).segmentIncl _ _ (gluePunctureIndex_lt_gluePunctureIndex h ha hks hks' hk)
        (((D.glue a t h ha).segment _ _
          (gluePunctureIndex_lt_gluePunctureIndex h ha hks hks' hk)).marking.point l))
    (x : Σ _ : ((D.toTreeCurve.smoothingComponentEquiv _ h
      D.eq_of_det_specialVector_eq_zero).symm ''
        (D.data.contractClass {f | D.glueParam a t f ≠ 0} '' D.segmentSet k k')), OnePoint ℂ) :
    (D.glue a t h ha).segmentIncl _ _ (gluePunctureIndex_lt_gluePunctureIndex h ha hks hks' hk)
        (glueSmoothingSegmentIso h ha hks hks' hk m' hm' x) =
      glueSmoothingIso h ha ((D.toTreeCurve.smoothing (D.glueParam a t) h
        D.eq_of_det_specialVector_eq_zero).restrictIncl _ x) := by
  rw [glueSmoothingSegmentIso, TreeCurve.Iso.coe_mk',
    segmentIncl_glueSmoothingSegmentNodalIso_apply]

/-- **The restriction of `glueSmoothingIso` to a segment on each class.** Read through the map of
normalizations of the segment of the glued domain, it sends the point `z` of a class `c` of the
segment of `D` to the point `glueCoord c • z` of `c`. -/
theorem segmentIncl_glueSmoothingSegmentIso_mk
    (m' : Marking ((D.toTreeCurve.smoothing (D.glueParam a t) h
      D.eq_of_det_specialVector_eq_zero).data.restrict
        ((D.toTreeCurve.smoothingComponentEquiv _ h D.eq_of_det_specialVector_eq_zero).symm ''
          (D.data.contractClass {f | D.glueParam a t f ≠ 0} '' D.segmentSet k k'))) (Fin 2))
    (hm' : ∀ l, glueSmoothingIso h ha ((D.toTreeCurve.smoothing (D.glueParam a t) h
        D.eq_of_det_specialVector_eq_zero).restrictIncl _ (m'.point l)) =
      (D.glue a t h ha).segmentIncl _ _ (gluePunctureIndex_lt_gluePunctureIndex h ha hks hks' hk)
        (((D.glue a t h ha).segment _ _
          (gluePunctureIndex_lt_gluePunctureIndex h ha hks hks' hk)).marking.point l))
    (c : (D.toTreeCurve.smoothingComponentEquiv _ h D.eq_of_det_specialVector_eq_zero).symm ''
      (D.data.contractClass {f | D.glueParam a t f ≠ 0} '' D.segmentSet k k'))
    (z : OnePoint ℂ) :
    (D.glue a t h ha).segmentIncl _ _ (gluePunctureIndex_lt_gluePunctureIndex h ha hks hks' hk)
        (glueSmoothingSegmentIso h ha hks hks' hk m' hm' ⟨c, z⟩) =
      (⟨c.val, D.glueCoord a t
        (D.toTreeCurve.smoothingComponentEquiv _ h D.eq_of_det_specialVector_eq_zero c) • z⟩ :
          Σ _ : (D.glue a t h ha).V, OnePoint ℂ) := by
  rw [segmentIncl_glueSmoothingSegmentIso_apply, TreeCurve.restrictIncl_mk, glueSmoothingIso_mk]

/-- **The restriction of `glueSmoothingIso` to a segment fixes each class.** Like
`glueSmoothingIso` (`vertexEquiv_glueSmoothingIso`), it sends a class `c` to `c` itself. -/
theorem coe_vertexEquiv_glueSmoothingSegmentIso_apply
    (m' : Marking ((D.toTreeCurve.smoothing (D.glueParam a t) h
      D.eq_of_det_specialVector_eq_zero).data.restrict
        ((D.toTreeCurve.smoothingComponentEquiv _ h D.eq_of_det_specialVector_eq_zero).symm ''
          (D.data.contractClass {f | D.glueParam a t f ≠ 0} '' D.segmentSet k k'))) (Fin 2))
    (hm' : ∀ l, glueSmoothingIso h ha ((D.toTreeCurve.smoothing (D.glueParam a t) h
        D.eq_of_det_specialVector_eq_zero).restrictIncl _ (m'.point l)) =
      (D.glue a t h ha).segmentIncl _ _ (gluePunctureIndex_lt_gluePunctureIndex h ha hks hks' hk)
        (((D.glue a t h ha).segment _ _
          (gluePunctureIndex_lt_gluePunctureIndex h ha hks hks' hk)).marking.point l))
    (c : (D.toTreeCurve.smoothingComponentEquiv _ h D.eq_of_det_specialVector_eq_zero).symm ''
      (D.data.contractClass {f | D.glueParam a t f ≠ 0} '' D.segmentSet k k')) :
    Subtype.val ((glueSmoothingSegmentIso h ha hks hks' hk m' hm').toIso.vertexEquiv c) =
      (c.val : (D.glue a t h ha).V) := by
  rw [glueSmoothingSegmentIso, TreeCurve.Iso.toIso_mk', ← vertexEquiv_glueSmoothingIso h ha c.val]
  exact (glueSmoothingIso h ha).toIso.coe_vertexEquiv_restrict_apply _ _ _ c

end TrajectoryDomain

end SymplecticGeometry.Floer

end
