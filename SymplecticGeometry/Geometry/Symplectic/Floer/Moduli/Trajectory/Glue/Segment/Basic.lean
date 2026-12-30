/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Trajectory.Glue.Segment.Restrict
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Trajectory.Glue.Segment.Smoothing
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Trajectory.Glue.Segment.Coord

/-!
# The gluing of the segment is the segment of the glued domain

Let `D` be a trajectory domain, `a ≥ 0` parameters at the breaks and `t` at the nodes, with radii
`h` that fit the necks of the gluing parameters, and let `k < k'` be punctures of `D` that survive
the gluing (`TrajectoryDomain.PunctureSurvives`). Gluing the segment `D.segment k k' hk` at its own
parameters (`Glue/Segment/Param.lean`) gives a trajectory domain isomorphic to the segment of the
glued domain `D.glue a t h ha` between the punctures `gluePunctureIndex h ha k` and
`gluePunctureIndex h ha k'` (`TrajectoryDomain.glueSegmentIso`).

The isomorphism is a composite of three:

1. the inverse of `TrajectoryDomain.glueSmoothingIso` of the segment, from its glued domain to
   its smoothed tree;
2. `TrajectoryDomain.segmentSmoothingIso`, from the smoothed tree of the segment to the
   restriction of the smoothed tree of `D` to the classes of the components of the segment;
3. `TrajectoryDomain.glueSmoothingSegmentIso`, the restriction of `glueSmoothingIso` of `D` to
   these classes, onto the segment of the glued domain.

The last two take marks on the restriction of the smoothed tree of `D`; these are the marks
`TrajectoryDomain.glueSmoothingSegmentMarking` carried back from the segment of the glued domain,
and the step that remains is that they sit where the second step asks: on the class of the
component of each mark of the segment, at the image of its point under the Möbius transformation
of `D` (`TrajectoryDomain.restrictIncl_glueSmoothingSegmentMarking_point`). Both are the points
`0` and `∞` of cylinders, which the changes of coordinate keep
(`TrajectoryDomain.glueCoord_mul_smoothingMoebius_cylinders_smul_coe`).

On the class of a component `u` of the segment, the isomorphism undoes the change of coordinate
`glueCoord` of the segment, applies the Möbius transformation `TreeCurve.smoothingRestrictMoebius`
of the class and then the change of coordinate `glueCoord` of `D`
(`TrajectoryDomain.segmentIncl_glueSegmentIso_mk`). On a class of the segment with a cylinder,
`glueCoord` of the segment is `glueCoord` of `D` after that Möbius transformation
(`TrajectoryDomain.glueCoord_segment_smul`), so there the isomorphism is the identity in the
coordinates of the classes (`TrajectoryDomain.segmentIncl_glueSegmentIso_mk_of_nonempty`).

The isomorphism carries the map `TrajectoryDomain.glueIncl` of the segment to that of `D`: on the
glued curves, read in that of the glued domain by
`TauCeti.NodalGluing.FlagPairData.restrictGluedIncl`, it sends `glueIncl` of the segment at a
point to `glueIncl` of `D` at the same point of `D`
(`TrajectoryDomain.restrictGluedIncl_gluedCurveHomeomorph_glueSegmentIso_glueIncl`). The two
changes of coordinate of the segment cancel, and the Möbius transformation of the class after that
of the component of the segment is that of the component in `D`.

## Main definitions

* `SymplecticGeometry.Floer.TrajectoryDomain.glueSegmentIso`: the isomorphism from the gluing of
  the segment to the segment of the glued domain.

## Main results

* `SymplecticGeometry.Floer.TrajectoryDomain.segmentIncl_glueSegmentIso_mk`: how it acts on the
  points of each class, read in the glued domain through `segmentIncl`.
* `SymplecticGeometry.Floer.TrajectoryDomain.segmentIncl_glueSegmentIso_mk_of_nonempty`: on a
  class with a cylinder it is the identity in the coordinates of the classes.
* `TrajectoryDomain.restrictGluedIncl_gluedCurveHomeomorph_glueSegmentIso_glueIncl`: it
  carries `glueIncl` of the segment to `glueIncl` of `D` after `segmentIncl`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Appendix C, §C.1.
-/

public noncomputable section

open Set TauCeti NodalGluing SymplecticGeometry.StableCurve
open scoped OnePoint Manifold

namespace SymplecticGeometry.Floer

namespace TrajectoryDomain

variable {D : TrajectoryDomain} {a : Fin D.length → ℝ} {t : D.Flag → ℂ}
  (h : ∃ r, D.NeckDiscs D.centeredCoord D.specialVector (D.glueParam a t) r) (ha : 0 ≤ a)
  {k k' : Fin (D.length + 2)} (hks : PunctureSurvives a k) (hks' : PunctureSurvives a k')
  (hk : k < k')

/-- **The marks carried back from the segment of the glued domain.** The marks
`glueSmoothingSegmentMarking` sit on the class of the component of the mark of the same label of
the segment of `D`, at the image of its point under the Möbius transformation of `D`: these are
the marks that `TrajectoryDomain.segmentSmoothingIso` takes. -/
theorem restrictIncl_glueSmoothingSegmentMarking_point (l : Fin 2) :
    (D.toTreeCurve.smoothing (D.glueParam a t) h D.eq_of_det_specialVector_eq_zero).restrictIncl _
        ((glueSmoothingSegmentMarking h ha hks hks' hk).point l) =
      ⟨(D.toTreeCurve.smoothingComponentEquiv _ h D.eq_of_det_specialVector_eq_zero).symm
          (D.data.contractClass _ ((D.segmentMarking hk).point l).1.val),
        D.toTreeCurve.smoothingMoebius D.centeredCoord (D.glueParam a t)
            ((D.segmentMarking hk).point l).1.val •
          OnePoint.ofHomogeneous ((D.segment k k' hk).specialVector (.inr l))⟩ := by
  apply EquivLike.injective (glueSmoothingIso h ha)
  rw [glueSmoothingIso_restrictIncl_glueSmoothingSegmentMarking_point, glueSmoothingIso_mk,
    Equiv.apply_symm_apply]
  obtain ⟨q, hq, hqv⟩ := exists_restrictIncl_segmentMarking_point_eq_specialPoint hk l
  have hv : ((D.segmentMarking hk).point l).1.val = (D.marking.specialPoint q).1 := by
    rw [← hq, TreeCurve.fst_restrictIncl]
  obtain rfl | rfl : l = 0 ∨ l = 1 := by fin_cases l <;> simp
  · obtain ⟨i, rfl⟩ := Fin.exists_castSucc_eq.2 (Fin.ne_last_of_lt hk)
    have hq0 : D.marking.specialPoint q = ⟨D.cylinders i, ((0 : ℂ) : OnePoint ℂ)⟩ := by
      rw [← hq, segmentMarking_point_zero, TreeCurve.restrictIncl_mk]
      simp only [Fin.castPred_castSucc]
    rw [segmentIncl_marking_point_zero]
    refine Sigma.ext ?_ (heq_of_eq ?_)
    · dsimp only
      rw [hv, hq0]
      simp only [gluePunctureIndex_castSucc, Fin.castPred_castSucc]
      exact (cylinders_glue h ha i).trans (glueComponentEquiv_def h ha _)
    · dsimp only
      rw [hqv, TreeCurve.ofHomogeneous_specialVector, hv, hq0, ← mul_smul,
        glueCoord_mul_smoothingMoebius_cylinders_smul_coe ha rfl, mul_zero]
  · obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.2 (Fin.ne_zero_of_lt hk)
    have hq1 : D.marking.specialPoint q = ⟨D.cylinders j, ∞⟩ := by
      rw [← hq, segmentMarking_point_one, TreeCurve.restrictIncl_mk]
      simp only [Fin.pred_succ]
    rw [segmentIncl_marking_point_one]
    refine Sigma.ext ?_ (heq_of_eq ?_)
    · dsimp only
      rw [hv, hq1]
      simp only [gluePunctureIndex_succ h ha hks', Fin.pred_succ]
      exact (cylinders_glue h ha j).trans (glueComponentEquiv_def h ha _)
    · dsimp only
      rw [hqv, TreeCurve.ofHomogeneous_specialVector, hv, hq1, ← mul_smul,
        glueCoord_mul_smoothingMoebius_cylinders_smul_infty ha rfl]

variable [DecidablePred (· ∈ (D.toTreeCurve.smoothingComponentEquiv (D.glueParam a t) h
  D.eq_of_det_specialVector_eq_zero).symm ''
    (D.data.contractClass {f | D.glueParam a t f ≠ 0} '' D.segmentSet k k'))]

/-- **The gluing of the segment is the segment of the glued domain.** Let `k < k'` be punctures of
`D` that survive the gluing at the break parameters `a ≥ 0`. The segment of `D` between `k` and
`k'`, glued at its own parameters (`segmentParam` at its breaks, `t` at its nodes), is isomorphic
to the segment of the glued domain `D.glue a t h ha` between the punctures
`gluePunctureIndex h ha k` and `gluePunctureIndex h ha k'`. -/
def glueSegmentIso :
    ((D.segment k k' hk).glue (D.segmentParam k k' hk a) (t ∘ Subtype.val)
        (exists_neckDiscs_segment hk h) (segmentParam_nonneg hk ha)).toTreeCurve.Iso
      ((D.glue a t h ha).segment (gluePunctureIndex h ha k) (gluePunctureIndex h ha k')
        (gluePunctureIndex_lt_gluePunctureIndex h ha hks hks' hk)).toTreeCurve :=
  ((glueSmoothingIso (exists_neckDiscs_segment hk h) (segmentParam_nonneg hk ha)).symm.trans
    (segmentSmoothingIso h hk hks hks' (glueSmoothingSegmentMarking h ha hks hks' hk)
      (restrictIncl_glueSmoothingSegmentMarking_point h ha hks hks' hk))).trans
    (glueSmoothingSegmentIso h ha hks hks' hk (glueSmoothingSegmentMarking h ha hks hks' hk)
      (glueSmoothingIso_restrictIncl_glueSmoothingSegmentMarking_point h ha hks hks' hk))

/-- **The isomorphism of the segments on each class.** Read in the glued domain through
`segmentIncl`, `TrajectoryDomain.glueSegmentIso` sends the point `z` of the class of a component
`u` of the segment, in the gluing of the segment, to the class of `u` in the glued domain, at the
image of `z` under the inverse of the change of coordinate `glueCoord` of the class in the
segment, then the Möbius transformation `TreeCurve.smoothingRestrictMoebius` of the class, then
the change of coordinate `glueCoord` of the class of `u` in `D`. -/
theorem segmentIncl_glueSegmentIso_mk (u : D.segmentSet k k') (z : OnePoint ℂ) :
    (D.glue a t h ha).segmentIncl _ _ (gluePunctureIndex_lt_gluePunctureIndex h ha hks hks' hk)
        (glueSegmentIso h ha hks hks' hk
          ⟨((D.segment k k' hk).toTreeCurve.smoothingComponentEquiv _
              (exists_neckDiscs_segment hk h)
              (D.segment k k' hk).eq_of_det_specialVector_eq_zero).symm
            ((D.data.restrict (D.segmentSet k k')).contractClass _ u), z⟩) =
      (⟨glueComponentEquiv h ha (D.data.contractClass _ u.val),
        D.glueCoord a t (D.data.contractClass _ u.val) •
          TreeCurve.smoothingRestrictMoebius D.centeredCoord (D.glueParam a t)
            ((D.data.restrict (D.segmentSet k k')).contractClass _ u) •
          ((D.segment k k' hk).glueCoord (D.segmentParam k k' hk a) (t ∘ Subtype.val)
            ((D.data.restrict (D.segmentSet k k')).contractClass _ u))⁻¹ • z⟩ :
        Σ _ : (D.glue a t h ha).V, OnePoint ℂ) := by
  rw [glueSegmentIso, AuxiliaryIso.trans_apply, segmentIncl_glueSmoothingSegmentIso_apply,
    AuxiliaryIso.trans_apply, glueSmoothingIso_symm_mk]
  rw [restrictIncl_segmentSmoothingIso_mk, glueSmoothingIso_mk, Equiv.apply_symm_apply,
    glueComponentEquiv_def]
  -- The class of `u` in the segment and in the restriction of `D` to the segment set agree only
  -- up to unfolding the segment (`toTreeCurve_segment`, which holds by `rfl`), so `rw` does not
  -- see the composite of the class map of the segment and its inverse.
  erw [Equiv.apply_symm_apply]

/-- **On a class with a cylinder, the isomorphism of the segments is the identity in the
coordinates of the classes.** If the class of a component `u` of the segment, in the segment
smoothed at its own gluing parameters, contains a cylinder, then `TrajectoryDomain.glueSegmentIso`,
read in the glued domain through `segmentIncl`, sends the point `z` of that class to the point `z`
of the class of `u` in the glued domain: there the change of coordinate `glueCoord` of the segment
is that of `D` after the Möbius transformation of the class (`glueCoord_segment_smul`). -/
theorem segmentIncl_glueSegmentIso_mk_of_nonempty (u : D.segmentSet k k')
    (hu : ((D.segment k k' hk).glueRun (D.segmentParam k k' hk a) (t ∘ Subtype.val)
      ((D.data.restrict (D.segmentSet k k')).contractClass _ u)).Nonempty)
    (z : OnePoint ℂ) :
    (D.glue a t h ha).segmentIncl _ _ (gluePunctureIndex_lt_gluePunctureIndex h ha hks hks' hk)
        (glueSegmentIso h ha hks hks' hk
          ⟨((D.segment k k' hk).toTreeCurve.smoothingComponentEquiv _
              (exists_neckDiscs_segment hk h)
              (D.segment k k' hk).eq_of_det_specialVector_eq_zero).symm
            ((D.data.restrict (D.segmentSet k k')).contractClass _ u), z⟩) =
      (⟨glueComponentEquiv h ha (D.data.contractClass _ u.val), z⟩ :
        Σ _ : (D.glue a t h ha).V, OnePoint ℂ) := by
  rw [segmentIncl_glueSegmentIso_mk]
  have hc := glueCoord_segment_smul hks hks' hu
    (((D.segment k k' hk).glueCoord (D.segmentParam k k' hk a) (t ∘ Subtype.val)
      ((D.data.restrict (D.segmentSet k k')).contractClass _ u))⁻¹ • z)
  -- The segment is the restriction of `D` to the segment set only up to unfolding
  -- (`toTreeCurve_segment`), and its gluing parameters are those of `D` only propositionally
  -- (`glueParam_segment`): `hb` compares the base components of the class of `u` across both.
  have hD : (D.segmentContractClassEquiv hk a t
      ((D.data.restrict (D.segmentSet k k')).contractClass _ u)).val =
        D.data.contractClass _ u.val :=
    congrArg Subtype.val (segmentContractClassEquiv_contractClass hk a t u)
  have hb : ∀ τ' : (D.segment k k' hk).Flag → ℂ, τ' = D.glueParam a t ∘ Subtype.val →
      ((D.segment k k' hk).data.contractBase _
        ((D.data.restrict (D.segmentSet k k')).contractClass {f | τ' f ≠ 0} u)).val =
      ((D.data.restrict (D.segmentSet k k')).contractBase _
        ((D.data.restrict (D.segmentSet k k')).contractClass
          {f | (D.glueParam a t ∘ Subtype.val) f ≠ 0} u)).val := by
    rintro _ rfl
    rfl
  rw [smul_inv_smul, hD] at hc
  refine Sigma.ext rfl (heq_of_eq ?_)
  rw [TreeCurve.smoothingRestrictMoebius_def, ← hb _ (glueParam_segment hk a t)]
  exact hc.symm

/-- **`glueIncl` of the segment is `glueIncl` of `D` after `segmentIncl`.** For a point `p` of the
normalization of the segment of `D` between `k` and `k'`, the homeomorphism of glued curves of
`TrajectoryDomain.glueSegmentIso` sends the image of `p` under `glueIncl` of the segment to a
point of the glued curve of the segment of the glued domain, which, read in the glued curve of
`D.glue a t h ha` by `TauCeti.NodalGluing.FlagPairData.restrictGluedIncl`, is the image under
`glueIncl` of `D` of the same point `D.segmentIncl k k' hk p` of `D`. -/
theorem restrictGluedIncl_gluedCurveHomeomorph_glueSegmentIso_glueIncl
    (p : Σ _ : (D.segment k k' hk).V, OnePoint ℂ) :
    (D.glue a t h ha).data.restrictGluedIncl
        ((D.glue a t h ha).segmentSet (gluePunctureIndex h ha k) (gluePunctureIndex h ha k'))
        ((glueSegmentIso h ha hks hks' hk).toIso.gluedCurveHomeomorph
          (glueIncl (exists_neckDiscs_segment hk h) (segmentParam_nonneg hk ha) p)) =
      glueIncl h ha (D.segmentIncl k k' hk p) := by
  obtain ⟨u, z⟩ := p
  have key := segmentIncl_glueSegmentIso_mk h ha hks hks' hk u
    (((D.segment k k' hk).glueCoord (D.segmentParam k k' hk a) (t ∘ Subtype.val)
        ((D.data.restrict (D.segmentSet k k')).contractClass _ u) *
      (D.segment k k' hk).smoothingMoebius (D.segment k k' hk).centeredCoord
        ((D.segment k k' hk).glueParam (D.segmentParam k k' hk a) (t ∘ Subtype.val)) u) • z)
  rw [segmentIncl_def, TreeCurve.restrictIncl_def] at key
  -- The components of the segment are those of `D.segmentSet k k'` only up to unfolding the
  -- segment (`toTreeCurve_segment`), so `segmentIncl_mk` is stated here for `u`.
  have hu : D.segmentIncl k k' hk ⟨u, z⟩ = ⟨u.val, z⟩ := segmentIncl_mk hk u z
  rw [hu, glueIncl_mk h ha, glueIncl_mk, NodalGluing.Iso.gluedCurveHomeomorph_mk,
    glueComponentEquiv_def]
  refine (FlagPairData.restrictGluedIncl_mk _).trans ?_
  refine congrArg (Quotient.mk _) (key.trans (Sigma.ext rfl (heq_of_eq ?_)))
  rw [mul_smul, inv_smul_smul, mul_smul, glueParam_segment hk a t]
  have hm := TreeCurve.smoothingRestrictMoebius_smul_smoothingMoebius_smul (C := D.toTreeCurve)
    (Z := D.centeredCoord) (τ := D.glueParam a t) (D.isConvex_segmentSet hk)
    ⟨_, D.cylinders_castPred_mem_segmentSet hk⟩ (D.segmentMarking hk)
    D.det_centeredCoord_ne_zero u z
  rw [← TreeCurve.centeredCoord_restrict] at hm
  exact congrArg (D.glueCoord a t (D.data.contractClass _ u.val) • ·) hm

end TrajectoryDomain

end SymplecticGeometry.Floer

end
