/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Trajectory.Glue.Punctures
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Trajectory.Segment
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Trajectory.Glue.Segment.Param
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Trajectory.Glue.Cylinders
import SymplecticGeometry.AlgebraicGeometry.Curves.NodalGluing.ContractNodes.Restrict

/-!
# The segment set of the glued trajectory domain

Let `D` be a trajectory domain and `D.glue a t h ha` the glued trajectory domain of
`Glue/Basic.lean`, for parameters `a ≥ 0` at the breaks and `t` at the nodes. Its components are
the classes of components of `D` joined by the nodes with nonzero gluing parameter
(`TrajectoryDomain.glueComponentEquiv`). For punctures `k` and `k'` of `D` that survive the
gluing (`TrajectoryDomain.PunctureSurvives`), this file identifies the components of the segment
of the glued domain between the punctures `gluePunctureIndex h ha k` and
`gluePunctureIndex h ha k'` that they become: they are the classes of the components of the
segment of `D` between `k` and `k'`.

The class of a component `v` is attached to the glued cylinder `glueCylinderIndex h ha i`, where
`i` is the cylinder of `D` to which `v` is attached (`TrajectoryDomain.attachedIndex_glue`, in
`Glue/Cylinders.lean`). No glued break sits at a surviving puncture, so the map of cylinders
places a cylinder before or after a surviving puncture as `D` does
(`TrajectoryDomain.val_gluePunctureIndex_le_glueCylinderIndex_iff` and
`TrajectoryDomain.glueCylinderIndex_lt_val_gluePunctureIndex_iff`, in `Glue/Punctures.lean`).
The segment of `D` between surviving punctures is a union of classes
(`TrajectoryDomain.fst_mem_segmentSet_iff_of_glueParam_ne_zero`, in `Glue/Segment/Param.lean`),
so its set of classes, carried to the glued domain, is the segment set of the glued domain. That
set of classes is the one to which `TreeCurve.smoothingRestrictIso` restricts the smoothed tree.

## Main results

* `SymplecticGeometry.Floer.TrajectoryDomain.glueComponentEquiv_contractClass_mem_segmentSet_iff`:
  the class of `v` lies in the segment of the glued domain exactly when `v` lies in the segment of
  `D`.
* `SymplecticGeometry.Floer.TrajectoryDomain.segmentSet_glue`: the segment set of the glued domain
  is the image of the classes of the segment set of `D`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Appendix C, §C.1.
-/

public noncomputable section

open Set TauCeti NodalGluing SymplecticGeometry.StableCurve

namespace SymplecticGeometry.Floer

namespace TrajectoryDomain

variable {D : TrajectoryDomain} {a : Fin D.length → ℝ} {t : D.Flag → ℂ}
  (h : ∃ r, D.NeckDiscs D.centeredCoord D.specialVector (D.glueParam a t) r) (ha : 0 ≤ a)

/-- **The classes in the segment of the glued domain.** For punctures `k` and `k'` of `D` that
survive the gluing, the class of a component `v` of `D` lies in the segment of the glued domain
between the punctures that `k` and `k'` become exactly when `v` lies in the segment of `D` between
`k` and `k'`. -/
theorem glueComponentEquiv_contractClass_mem_segmentSet_iff {k k' : Fin (D.length + 2)}
    (hk : PunctureSurvives a k) (hk' : PunctureSurvives a k') {v : D.V} :
    glueComponentEquiv h ha (D.data.contractClass _ v) ∈
        (D.glue a t h ha).segmentSet (gluePunctureIndex h ha k) (gluePunctureIndex h ha k') ↔
      v ∈ D.segmentSet k k' := by
  rw [mem_segmentSet_iff, mem_segmentSet_iff, attachedIndex_glue,
    val_gluePunctureIndex_le_glueCylinderIndex_iff h ha hk,
    glueCylinderIndex_lt_val_gluePunctureIndex_iff h ha hk']

/-- **The segment set of the glued domain.** For punctures `k` and `k'` of `D` that survive the
gluing, the components of the segment of the glued domain between the punctures that `k` and `k'`
become are the classes of the components of the segment of `D` between `k` and `k'`. -/
theorem segmentSet_glue {k k' : Fin (D.length + 2)} (hk : PunctureSurvives a k)
    (hk' : PunctureSurvives a k') :
    (D.glue a t h ha).segmentSet (gluePunctureIndex h ha k) (gluePunctureIndex h ha k') =
      glueComponentEquiv h ha '' (D.data.contractClass _ '' D.segmentSet k k') := by
  ext x
  obtain ⟨c, rfl⟩ := (glueComponentEquiv h ha).surjective x
  obtain ⟨v, rfl⟩ := D.data.contractClass_surjective _ c
  rw [glueComponentEquiv_contractClass_mem_segmentSet_iff h ha hk hk',
    (glueComponentEquiv h ha).injective.mem_set_image, ← mem_preimage,
    FlagPairData.contractClass_preimage_image
      fun _ hf ↦ fst_mem_segmentSet_iff_of_glueParam_ne_zero hk hk' hf]

end TrajectoryDomain

end SymplecticGeometry.Floer

end
