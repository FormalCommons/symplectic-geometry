/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.ChainModel.Cylinder.FaceInterval.Basic
public import SymplecticGeometry.AlgebraicTopology.ChainModel.Cylinder.IncidenceInterval
public import SymplecticGeometry.AlgebraicTopology.ChainModel.IsoOrientation.Basic
import SymplecticGeometry.AlgebraicTopology.SimplicialComplex.OrderedProd.StaircaseProd

/-!
# The orientations of the strata `t × Δ¹` and the faces of the cylinder

Let `X` be a cell, `s` a stratum of `X` and `t` a stratum of the face `X.face s`. The stratum
`interval t` of the cylinder `(X.face s).cylinder` corresponds, under the isomorphism of cells
`PLCell.cylinderFaceIntervalIso X s`, to the stratum `interval t.val` of the
face of `X.cylinder` at `interval s`. This file shows that the identifications
`PLCell.orientationCylinderInterval` of the orientation modules of `t` and of
`interval t` are compatible with this isomorphism and with the identifications
`PLCell.faceOrientationEquiv` of the orientation modules of strata of faces
with those of the strata of the cell, with no sign
(`PLCell.faceOrientationEquiv_cylinderFaceIntervalIso_symm_orientationCylinderInterval`).

The proof follows that of
`PLCell.faceOrientationEquiv_faceProdIso_orientationEquiv_symm_orientationProd_tmul`
for the faces of products of cells. All the maps are combinatorial on functions on finite sets of
vertices: the transport back along `cylinderFaceIntervalIso`, read in `X.cylinder` by
`faceOrientationEquiv`, pushes vertex sets forward along the inclusion of the vertices of
`X.face s` into those of `X`, times the identity of `Fin 2`
(`PLCell.Iso.toFinsetFinsupp_faceOrientationEquiv_orientationEquiv_symm_apply`), and
`orientationCylinderInterval` is the signed staircase product with the edge of `Fin 2`, which
commutes with the inclusions of vertices
(`staircaseProd_mapDomain_map`).

As a corollary, the incidence maps of the cylinder between strata `s × Δ¹` and `t × Δ¹`
(`PLCell.incidence_cylinder_orientationCylinderInterval`) can be read with the
target through the face of the cylinder at `interval t`
(`PLCell.incidence_cylinder_orientationCylinderInterval_eq_faceOrientationEquiv`).

## Main results

* `PLCell.faceOrientationEquiv_cylinderFaceIntervalIso_symm_orientationCylinderInterval`:
  for an orientation `z` of a stratum `t` of `X.face s`, the image of `z` under
  `orientationCylinderInterval t`, transported back along `cylinderFaceIntervalIso X s` and read in
  `X.cylinder` by `faceOrientationEquiv`, is `orientationCylinderInterval t.val` of `z` read in `X`.
* `PLCell.incidence_cylinder_orientationCylinderInterval_eq_faceOrientationEquiv`:
  the incidence map of the cylinder from `interval s` to `interval t`, with the target read through
  the face of `X` at `t`, its cylinder and `cylinderFaceIntervalIso X t`.
* `PLCell.orientationEquiv_cylinderFaceIntervalIso_incidence_cylinder`: the same, read in the
  face of the cylinder at `interval t` and transported to `(X.face t).cylinder`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016], §8.7.1
-/

public section

noncomputable section

open TauCeti AbstractSimplicialComplex OrderedSimplicialChain

namespace SymplecticGeometry

namespace PLCell

universe u

variable {X : PLCell.{u}}

/-- **The orientations of the strata `t × Δ¹` and the faces of the cylinder.** Let `t` be a
stratum of the face of `X` at `s`, and `z` an orientation of `t`. The image of `z` under
`PLCell.orientationCylinderInterval t` of `X.face s`, transported back along
`PLCell.cylinderFaceIntervalIso X s` to the stratum `interval t.val` of the face of `X.cylinder` at
`interval s` and read in `X.cylinder` by `PLCell.faceOrientationEquiv`, is the image under
`PLCell.orientationCylinderInterval t.val` of `z` read in `X` by `PLCell.faceOrientationEquiv`. -/
theorem faceOrientationEquiv_cylinderFaceIntervalIso_symm_orientationCylinderInterval
    (s : X.Idx) (t : (X.face s).Idx) (z : (X.face s).orientation t) :
    X.cylinder.faceOrientationEquiv (CylinderIdx.interval s : X.CylinderIdx)
        ⟨CylinderIdx.interval t.val, CylinderIdx.interval_le_interval_iff.mpr t.property⟩
        (((cylinderFaceIntervalIso X s).orientationEquiv (t := CylinderIdx.interval t)
            (cylinderFaceIntervalIso_idxIso_apply_interval
              (CylinderIdx.interval_le_interval_iff.mpr t.property))).symm
          ((X.face s).orientationCylinderInterval t z)) =
      X.orientationCylinderInterval t.val (X.faceOrientationEquiv s t z) := by
  have hz := toFinsetFinsupp_faceOrientationEquiv (X := X) (s := s) (t := t) z
  refine Subtype.ext (toFinsetFinsupp_injective
    ((Iso.toFinsetFinsupp_faceOrientationEquiv_orientationEquiv_symm_apply _
      cylinder_e_symm_cylinderFaceIntervalIso_val (strictMono_cylinderFaceIntervalVertexEmb X s)
      (cylinderFaceIntervalVertexEmb_trans_faceVertexEmb X s) _ _).trans ?_))
  rw [toFinsetFinsupp_orientationCylinderInterval, toFinsetFinsupp_orientationCylinderInterval, hz,
    ← Finset.map_refl (s := Finset.univ (α := Fin 2)), ← Finsupp.mapDomain_single,
    staircaseProd_mapDomain_map strictMono_faceVertexEmb strictMono_id, Finsupp.mapDomain_single,
    Finset.map_refl]
  -- The two sides differ only in how the type of vertices of `(X.face s).cylinder` is written:
  -- as that type, or as the lexicographic product that it is by definition, as in
  -- `toFinsetFinsupp_orientationCylinderInterval`.
  rfl

/-- **The incidence maps of the cylinder between strata `s × Δ¹`, with the target read through
its face.** For strata `t < s` of a cell `X` with `X.dim s = X.dim t + 1` and an orientation `z`
of `s`, the incidence map of `X.cylinder` from `interval s` to `interval t` sends
`PLCell.orientationCylinderInterval s z` to the orientation of `interval t` obtained from the
image `w` of `z` under the incidence map of `X` by reading `w` in the face of `X` at `t` (inverse
of `PLCell.faceOrientationEquiv` at its top stratum), applying
`PLCell.orientationCylinderInterval ⊤` of that face, transporting back along
`PLCell.cylinderFaceIntervalIso X t` and reading the result in `X.cylinder` by
`PLCell.faceOrientationEquiv`. There is no sign. -/
theorem incidence_cylinder_orientationCylinderInterval_eq_faceOrientationEquiv {s t : X.Idx}
    (hts : t < s) (hdim : X.dim s = X.dim t + 1) (z : X.orientation s) :
    X.cylinder.incidence (CylinderIdx.interval_lt_interval_iff.mpr hts)
        (cylinder_dim_interval_eq_add_one hdim) (X.orientationCylinderInterval s z) =
      X.cylinder.faceOrientationEquiv (CylinderIdx.interval t : X.CylinderIdx) ⊤
        (((cylinderFaceIntervalIso X t).orientationEquiv
            (cylinderFaceIntervalIso_idxIso_apply_interval le_rfl)).symm
          ((X.face t).orientationCylinderInterval ⊤
            ((X.faceOrientationEquiv t ⊤).symm (X.incidence hts hdim z)))) := by
  rw [incidence_cylinder_orientationCylinderInterval]
  exact ((faceOrientationEquiv_cylinderFaceIntervalIso_symm_orientationCylinderInterval t ⊤ _).trans
    (congrArg _ (LinearEquiv.apply_symm_apply _ _))).symm

/-- **The incidence maps of the cylinder between strata `s × Δ¹`, read in the face.** For strata
`t < s` of a cell `X` with `X.dim s = X.dim t + 1`, given here on the strata
`interval t < interval s` of the cylinder, and an orientation `z` of `s`, the image of
`PLCell.orientationCylinderInterval s z` under the incidence map of `X.cylinder` from `interval s`
to `interval t`, read in the face of `X.cylinder` at `interval t` and transported along
`PLCell.cylinderFaceIntervalIso X t`, is `PLCell.orientationCylinderInterval ⊤` of the image of
`z` under the incidence map of `X`, read in the face of `X` at `t`. There is no sign.

The hypotheses are stated on the cylinder, as those of `PLCell.incidence`, so that the lemma
applies where the greatest stratum of the cylinder is written `⊤` rather than `interval ⊤`. -/
theorem orientationEquiv_cylinderFaceIntervalIso_incidence_cylinder {s t : X.Idx}
    (hlt : (CylinderIdx.interval t : X.cylinder.Idx) < CylinderIdx.interval s)
    (hdim : X.cylinder.dim (CylinderIdx.interval s : X.CylinderIdx) =
      X.cylinder.dim (CylinderIdx.interval t : X.CylinderIdx) + 1)
    (z : X.orientation s) :
    (cylinderFaceIntervalIso X t).orientationEquiv cylinderFaceIntervalIso_idxIso_top
        ((X.cylinder.faceOrientationEquiv (CylinderIdx.interval t : X.CylinderIdx) ⊤).symm
          (X.cylinder.incidence hlt hdim (X.orientationCylinderInterval s z))) =
      (X.face t).orientationCylinderInterval ⊤ ((X.faceOrientationEquiv t ⊤).symm
        (X.incidence (CylinderIdx.interval_lt_interval_iff.mp hlt)
          (by simpa only [cylinder_dim_interval, Nat.add_right_cancel_iff] using hdim) z)) := by
  -- `incidence_cylinder_orientationCylinderInterval_eq_faceOrientationEquiv`, with the stratum of
  -- `(X.face t).cylinder` written `interval ⊤`, as in the statement.
  have h : X.cylinder.incidence hlt hdim (X.orientationCylinderInterval s z) =
      X.cylinder.faceOrientationEquiv (CylinderIdx.interval t : X.CylinderIdx) ⊤
        (((cylinderFaceIntervalIso X t).orientationEquiv cylinderFaceIntervalIso_idxIso_top).symm
          ((X.face t).orientationCylinderInterval ⊤ ((X.faceOrientationEquiv t ⊤).symm
            (X.incidence (CylinderIdx.interval_lt_interval_iff.mp hlt)
              (by simpa only [cylinder_dim_interval, Nat.add_right_cancel_iff] using hdim) z)))) :=
    incidence_cylinder_orientationCylinderInterval_eq_faceOrientationEquiv _ _ z
  rw [h, LinearEquiv.symm_apply_apply, LinearEquiv.apply_symm_apply]

end PLCell

end SymplecticGeometry

end
