/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.ChainModel.Cylinder.FaceAtOne
public import SymplecticGeometry.AlgebraicTopology.ChainModel.Cylinder.FaceAtZero
public import SymplecticGeometry.AlgebraicTopology.ChainModel.Cylinder.FaceInterval

/-!
# The ends of the face of the cylinder at `s × Δ¹`

The face of the cylinder `X.cylinder` at `CylinderIdx.interval s` is the cylinder of the face
`X.face s` (`SymplecticGeometry.PLCell.cylinderFaceIntervalIso`). Its faces at the ends, the
strata `t × {0}` for `t ≤ s` and `σ × {1}` for a face `σ` of the subcomplex of `s`, are then
identified with known cells in two ways: as faces of `X.cylinder`, through
`SymplecticGeometry.PLCell.faceFaceIso` and the identifications of the faces of `X.cylinder` at
its ends, or as faces of `(X.face s).cylinder`, through the face of `cylinderFaceIntervalIso`
(`SymplecticGeometry.PLCell.Iso.face`) and the identifications of the faces of
`(X.face s).cylinder` at its ends. This file shows that the two ways agree:

* at `t × {0}`, both identify the face with `X.face t`, the second way followed by
  `faceFaceIso` of `X`;
* at `σ × {1}`, both identify the face with a standard simplex: on the vertices of `σ` for the
  first way, and on those of the face `SymplecticGeometry.PLCell.facePreimage σ` of `X.face s`
  for the second, followed by `SymplecticGeometry.PLCell.stdSimplexCongr` along the bijection
  of their vertices given by `SymplecticGeometry.PLCell.faceVertexEmb` (`Finset.equivMap`).

With `SymplecticGeometry.PLCell.faceFaceIso_comp_cylinderFaceIntervalIso` for the strata
`t × Δ¹`, this covers every face of the face of the cylinder at `s × Δ¹`, as in Pardon's
description of the faces of `X × [0, 1]` [Pardon2016, §8.7].

## Main results

* `SymplecticGeometry.PLCell.faceFaceIso_comp_cylinderFaceAtZeroIso`: the two readings of the
  face at `t × {0}` of the face at `s × Δ¹`.
* `SymplecticGeometry.PLCell.faceFaceIso_comp_cylinderFaceAtOneIso`: the two readings of the face
  at `τ × {1}` of the face at `s × Δ¹`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016], §8.7
-/

public section

universe u

open CategoryTheory TauCeti.SetLike

namespace SymplecticGeometry

namespace PLCell

open CylinderIdx

variable (X : PLCell.{u}) {s : X.Idx}

/-- The face at `t × {0}`, for `t ≤ s`, of the face of `X.cylinder` at `s × Δ¹`, read in two
ways: `faceFaceIso` of `X.cylinder` followed by `cylinderFaceAtZeroIso X t` is the face of
`cylinderFaceIntervalIso X s` at `t × {0}`, followed by `cylinderFaceAtZeroIso` of `X.face s` at
`t` and `faceFaceIso X s t` (after the isomorphism `eqToHom` between the faces of
`(X.face s).cylinder` at the image of `t × {0}` under the map of indices of
`cylinderFaceIntervalIso X s` and at `t × {0}`). -/
@[reassoc]
theorem faceFaceIso_comp_cylinderFaceAtZeroIso {t : X.Idx} (ht : t ≤ s) :
    X.cylinder.faceFaceIso (interval s : X.CylinderIdx)
        ⟨atZero t, atZero_le_interval_iff.mpr ht⟩ ≫ X.cylinderFaceAtZeroIso t =
      (cylinderFaceIntervalIso X s).face ⟨atZero t, atZero_le_interval_iff.mpr ht⟩ ≫
        eqToHom (congrArg (X.face s).cylinder.face
          (cylinderFaceIntervalIso_idxIso_apply_atZero (atZero_le_interval_iff.mpr ht))) ≫
        (X.face s).cylinderFaceAtZeroIso ⟨t, ht⟩ ≫ X.faceFaceIso s ⟨t, ht⟩ := by
  refine ConcreteCategory.hom_ext _ _ fun p => Subtype.ext ?_
  -- The indices of the faces of `X.cylinder` are not found by unification, so they are given.
  rw [comp_apply, comp_apply, comp_apply, comp_apply, cylinderFaceAtZeroIso_apply_coe,
    faceFaceIso_apply_coe X.cylinder (interval s) ⟨atZero t, _⟩ p,
    faceFaceIso_apply_coe X s ⟨t, ht⟩]
  -- The rest is in term mode: `rw` cannot abstract the faces of `X.cylinder` at these indices.
  exact (cylinderFaceIntervalIso_apply_fst_coe p.val).symm.trans
    ((congrArg (fun q : (X.face s).cylinder => q.1.val)
      ((eqToHom_face_apply_coe (cylinderFaceIntervalIso_idxIso_apply_atZero
        (atZero_le_interval_iff.mpr ht)) _).trans (Iso.face_apply_coe _ _ p)).symm).trans
    (congrArg Subtype.val (cylinderFaceAtZeroIso_apply_coe _)).symm)

/-- The face at `σ × {1}`, for a face `σ` of the subcomplex of `s`, of the face of `X.cylinder`
at `s × Δ¹`, read in two ways: `faceFaceIso` of `X.cylinder` followed by
`cylinderFaceAtOneIso σ` is the face of `cylinderFaceIntervalIso X s` at `σ × {1}`, followed by
`cylinderFaceAtOneIso` of `X.face s` at the face `τ = facePreimage σ` of `X.face s` that `σ` is a
copy of, and by `stdSimplexCongr` along the bijection of the vertices of `τ` with those of `σ`
given by `faceVertexEmb` (after the isomorphism `eqToHom` between the faces of
`(X.face s).cylinder` at the image of `σ × {1}` under the map of indices of
`cylinderFaceIntervalIso X s` and at `τ × {1}`). -/
@[reassoc]
theorem faceFaceIso_comp_cylinderFaceAtOneIso {σ : Face X.triangulation.K}
    (hσ : (atOne σ : X.CylinderIdx) ≤ interval s) :
    X.cylinder.faceFaceIso (interval s : X.CylinderIdx) ⟨atOne σ, hσ⟩ ≫
        cylinderFaceAtOneIso σ =
      (cylinderFaceIntervalIso X s).face ⟨atOne σ, hσ⟩ ≫
        eqToHom (congrArg (X.face s).cylinder.face
          (cylinderFaceIntervalIso_idxIso_apply_atOne hσ)) ≫
        cylinderFaceAtOneIso (facePreimage σ.val (atOne_le_interval_iff.mp hσ)) ≫
        stdSimplexCongr (((facePreimage σ.val (atOne_le_interval_iff.mp hσ)).val.equivMap
          (X.faceVertexEmb s)).trans
            (Finset.equivOfEq (map_coe_facePreimage σ.val (atOne_le_interval_iff.mp hσ)))) := by
  refine ConcreteCategory.hom_ext _ _ fun p => ?_
  refine Convexity.StdSimplex.weights_inj.mp (Finsupp.ext fun j => ?_)
  rw [comp_apply, comp_apply, comp_apply, comp_apply, weights_cylinderFaceAtOneIso_apply,
    weights_stdSimplexCongr_apply, weights_cylinderFaceAtOneIso_apply,
    faceFaceIso_apply_coe X.cylinder (interval s) ⟨atOne σ, hσ⟩ p]
  -- Read the coordinates of the face of `X` at `s` in `X`, at the image of the vertex.
  refine Eq.trans ?_ (Finsupp.mapDomain_apply_of_injective (X.faceVertexEmb s).injective _ _)
  rw [face_e_symm_val]
  -- `rw` cannot abstract the faces of `X.cylinder` at these indices, so the rest is in term mode.
  refine congrArg₂ (fun x i => (X.triangulation.e.symm x).val i)
    ((cylinderFaceIntervalIso_apply_fst_coe p.val).symm.trans
      (congrArg (fun q : (X.face s).cylinder => q.1.val)
        ((eqToHom_face_apply_coe (cylinderFaceIntervalIso_idxIso_apply_atOne hσ) _).trans
          (Iso.face_apply_coe _ _ p)).symm)) ?_
  -- The bijection of the vertices of `facePreimage σ` with those of `σ` is `faceVertexEmb`.
  have he : ∀ a, ((((facePreimage σ.val (atOne_le_interval_iff.mp hσ)).val.equivMap
      (X.faceVertexEmb s)).trans (Finset.equivOfEq
        (map_coe_facePreimage σ.val (atOne_le_interval_iff.mp hσ)))) a).val =
      X.faceVertexEmb s a.val := fun a => by simp
  exact (congrArg Subtype.val (Equiv.apply_symm_apply _ j)).symm.trans (he _)

end PLCell

end SymplecticGeometry

end
