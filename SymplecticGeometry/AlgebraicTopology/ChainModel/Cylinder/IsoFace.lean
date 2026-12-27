/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.ChainModel.Cylinder.FaceAtOne
public import SymplecticGeometry.AlgebraicTopology.ChainModel.Cylinder.FaceAtZero
public import SymplecticGeometry.AlgebraicTopology.ChainModel.Cylinder.FaceInterval.Basic
public import SymplecticGeometry.AlgebraicTopology.ChainModel.Cylinder.Iso

/-!
# The faces of the cylinder of an isomorphism of cells

Let `f : X ⟶ Y` be an isomorphism of cells realized by an equivalence `e` of the vertices of the
triangulations, and `SymplecticGeometry.PLCell.Iso.cylinder f e he` its cylinder, which sends
`(x, t)` to `(f x, t)`. The faces of the cylinders of `X` and `Y` are identified with known cells:
the face at `s × {0}` with the face of the cell at `s`
(`SymplecticGeometry.PLCell.cylinderFaceAtZeroIso`), the face at `σ × {1}` with the standard
simplex on the vertices of `σ` (`SymplecticGeometry.PLCell.cylinderFaceAtOneIso`), and the face
at `s × Δ¹` with the cylinder of the face of the cell at `s`
(`SymplecticGeometry.PLCell.cylinderFaceIntervalIso`). This file shows that, through these
identifications, the faces of the cylinder of `f` are:

* at `s × {0}`, the face `SymplecticGeometry.PLCell.Iso.face f s` of `f`;
* at `σ × {1}`, the isomorphism `SymplecticGeometry.PLCell.stdSimplexCongr` of standard simplices
  along the bijection of the vertices of `σ` with those of `e '' σ` given by `e`;
* at `s × Δ¹`, the cylinder of the face of `f` at `s`, realized by the restriction
  `SymplecticGeometry.PLCell.Iso.faceVertexEquiv` of `e` to the vertices of the face.

At the greatest stratum `⊤ × Δ¹`, the identification of the face of `X.cylinder` with the
cylinder of `X.face ⊤`, followed by the cylinder of `SymplecticGeometry.PLCell.faceTopIso`, is
`faceTopIso` of `X.cylinder`. This is the counterpart, for any cell, of
`SymplecticGeometry.PLCell.cylinderFaceIntervalSimplexIso_top_comp_eqToHom` for the standard
simplex.

These are the faces of `X × [0, 1]` in Pardon's description [Pardon2016, §8.7].

## Main results

* `SymplecticGeometry.PLCell.Iso.cylinder_face_atZero_comp_cylinderFaceAtZeroIso`,
  `SymplecticGeometry.PLCell.Iso.cylinder_face_atOne_comp_cylinderFaceAtOneIso`,
  `SymplecticGeometry.PLCell.Iso.cylinder_face_interval_comp_cylinderFaceIntervalIso`: the faces
  of the cylinder of `f` at `s × {0}`, `σ × {1}` and `s × Δ¹`.
* `SymplecticGeometry.PLCell.cylinderFaceIntervalIso_top_comp_cylinder_faceTopIso`: the face of
  the cylinder of `X` at the greatest stratum.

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

variable {X Y : PLCell.{u}}

namespace Iso

variable (f : X ⟶ Y) (e : X.triangulation.ι ≃ Y.triangulation.ι)
  (he : X.triangulation.Realizes Y.triangulation e f)

/-- The face of the cylinder of `f` at `s × {0}`: followed by the identification
`cylinderFaceAtZeroIso` of the face of `Y.cylinder` at `f.idxIso s × {0}` with `Y.face (f.idxIso s)`
(after the isomorphism `eqToHom` along `cylinder_idxIso_atZero`), it is the identification
`cylinderFaceAtZeroIso` of the face of `X.cylinder` at `s × {0}` with `X.face s`, followed by the
face of `f` at `s`. -/
@[reassoc]
theorem cylinder_face_atZero_comp_cylinderFaceAtZeroIso (s : X.Idx) :
    (cylinder f e he).face (atZero s : X.CylinderIdx) ≫
        eqToHom (congrArg Y.cylinder.face (cylinder_idxIso_atZero f e he s)) ≫
        Y.cylinderFaceAtZeroIso (Iso.idxIso f s) =
      X.cylinderFaceAtZeroIso s ≫ Iso.face f s := by
  refine ConcreteCategory.hom_ext _ _ fun p => Subtype.ext ?_
  simp [eqToHom_face_apply_coe (X := Y.cylinder) (cylinder_idxIso_atZero f e he s),
    face_apply_coe (cylinder f e he) (atZero s : X.CylinderIdx) p]

/-- The face of the cylinder of `f` at `σ × {1}`: followed by the identification
`cylinderFaceAtOneIso` of the face of `Y.cylinder` at `faceOrderIso f e he σ × {1}` with the
standard simplex on its vertices (after the isomorphism `eqToHom` along `cylinder_idxIso_atOne`),
it is the identification `cylinderFaceAtOneIso σ` of the face of `X.cylinder` at `σ × {1}` with
the standard simplex on the vertices of `σ`, followed by `stdSimplexCongr` along the bijection of
the vertices of `σ` with those of `faceOrderIso f e he σ` given by `e`. -/
@[reassoc]
theorem cylinder_face_atOne_comp_cylinderFaceAtOneIso (σ : Face X.triangulation.K) :
    (cylinder f e he).face (atOne σ : X.CylinderIdx) ≫
        eqToHom (congrArg Y.cylinder.face (cylinder_idxIso_atOne f e he σ)) ≫
        cylinderFaceAtOneIso (faceOrderIso f e he σ) =
      cylinderFaceAtOneIso σ ≫ stdSimplexCongr ((σ.val.equivMap e.toEmbedding).trans
        (Finset.equivOfEq (faceOrderIso_apply_val f e he σ).symm)) := by
  refine ConcreteCategory.hom_ext _ _ fun p => ?_
  refine Convexity.StdSimplex.weights_inj.mp (Finsupp.ext fun j => ?_)
  obtain ⟨a, rfl⟩ := ((σ.val.equivMap e.toEmbedding).trans
    (Finset.equivOfEq (faceOrderIso_apply_val f e he σ).symm)).surjective j
  rw [comp_apply, comp_apply, comp_apply, weights_cylinderFaceAtOneIso_apply,
    weights_stdSimplexCongr_apply, weights_cylinderFaceAtOneIso_apply,
    eqToHom_face_apply_coe (cylinder_idxIso_atOne f e he σ), face_apply_coe, fst_cylinder_apply,
    OrderedTriangulation.realizes_iff.mp he, Equiv.symm_apply_apply]
  -- The bijection of the vertices sends `a` to `e a`, at which `mapDomain e` reads the weight
  -- at `a`.
  simp

/-- The face of the cylinder of `f` at `s × Δ¹`: followed by the identification
`cylinderFaceIntervalIso` of the face of `Y.cylinder` at `f.idxIso s × Δ¹` with the cylinder of
`Y.face (f.idxIso s)` (after the isomorphism `eqToHom` along `cylinder_idxIso_interval`), it is
the identification `cylinderFaceIntervalIso X s` of the face of `X.cylinder` at `s × Δ¹` with the
cylinder of `X.face s`, followed by the cylinder of the face of `f` at `s`, realized by the
restriction `faceVertexEquiv f e he s` of `e`. -/
@[reassoc]
theorem cylinder_face_interval_comp_cylinderFaceIntervalIso (s : X.Idx) :
    (cylinder f e he).face (interval s : X.CylinderIdx) ≫
        eqToHom (congrArg Y.cylinder.face (cylinder_idxIso_interval f e he s)) ≫
        cylinderFaceIntervalIso Y (Iso.idxIso f s) =
      cylinderFaceIntervalIso X s ≫
        cylinder (Iso.face f s) (faceVertexEquiv f e he s) (realizes_face f e he s) := by
  refine ConcreteCategory.hom_ext _ _ fun p => Prod.ext (Subtype.ext ?_) ?_ <;>
    simp [eqToHom_face_apply_coe (X := Y.cylinder) (cylinder_idxIso_interval f e he s),
      face_apply_coe (cylinder f e he) (interval s : X.CylinderIdx) p]

end Iso

variable (X) in
/-- At the greatest stratum `⊤ × Δ¹`: the identification `cylinderFaceIntervalIso X ⊤` of the
face of `X.cylinder` with the cylinder of `X.face ⊤`, followed by the cylinder of
`X.faceTopIso`, realized by `faceTopVertexEquiv`, is the isomorphism `faceTopIso` from the face
of `X.cylinder` at its greatest stratum to `X.cylinder`. -/
theorem cylinderFaceIntervalIso_top_comp_cylinder_faceTopIso :
    cylinderFaceIntervalIso X ⊤ ≫
        Iso.cylinder X.faceTopIso X.faceTopVertexEquiv
          (by rw [coe_faceTopVertexEquiv]; exact X.realizes_faceTopIso) =
      X.cylinder.faceTopIso := by
  refine ConcreteCategory.hom_ext _ _ fun p => ?_
  rw [comp_apply, Iso.cylinder_apply, coe_faceTopIso, cylinderFaceIntervalIso_apply_fst_coe,
    cylinderFaceIntervalIso_apply_snd]
  -- `faceTopIso` of `X.cylinder` is read at the face at `⊤`, which is the face at `interval ⊤`
  -- only up to unfolding `cylinder_top`; `erw` sees through it.
  erw [coe_faceTopIso]
  exact Prod.mk.eta

end PLCell

end SymplecticGeometry

end
