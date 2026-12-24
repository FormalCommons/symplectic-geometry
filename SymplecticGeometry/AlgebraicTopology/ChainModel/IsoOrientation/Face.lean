/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.ChainModel.Cell.IsoFace
public import SymplecticGeometry.AlgebraicTopology.ChainModel.IsoOrientation.Basic
public import SymplecticGeometry.AlgebraicTopology.ChainModel.Orientation.Face.Homology
import SymplecticGeometry.AlgebraicTopology.Singular.PairMap

/-!
# Transport of orientations along the faces of an isomorphism of cells

For an isomorphism of cells `e : X ⟶ Y` and a stratum `s` of `X`, the face
`e.face s : X.face s ⟶ Y.face (e.idxIso s)` (`SymplecticGeometry.PLCell.Iso.face`) is the
restriction of `e` to the closed stratum of `s`. This file shows that transporting orientations
along `e.face s` and along `e` agree, once the orientation modules of the faces are read in `X`
and in `Y` by the isomorphisms `SymplecticGeometry.PLCell.faceOrientationEquiv`: the orientation
of a stratum does not depend on the face of the cell in which it is read.

Since `e` is not simplicial, the comparison goes through singular homology. Under the
identifications of orientation modules with relative singular homology
(`SymplecticGeometry.PLCell.orientationEquivSingularHomology`), `PLCell.faceOrientationEquiv` is
the map induced by the inclusion of pairs `SymplecticGeometry.PLCell.faceClosedStratumPairHom`
(`SymplecticGeometry.PLCell.orientationEquivSingularHomology_faceOrientationEquiv`), and the
transport along an isomorphism is the map induced by its map of pairs of closed strata. The two
composites of maps of pairs, the inclusion followed by `e` and the face of `e` followed by the
inclusion, agree pointwise (`SymplecticGeometry.PLCell.Iso.face_apply_coe`).

## Main results

* `SymplecticGeometry.PLCell.Iso.faceOrientationEquiv_orientationEquiv_face`,
  `SymplecticGeometry.PLCell.Iso.orientationEquiv_face_trans_faceOrientationEquiv`: the transport
  along `e.face s`, followed by the isomorphism of the face of `Y`, is the isomorphism of the face
  of `X`, followed by the transport along `e`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016], §8.7.1
-/

public section

noncomputable section

open CategoryTheory Set

universe u

namespace SymplecticGeometry

namespace PLCell

open TauCeti PreAbstractSimplicialComplex AbstractSimplicialComplex

variable {X Y : PLCell.{u}}

namespace Iso

variable (e : X ⟶ Y) (s : X.Idx)

/-- The inclusion of the pair of a closed stratum of the face of `X` at `s` into the pair of the
same stratum of `X`, followed by the map of pairs of `e`, is the map of pairs of the face
`e.face s`, followed by the inclusion of pairs of the face of `Y`. -/
theorem faceClosedStratumPairHom_comp_closedStratumPairHom {u : (X.face s).Idx}
    {t : (Y.face (e.idxIso s)).Idx} (h₁ : (e.face s).idxIso u = t) (h₂ : e.idxIso u.val = t.val) :
    X.faceClosedStratumPairHom s u ≫ e.closedStratumPairHom h₂ =
      (e.face s).closedStratumPairHom h₁ ≫ Y.faceClosedStratumPairHom (e.idxIso s) t :=
  TopPair.ofInclusion_hom_ext fun x ↦ by
    simp only [TopPair.Hom.fst_comp, TopCat.comp_app, closedStratumPairHom_fst_apply,
      faceClosedStratumPairHom_fst_apply]
    exact (face_apply_coe e s x.val).symm

/-- **Transport of orientations along the face of an isomorphism.** For a stratum `u` of the
face of `X` at `s`, transporting an orientation of `u` along the face `e.face s` and reading it
in `Y` by `PLCell.faceOrientationEquiv` is reading it in `X` and transporting it along `e`. The
stratum `t` is given with the equations `(e.face s).idxIso u = t` and `e.idxIso u.val = t.val`;
the second follows from the first by `PLCell.Iso.face_idxIso_apply_coe`. -/
theorem faceOrientationEquiv_orientationEquiv_face {u : (X.face s).Idx}
    {t : (Y.face (e.idxIso s)).Idx} (h₁ : (e.face s).idxIso u = t) (h₂ : e.idxIso u.val = t.val)
    (z : (X.face s).orientation u) :
    Y.faceOrientationEquiv (e.idxIso s) t ((e.face s).orientationEquiv h₁ z) =
      e.orientationEquiv h₂ (X.faceOrientationEquiv s u z) := by
  subst h₁
  have ht : Y.dim ((e.face s).idxIso u).val = X.dim u.val := (e.face s).dim_idxIso u
  apply (Y.orientationEquivSingularHomology ((e.face s).idxIso u).val).injective
  rw [orientationEquivSingularHomology_faceOrientationEquiv,
    orientationEquivSingularHomology_orientationEquiv _ rfl rfl ((e.face s).dim_idxIso u) z,
    orientationEquivSingularHomology_orientationEquiv e h₂ rfl ht (X.faceOrientationEquiv s u z),
    orientationEquivSingularHomology_faceOrientationEquiv]
  -- Move the change of degree of the stratum of `Y` past the inclusion of its face.
  have hnat := ConcreteCategory.congr_hom
    (TopPair.singularHomologyMap_comp_singularHomologyCongrDegreeIso_inv
      (ModuleCat.of (ULift.{u} ℤ) (ULift.{u} ℤ))
      (Y.faceClosedStratumPairHom (e.idxIso s) ((e.face s).idxIso u)) ht)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hnat
  refine (hnat _).symm.trans (congrArg (ModuleCat.Hom.hom _) ?_)
  have hcomp := ConcreteCategory.congr_hom (congrArg
    (TopPair.singularHomologyMap · (ModuleCat.of (ULift.{u} ℤ) (ULift.{u} ℤ)) (X.dim u.val))
    (faceClosedStratumPairHom_comp_closedStratumPairHom e s rfl h₂))
    ((X.face s).orientationEquivSingularHomology u z)
  simp only [TopPair.singularHomologyMap_comp] at hcomp
  simp only [TopPair.singularHomologyCongrDegreeIso_hom, eqToHom_refl, ModuleCat.hom_id,
    LinearMap.id_apply]
  exact hcomp.symm

/-- **Transport of orientations along the face of an isomorphism**, as an equality of linear
isomorphisms `(X.face s).orientation u ≃ₗ[ℤ] Y.orientation t.val`: the transport along
`e.face s` followed by the isomorphism of the face of `Y` is the isomorphism of the face of `X`
followed by the transport along `e`. -/
theorem orientationEquiv_face_trans_faceOrientationEquiv {u : (X.face s).Idx}
    {t : (Y.face (e.idxIso s)).Idx} (h₁ : (e.face s).idxIso u = t) (h₂ : e.idxIso u.val = t.val) :
    ((e.face s).orientationEquiv h₁).trans (Y.faceOrientationEquiv (e.idxIso s) t) =
      (X.faceOrientationEquiv s u).trans (e.orientationEquiv h₂) :=
  LinearEquiv.ext (faceOrientationEquiv_orientationEquiv_face e s h₁ h₂)

end Iso

end PLCell

end SymplecticGeometry

end
