/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.ChainModel.Cell.IsoFace
public import SymplecticGeometry.AlgebraicTopology.ChainModel.IsoOrientation.Basic
import SymplecticGeometry.AlgebraicTopology.SimplicialComplex.AffinePairHomology
import SymplecticGeometry.AlgebraicTopology.SimplicialComplex.RelativeTopCyclesRestrict

/-!
# Transport of orientations along the faces of an isomorphism of cells

For an isomorphism of cells `e : X.Iso Y` and a stratum `s` of `X`, the face
`e.face s : (X.face s).Iso (Y.face (e.idxIso s))` (`SymplecticGeometry.PLCell.Iso.face`) is the
restriction of `e` to the closed stratum of `s`. This file shows that transporting orientations
along `e.face s` and along `e` agree, once the orientation modules of the faces are read in `X`
and in `Y` by the isomorphisms `SymplecticGeometry.PLCell.faceOrientationEquiv`: the orientation
of a stratum does not depend on the face of the cell in which it is read.

Since `e` is not simplicial, the comparison goes through singular homology. The isomorphism
`PLCell.faceOrientationEquiv` of the face of `X` at `s`, at a stratum `u`, is the map of relative
top cycles of the inclusion of vertices (`SymplecticGeometry.PLCell.faceSimplicialMap`;
`SymplecticGeometry.PLCell.faceOrientationEquiv_apply_eq_relativeTopCyclesMap`), and the map of
pairs of polyhedra of that inclusion is the inclusion of pairs
(`SymplecticGeometry.PLCell.realizationPolyhedronPairMap_faceSimplicialMap_comp`). So under
the identifications of orientation modules with relative singular homology
(`SymplecticGeometry.PLCell.orientationEquivSingularHomology`), `PLCell.faceOrientationEquiv` is
the map induced by the
inclusion of the pair of the closed stratum of `u` in the face into that of `u` in `X`
(`SymplecticGeometry.PLCell.faceClosedStratumPairHom`). This uses that the map of pairs of
polyhedra of a simplicial map acts on the singular classes of relative top cycles as its map of
relative top cycles
(`relativeOrderedSimplicialHomologyIsoSingularHomology_hom_relativeTopCyclesMap` in the namespace
`PreAbstractSimplicialComplex`), as in the proof of
`SymplecticGeometry.PLCell.Iso.orientationEquiv_apply_eq_relativeTopCyclesMap_of_comp`. The two
composites of maps of pairs, the inclusion followed by `e` and the face of `e` followed by the
inclusion, agree pointwise (`SymplecticGeometry.PLCell.Iso.face_apply_coe`).

## Main definitions

* `SymplecticGeometry.PLCell.faceSimplicialMap`: the inclusion of the vertices of a face, as a
  simplicial map of the triangulating complexes.
* `SymplecticGeometry.PLCell.faceClosedStratumPairHom`: the inclusion of the pair of a closed
  stratum of a face into the pair of the same stratum of the cell.

## Main results

* `SymplecticGeometry.PLCell.faceOrientationEquiv_apply_eq_relativeTopCyclesMap`:
  `PLCell.faceOrientationEquiv` is the map of relative top cycles of `PLCell.faceSimplicialMap`.
* `SymplecticGeometry.PLCell.orientationEquivSingularHomology_faceOrientationEquiv`: under the
  identifications with singular homology, `PLCell.faceOrientationEquiv` is the map induced by
  `PLCell.faceClosedStratumPairHom`.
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

/-! ### The inclusion of a face, in singular homology -/

section Face

variable (X) (s : X.Idx)

/-- The inclusion of the vertices of the face of `X` at `s` (`PLCell.faceVertexEmb`), as a
simplicial map from the triangulating complex of the face to that of `X`. -/
def faceSimplicialMap :
    SimplicialMap (X.face s).triangulation.K.toPreAbstractSimplicialComplex
      X.triangulation.K.toPreAbstractSimplicialComplex :=
  ⟨X.faceVertexEmb s, fun σ hσ ↦ by
    rw [← Finset.map_eq_image, faceVertexEmb_def]
    exact X.subcomplex_le s
      ((OrderedTriangulation.mem_restrict_K_iff _ _ (X.preimage_Iic s) σ).mp hσ)⟩

/-- The simplicial map `PLCell.faceSimplicialMap` is the inclusion of vertices. -/
@[simp]
theorem coe_faceSimplicialMap : ⇑(X.faceSimplicialMap s) = X.faceVertexEmb s :=
  (rfl)

/-- The inclusion of the pair of the closed stratum of `u` in the face of `X` at `s` into the
pair of the closed stratum of `u.val` in `X`. -/
def faceClosedStratumPairHom (u : (X.face s).Idx) :
    (X.face s).closedStratumPair u ⟶ X.closedStratumPair u.val :=
  TopPair.ofInclusionMap _ _
    ⟨fun x ↦ ⟨x.val.val, face_stratum_le_iff.mp x.property⟩, by fun_prop⟩
    fun x hx ↦ Subtype.coe_lt_coe.mpr hx

/-- On ambient spaces, `PLCell.faceClosedStratumPairHom` is the inclusion. -/
@[simp]
theorem faceClosedStratumPairHom_fst_apply (u : (X.face s).Idx)
    (x : ((X.face s).closedStratumPair u).fst) :
    (TopPair.Hom.fst (X.faceClosedStratumPairHom s u) x).val = x.val.val :=
  congrArg Subtype.val (TopPair.ofInclusionMap_fst_apply _ _ x)

variable {X s}

/-- The simplicial map `PLCell.faceSimplicialMap` is the inclusion of the subtype of vertices. -/
theorem coe_faceSimplicialMap_eq_val :
    ⇑(X.faceSimplicialMap s) = Subtype.val (p := (· ∈ (X.subcomplex s).vertices)) := by
  rw [coe_faceSimplicialMap]
  exact funext faceVertexEmb_apply

/-- The inclusion of vertices `PLCell.faceSimplicialMap` maps the subcomplex of a stratum `u` of
the face of `X` at `s` into the subcomplex of `u.val` in `X`. -/
theorem map_subcomplex_faceSimplicialMap_le (u : (X.face s).Idx) :
    ((X.face s).subcomplex u).map (X.faceSimplicialMap s) ≤ X.subcomplex u.val :=
  coe_faceSimplicialMap_eq_val ▸ map_val_restrict_le _ _

/-- The inclusion of vertices `PLCell.faceSimplicialMap` maps the pseudomanifold boundary of the
subcomplex of a stratum `u` of the face of `X` at `s` into that of the subcomplex of `u.val` in
`X`, in every degree. -/
theorem map_pseudomanifoldBoundary_faceSimplicialMap_le (u : (X.face s).Idx) (k : ℕ) :
    (((X.face s).subcomplex u).pseudomanifoldBoundary k).map (X.faceSimplicialMap s) ≤
      (X.subcomplex u.val).pseudomanifoldBoundary k :=
  coe_faceSimplicialMap_eq_val ▸
    map_val_pseudomanifoldBoundary_restrict_le (vertices_mono (X.subcomplex_mono u.property))

/-- The isomorphism `PLCell.faceOrientationEquiv` of the face of `X` at `s`, at a stratum `u`, is
the map of relative top cycles of the inclusion of vertices `PLCell.faceSimplicialMap`, read in
the orientation modules. -/
theorem faceOrientationEquiv_apply_eq_relativeTopCyclesMap (u : (X.face s).Idx)
    (z : (X.face s).orientation u) :
    X.faceOrientationEquiv s u z = LinearEquiv.ofEq _ _ (orientation_def u.val).symm
      (relativeTopCyclesMap ℤ (map_subcomplex_faceSimplicialMap_le u)
        (map_pseudomanifoldBoundary_faceSimplicialMap_le u (X.dim u.val))
        (LinearEquiv.ofEq _ _ (orientation_def u) z)) := by
  have hS := vertices_mono (X.subcomplex_mono u.property)
  -- Once the map is a variable equal to `Subtype.val`, the two maps of relative top cycles differ
  -- only in the proofs of their containments.
  have key : ∀ (g : (X.face s).triangulation.ι → X.triangulation.ι) (_ : g = Subtype.val)
      (hM : ((X.face s).subcomplex u).map g ≤ X.subcomplex u.val)
      (hB : (((X.face s).subcomplex u).pseudomanifoldBoundary (X.dim u.val)).map g ≤
        (X.subcomplex u.val).pseudomanifoldBoundary (X.dim u.val)),
      relativeTopCyclesMap ℤ hM hB (LinearEquiv.ofEq _ _ (orientation_def u) z) =
        relativeTopCyclesMap ℤ (map_val_restrict_le _ _)
          (map_val_pseudomanifoldBoundary_restrict_le hS)
          (LinearEquiv.ofEq _ _ (orientation_def u) z) := by
    rintro _ rfl _ _
    rfl
  rw [faceOrientationEquiv_def]
  exact congrArg (LinearEquiv.ofEq _ _ (orientation_def u.val).symm)
    ((relativeTopCyclesRestrictEquiv_apply hS _).trans
      (key _ coe_faceSimplicialMap_eq_val _ _).symm)

/-- Under the identifications of the pairs of polyhedra of the closed strata with the pairs of
closed strata (`PLCell.realizationPolyhedronPairIso`), the map of pairs of polyhedra of the
inclusion of vertices `PLCell.faceSimplicialMap` is the inclusion of pairs
`PLCell.faceClosedStratumPairHom`. -/
theorem realizationPolyhedronPairMap_faceSimplicialMap_comp (u : (X.face s).Idx) :
    realizationPolyhedronPairMap (X.faceSimplicialMap s) (pseudomanifoldBoundary_le _ _)
        (pseudomanifoldBoundary_le _ _) (map_subcomplex_faceSimplicialMap_le u)
        (map_pseudomanifoldBoundary_faceSimplicialMap_le u (X.dim u.val)) ≫
        (X.realizationPolyhedronPairIso u.val).hom =
      ((X.face s).realizationPolyhedronPairIso u).hom ≫ X.faceClosedStratumPairHom s u := by
  refine closedStratumPair_hom_ext X fun x ↦ ?_
  rw [TopPair.Hom.fst_comp, TopPair.Hom.fst_comp, TopCat.comp_app, TopCat.comp_app,
    realizationPolyhedronPairIso_hom_fst_apply, faceClosedStratumPairHom_fst_apply,
    realizationPolyhedronPairIso_hom_fst_apply, coe_realizationPolyhedronPairMap_fst_apply,
    Homeomorph.symm_apply_apply, SimplicialMap.realizationMap_val, symm_face_e_val,
    coe_faceSimplicialMap]

/-- **The isomorphism of a face in singular homology.** Under the identifications of the
orientation modules with relative singular homology, the isomorphism
`PLCell.faceOrientationEquiv` of the face of `X` at `s`, at a stratum `u`, is the map of singular
homology induced by the inclusion of pairs `PLCell.faceClosedStratumPairHom`. -/
theorem orientationEquivSingularHomology_faceOrientationEquiv {u : (X.face s).Idx}
    (z : (X.face s).orientation u) :
    X.orientationEquivSingularHomology u.val (X.faceOrientationEquiv s u z) =
      (TopPair.singularHomologyMap (X.faceClosedStratumPairHom s u)
          (ModuleCat.of (ULift.{u} ℤ) (ULift.{u} ℤ)) (X.dim u.val)).hom
        ((X.face s).orientationEquivSingularHomology u z) := by
  -- The map of pairs of polyhedra of the inclusion of vertices, read in the pairs of closed
  -- strata, is the inclusion of pairs.
  have hmap : ∀ y, (TopPair.singularHomologyMap (X.realizationPolyhedronPairIso u.val).hom
        (ModuleCat.of (ULift.{u} ℤ) (ULift.{u} ℤ)) (X.dim u.val)).hom
        ((TopPair.singularHomologyMap (realizationPolyhedronPairMap (X.faceSimplicialMap s)
          (pseudomanifoldBoundary_le _ _) (pseudomanifoldBoundary_le _ _)
          (map_subcomplex_faceSimplicialMap_le u)
          (map_pseudomanifoldBoundary_faceSimplicialMap_le u (X.dim u.val)))
          (ModuleCat.of (ULift.{u} ℤ) (ULift.{u} ℤ)) (X.dim u.val)).hom y) =
      (TopPair.singularHomologyMap (X.faceClosedStratumPairHom s u)
        (ModuleCat.of (ULift.{u} ℤ) (ULift.{u} ℤ)) (X.dim u.val)).hom
        ((TopPair.singularHomologyMap ((X.face s).realizationPolyhedronPairIso u).hom
          (ModuleCat.of (ULift.{u} ℤ) (ULift.{u} ℤ)) (X.dim u.val)).hom y) := fun y ↦ by
    rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, ← TopPair.singularHomologyMap_comp,
      realizationPolyhedronPairMap_faceSimplicialMap_comp]
    exact ConcreteCategory.congr_hom (TopPair.singularHomologyMap_comp ..) y
  rw [faceOrientationEquiv_apply_eq_relativeTopCyclesMap, orientationEquivSingularHomology_apply,
    ← LinearEquiv.ofEq_symm (orientation_def u.val), LinearEquiv.apply_symm_apply,
    orientationEquivSingularHomology_apply]
  exact (congrArg (ModuleCat.Hom.hom _)
    (relativeOrderedSimplicialHomologyIsoSingularHomology_hom_relativeTopCyclesMap
      ((X.face s).subcomplex_le u) (X.subcomplex_le u.val)
      (fun _ hσ ↦ ((X.face s).isPseudomanifold u).isPure.card_le hσ)
      (fun _ hσ ↦ (X.isPseudomanifold u.val).isPure.card_le hσ) _ _ _ _)).trans (hmap _)

end Face

namespace Iso

variable (e : X.Iso Y) (s : X.Idx)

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
  simp only [TopPair.singularHomologyCongrDegreeIso_inv]
  have hnat := ConcreteCategory.congr_hom (eqToHom_naturality (fun k ↦ TopPair.singularHomologyMap
    (Y.faceClosedStratumPairHom (e.idxIso s) ((e.face s).idxIso u))
    (ModuleCat.of (ULift.{u} ℤ) (ULift.{u} ℤ)) k) ht.symm)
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
