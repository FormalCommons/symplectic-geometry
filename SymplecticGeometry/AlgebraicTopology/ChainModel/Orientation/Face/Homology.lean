/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.ChainModel.Orientation.Face.Basic
public import SymplecticGeometry.AlgebraicTopology.ChainModel.Orientation.Homology

/-!
# The orientation modules of the faces of a cell in singular homology

For a cell `X` (`SymplecticGeometry.PLCell`), a stratum `s` of `X` and a stratum `u` of the face
`X.face s`, the isomorphism `SymplecticGeometry.PLCell.faceOrientationEquiv` identifies the
orientation module of `u` in the face with that of `u.val` in `X`. This file shows that, under
the identifications of orientation modules with relative singular homology
(`SymplecticGeometry.PLCell.orientationEquivSingularHomology`), that isomorphism is the map
induced by the inclusion of the pair of the closed stratum of `u` in the face into that of
`u.val` in `X` (`SymplecticGeometry.PLCell.faceClosedStratumPairHom`).

The isomorphism `PLCell.faceOrientationEquiv` is the map of relative top cycles of the simplicial
map (`SymplecticGeometry.OrderedTriangulation.Realizes.simplicialMap`) of the inclusion of
vertices, which realizes the inclusion of the face
(`SymplecticGeometry.PLCell.realizes_faceVertexEmb`;
`SymplecticGeometry.PLCell.faceOrientationEquiv_apply_eq_relativeTopCyclesMap`), and the map of
pairs of polyhedra of that simplicial map is the inclusion of pairs
(`SymplecticGeometry.PLCell.realizationPolyhedronPairMap_faceVertexEmb_simplicialMap_comp`). So
the result follows from
`SymplecticGeometry.PLCell.orientationEquivSingularHomology_relativeTopCyclesMap_of_comp`.

## Main definitions

* `SymplecticGeometry.PLCell.faceClosedStratumPairHom`: the inclusion of the pair of a closed
  stratum of a face into the pair of the same stratum of the cell.

## Main results

* `SymplecticGeometry.PLCell.faceOrientationEquiv_apply_eq_relativeTopCyclesMap`:
  `PLCell.faceOrientationEquiv` is the map of relative top cycles of the simplicial map of
  `PLCell.faceVertexEmb`.
* `SymplecticGeometry.PLCell.orientationEquivSingularHomology_faceOrientationEquiv`: under the
  identifications with singular homology, `PLCell.faceOrientationEquiv` is the map induced by
  `PLCell.faceClosedStratumPairHom`.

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

variable {X : PLCell.{u}}

section Face

variable (X) (s : X.Idx)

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

/-- The simplicial map of the inclusion of the vertices of the face of `X` at `s`
(`PLCell.realizes_faceVertexEmb`) is the inclusion of the subtype of vertices. -/
theorem coe_faceVertexEmb_simplicialMap :
    ⇑(realizes_faceVertexEmb (s := s)).simplicialMap =
      Subtype.val (p := (· ∈ (X.subcomplex s).vertices)) :=
  realizes_faceVertexEmb.coe_simplicialMap.trans (funext faceVertexEmb_apply)

/-- The simplicial map of the inclusion of vertices `PLCell.faceVertexEmb` maps the subcomplex of
a stratum `u` of the face of `X` at `s` into the subcomplex of `u.val` in `X`. -/
theorem map_subcomplex_faceVertexEmb_simplicialMap_le (u : (X.face s).Idx) :
    ((X.face s).subcomplex u).map (realizes_faceVertexEmb (s := s)).simplicialMap ≤
      X.subcomplex u.val :=
  coe_faceVertexEmb_simplicialMap ▸ map_val_restrict_le _ _

/-- The simplicial map of the inclusion of vertices `PLCell.faceVertexEmb` maps the pseudomanifold
boundary of the subcomplex of a stratum `u` of the face of `X` at `s` into that of the subcomplex
of `u.val` in `X`, in every degree. -/
theorem map_pseudomanifoldBoundary_faceVertexEmb_simplicialMap_le (u : (X.face s).Idx)
    (k : ℕ) :
    (((X.face s).subcomplex u).pseudomanifoldBoundary k).map
        (realizes_faceVertexEmb (s := s)).simplicialMap ≤
      (X.subcomplex u.val).pseudomanifoldBoundary k :=
  coe_faceVertexEmb_simplicialMap ▸
    map_val_pseudomanifoldBoundary_restrict_le (vertices_mono (X.subcomplex_mono u.property))

/-- The isomorphism `PLCell.faceOrientationEquiv` of the face of `X` at `s`, at a stratum `u`, is
the map of relative top cycles of the simplicial map of the inclusion of vertices
`PLCell.faceVertexEmb`, read in the orientation modules. -/
theorem faceOrientationEquiv_apply_eq_relativeTopCyclesMap (u : (X.face s).Idx)
    (z : (X.face s).orientation u) :
    X.faceOrientationEquiv s u z = LinearEquiv.ofEq _ _ (orientation_def u.val).symm
      (relativeTopCyclesMap ℤ (map_subcomplex_faceVertexEmb_simplicialMap_le u)
        (map_pseudomanifoldBoundary_faceVertexEmb_simplicialMap_le u (X.dim u.val))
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
      (key _ coe_faceVertexEmb_simplicialMap _ _).symm)

/-- Under the identifications of the pairs of polyhedra of the closed strata with the pairs of
closed strata (`PLCell.realizationPolyhedronPairIso`), the map of pairs of polyhedra of the
simplicial map of the inclusion of vertices `PLCell.faceVertexEmb` is the inclusion of pairs
`PLCell.faceClosedStratumPairHom`. -/
theorem realizationPolyhedronPairMap_faceVertexEmb_simplicialMap_comp
    (u : (X.face s).Idx) :
    realizationPolyhedronPairMap (realizes_faceVertexEmb (s := s)).simplicialMap
        (pseudomanifoldBoundary_le _ _) (pseudomanifoldBoundary_le _ _)
        (map_subcomplex_faceVertexEmb_simplicialMap_le u)
        (map_pseudomanifoldBoundary_faceVertexEmb_simplicialMap_le u (X.dim u.val)) ≫
        (X.realizationPolyhedronPairIso u.val).hom =
      ((X.face s).realizationPolyhedronPairIso u).hom ≫ X.faceClosedStratumPairHom s u := by
  refine closedStratumPair_hom_ext X fun x ↦ ?_
  rw [TopPair.Hom.fst_comp, TopPair.Hom.fst_comp, TopCat.comp_app, TopCat.comp_app,
    realizationPolyhedronPairIso_hom_fst_apply, faceClosedStratumPairHom_fst_apply,
    realizationPolyhedronPairIso_hom_fst_apply, coe_realizationPolyhedronPairMap_fst_apply]
  have hx := ContinuousMap.congr_fun (realizes_faceVertexEmb.comp_e_eq_e_comp_realizationMap
    (f := ⟨Subtype.val, continuous_subtypeVal⟩)) x.val
  simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk, Homeomorph.coe_toContinuousMap] at hx
  -- `rw [hx]` fails: the realized map `Subtype.val` is typed on the subtype that the face is by
  -- definition, so its simplicial map is not type correct at the transparency of `rw`.
  exact congrArg X.triangulation.coord hx.symm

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
  rw [faceOrientationEquiv_apply_eq_relativeTopCyclesMap]
  -- The stratum `u` of the face has the dimension of `u.val` in `X` by definition
  -- (`PLCell.face_dim`, proved by `rfl`), so the change of degree and the cast in the general
  -- statement are identities, which `exact` sees by unfolding; the `show` puts the square in the
  -- degree of the face, where `PLCell.realizationPolyhedronPairIsoOfDimEq_rfl` applies.
  exact orientationEquivSingularHomology_relativeTopCyclesMap_of_comp (X := X.face s) (Y := X)
    (s := u) (t := u.val) rfl (realizes_faceVertexEmb (s := s)).simplicialMap
    (map_subcomplex_faceVertexEmb_simplicialMap_le u)
    (map_pseudomanifoldBoundary_faceVertexEmb_simplicialMap_le u (X.dim u.val))
    (X.faceClosedStratumPairHom s u)
    (show _ = _ ≫ (X.realizationPolyhedronPairIsoOfDimEq u.val rfl).hom by
      rw [realizationPolyhedronPairIsoOfDimEq_rfl]
      exact (realizationPolyhedronPairMap_faceVertexEmb_simplicialMap_comp u).symm) z

end Face

end PLCell

end SymplecticGeometry

end
