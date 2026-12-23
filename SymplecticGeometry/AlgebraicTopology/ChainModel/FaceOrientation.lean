/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.ChainModel.Incidence
public import SymplecticGeometry.AlgebraicTopology.SimplicialComplex.RelativeTopCyclesRestrict
import SymplecticGeometry.Data.Finsupp.Basic

/-!
# The orientation modules of the strata of a face of a cell

Let `X` be a cell (`SymplecticGeometry.PLCell`) and `s` a stratum of `X`. A stratum `t` of the
face `X.face s` is a stratum `t.val ≤ s` of `X`; its subcomplex in the face is the subcomplex of
`t.val` in `X`, restricted to the vertices of the subcomplex of `s`, and its dimension is that of
`t.val` (`SymplecticGeometry.PLCell.face_subcomplex`, `SymplecticGeometry.PLCell.face_dim`).
Since those vertices contain every vertex of the subcomplex of `t.val`, the orientation module of
`t` in the face and that of `t.val` in `X` are isomorphic
(`SymplecticGeometry.PLCell.faceOrientationEquiv`), by
`PreAbstractSimplicialComplex.relativeTopCyclesRestrictEquiv`. On functions on finite sets of
vertices (`TauCeti.OrderedSimplicialChain.toFinsetFinsupp`), the isomorphism keeps the coefficient
of each simplex and maps its vertex set into the vertices of `X` along
`SymplecticGeometry.PLCell.faceVertexEmb`.

The isomorphism commutes with the incidence maps (`SymplecticGeometry.PLCell.incidence`) of the
face and of `X`. On functions on finite sets of vertices, the incidence map is the face operator
`TauCeti.IntervalDiagram.flagFaceSum` followed by `Finsupp.filter`; the face operator commutes
with the pushforward along the order embedding of the vertices
(`TauCeti.IntervalDiagram.flagFaceSum_mapDomain_map`), and filtering commutes with the pushforward
(`Finsupp.filter_mapDomain`) since a simplex of the face lies in the subcomplex of a stratum of
the face exactly when its image lies in the subcomplex of that stratum in `X`
(`SymplecticGeometry.PLCell.mem_face_subcomplex_iff`).

For a face of a face, the composite of the two isomorphisms maps vertex sets into the vertices
of `X` along the composite of the two inclusions of vertices. That composite factors through the
vertices of the face of `X` at the same stratum, along
`SymplecticGeometry.PLCell.faceFaceVertexEmb`, of which the isomorphism of cells
`SymplecticGeometry.PLCell.faceFaceIso` is the realization
(`SymplecticGeometry.PLCell.face_e_symm_faceFaceIso_val`). So the composite agrees with the
isomorphism of that face of `X` on functions on finite sets of vertices of `X` exactly when this
vertex map carries one function to the other. The comparison has to go through a map of vertices,
since the vertices of the face of the face and those of the face of `X` at the same stratum are
two different types, which are not equal by definition even where every body is visible.

This is general chain-model infrastructure: it lets orientation data and incidence signs of a
cell be computed on any face that contains the strata involved.

## Main definitions

* `SymplecticGeometry.PLCell.faceOrientationEquiv`: the isomorphism between the orientation module
  of a stratum of a face of `X` and the orientation module of the same stratum of `X`.

## Main results

* `SymplecticGeometry.PLCell.toFinsetFinsupp_faceOrientationEquiv`: the isomorphism, on functions
  on finite sets of vertices.
* `SymplecticGeometry.PLCell.faceOrientationEquiv_incidence`: the isomorphism commutes with the
  incidence maps of the face and of `X`.
* `SymplecticGeometry.PLCell.toFinsetFinsupp_faceOrientationEquiv_faceOrientationEquiv`: the
  composite of the isomorphisms of a face of a face and of that face, on functions on finite sets
  of vertices.
* `SymplecticGeometry.PLCell.toFinsetFinsupp_faceOrientationEquiv_faceFaceIso_iff`: that
  composite and the isomorphism of the corresponding face of `X` agree on functions on finite
  sets of vertices of `X` exactly when `PLCell.faceFaceVertexEmb`, of which `PLCell.faceFaceIso`
  is the realization (`PLCell.face_e_symm_faceFaceIso_val`), carries one
  function to the other.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016], §8.7.1, §8.7.2
-/

public section

noncomputable section

open PreAbstractSimplicialComplex TauCeti TauCeti.OrderedSimplicialChain

namespace SymplecticGeometry

namespace PLCell

universe u

variable (X : PLCell.{u}) (s : X.Idx)

/-- The orientation module of a stratum `t` of the face of a cell `X` at `s` is isomorphic to the
orientation module of `t` as a stratum of `X`. Both are relative top cycles of dimension
`X.dim t.val`, of the subcomplex of `t.val` restricted to the vertices of the subcomplex of `s`
and of the subcomplex of `t.val`; the isomorphism is the chain map of the inclusion of vertices
(`PreAbstractSimplicialComplex.relativeTopCyclesRestrictEquiv`), and keeps the coefficient of each
simplex (`PLCell.toFinsetFinsupp_faceOrientationEquiv`). -/
def faceOrientationEquiv (t : (X.face s).Idx) :
    (X.face s).orientation t ≃ₗ[ℤ] X.orientation t.val :=
  -- The subcomplex and the dimension of `t` in the face are those of `face_subcomplex` and
  -- `face_dim` by definition; they are matched by unification, since a rewrite would change the
  -- type of the chains.
  (LinearEquiv.ofEq _ _ (orientation_def t)).trans <|
    (relativeTopCyclesRestrictEquiv (X.subcomplex t.val) (X.subcomplex s).vertices ℤ
      (vertices_mono (X.subcomplex_mono t.property)) (X.dim t.val)).trans
      (LinearEquiv.ofEq _ _ (orientation_def t.val).symm)

/-- `PLCell.faceOrientationEquiv` unfolded: the isomorphism
`PreAbstractSimplicialComplex.relativeTopCyclesRestrictEquiv` of relative top cycles, read in the
orientation modules. -/
theorem faceOrientationEquiv_def (t : (X.face s).Idx) :
    X.faceOrientationEquiv s t =
      (LinearEquiv.ofEq _ _ (orientation_def t)).trans
        ((relativeTopCyclesRestrictEquiv (X.subcomplex t.val) (X.subcomplex s).vertices ℤ
          (vertices_mono (X.subcomplex_mono t.property)) (X.dim t.val)).trans
          (LinearEquiv.ofEq _ _ (orientation_def t.val).symm)) :=
  (rfl)

variable {X s}

/-- On functions on finite sets of vertices, `PLCell.faceOrientationEquiv` keeps the coefficient of
each simplex and maps its vertex set into the vertices of `X`. -/
theorem toFinsetFinsupp_faceOrientationEquiv {t : (X.face s).Idx}
    (z : (X.face s).orientation t) :
    toFinsetFinsupp ℤ (X.dim t.val) (X.faceOrientationEquiv s t z).val =
      Finsupp.mapDomain (Finset.map (X.faceVertexEmb s))
        (toFinsetFinsupp ℤ ((X.face s).dim t) z.val) := by
  rw [faceVertexEmb_def]
  -- `faceOrientationEquiv` is `relativeTopCyclesRestrictEquiv` between two `LinearEquiv.ofEq`,
  -- which keep the underlying chain, and `relativeTopCyclesRestrictEquiv` is
  -- `relativeTopCyclesMap`; the chains of `z` have the types of the restricted complex by
  -- definition (`face_subcomplex`, `face_dim`), so a rewrite does not apply.
  have hS := vertices_mono (X.subcomplex_mono t.property)
  let z' := LinearEquiv.ofEq _ _ (orientation_def t) z
  exact (congrArg (fun y ↦ toFinsetFinsupp ℤ _ (Subtype.val y))
    (relativeTopCyclesRestrictEquiv_apply hS z')).trans <|
    (toFinsetFinsupp_relativeTopCyclesMap_apply (f := Subtype.val)
      (fun _ _ ↦ (Set.subtypeVal_strictMono _).strictMonoOn _) _
      (map_val_pseudomanifoldBoundary_restrict_le hS) z').trans <|
    congrArg (Finsupp.mapDomain · _) (funext fun σ ↦ (Finset.map_eq_image (.subtype _) σ).symm)

/-- The isomorphism `PLCell.faceOrientationEquiv` commutes with the incidence maps: for strata
`t' < t` of the face of `X` at `s` with `(X.face s).dim t = (X.face s).dim t' + 1`, the incidence
map of the face from `t` to `t'` followed by the isomorphism at `t'` is the isomorphism at `t`
followed by the incidence map of `X` from `t.val` to `t'.val`. -/
theorem faceOrientationEquiv_incidence {t t' : (X.face s).Idx} (hts : t' < t)
    (hdim : (X.face s).dim t = (X.face s).dim t' + 1) (z : (X.face s).orientation t) :
    X.faceOrientationEquiv s t' ((X.face s).incidence hts hdim z) =
      X.incidence (Subtype.coe_lt_coe.mpr hts) (by rwa [face_dim, face_dim] at hdim)
        (X.faceOrientationEquiv s t z) := by
  classical
  refine Subtype.ext (toFinsetFinsupp_injective ?_)
  rw [toFinsetFinsupp_faceOrientationEquiv, toFinsetFinsupp_incidence, toFinsetFinsupp_incidence,
    toFinsetFinsupp_faceOrientationEquiv,
    IntervalDiagram.flagFaceSum_mapDomain_map _ fun σ _ =>
      (strictMono_faceVertexEmb (X := X) (s := s)).strictMonoOn σ,
    Finsupp.filter_mapDomain]
  simp_rw [mem_face_subcomplex_iff]

/-! ### Faces of faces -/

/-- On functions on finite sets of vertices, the isomorphism of a stratum `u` of the face at `t`
of the face of `X` at `s`, followed by the isomorphism of `u.val`, keeps the coefficient of each
simplex and maps its vertex set into the vertices of `X` along the two inclusions of vertices. -/
theorem toFinsetFinsupp_faceOrientationEquiv_faceOrientationEquiv {t : (X.face s).Idx}
    {u : ((X.face s).face t).Idx} (z : ((X.face s).face t).orientation u) :
    toFinsetFinsupp ℤ (X.dim u.val.val)
        (X.faceOrientationEquiv s u.val ((X.face s).faceOrientationEquiv t u z)).val =
      Finsupp.mapDomain (Finset.map (((X.face s).faceVertexEmb t).trans (X.faceVertexEmb s)))
        (toFinsetFinsupp ℤ (((X.face s).face t).dim u) z.val) := by
  rw [toFinsetFinsupp_faceOrientationEquiv, toFinsetFinsupp_faceOrientationEquiv,
    ← Finsupp.mapDomain_comp]
  exact congrArg (Finsupp.mapDomain · _) (funext (Finset.map_map _ _))

/-- On functions on finite sets of vertices, the isomorphism of a stratum `u` of the face at `t`
of the face of `X` at `s`, followed by the isomorphism of `u.val`, factors through the vertices
of the face of `X` at `t.val`: it maps vertex sets into those along
`PLCell.faceFaceVertexEmb`, of which `PLCell.faceFaceIso` is the realization
(`PLCell.face_e_symm_faceFaceIso_val`), and then into the
vertices of `X`. -/
theorem toFinsetFinsupp_faceOrientationEquiv_faceOrientationEquiv_eq_mapDomain_faceFaceVertexEmb
    {t : (X.face s).Idx} {u : ((X.face s).face t).Idx} (z : ((X.face s).face t).orientation u) :
    toFinsetFinsupp ℤ (X.dim u.val.val)
        (X.faceOrientationEquiv s u.val ((X.face s).faceOrientationEquiv t u z)).val =
      Finsupp.mapDomain (Finset.map (X.faceVertexEmb t.val))
        (Finsupp.mapDomain (Finset.map (X.faceFaceVertexEmb s t))
          (toFinsetFinsupp ℤ (((X.face s).face t).dim u) z.val)) := by
  rw [toFinsetFinsupp_faceOrientationEquiv_faceOrientationEquiv,
    ← faceFaceVertexEmb_trans_faceVertexEmb, ← Finsupp.mapDomain_comp]
  exact congrArg (Finsupp.mapDomain · _) (funext fun σ => (Finset.map_map _ _ σ).symm)

/-- The isomorphisms `PLCell.faceOrientationEquiv` are compatible with the isomorphism
`PLCell.faceFaceIso` from the face at `t` of the face of `X` at `s` to the face of `X` at
`t.val`. Let `u` be a stratum of the face of the face, `z` an element of its orientation module,
and `w` an element of the orientation module of the face of `X` at `t.val` at the stratum
`(X.faceFaceIso s t).idxIso u`. The image of `z` under the isomorphisms of the two faces and the
image of `w` under the isomorphism of the face at `t.val` have the same function on finite sets
of vertices of `X` exactly when the function of `z`, with its vertex sets mapped into the
vertices of the face at `t.val` along `PLCell.faceFaceVertexEmb`, of which
`PLCell.faceFaceIso` is the realization (`PLCell.face_e_symm_faceFaceIso_val`), is that of
`w`. -/
theorem toFinsetFinsupp_faceOrientationEquiv_faceFaceIso_iff {t : (X.face s).Idx}
    {u : ((X.face s).face t).Idx} (z : ((X.face s).face t).orientation u)
    (w : (X.face t.val).orientation ((X.faceFaceIso s t).idxIso u)) :
    toFinsetFinsupp ℤ (X.dim u.val.val)
        (X.faceOrientationEquiv s u.val ((X.face s).faceOrientationEquiv t u z)).val =
      toFinsetFinsupp ℤ (X.dim ((X.faceFaceIso s t).idxIso u).val)
        (X.faceOrientationEquiv t.val _ w).val ↔
      Finsupp.mapDomain (Finset.map (X.faceFaceVertexEmb s t))
          (toFinsetFinsupp ℤ (((X.face s).face t).dim u) z.val) =
        toFinsetFinsupp ℤ ((X.face t.val).dim ((X.faceFaceIso s t).idxIso u)) w.val := by
  rw [toFinsetFinsupp_faceOrientationEquiv_faceOrientationEquiv_eq_mapDomain_faceFaceVertexEmb,
    toFinsetFinsupp_faceOrientationEquiv]
  exact (Finsupp.mapDomain_injective (Finset.map_injective _)).eq_iff

end PLCell

end SymplecticGeometry

end
