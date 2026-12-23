/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.ChainModel.Cell.Simplex
public import SymplecticGeometry.AlgebraicTopology.ChainModel.Cylinder.Basic
import SymplecticGeometry.Data.Finset.Preimage
import SymplecticGeometry.Geometry.Convex.ConvexSpace.Topology

/-!
# The face of the cylinder at the end `σ × {1}`

For a cell `X` and a face `σ` of its triangulating complex, the face of the cylinder
`SymplecticGeometry.PLCell.cylinder X` at the stratum `CylinderIdx.atOne σ` is the closed stratum
`σ × {1}`: the points `(x, 1)` whose barycentric coordinates are supported in `σ`. This file
identifies it with the standard simplex `SymplecticGeometry.PLCell.stdSimplex σ` on the vertices
of `σ` (`SymplecticGeometry.PLCell.cylinderFaceAtOneIso`): the point `(x, 1)` goes to the point
whose weights are the barycentric coordinates of `x`, read on `σ`, and the stratum `τ × {1}`, for
a face `τ ⊆ σ`, goes to `τ`, read as a nonempty set of vertices of `σ`.

The subcomplex of `σ × {1}` is the copy `a ↦ (a, 1)` of the simplex `σ`, so the vertices of the
face are the pairs `(a, 1)` with `a ∈ σ`, and forgetting the second coordinate is a bijection onto
the vertices of `σ`. This bijection and its inverse are simplicial maps between the triangulating
complex of the face and the full complex on `σ`, so they induce mutually inverse homeomorphisms of
the realizations (Tau Ceti's
`PreAbstractSimplicialComplex.SimplicialMap.realizationHomeomorph`), and the isomorphism is
piecewise linear by `OrderedTriangulation.isPLMap_of_realizationMap`, as in
`SymplecticGeometry.PLCell.faceProdIso`. The barycentric coordinates of `x` are the first
marginal of those of `(x, 1)` (`OrderedTriangulation.prod_e_symm_fst_val`), which gives the
formula for the weights of the image of a point.

These identifications are compatible with faces of faces
(`SymplecticGeometry.PLCell.cylinderFaceAtOneIso_face_comp_stdSimplexFaceIso`): for `τ ⊆ σ`, the
face at `τ × {1}` of the face at `σ × {1}` is identified with the standard simplex on `τ` in the
same way through `SymplecticGeometry.PLCell.faceFaceIso` and through the face of
`cylinderFaceAtOneIso σ`, `SymplecticGeometry.PLCell.stdSimplexFaceIso` and
`SymplecticGeometry.PLCell.stdSimplexCongr`, up to the isomorphism `CategoryTheory.eqToHom`
between the faces of the cylinder at a stratum `t` of the face and at `τ × {1}`, where
`t.val = τ × {1}` holds only propositionally. This is how the end `X × {1}` of the cylinder is
stratified by the simplices of the triangulation of `X` in [Pardon2016, §8.7].

## Main definitions

* `SymplecticGeometry.PLCell.cylinderFaceAtOneIso`: the face of the cylinder at `σ × {1}` is the
  standard simplex on `σ`.

## Main results

* `SymplecticGeometry.PLCell.mem_vertices_cylinderSubcomplex_atOne_iff`: the vertices of the
  subcomplex of `σ × {1}` are the pairs `(a, 1)` with `a ∈ σ`.
* `SymplecticGeometry.PLCell.weights_cylinderFaceAtOneIso_apply`,
  `SymplecticGeometry.PLCell.e_symm_fst_inv_cylinderFaceAtOneIso_apply`,
  `SymplecticGeometry.PLCell.snd_inv_cylinderFaceAtOneIso_apply`: the maps of points.
* `SymplecticGeometry.PLCell.coe_cylinderFaceAtOneIso_idxIso_apply_atOne`,
  `SymplecticGeometry.PLCell.coe_cylinderFaceAtOneIso_idxIso_symm_apply`,
  `SymplecticGeometry.PLCell.mem_coe_cylinderFaceAtOneIso_idxIso_apply_iff`: the maps of indices.
* `SymplecticGeometry.PLCell.cylinderFaceAtOneIso_face_comp_stdSimplexFaceIso`: the compatibility
  with faces of faces.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016], §8.7
-/

public section

noncomputable section

universe u

open CategoryTheory Set TauCeti.SetLike

namespace SymplecticGeometry

namespace PLCell

open CylinderIdx

variable {X : PLCell.{u}}

/-- A face of the triangulating complex of a cell is nonempty, so the standard simplex on its
vertices is defined. -/
instance instNonemptyCoeSortFace (σ : Face X.triangulation.K) : Nonempty σ.val :=
  (X.triangulation.K.isRelLowerSet_faces.prop_of_mem σ.property).coe_sort

/-- The vertices of the subcomplex of the stratum `σ × {1}` of the cylinder are the pairs
`(a, 1)` with `a ∈ σ`. -/
theorem mem_vertices_cylinderSubcomplex_atOne_iff {σ : Face X.triangulation.K}
    {v : X.triangulation.ι ×ₗ Fin 2} :
    v ∈ (X.cylinderSubcomplex (atOne σ)).vertices ↔ (ofLex v).1 ∈ σ.val ∧ (ofLex v).2 = 1 := by
  rw [cylinderSubcomplex_atOne, PreAbstractSimplicialComplex.mem_vertices,
    PreAbstractSimplicialComplex.mem_map_iff]
  constructor
  · rintro ⟨W, hW, hWv⟩
    obtain ⟨hne, hsub⟩ := PreAbstractSimplicialComplex.mem_simplex.mp hW
    obtain ⟨a, ha⟩ := hne
    have h := hWv ▸ Finset.mem_image_of_mem (fun a => toLex (a, (1 : Fin 2))) ha
    rw [Finset.mem_singleton] at h
    subst h
    exact ⟨hsub ha, rfl⟩
  · rintro ⟨h₁, h₂⟩
    refine ⟨{(ofLex v).1}, PreAbstractSimplicialComplex.mem_simplex.mpr
      ⟨Finset.singleton_nonempty _, Finset.singleton_subset_iff.mpr h₁⟩, ?_⟩
    rw [Finset.image_singleton, ← h₂]
    rfl

variable (σ : Face X.triangulation.K)

/-- The vertices of the face of the cylinder at `σ × {1}`, the pairs `(a, 1)` with `a ∈ σ`, are
in bijection with the vertices of `σ`, by forgetting the second coordinate. -/
private def cylinderFaceAtOneVertexEquiv :
    (X.cylinder.face (atOne σ : X.CylinderIdx)).triangulation.ι ≃ σ.val where
  toFun v := ⟨(ofLex v.val).1, (mem_vertices_cylinderSubcomplex_atOne_iff.mp v.property).1⟩
  invFun a := ⟨toLex (a.val, (1 : Fin 2)),
    mem_vertices_cylinderSubcomplex_atOne_iff.mpr ⟨a.property, rfl⟩⟩
  left_inv v := Subtype.ext <| by
    have h := (mem_vertices_cylinderSubcomplex_atOne_iff.mp v.property).2
    -- Unfold the two maps of vertices: the pair `(a, 1)` built from the first coordinate of `v`.
    change toLex ((ofLex v.val).1, (1 : Fin 2)) = v.val
    rw [← h]
    rfl
  right_inv _ := rfl

/-- Forgetting the second coordinate of the vertices of the face of the cylinder at `σ × {1}`, as
a simplicial map to the full complex on `σ`. -/
private def cylinderFaceAtOneSimplicialMap :
    PreAbstractSimplicialComplex.SimplicialMap
      (X.cylinder.face (atOne σ : X.CylinderIdx)).triangulation.K.toPreAbstractSimplicialComplex
      (OrderedTriangulation.stdSimplex σ.val).K.toPreAbstractSimplicialComplex where
  toFun := cylinderFaceAtOneVertexEquiv σ
  map_face' _ hτ := TauCeti.AbstractSimplicialComplex.mem_top_iff.mpr
    (((X.cylinder.face (atOne σ : X.CylinderIdx)).triangulation.K.isRelLowerSet_faces.prop_of_mem
      hτ).image _)

/-- The vertex map `a ↦ (a, 1)`, as a simplicial map from the full complex on `σ` to the complex
of the face of the cylinder at `σ × {1}`. -/
private def cylinderFaceAtOneSimplicialMapSymm :
    PreAbstractSimplicialComplex.SimplicialMap
      (OrderedTriangulation.stdSimplex σ.val).K.toPreAbstractSimplicialComplex
      (X.cylinder.face (atOne σ : X.CylinderIdx)).triangulation.K.toPreAbstractSimplicialComplex
    where
  toFun := (cylinderFaceAtOneVertexEquiv σ).symm
  map_face' W hW := by
    have hne : W.Nonempty := TauCeti.AbstractSimplicialComplex.mem_top_iff.mp hW
    rw [← subcomplex_top]
    refine (mem_face_subcomplex_iff ⊤ _).mpr ?_
    rw [coe_top_face, cylinder_subcomplex_atOne, PreAbstractSimplicialComplex.mem_map_iff]
    refine ⟨W.map (Function.Embedding.subtype _), PreAbstractSimplicialComplex.mem_simplex.mpr
      ⟨hne.map, fun _ ha => Finset.property_of_mem_map_subtype _ ha⟩, ?_⟩
    -- Both sides are the image of `W` under `a ↦ (a, 1)`.
    rw [Finset.map_eq_image, Finset.image_image, Finset.map_eq_image, Finset.image_image]
    refine Finset.image_congr fun a _ => ?_
    rw [Function.comp_apply, Function.comp_apply, faceVertexEmb_apply]
    rfl

/-- The face of the cylinder at `σ × {1}` is homeomorphic to the standard simplex on `σ`, through
the realizations of its triangulating complex and of the full complex on `σ`. -/
private def cylinderFaceAtOneHomeomorph :
    X.cylinder.face (atOne σ : X.CylinderIdx) ≃ₜ stdSimplex σ.val :=
  (X.cylinder.face (atOne σ : X.CylinderIdx)).triangulation.e.symm.trans
    (((cylinderFaceAtOneSimplicialMap σ).realizationHomeomorph
      (cylinderFaceAtOneSimplicialMapSymm σ)
      (DFunLike.ext _ _ fun v => by
        simp [cylinderFaceAtOneSimplicialMap, cylinderFaceAtOneSimplicialMapSymm])
      (DFunLike.ext _ _ fun a => by
        simp [cylinderFaceAtOneSimplicialMap, cylinderFaceAtOneSimplicialMapSymm])).trans
      (OrderedTriangulation.stdSimplex σ.val).e)

private theorem cylinderFaceAtOneHomeomorph_e (y : AbstractSimplicialComplex.Realization
      (X.cylinder.face (atOne σ : X.CylinderIdx)).triangulation.K) :
    cylinderFaceAtOneHomeomorph σ ((X.cylinder.face (atOne σ : X.CylinderIdx)).triangulation.e y) =
      (OrderedTriangulation.stdSimplex σ.val).e
        ((cylinderFaceAtOneSimplicialMap σ).realizationMap y) := by
  rw [cylinderFaceAtOneHomeomorph, Homeomorph.trans_apply, Homeomorph.symm_apply_apply,
    Homeomorph.trans_apply, PreAbstractSimplicialComplex.SimplicialMap.realizationHomeomorph_apply]

/-- The barycentric coordinates of `x`, for a point `(x, 1)` of the face of the cylinder at
`σ × {1}`, are the weights of its image in the standard simplex on `σ`, pushed forward along the
inclusion of `σ`. -/
private theorem e_symm_fst_eq_mapDomain_weights_cylinderFaceAtOneHomeomorph
    (x : X.cylinder.face (atOne σ : X.CylinderIdx)) :
    (X.triangulation.e.symm x.val.1).val =
      Finsupp.mapDomain Subtype.val
        (Convexity.StdSimplex.weights (cylinderFaceAtOneHomeomorph σ x)) := by
  have h : Convexity.StdSimplex.weights (cylinderFaceAtOneHomeomorph σ x) =
      Finsupp.mapDomain (cylinderFaceAtOneVertexEquiv σ)
        ((X.cylinder.face (atOne σ : X.CylinderIdx)).triangulation.e.symm x).val := by
    conv_lhs =>
      rw [← (X.cylinder.face (atOne σ : X.CylinderIdx)).triangulation.e.apply_symm_apply x]
    rw [cylinderFaceAtOneHomeomorph_e, OrderedTriangulation.weights_stdSimplex_e_apply,
      PreAbstractSimplicialComplex.SimplicialMap.realizationMap_val]
    rfl
  rw [h, ← Finsupp.mapDomain_comp, OrderedTriangulation.prod_e_symm_fst_val X.triangulation
    (OrderedTriangulation.stdSimplex (Fin 2)) x.val, ← face_e_symm_val x, ← Finsupp.mapDomain_comp]
  -- Both composites of vertex maps send `(a, 1)` to `a`.
  congr 1
  funext v
  rw [Function.comp_apply, Function.comp_apply, faceVertexEmb_apply]
  rfl

/-- The map of indices of `cylinderFaceAtOneIso`, read backwards: a nonempty set of vertices of
`σ` goes to the stratum `τ × {1}` of the face `τ` that it spans. -/
private def cylinderFaceAtOneIdxIso :
    (stdSimplex σ.val).Idx ≃o (X.cylinder.face (atOne σ : X.CylinderIdx)).Idx where
  toFun W := ⟨atOne ⟨W.val.map (Function.Embedding.subtype _),
      (X.triangulation.K.isRelLowerSet_faces σ.property).2
        (fun _ ha => Finset.property_of_mem_map_subtype _ ha) W.property.map⟩,
    atOne_le_atOne_iff.mpr (face_le_iff.mpr fun _ ha => Finset.property_of_mem_map_subtype _ ha)⟩
  invFun
    | ⟨atOne τ, h⟩ => ⟨τ.val.preimage Subtype.val Subtype.val_injective.injOn, by
        obtain ⟨i, hi⟩ := X.triangulation.K.isRelLowerSet_faces.prop_of_mem τ.property
        exact ⟨⟨i, face_le_iff.mp (atOne_le_atOne_iff.mp h) hi⟩, Finset.mem_preimage.mpr hi⟩⟩
    | ⟨interval _, h⟩ => absurd h not_interval_le_atOne
    | ⟨atZero _, h⟩ => absurd h not_atZero_le_atOne
  left_inv W := Subtype.ext (Finset.preimage_map _ _)
  right_inv := by
    rintro ⟨_ | _ | _, h⟩
    · exact absurd h not_interval_le_atOne
    · exact absurd h not_atZero_le_atOne
    · exact Subtype.ext (congrArg atOne (Subtype.ext
        (Finset.map_preimage_of_subset_range fun j hj =>
          ⟨⟨j, face_le_iff.mp (atOne_le_atOne_iff.mp h) hj⟩, rfl⟩)))
  map_rel_iff' :=
    Subtype.coe_le_coe.symm.trans <| atOne_le_atOne_iff.trans <| face_le_iff.trans <|
      Finset.map_subset_map.trans Subtype.coe_le_coe

/-- **The face of the cylinder of `X` at the end `σ × {1}` is the standard simplex on the
vertices of `σ`.** A point `(x, 1)` goes to the point whose weights are the barycentric
coordinates of `x`, read on `σ`; the stratum `τ × {1}`, for a face `τ ⊆ σ`, goes to `τ`, as a
nonempty set of vertices of `σ`. -/
def cylinderFaceAtOneIso : X.cylinder.face (atOne σ : X.CylinderIdx) ⟶ stdSimplex σ.val where
  toPLHomeomorph :=
    { toHomeomorph := cylinderFaceAtOneHomeomorph σ
      isPLMap := OrderedTriangulation.isPLMap_of_realizationMap
        (cylinderFaceAtOneSimplicialMap σ) (cylinderFaceAtOneHomeomorph_e σ) }
  idxIso := (cylinderFaceAtOneIdxIso σ).symm
  stratum_apply' x := by
    rw [OrderIso.eq_symm_apply]
    have hx := cylinderStratum_le_atOne_iff.mp x.property
    refine Subtype.ext ?_
    rw [face_stratum, cylinder_stratum, eq_comm]
    refine cylinderStratum_eq_atOne_iff.mpr ⟨hx.1, ?_⟩
    rw [e_symm_fst_eq_mapDomain_weights_cylinderFaceAtOneHomeomorph]
    -- The stratum of a point of the standard simplex is the support of its weights.
    exact Finsupp.support_mapDomain_embedding (Function.Embedding.subtype _) _

private theorem coe_cylinderFaceAtOneIso :
    ⇑(cylinderFaceAtOneIso σ) = cylinderFaceAtOneHomeomorph σ :=
  (rfl)

/-- The barycentric coordinates of `x`, for a point `(x, 1)` of the face of the cylinder at
`σ × {1}`, are the weights of its image under `cylinderFaceAtOneIso σ`, pushed forward along the
inclusion of `σ`. -/
theorem e_symm_fst_eq_mapDomain_weights_cylinderFaceAtOneIso
    (x : X.cylinder.face (atOne σ : X.CylinderIdx)) :
    (X.triangulation.e.symm x.val.1).val =
      Finsupp.mapDomain Subtype.val
        (Convexity.StdSimplex.weights (cylinderFaceAtOneIso σ x)) := by
  rw [coe_cylinderFaceAtOneIso]
  exact e_symm_fst_eq_mapDomain_weights_cylinderFaceAtOneHomeomorph σ x

/-- The isomorphism from the face of the cylinder at `σ × {1}` to the standard simplex on `σ`
sends a point `(x, 1)` to the point whose weight at a vertex `a` of `σ` is the barycentric
coordinate of `x` at `a`. -/
@[simp]
theorem weights_cylinderFaceAtOneIso_apply (x : X.cylinder.face (atOne σ : X.CylinderIdx))
    (a : σ.val) :
    Convexity.StdSimplex.weights (cylinderFaceAtOneIso σ x) a =
      (X.triangulation.e.symm x.val.1).val a := by
  rw [e_symm_fst_eq_mapDomain_weights_cylinderFaceAtOneIso]
  exact (Finsupp.mapDomain_apply_of_injective Subtype.val_injective _ a).symm

/-- The inverse of the isomorphism from the face of the cylinder at `σ × {1}` to the standard
simplex on `σ` sends a point `y` to a point whose first coordinate has as barycentric
coordinates the weights of `y`, pushed forward along the inclusion of `σ`. -/
@[simp]
theorem e_symm_fst_inv_cylinderFaceAtOneIso_apply (y : stdSimplex σ.val) :
    (X.triangulation.e.symm (inv (cylinderFaceAtOneIso σ) y).val.1).val =
      Finsupp.mapDomain Subtype.val (Convexity.StdSimplex.weights y) := by
  rw [e_symm_fst_eq_mapDomain_weights_cylinderFaceAtOneIso, IsIso.inv_hom_id_apply]

/-- The inverse of the isomorphism from the face of the cylinder at `σ × {1}` to the standard
simplex on `σ` lands in the end of the cylinder at the vertex `1` of `Δ¹`. -/
@[simp]
theorem snd_inv_cylinderFaceAtOneIso_apply (y : stdSimplex σ.val) :
    (inv (cylinderFaceAtOneIso σ) y).val.2 = Convexity.StdSimplex.single 1 :=
  Convexity.StdSimplex.support_weights_eq_singleton.mp
    ((Convexity.StdSimplex.support_weights_eq_singleton_one_iff _).mpr
      (cylinderStratum_le_atOne_iff.mp (inv (cylinderFaceAtOneIso σ) y).property).1)

/-- The isomorphism from the face of the cylinder at `σ × {1}` to the standard simplex on `σ`
sends the stratum `τ × {1}`, for a face `τ ⊆ σ`, to `τ`, read as a nonempty set of vertices of
`σ`. -/
@[simp]
theorem coe_cylinderFaceAtOneIso_idxIso_apply_atOne {τ : Face X.triangulation.K}
    (h : (atOne τ : X.CylinderIdx) ≤ atOne σ) :
    ((cylinderFaceAtOneIso σ).idxIso ⟨atOne τ, h⟩).val =
      τ.val.preimage Subtype.val Subtype.val_injective.injOn :=
  (rfl)

/-- The inverse of the map of indices of `cylinderFaceAtOneIso σ` sends a nonempty set `W` of
vertices of `σ` to the stratum `τ × {1}` of the face `τ` of the triangulating complex that `W`
spans. -/
@[simp]
theorem coe_cylinderFaceAtOneIso_idxIso_symm_apply (W : (stdSimplex σ.val).Idx) :
    ((cylinderFaceAtOneIso σ).idxIso.symm W).val =
      atOne ⟨W.val.map (Function.Embedding.subtype _),
        (X.triangulation.K.isRelLowerSet_faces σ.property).2
          (fun _ ha => Finset.property_of_mem_map_subtype _ ha) W.property.map⟩ :=
  (rfl)

variable {σ}

/-- The map of indices of `cylinderFaceAtOneIso σ` sends a stratum `τ × {1}` of the face at
`σ × {1}` to the set of vertices of `σ` that lie in `τ`. -/
theorem mem_coe_cylinderFaceAtOneIso_idxIso_apply_iff
    {t : (X.cylinder.face (atOne σ : X.CylinderIdx)).Idx} {τ : Face X.triangulation.K}
    (ht : t.val = atOne τ) {j : σ.val} :
    j ∈ ((cylinderFaceAtOneIso σ).idxIso t).val ↔ j.val ∈ τ.val := by
  obtain ⟨c, hc⟩ := t
  obtain rfl : c = atOne τ := ht
  exact (Iff.of_eq (congrArg (j ∈ ·) (coe_cylinderFaceAtOneIso_idxIso_apply_atOne σ hc))).trans
    Finset.mem_preimage

/-- The identifications of the faces of the cylinder at the end `X × {1}` with standard simplices
are compatible with faces of faces: for a stratum `t = τ × {1}` of the face at `σ × {1}`, the face
at `t` of `cylinderFaceAtOneIso σ`, followed by `stdSimplexFaceIso` at the image of `t` and the
isomorphism along the equivalence of that image with `τ`, is the isomorphism `faceFaceIso` of a
face of a face with a face, followed by the isomorphism `eqToHom` between the faces of the
cylinder at `t` and at `τ × {1}` and by `cylinderFaceAtOneIso τ`. -/
theorem cylinderFaceAtOneIso_face_comp_stdSimplexFaceIso
    (t : (X.cylinder.face (atOne σ : X.CylinderIdx)).Idx) {τ : Face X.triangulation.K}
    (ht : t.val = atOne τ) :
    (cylinderFaceAtOneIso σ).face t ≫ stdSimplexFaceIso ((cylinderFaceAtOneIso σ).idxIso t) ≫
        stdSimplexCongr ((Equiv.subtypeEquivRight (q := fun j : σ.val => j.val ∈ τ.val)
          fun _ => mem_coe_cylinderFaceAtOneIso_idxIso_apply_iff ht).trans
          (Equiv.subtypeSubtypeEquivSubtype fun hj =>
            face_le_iff.mp (atOne_le_atOne_iff.mp (ht ▸ t.property)) hj)) =
      X.cylinder.faceFaceIso (atOne σ : X.CylinderIdx) t ≫
        eqToHom (congrArg X.cylinder.face ht) ≫ cylinderFaceAtOneIso τ := by
  refine ConcreteCategory.hom_ext _ _ fun x => ?_
  refine Convexity.StdSimplex.weights_inj.mp (Finsupp.ext fun i => ?_)
  rw [comp_apply, comp_apply, weights_stdSimplexCongr_apply, weights_stdSimplexFaceIso_apply,
    Iso.face_apply_coe, weights_cylinderFaceAtOneIso_apply, comp_apply, comp_apply,
    weights_cylinderFaceAtOneIso_apply, eqToHom_face_apply_coe ht, faceFaceIso_apply_coe]
  -- The inverse of the equivalence sends `i` to `⟨⟨i, _⟩, _⟩` by definition.
  rfl

end PLCell

end SymplecticGeometry

end
