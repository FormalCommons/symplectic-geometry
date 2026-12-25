/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.CategoryTheory.EqToHom
public import SymplecticGeometry.AlgebraicTopology.ChainModel.Cell.Basic

/-!
# Isomorphisms of cells given by equalities, and faces of isomorphisms of cells

In the groupoid of cells (`PLCell.instGroupoid`, in
`SymplecticGeometry/AlgebraicTopology/ChainModel/Cell/Basic.lean`), an equality of cells
`h : X = Y` gives the isomorphism `CategoryTheory.eqToHom h`, the identity of `X` transported
along `h`, and Mathlib's lemmas on `eqToHom` (`CategoryTheory.eqToHom_refl`,
`CategoryTheory.eqToHom_trans`, `CategoryTheory.eqToHom_naturality`) say how these isomorphisms
compose. They let one compare isomorphisms into cells `X.face s` and `X.face t` with `s = t`, or
into the cells of a family at equal indices.

An isomorphism of cells `f : X ⟶ Y` maps the closed stratum of `s` onto that of `f.idxIso s`, so
it restricts to an isomorphism of faces `PLCell.Iso.face f s : X.face s ⟶ Y.face (f.idxIso s)`.
Its map of points is that of `f`, and its map of indices is that of `f`, restricted to
`Set.Iic s`. Its piecewise-linear homeomorphism is that of `f`, restricted to the closed strata
by `OrderedTriangulation.PLHomeomorph.restrict`.

Faces of isomorphisms are compatible with identities, inverses and composites
(`PLCell.Iso.face_id`, `PLCell.Iso.face_inv`, `PLCell.Iso.face_comp`), with the face of the
greatest stratum (`PLCell.Iso.face_top`) and with faces of faces (`PLCell.Iso.face_face`), up to
the isomorphisms `eqToHom` where the indices agree only propositionally. They are what one needs
to compare isomorphisms of cells with the identifications of faces of cells, as the
compatibility of the isomorphisms of MF-sets with faces does [Pardon2016, §8.7.1].

## Main definitions

* `PLCell.Iso.face`: the face of an isomorphism of cells at a stratum.

## Main results

* `PLCell.eqToHom_apply`, `PLCell.eqToHom_idxIso_apply`: the isomorphism of cells given by an
  equality of cells is the cast on points and on indices.
* `PLCell.eqToHom_face_apply_coe`, `PLCell.eqToHom_face_idxIso_apply_coe`: the isomorphism
  between faces at equal strata is the identity on points and on indices.
* `PLCell.Iso.toPLHomeomorph_apply_mem_preimage_Iic_iff`: an isomorphism of cells maps the closed
  stratum of `s` onto that of `f.idxIso s`.
* `PLCell.Iso.face_toPLHomeomorph`: the piecewise-linear homeomorphism of a face of an
  isomorphism is the restriction of that of the isomorphism.
* `PLCell.Iso.face_apply_coe`, `PLCell.Iso.inv_face_apply_coe`,
  `PLCell.Iso.face_idxIso_apply_coe`: the maps of points and of indices of a face of an
  isomorphism.
* `PLCell.Iso.face_id`, `PLCell.Iso.face_inv`, `PLCell.Iso.face_comp`: faces of identities,
  inverses and composites.
* `PLCell.Iso.face_top`: the face of an isomorphism at the greatest stratum is the isomorphism,
  read through `PLCell.faceTopIso`.
* `PLCell.Iso.face_face`: the face of a face of an isomorphism is a face of the isomorphism, read
  through `PLCell.faceFaceIso`.
* `PLCell.Iso.face_faceTopIso`: the faces of `PLCell.faceTopIso` are the isomorphisms
  `PLCell.faceFaceIso` of the faces of the face at the greatest stratum.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016], §8.7.1
-/

public section

noncomputable section

open CategoryTheory Set

namespace SymplecticGeometry

namespace PLCell

universe u

variable {X Y Z : PLCell.{u}}

/-! ### Isomorphisms given by equalities of cells -/

/-- The isomorphism of cells given by `h : X = Y` maps a point `x` to `x`, cast along the
equality of the underlying types. -/
theorem eqToHom_apply (h : X = Y) (x : X) :
    eqToHom h x = cast (congrArg carrier h) x := by
  subst h
  rw [eqToHom_refl, id_apply, cast_eq]

/-- The isomorphism of cells given by `h : X = Y` maps an index `s` to `s`, cast along the
equality of the index types. -/
theorem eqToHom_idxIso_apply (h : X = Y) (s : X.Idx) :
    Iso.idxIso (eqToHom h) s = cast (congrArg Idx h) s := by
  subst h
  rw [eqToHom_refl, id_idxIso, OrderIso.refl_apply, cast_eq]

/-- The isomorphism between the faces of `X` at equal strata maps a point to itself. -/
@[simp]
theorem eqToHom_face_apply_coe {s t : X.Idx} (h : s = t) (x : X.face s) :
    (eqToHom (congrArg X.face h) x).val = x.val := by
  subst h
  rw [eqToHom_refl, id_apply]

/-- The isomorphism between the faces of `X` at equal strata maps an index to itself. -/
@[simp]
theorem eqToHom_face_idxIso_apply_coe {s t : X.Idx} (h : s = t) (u : (X.face s).Idx) :
    (Iso.idxIso (eqToHom (congrArg X.face h)) u).val = u.val := by
  subst h
  rw [eqToHom_refl, id_idxIso, OrderIso.refl_apply]

namespace Iso

variable {X Y Z : PLCell.{u}}

/-! ### Faces of isomorphisms -/

/-- An isomorphism of cells `f` maps a point into the closed stratum of `f.idxIso s` exactly when
the point lies in the closed stratum of `s`. -/
theorem toPLHomeomorph_apply_mem_preimage_Iic_iff (f : X ⟶ Y) (s : X.Idx) (x : X) :
    f.toPLHomeomorph x ∈ Y.stratum ⁻¹' Iic (Iso.idxIso f s) ↔ x ∈ X.stratum ⁻¹' Iic s := by
  rw [coe_toPLHomeomorph, mem_preimage, mem_preimage, mem_Iic, mem_Iic, stratum_apply,
    OrderIso.le_iff_le]

/-- The **face** of an isomorphism of cells `f : X ⟶ Y` at a stratum `s`: the restriction of
`f` to an isomorphism from the face of `X` at `s` to the face of `Y` at `f.idxIso s`. Its map of
points is that of `f`, and its map of indices is that of `f`, restricted to `Set.Iic s`. -/
def face (f : X ⟶ Y) (s : X.Idx) : X.face s ⟶ Y.face (Iso.idxIso f s) where
  toPLHomeomorph := f.toPLHomeomorph.restrict (X.subcomplex_le s) (X.preimage_Iic s)
    (Y.subcomplex_le _) (Y.preimage_Iic _) (toPLHomeomorph_apply_mem_preimage_Iic_iff f s)
  idxIso :=
    { toFun t := ⟨f.idxIso t.val, f.idxIso.monotone t.property⟩
      invFun t := ⟨f.idxIso.symm t.val, f.idxIso.symm_apply_le.mpr t.property⟩
      left_inv t := Subtype.ext (f.idxIso.symm_apply_apply t.val)
      right_inv t := Subtype.ext (f.idxIso.apply_symm_apply t.val)
      map_rel_iff' := f.idxIso.le_iff_le }
  -- The stratum of a point of a face is the stratum of the point in the cell.
  stratum_apply' x := Subtype.ext <|
    (congrArg Y.stratum ((OrderedTriangulation.PLHomeomorph.coe_restrict_apply _ _ _ _ _ _ x).trans
      (congrFun (coe_toPLHomeomorph f) x.val))).trans (f.stratum_apply x.val)

/-- The piecewise-linear homeomorphism of the face of an isomorphism of cells `f` at `s` is that
of `f`, restricted to the closed strata of `s` and of `f.idxIso s`. -/
theorem face_toPLHomeomorph (f : X ⟶ Y) (s : X.Idx) :
    (face f s).toPLHomeomorph = f.toPLHomeomorph.restrict (X.subcomplex_le s) (X.preimage_Iic s)
      (Y.subcomplex_le _) (Y.preimage_Iic _) (toPLHomeomorph_apply_mem_preimage_Iic_iff f s) :=
  (rfl)

/-- The face of an isomorphism of cells maps a point to its image under the isomorphism. -/
@[simp]
theorem face_apply_coe (f : X ⟶ Y) (s : X.Idx) (x : X.face s) : (face f s x).val = f x.val := by
  rw [← coe_toPLHomeomorph, ← coe_toPLHomeomorph]
  exact OrderedTriangulation.PLHomeomorph.coe_restrict_apply _ _ _ _ _ _ x

/-- The inverse of the face of an isomorphism of cells maps a point to its image under the
inverse of the isomorphism. -/
@[simp]
theorem inv_face_apply_coe (f : X ⟶ Y) (s : X.Idx) (y : Y.face (Iso.idxIso f s)) :
    (inv (face f s) y).val = inv f y.val := by
  have h := congrArg Subtype.val (IsIso.inv_hom_id_apply (face f s) y)
  rw [face_apply_coe] at h
  rw [← h, IsIso.hom_inv_id_apply]

/-- The face of an isomorphism of cells maps an index to its image under the isomorphism. -/
@[simp]
theorem face_idxIso_apply_coe (f : X ⟶ Y) (s : X.Idx) (t : (X.face s).Idx) :
    (Iso.idxIso (face f s) t).val = Iso.idxIso f t.val :=
  (rfl)

/-- The inverse of the map of indices of the face of an isomorphism of cells maps an index to its
image under the inverse of the map of indices of the isomorphism. -/
@[simp]
theorem face_idxIso_symm_apply_coe (f : X ⟶ Y) (s : X.Idx) (t : (Y.face (Iso.idxIso f s)).Idx) :
    ((Iso.idxIso (face f s)).symm t).val = (Iso.idxIso f).symm t.val :=
  (rfl)

/-- The face of the identity of `X` at `s` is the isomorphism `eqToHom` from the face of `X` at
`s` to that at `(𝟙 X).idxIso s`, which is `s`. -/
theorem face_id (X : PLCell.{u}) (s : X.Idx) :
    face (𝟙 X) s = eqToHom (congrArg X.face (by rw [id_idxIso, OrderIso.refl_apply])) := by
  refine ConcreteCategory.hom_ext _ _ fun x => Subtype.ext ?_
  simp

/-- The face at `s` of a composite of isomorphisms of cells is the composite of the faces, at `s`
and at its image, followed by the isomorphism `eqToHom` between the faces of `Z` at
`g.idxIso (f.idxIso s)` and at `(f ≫ g).idxIso s`, which are equal. -/
theorem face_comp (f : X ⟶ Y) (g : Y ⟶ Z) (s : X.Idx) :
    face (f ≫ g) s = face f s ≫ face g (Iso.idxIso f s) ≫
      eqToHom (congrArg Z.face (by rw [comp_idxIso, OrderIso.trans_apply])) := by
  refine ConcreteCategory.hom_ext _ _ fun x => Subtype.ext ?_
  simp

/-- The face of the inverse of `f` at the image `f.idxIso s` of `s` is the inverse of the face of
`f` at `s`, followed by the isomorphism `eqToHom` between the faces of `X` at `s` and at
`(inv f).idxIso (f.idxIso s)`, which are equal. -/
theorem face_inv (f : X ⟶ Y) (s : X.Idx) :
    face (inv f) (Iso.idxIso f s) = inv (face f s) ≫
      eqToHom (congrArg X.face (by rw [inv_idxIso, OrderIso.symm_apply_apply])) := by
  refine ConcreteCategory.hom_ext _ _ fun y => Subtype.ext ?_
  simp

/-- The face of an isomorphism of cells `f : X ⟶ Y` at the greatest stratum, read through the
isomorphisms `faceTopIso` of the faces at the greatest strata with the cells (and the isomorphism
`eqToHom` between the faces of `Y` at `f.idxIso ⊤` and at `⊤`), is `f`. -/
theorem face_top (f : X ⟶ Y) :
    face f ⊤ ≫ eqToHom (congrArg Y.face (Iso.idxIso f).map_top) ≫ Y.faceTopIso =
      X.faceTopIso ≫ f := by
  refine ConcreteCategory.hom_ext _ _ fun x => ?_
  simp

/-- The face at `t` of the face of `f : X ⟶ Y` at `s`, read through the isomorphisms
`faceFaceIso` of faces of faces with faces (and the isomorphism `eqToHom` between the faces of `Y`
at `((face f s).idxIso t).val` and at `f.idxIso t.val`), is the face of `f` at `t.val`. -/
theorem face_face (f : X ⟶ Y) (s : X.Idx) (t : (X.face s).Idx) :
    face (face f s) t ≫ Y.faceFaceIso (Iso.idxIso f s) (Iso.idxIso (face f s) t) ≫
      eqToHom (congrArg Y.face (face_idxIso_apply_coe f s t)) =
      X.faceFaceIso s t ≫ face f t.val := by
  refine ConcreteCategory.hom_ext _ _ fun x => Subtype.ext ?_
  simp

/-- The face at `t` of the isomorphism `faceTopIso` from the face of `X` at `⊤` to `X`, followed
by the isomorphism `eqToHom` between the faces of `X` at `faceTopIso.idxIso t` and at `t.val`, is
the isomorphism `faceFaceIso` from the face at `t` of the face at `⊤` to the face of `X` at
`t.val`. -/
theorem face_faceTopIso (X : PLCell.{u}) (t : (X.face ⊤).Idx) :
    face X.faceTopIso t ≫ eqToHom (congrArg X.face (X.faceTopIso_idxIso_apply t)) =
      X.faceFaceIso ⊤ t := by
  refine ConcreteCategory.hom_ext _ _ fun x => Subtype.ext ?_
  simp

end Iso

end PLCell

end SymplecticGeometry

end
