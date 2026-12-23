/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.CategoryTheory.EqToHom
public import Mathlib.CategoryTheory.Groupoid
public import SymplecticGeometry.AlgebraicTopology.ChainModel.Cell.Basic

/-!
# The groupoid of cells, and faces of isomorphisms of cells

Cells and their isomorphisms form a groupoid, `PLCell.instGroupoid`: a morphism `X ⟶ Y` is an
isomorphism of cells `PLCell.Iso X Y`, with identities `PLCell.Iso.refl`, composition
`PLCell.Iso.trans` and inverses `PLCell.Iso.symm` (`PLCell.id_def`, `PLCell.comp_def`,
`PLCell.inv_def`). An equality of cells `h : X = Y` then gives the isomorphism
`CategoryTheory.eqToHom h`, the identity of `X` transported along `h`, and Mathlib's lemmas on
`eqToHom` (`CategoryTheory.eqToHom_refl`, `CategoryTheory.eqToHom_trans`,
`CategoryTheory.eqToHom_naturality`) say how these isomorphisms compose. They let one compare
isomorphisms into cells `X.face s` and `X.face t` with `s = t`, or into the cells of a family at
equal indices.

An isomorphism of cells `f : PLCell.Iso X Y` maps the closed stratum of `s` onto that of
`f.idxIso s`, so it restricts to an isomorphism of faces
`PLCell.Iso.face f s : PLCell.Iso (X.face s) (Y.face (f.idxIso s))`. Its map of points is that of
`f`, and its map of indices is that of `f`, restricted to `Set.Iic s`. The restriction is
piecewise linear by `OrderedTriangulation.isPLMap_restrict_right_iff`, since its composite with
the inclusion of the face of `Y` is the composite of `f` with the inclusion of the face of `X`.

Faces of isomorphisms are compatible with identities, inverses and composites
(`PLCell.Iso.face_id`, `PLCell.Iso.face_symm`, `PLCell.Iso.face_comp`), with the face of the
greatest stratum (`PLCell.Iso.face_top`) and with faces of faces (`PLCell.Iso.face_face`), up to
the isomorphisms `eqToHom` where the indices agree only propositionally. They are what one needs
to compare isomorphisms of cells with the identifications of faces of cells, as the
compatibility of the isomorphisms of MF-sets with faces does [Pardon2016, §8.7.1]. Each of them
is proved by `PLCell.Iso.ext` and `simp` on the maps of points.

## Main definitions

* `PLCell.instGroupoid`: the groupoid of cells and their isomorphisms.
* `PLCell.Iso.face`: the face of an isomorphism of cells at a stratum.

## Main results

* `PLCell.eqToHom_apply`, `PLCell.eqToHom_idxIso_apply`: the isomorphism of cells given by an
  equality of cells is the cast on points and on indices.
* `PLCell.eqToHom_face_apply_coe`, `PLCell.eqToHom_face_idxIso_apply_coe`: the isomorphism
  between faces at equal strata is the identity on points and on indices.
* `PLCell.Iso.face_apply_coe`, `PLCell.Iso.face_idxIso_apply_coe`: the maps of points and of
  indices of a face of an isomorphism.
* `PLCell.Iso.face_id`, `PLCell.Iso.face_symm`, `PLCell.Iso.face_comp`: faces of identities,
  inverses and composites.
* `PLCell.Iso.face_top`: the face of an isomorphism at the greatest stratum is the isomorphism,
  read through `PLCell.faceTopIso`.
* `PLCell.Iso.face_face`: the face of a face of an isomorphism is a face of the isomorphism, read
  through `PLCell.faceFaceIso`.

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

/-! ### The groupoid of cells -/

/-- Cells form a groupoid whose morphisms are the isomorphisms of cells: the identities are
`PLCell.Iso.refl`, composition is `PLCell.Iso.trans` and inverses are `PLCell.Iso.symm`. -/
instance instGroupoid : Groupoid.{u} PLCell.{u} where
  Hom := Iso
  id := Iso.refl
  comp f g := f.trans g
  inv f := f.symm
  id_comp := Iso.refl_trans
  comp_id := Iso.trans_refl
  assoc := Iso.trans_assoc
  inv_comp := Iso.symm_trans_self
  comp_inv := Iso.self_trans_symm

/-- The identity of a cell in the groupoid of cells is `PLCell.Iso.refl`. -/
theorem id_def (X : PLCell.{u}) : 𝟙 X = Iso.refl X :=
  (rfl)

/-- Composition in the groupoid of cells is `PLCell.Iso.trans`. -/
theorem comp_def (f : X ⟶ Y) (g : Y ⟶ Z) : f ≫ g = Iso.trans f g :=
  (rfl)

/-- The inverse in the groupoid of cells is `PLCell.Iso.symm`. -/
theorem inv_def (f : X ⟶ Y) : inv f = Iso.symm f := by
  rw [← Groupoid.inv_eq_inv]
  rfl

/-- The identity of a cell maps a point to itself. -/
@[simp]
theorem id_apply (X : PLCell.{u}) (x : X) : DFunLike.coe (F := Iso X X) (𝟙 X) x = x := by
  rw [id_def, Iso.coe_refl, id]

/-- A composite of isomorphisms of cells maps a point to the image under the second of its image
under the first. -/
@[simp]
theorem comp_apply (f : X ⟶ Y) (g : Y ⟶ Z) (x : X) :
    DFunLike.coe (F := Iso X Z) (f ≫ g) x =
      DFunLike.coe (F := Iso Y Z) g (DFunLike.coe (F := Iso X Y) f x) := by
  rw [comp_def, Iso.trans_apply]

/-- The inverse of an isomorphism of cells `f` maps a point to its image under `Iso.symm f`. -/
@[simp]
theorem inv_apply (f : X ⟶ Y) (y : Y) :
    DFunLike.coe (F := Iso Y X) (inv f) y = Iso.symm f y := by
  rw [inv_def]

/-- The map of indices of the identity of a cell is the identity. -/
@[simp]
theorem id_idxIso (X : PLCell.{u}) : Iso.idxIso (𝟙 X) = OrderIso.refl X.Idx := by
  rw [id_def, Iso.refl_idxIso]

/-- The map of indices of a composite of isomorphisms of cells is the composite of their maps of
indices. -/
@[simp]
theorem comp_idxIso (f : X ⟶ Y) (g : Y ⟶ Z) :
    Iso.idxIso (f ≫ g) = (Iso.idxIso f).trans (Iso.idxIso g) := by
  rw [comp_def, Iso.trans_idxIso]

/-- The map of indices of the inverse of an isomorphism of cells is the inverse of its map of
indices. -/
@[simp]
theorem inv_idxIso (f : X ⟶ Y) : Iso.idxIso (inv f) = (Iso.idxIso f).symm := by
  rw [inv_def, Iso.symm_idxIso]

/-- The inverse of the isomorphism of cells given by `h : X = Y` is that given by `h.symm`. -/
@[simp]
theorem symm_eqToHom (h : X = Y) : Iso.symm (eqToHom h) = eqToHom h.symm := by
  rw [← inv_def, inv_eqToHom]

/-- The isomorphism of cells given by `h : X = Y` maps a point `x` to `x`, cast along the
equality of the underlying types. -/
theorem eqToHom_apply (h : X = Y) (x : X) :
    DFunLike.coe (F := Iso X Y) (eqToHom h) x = cast (congrArg carrier h) x := by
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
    (DFunLike.coe (F := Iso (X.face s) (X.face t)) (eqToHom (congrArg X.face h)) x).val =
      x.val := by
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

/-- The **face** of an isomorphism of cells `f : Iso X Y` at a stratum `s`: the restriction of
`f` to an isomorphism from the face of `X` at `s` to the face of `Y` at `f.idxIso s`. Its map of
points is that of `f`, and its map of indices is that of `f`, restricted to `Set.Iic s`. -/
def face (f : Iso X Y) (s : X.Idx) : Iso (X.face s) (Y.face (f.idxIso s)) where
  toPLHomeomorph :=
    { toHomeomorph := f.toPLHomeomorph.toHomeomorph.subtype fun x => by
        rw [OrderedTriangulation.PLHomeomorph.coe_toHomeomorph, coe_toPLHomeomorph, mem_preimage,
          mem_preimage, mem_Iic, mem_Iic, stratum_apply, OrderIso.le_iff_le]
      -- The composite with the inclusion of the face of `Y` is `f` on the face of `X`.
      isPLMap := (OrderedTriangulation.isPLMap_restrict_right_iff _ (Y.subcomplex_le _)
        (Y.preimage_Iic _)).mpr <|
        f.isPLMap.comp isPLMap_face_val }
  idxIso :=
    { toFun t := ⟨f.idxIso t.val, f.idxIso.monotone t.property⟩
      invFun t := ⟨f.idxIso.symm t.val, f.idxIso.symm_apply_le.mpr t.property⟩
      left_inv t := Subtype.ext (f.idxIso.symm_apply_apply t.val)
      right_inv t := Subtype.ext (f.idxIso.apply_symm_apply t.val)
      map_rel_iff' := f.idxIso.le_iff_le }
  stratum_apply' x := Subtype.ext (f.stratum_apply x.val)

/-- The face of an isomorphism of cells maps a point to its image under the isomorphism. -/
@[simp]
theorem face_apply_coe (f : Iso X Y) (s : X.Idx) (x : X.face s) : (f.face s x).val = f x.val :=
  (rfl)

/-- The inverse of the face of an isomorphism of cells maps a point to its image under the
inverse of the isomorphism. -/
@[simp]
theorem face_symm_apply_coe (f : Iso X Y) (s : X.Idx) (y : Y.face (f.idxIso s)) :
    ((f.face s).symm y).val = f.symm y.val := by
  rw [← congrArg Subtype.val ((f.face s).apply_symm_apply y), face_apply_coe, symm_apply_apply]

/-- The face of an isomorphism of cells maps an index to its image under the isomorphism. -/
@[simp]
theorem face_idxIso_apply_coe (f : Iso X Y) (s : X.Idx) (t : (X.face s).Idx) :
    ((f.face s).idxIso t).val = f.idxIso t.val :=
  (rfl)

/-- The inverse of the map of indices of the face of an isomorphism of cells maps an index to its
image under the inverse of the map of indices of the isomorphism. -/
@[simp]
theorem face_idxIso_symm_apply_coe (f : Iso X Y) (s : X.Idx) (t : (Y.face (f.idxIso s)).Idx) :
    ((f.face s).idxIso.symm t).val = f.idxIso.symm t.val :=
  (rfl)

/-- The face of the identity of `X` at `s` is the isomorphism `eqToHom` from the face of `X` at
`s` to that at `(𝟙 X).idxIso s`, which is `s`. -/
theorem face_id (X : PLCell.{u}) (s : X.Idx) :
    face (𝟙 X) s = eqToHom (congrArg X.face (by rw [id_idxIso, OrderIso.refl_apply])) := by
  refine Iso.ext fun x => Subtype.ext ?_
  simp

/-- The face at `s` of a composite of isomorphisms of cells is the composite of the faces, at `s`
and at its image, followed by the isomorphism `eqToHom` between the faces of `Z` at
`g.idxIso (f.idxIso s)` and at `(f ≫ g).idxIso s`, which are equal. -/
theorem face_comp (f : X ⟶ Y) (g : Y ⟶ Z) (s : X.Idx) :
    face (f ≫ g) s = face f s ≫ face g (f.idxIso s) ≫
      eqToHom (congrArg Z.face (by rw [comp_idxIso, OrderIso.trans_apply])) := by
  refine Iso.ext fun x => Subtype.ext ?_
  simp

/-- The faces of an isomorphism of cells at equal strata `s = t` agree, up to the isomorphisms
`eqToHom` along the equalities of the faces. -/
@[reassoc]
theorem eqToHom_comp_face (f : X ⟶ Y) {s t : X.Idx} (h : s = t) :
    eqToHom (congrArg X.face h) ≫ face f t =
      face f s ≫ eqToHom (congrArg Y.face (congrArg (Iso.idxIso f) h)) := by
  subst h
  simp

/-- The face of the inverse of `f` at the image `f.idxIso s` of `s` is the inverse of the face of
`f` at `s`, followed by the isomorphism `eqToHom` between the faces of `X` at `s` and at
`f.symm.idxIso (f.idxIso s)`, which are equal. -/
theorem face_symm (f : Iso X Y) (s : X.Idx) :
    f.symm.face (f.idxIso s) = (f.face s).symm ≫
      eqToHom (congrArg X.face (by rw [symm_idxIso, OrderIso.symm_apply_apply])) := by
  refine Iso.ext fun y => Subtype.ext ?_
  simp

/-- The face of the inverse of `f` in the groupoid of cells at the image `f.idxIso s` of `s` is
the inverse of the face of `f` at `s`, followed by the isomorphism `eqToHom` between the faces of
`X` at `s` and at `(inv f).idxIso (f.idxIso s)`, which are equal. -/
theorem face_inv (f : X ⟶ Y) (s : X.Idx) :
    face (inv f) (Iso.idxIso f s) = inv (face f s) ≫
      eqToHom (congrArg X.face (by rw [inv_idxIso, OrderIso.symm_apply_apply])) := by
  refine Iso.ext fun y => Subtype.ext ?_
  simp

/-- The face of an isomorphism of cells `f : X ⟶ Y` at the greatest stratum, read through the
isomorphisms `faceTopIso` of the faces at the greatest strata with the cells (and the isomorphism
`eqToHom` between the faces of `Y` at `f.idxIso ⊤` and at `⊤`), is `f`. -/
theorem face_top (f : X ⟶ Y) :
    face f ⊤ ≫ eqToHom (congrArg Y.face f.idxIso.map_top) ≫ Y.faceTopIso =
      X.faceTopIso ≫ f := by
  refine Iso.ext fun x => ?_
  simp

/-- The face at `t` of the face of `f : Iso X Y` at `s`, read through the isomorphisms
`faceFaceIso` of faces of faces with faces (and the isomorphism `eqToHom` between the faces of `Y`
at `((f.face s).idxIso t).val` and at `f.idxIso t.val`), is the face of `f` at `t.val`. -/
theorem face_face (f : Iso X Y) (s : X.Idx) (t : (X.face s).Idx) :
    (f.face s).face t ≫ Y.faceFaceIso (f.idxIso s) ((f.face s).idxIso t) ≫
      eqToHom (congrArg Y.face (f.face_idxIso_apply_coe s t)) =
      X.faceFaceIso s t ≫ f.face t.val := by
  refine Iso.ext fun x => Subtype.ext ?_
  simp

end Iso

end PLCell

end SymplecticGeometry

end
