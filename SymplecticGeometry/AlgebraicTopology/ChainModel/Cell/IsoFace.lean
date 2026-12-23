/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.ChainModel.Cell.Basic

/-!
# Faces of isomorphisms of cells, and casts of cells

An isomorphism of cells `f : PLCell.Iso X Y` maps the closed stratum of `s` onto that of
`f.idxIso s`, so it restricts to an isomorphism of faces
`PLCell.Iso.face f s : PLCell.Iso (X.face s) (Y.face (f.idxIso s))`. Its map of points is that of
`f`, and its map of indices is that of `f`, restricted to `Set.Iic s`. The restriction is
piecewise linear by `OrderedTriangulation.isPLMap_restrict_right_iff`, since its composite with
the inclusion of the face of `Y` is the composite of `f` with the inclusion of the face of `X`.

An equality of cells `h : X = Y` gives an isomorphism `PLCell.Iso.ofEq h`, the identity of `X`
transported along `h`. It lets one compare isomorphisms into cells `X.face s` and `X.face t`
with `s = t`, or into the cells of a family at equal indices.

Faces of isomorphisms are compatible with identities, inverses and composites
(`PLCell.Iso.face_refl`, `PLCell.Iso.face_symm`, `PLCell.Iso.face_trans`), with the face of the
greatest stratum (`PLCell.Iso.face_top`) and with faces of faces (`PLCell.Iso.face_face`), up to
the casts `PLCell.Iso.ofEq` where the indices agree only propositionally. They are what one
needs to compare isomorphisms of cells with the identifications of faces of cells, as the
compatibility of the isomorphisms of MF-sets with faces does [Pardon2016, §8.7.1]. Each of them
is proved by `PLCell.Iso.ext` and `simp` on the maps of points.

## Main definitions

* `PLCell.Iso.face`: the face of an isomorphism of cells at a stratum.
* `PLCell.Iso.ofEq`: the isomorphism of cells given by an equality of cells.

## Main results

* `PLCell.Iso.face_apply_coe`, `PLCell.Iso.face_idxIso_apply_coe`: the maps of points and of
  indices of a face of an isomorphism.
* `PLCell.Iso.ofEq_face_apply_coe`, `PLCell.Iso.ofEq_face_idxIso_apply_coe`: the cast between
  faces at equal strata is the identity on points and on indices.
* `PLCell.Iso.face_refl`, `PLCell.Iso.face_symm`, `PLCell.Iso.face_trans`: faces of identities,
  inverses and composites.
* `PLCell.Iso.face_top`: the face of an isomorphism at the greatest stratum is the isomorphism,
  read through `PLCell.faceTopIso`.
* `PLCell.Iso.face_face`: the face of a face of an isomorphism is a face of the isomorphism, read
  through `PLCell.faceFaceIso`.
* `PLCell.Iso.ofEq_rfl`, `PLCell.Iso.ofEq_symm`, `PLCell.Iso.ofEq_trans`: casts of cells along
  reflexivity, inverses and composites of equalities.
* `PLCell.Iso.ofEq_naturality`: casts of cells commute with a family of isomorphisms of cells.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016], §8.7.1
-/

public section

noncomputable section

open Set

namespace SymplecticGeometry

namespace PLCell

universe u

namespace Iso

variable {X Y Z : PLCell.{u}}

/-! ### Casts of cells -/

/-- The isomorphism of cells given by an equality of cells: the identity of `X`, transported
along `h : X = Y`. -/
def ofEq (h : X = Y) : Iso X Y :=
  h ▸ Iso.refl X

/-- The cast along the reflexivity of equality is the identity. -/
@[simp]
theorem ofEq_rfl (X : PLCell.{u}) : ofEq (rfl : X = X) = Iso.refl X :=
  (rfl)

/-- The inverse of the cast along `h` is the cast along `h.symm`. -/
@[simp]
theorem ofEq_symm (h : X = Y) : (ofEq h).symm = ofEq h.symm := by
  subst h
  rw [ofEq_rfl, refl_symm]

/-- The composite of the casts along `h₁` and `h₂` is the cast along `h₁.trans h₂`. -/
@[simp]
theorem ofEq_trans (h₁ : X = Y) (h₂ : Y = Z) : (ofEq h₁).trans (ofEq h₂) = ofEq (h₁.trans h₂) := by
  subst h₁ h₂
  rw [ofEq_rfl, refl_trans]

/-- The cast along `h : X = Y` maps a point `x` to `x`, cast along the equality of the underlying
types. -/
theorem ofEq_apply (h : X = Y) (x : X) : ofEq h x = cast (congrArg carrier h) x := by
  subst h
  rw [ofEq_rfl, coe_refl, id, cast_eq]

/-- The cast along `h : X = Y` maps an index `s` to `s`, cast along the equality of the index
types. -/
theorem ofEq_idxIso_apply (h : X = Y) (s : X.Idx) :
    (ofEq h).idxIso s = cast (congrArg Idx h) s := by
  subst h
  rw [ofEq_rfl, refl_idxIso, OrderIso.refl_apply, cast_eq]

/-- The cast between the faces of `X` at equal strata maps a point to itself. -/
@[simp]
theorem ofEq_face_apply_coe {s t : X.Idx} (h : s = t) (x : X.face s) :
    (ofEq (congrArg X.face h) x).val = x.val := by
  subst h
  rw [ofEq_rfl, coe_refl, id]

/-- The cast between the faces of `X` at equal strata maps an index to itself. -/
@[simp]
theorem ofEq_face_idxIso_apply_coe {s t : X.Idx} (h : s = t) (u : (X.face s).Idx) :
    ((ofEq (congrArg X.face h)).idxIso u).val = u.val := by
  subst h
  rw [ofEq_rfl, refl_idxIso, OrderIso.refl_apply]

/-- Casts of cells are natural: for a family of isomorphisms of cells `e a : Iso (F a) (G a)`
and an equality `h : a = b`, following `e a` by the cast from `G a` to `G b` is following the
cast from `F a` to `F b` by `e b`. -/
theorem ofEq_naturality {α : Sort*} {F G : α → PLCell.{u}} (e : ∀ a, Iso (F a) (G a))
    {a b : α} (h : a = b) :
    (e a).trans (ofEq (congrArg G h)) = (ofEq (congrArg F h)).trans (e b) := by
  subst h
  rw [ofEq_rfl, ofEq_rfl, trans_refl, refl_trans]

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

/-- The face of the identity of `X` at `s` is the cast from the face of `X` at `s` to that at
`(Iso.refl X).idxIso s`, which is `s`. -/
theorem face_refl (X : PLCell.{u}) (s : X.Idx) :
    (Iso.refl X).face s = ofEq (congrArg X.face (by rw [refl_idxIso, OrderIso.refl_apply])) := by
  ext x
  apply Subtype.ext
  simp

/-- The face at `s` of a composite of isomorphisms of cells is the composite of the faces, at `s`
and at its image, followed by the cast between the faces of `Z` at `g.idxIso (f.idxIso s)` and
at `(f.trans g).idxIso s`, which are equal. -/
theorem face_trans (f : Iso X Y) (g : Iso Y Z) (s : X.Idx) :
    (f.trans g).face s = ((f.face s).trans (g.face (f.idxIso s))).trans
      (ofEq (congrArg Z.face (by rw [trans_idxIso, OrderIso.trans_apply]))) := by
  ext x
  apply Subtype.ext
  simp

/-- The face of the inverse of `f` at the image `f.idxIso s` of `s` is the inverse of the face of
`f` at `s`, followed by the cast between the faces of `X` at `s` and at
`f.symm.idxIso (f.idxIso s)`, which are equal. -/
theorem face_symm (f : Iso X Y) (s : X.Idx) :
    f.symm.face (f.idxIso s) = (f.face s).symm.trans
      (ofEq (congrArg X.face (by rw [symm_idxIso, OrderIso.symm_apply_apply]))) := by
  ext y
  apply Subtype.ext
  simp

/-- The face of an isomorphism `f : Iso X Y` at the greatest stratum, read through the
isomorphisms `faceTopIso` of the faces at the greatest strata with the cells (and the cast
between the faces of `Y` at `f.idxIso ⊤` and at `⊤`), is `f`. -/
theorem face_top (f : Iso X Y) :
    (f.face ⊤).trans ((ofEq (congrArg Y.face f.idxIso.map_top)).trans Y.faceTopIso) =
      X.faceTopIso.trans f := by
  ext x
  simp

/-- The face at `t` of the face of `f : Iso X Y` at `s`, read through the isomorphisms
`faceFaceIso` of faces of faces with faces (and the cast between the faces of `Y` at
`((f.face s).idxIso t).val` and at `f.idxIso t.val`), is the face of `f` at `t.val`. -/
theorem face_face (f : Iso X Y) (s : X.Idx) (t : (X.face s).Idx) :
    ((f.face s).face t).trans ((Y.faceFaceIso (f.idxIso s) ((f.face s).idxIso t)).trans
      (ofEq (congrArg Y.face (f.face_idxIso_apply_coe s t)))) =
      (X.faceFaceIso s t).trans (f.face t.val) := by
  ext x
  apply Subtype.ext
  simp

end Iso

end PLCell

end SymplecticGeometry

end
