/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.ChainModel.CircleMFSet.Basic
public import SymplecticGeometry.AlgebraicTopology.ChainModel.MFSet.Attach
public import SymplecticGeometry.AlgebraicTopology.ChainModel.MFSet.Collared

/-!
# Faces and boundaries of circle cells, and attaching circle cells

Let `E` be a space with a jointly continuous action of `Circle` whose orbit projection is a
principal `Circle`-bundle, given by a proof `hE` of the field
`SymplecticGeometry.CircleMFSet.exists_principalBundle`. A circle cell `X : CircleCell E`
(`SymplecticGeometry.CircleCell`) gives two circle MF-sets with space `E`:

* `SymplecticGeometry.CircleMFSet.faces hE X`, whose MF-set of bases is the MF-set of faces
  `SymplecticGeometry.MFSet.faces X.base` of the base, whose map at a stratum `s` is that of the
  face `X.face s`, and whose face shifts are `0`;
* `SymplecticGeometry.CircleMFSet.boundary hE X`, the same over the boundary
  `SymplecticGeometry.MFSet.boundary X.base`, with the inclusion
  `SymplecticGeometry.CircleMFSet.boundaryι hE X : boundary hE X ⟶ faces hE X` over
  `SymplecticGeometry.MFSet.boundaryι`, with the identity of `E`.

A morphism of circle cells `f : X ⟶ X'` (`SymplecticGeometry.CircleCell.Hom`) gives morphisms
`SymplecticGeometry.CircleMFSet.facesMap hE f` and `SymplecticGeometry.CircleMFSet.boundaryMap hE f`
over `SymplecticGeometry.MFSet.facesMap` and `SymplecticGeometry.MFSet.boundaryMap` of its
isomorphism of bases, with the identity of `E` and the restrictions of the shift of `f` to the
faces. These respect identities and composites, so they are
the maps of functors `SymplecticGeometry.CircleMFSet.facesFunctor hE` and
`SymplecticGeometry.CircleMFSet.boundaryFunctor hE` on the groupoid of circle cells, and they
commute with the inclusions of the boundaries
(`SymplecticGeometry.CircleMFSet.boundaryMap_comp_boundaryι`), which form a natural
transformation `SymplecticGeometry.CircleMFSet.boundaryFunctorι hE`. At a stratum `s`, the
morphism of circle cells of `facesMap hE f` or `boundaryMap hE f` is the face
`SymplecticGeometry.CircleCell.Hom.face f s` of `f`.

For an index `i` of a circle MF-set `Y`, the face identifications of `Y` at `i`, with the face
shifts of `Y`, form the morphism `SymplecticGeometry.CircleMFSet.facesHom Y i` from
`faces Y.exists_principalBundle (Y.circleCell i)` to `Y`, over
`SymplecticGeometry.MFSet.facesHom`; at a stratum `s`, its morphism of circle cells is
`SymplecticGeometry.CircleMFSet.faceHom Y i s`.

A morphism `g : boundary hE X ⟶ Y` into a circle MF-set `Y` gives, for each proper face of `X`, an
index of `Y` and a morphism of circle cells from that face, composed with the map of spaces of `g`,
to the circle cell of the index (`SymplecticGeometry.CircleMFSet.Hom.cellHom`). These are the
objects in which the saturation of circle MF-sets in Pardon's construction is stated
[Pardon2016, §8.7], as `SymplecticGeometry.MFSet.boundary` is for MF-sets.

Given circle cells `X a : CircleCell Y.space` and morphisms `b a : boundary _ (X a) ⟶ Y` whose maps
of spaces are the identity, `SymplecticGeometry.CircleMFSet.attachCells b hb` attaches the `X a` to
`Y`. Its bases, cells and face identifications are those of the attachment
`SymplecticGeometry.MFSet.attachCells` of the bases along the morphisms of bases of the `b a`, and
its space is that of `Y`. Only the maps to the space and the face shifts are new: an index of `Y`
keeps its map, and the attached index of `X a` gets the map of `X a`. At each face, the face
identification moves these maps by a piecewise-linear shift of the circle coordinate, the face
shift of `Y`, `0`, or a shift of `b a`
(`SymplecticGeometry.CircleMFSet.exists_attachCells_faceShift`), and since the action on the
space is free, that shift is the face shift. The morphisms
`SymplecticGeometry.CircleMFSet.toAttachCells` from `Y` and
`SymplecticGeometry.CircleMFSet.facesToAttachCells` from the faces of each `X a` lie over
`SymplecticGeometry.MFSet.toAttachCells` and `SymplecticGeometry.MFSet.facesToAttachCells`, and
the second extends `b a` followed by the first. This is the step of the construction of saturated
circle MF-sets that adds missing circle cells [Pardon2016, §8.7], as `MFSet.attachCells` is for
MF-sets.

## Main definitions

* `SymplecticGeometry.CircleMFSet.faces`, `SymplecticGeometry.CircleMFSet.boundary`,
  `SymplecticGeometry.CircleMFSet.boundaryι`: the circle MF-sets of faces and of proper faces of a
  circle cell, and the inclusion of the second into the first.
* `SymplecticGeometry.CircleMFSet.facesMap`, `SymplecticGeometry.CircleMFSet.boundaryMap`,
  `SymplecticGeometry.CircleMFSet.facesFunctor`, `SymplecticGeometry.CircleMFSet.boundaryFunctor`,
  `SymplecticGeometry.CircleMFSet.boundaryFunctorι`: their functoriality in morphisms of circle
  cells.
* `SymplecticGeometry.CircleMFSet.facesHom`: the morphism to a circle MF-set from the faces of the
  circle cell of one of its indices.
* `SymplecticGeometry.CircleMFSet.attachCells`, `SymplecticGeometry.CircleMFSet.toAttachCells`,
  `SymplecticGeometry.CircleMFSet.facesToAttachCells`: the attachment of circle cells along
  morphisms from their boundaries, and the morphisms to it from the circle MF-set they are attached
  to and from the faces of each attached circle cell.

## Main results

* `SymplecticGeometry.CircleMFSet.boundaryι_injective`: the inclusion of the boundary is injective
  on indices.
* `SymplecticGeometry.CircleMFSet.facesMap_id`, `SymplecticGeometry.CircleMFSet.facesMap_comp`,
  `SymplecticGeometry.CircleMFSet.boundaryMap_id`,
  `SymplecticGeometry.CircleMFSet.boundaryMap_comp`,
  `SymplecticGeometry.CircleMFSet.boundaryMap_comp_boundaryι`: faces and boundaries are functorial
  in morphisms of circle cells, compatibly with the inclusions of the boundaries.
* `SymplecticGeometry.CircleMFSet.toAttachCells_injective`: the morphism to the attachment is
  injective on indices.
* `SymplecticGeometry.CircleMFSet.boundaryι_facesToAttachCells`: in the attachment, each `b a`
  extends over the faces of `X a`.
* `SymplecticGeometry.CircleMFSet.hasCollaredCells_attachCells`: attaching circle cells over
  collared bases keeps the bases collared.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016], §8.7
-/

public section

noncomputable section

open CategoryTheory Bundle MulAction TauCeti

namespace SymplecticGeometry

open OrderedTriangulation

namespace CircleMFSet

universe v

variable {E : Type v} [TopologicalSpace E] [MulAction Circle E] [ContinuousSMul Circle E]
  (hE : ∃ A : MapFiber.Atlas Circle (Quotient.mk (orbitRel Circle E)),
    letI := A.fiberBundle
    PrincipalBundle Circle (OrbitFiber Circle E))

/-! ### The circle MF-sets of faces and of the boundary -/

section Faces

variable (X : CircleCell E)

/-- The **circle MF-set of faces** of a circle cell `X` into `E`: the MF-set of faces of the base
of `X` (`MFSet.faces`), the space `E`, at a stratum `s` the map of the face `X.face s`, and face
shifts `0`. -/
@[expose, implicit_reducible]
def faces : CircleMFSet.{v} where
  base := MFSet.faces X.base
  space := E
  exists_principalBundle := hE
  map s := (X.face s).map
  faceShift _ _ _ := 0
  isPLMap_faceShift _ _ := isPLMap_const _ _ 0
  smul_map_faceIso s t x := by
    rw [AddCircle.toCircle_zero, one_smul]
    exact congrArg X.map (PLCell.faceFaceIso_apply_coe X.base s t x)

@[simp]
theorem faces_base : (faces hE X).base = MFSet.faces X.base :=
  (rfl)

@[simp]
theorem faces_space : (faces hE X).space = E :=
  (rfl)

theorem faces_map (s : (faces hE X).base.ι) : (faces hE X).map s = (X.face s).map :=
  (rfl)

@[simp]
theorem faces_map_apply (s : (faces hE X).base.ι) (x : (faces hE X).base.cell s) :
    (faces hE X).map s x = X.map x.val :=
  (rfl)

@[simp]
theorem faces_faceShift_apply (s : (faces hE X).base.ι) (t : ((faces hE X).base.cell s).Idx)
    (x : ((faces hE X).base.cell s).face t) : (faces hE X).faceShift s t x = 0 :=
  (rfl)

/-- The circle cell of a stratum `s` in the circle MF-set of faces of `X` is the face of `X` at
`s`. -/
theorem faces_circleCell (s : (faces hE X).base.ι) : (faces hE X).circleCell s = X.face s :=
  (rfl)

/-- The **circle MF-set of the boundary** of a circle cell `X` into `E`: the boundary of the base
of `X` (`MFSet.boundary`), the space `E`, at a proper stratum `s` the map of the face
`X.face s`, and face shifts `0`. -/
@[expose, implicit_reducible]
def boundary : CircleMFSet.{v} where
  base := MFSet.boundary X.base
  space := E
  exists_principalBundle := hE
  map s := (X.face s.val).map
  faceShift _ _ _ := 0
  isPLMap_faceShift _ _ := isPLMap_const _ _ 0
  smul_map_faceIso s t x := by
    rw [AddCircle.toCircle_zero, one_smul]
    exact congrArg X.map (PLCell.faceFaceIso_apply_coe X.base s.val t x)

@[simp]
theorem boundary_base : (boundary hE X).base = MFSet.boundary X.base :=
  (rfl)

@[simp]
theorem boundary_space : (boundary hE X).space = E :=
  (rfl)

theorem boundary_map (s : (boundary hE X).base.ι) : (boundary hE X).map s = (X.face s.val).map :=
  (rfl)

@[simp]
theorem boundary_map_apply (s : (boundary hE X).base.ι) (x : (boundary hE X).base.cell s) :
    (boundary hE X).map s x = X.map x.val :=
  (rfl)

@[simp]
theorem boundary_faceShift_apply (s : (boundary hE X).base.ι)
    (t : ((boundary hE X).base.cell s).Idx) (x : ((boundary hE X).base.cell s).face t) :
    (boundary hE X).faceShift s t x = 0 :=
  (rfl)

/-- The circle cell of a proper stratum `s` in the circle MF-set of the boundary of `X` is the
face of `X` at `s`. -/
theorem boundary_circleCell (s : (boundary hE X).base.ι) :
    (boundary hE X).circleCell s = X.face s.val :=
  (rfl)

/-- The inclusion of the circle MF-set of the boundary of a circle cell into that of its faces:
the inclusion `MFSet.boundaryι` of the bases, the identity of `E`, and shifts `0`. -/
def boundaryι : boundary hE X ⟶ faces hE X where
  spaceMap := ContinuousMap.id E
  spaceMap_smul _ _ := rfl
  base := MFSet.boundaryι X.base
  shift _ _ := 0
  isPLMap_shift _ := isPLMap_const _ _ 0
  smul_map s n := by
    rw [AddCircle.toCircle_zero, one_smul]
    exact congrArg X.map (congrArg Subtype.val (CategoryTheory.id_apply n))

@[simp]
theorem boundaryι_spaceMap : Hom.spaceMap (boundaryι hE X) = ContinuousMap.id E :=
  (rfl)

@[simp]
theorem boundaryι_base : Hom.base (boundaryι hE X) = MFSet.boundaryι X.base :=
  (rfl)

@[simp]
theorem boundaryι_shift_apply (s : (boundary hE X).base.ι) (n : (boundary hE X).base.cell s) :
    Hom.shift (boundaryι hE X) s n = 0 :=
  (rfl)

/-- The inclusion of the boundary of a circle cell into its faces is injective on indices. -/
theorem boundaryι_injective : Function.Injective (Hom.base (boundaryι hE X)).map :=
  MFSet.boundaryι_injective X.base

end Faces

/-! ### Morphisms of circle cells act on faces and boundaries -/

section Map

variable {X X' X'' : CircleCell E}

/-- The morphism of circle MF-sets of faces given by a morphism of circle cells `f : X ⟶ X'`:
the morphism `MFSet.facesMap` of the bases given by the isomorphism of bases of `f`, the identity
of `E`, and the shift of `f`, restricted to each face. -/
@[expose]
def facesMap (f : X ⟶ X') : faces hE X ⟶ faces hE X' where
  spaceMap := ContinuousMap.id E
  spaceMap_smul _ _ := rfl
  base := MFSet.facesMap (CircleCell.Hom.baseIso f)
  shift s (n : X.base.face s) := CircleCell.Hom.shift f n.val
  isPLMap_shift _ := (CircleCell.Hom.isPLMap_shift f).comp PLCell.isPLMap_face_val
  smul_map s (n : X.base.face s) := by
    refine Eq.trans ?_ (CircleCell.Hom.smul_map_baseIso f n.val)
    exact congrArg (fun y => (CircleCell.Hom.shift f n.val).toCircle • X'.map y)
      (PLCell.Iso.face_apply_coe _ s n)

@[simp]
theorem facesMap_spaceMap (f : X ⟶ X') :
    Hom.spaceMap (facesMap hE f) = ContinuousMap.id E :=
  (rfl)

@[simp]
theorem facesMap_base (f : X ⟶ X') :
    Hom.base (facesMap hE f) = MFSet.facesMap (CircleCell.Hom.baseIso f) :=
  (rfl)

@[simp]
theorem facesMap_shift_apply (f : X ⟶ X') (s : (faces hE X).base.ι)
    (n : (faces hE X).base.cell s) :
    Hom.shift (facesMap hE f) s n = CircleCell.Hom.shift f n.val :=
  (rfl)

/-- At a stratum `s`, the morphism of faces given by a morphism of circle cells `f` is the face
`CircleCell.Hom.face f s` of `f` at `s`. -/
@[simp]
theorem cellHom_facesMap (f : X ⟶ X') (s : (faces hE X).base.ι) :
    Hom.cellHom (facesMap hE f) s = CircleCell.Hom.face f s :=
  CircleCell.hom_ext
    ((Hom.cellHom_baseIso _ s).trans
      ((MFSet.facesMap_iso _ s).trans (CircleCell.Hom.face_baseIso f s).symm))
    (funext fun n => (congrFun (Hom.cellHom_shift _ s) n).trans
      (CircleCell.Hom.face_shift_apply f s n).symm)

@[simp]
theorem facesMap_id (X : CircleCell E) : facesMap hE (𝟙 X) = 𝟙 (faces hE X) :=
  hom_ext rfl (by
    rw [facesMap_base, CircleCell.id_baseIso, MFSet.facesMap_id, id_base]
    -- The two identities are of `MFSet.faces X.base`, written in two ways (`faces_base`); `rw`
    -- cannot use `faces_base` here, since the identity depends on the object.
    rfl)

@[simp]
theorem facesMap_comp (f : X ⟶ X') (g : X' ⟶ X'') :
    facesMap hE (f ≫ g) = facesMap hE f ≫ facesMap hE g :=
  hom_ext rfl (by
    rw [facesMap_base, CircleCell.comp_baseIso, MFSet.facesMap_comp, comp_base, facesMap_base,
      facesMap_base])

/-- **Faces of circle cells, as a functor** from the groupoid of circle cells into `E` to circle
MF-sets: it sends a circle cell `X` to `faces hE X` and a morphism `f` to `facesMap hE f`. -/
@[expose, simps -isSimp obj map]
def facesFunctor : CircleCell E ⥤ CircleMFSet.{v} where
  obj := faces hE
  map := facesMap hE
  map_id := facesMap_id hE
  map_comp := facesMap_comp hE

instance (f : X ⟶ X') : IsIso (facesMap hE f) :=
  (facesFunctor hE).map_isIso f

@[simp]
theorem facesMap_inv (f : X ⟶ X') : facesMap hE (inv f) = inv (facesMap hE f) :=
  (facesFunctor hE).map_inv f

/-- The morphism of circle MF-sets of boundaries given by a morphism of circle cells
`f : X ⟶ X'`: the morphism `MFSet.boundaryMap` of the bases given by the isomorphism of bases of
`f`, the identity of `E`, and the shift of `f`, restricted to each proper face. -/
@[expose]
def boundaryMap (f : X ⟶ X') : boundary hE X ⟶ boundary hE X' where
  spaceMap := ContinuousMap.id E
  spaceMap_smul _ _ := rfl
  base := MFSet.boundaryMap (CircleCell.Hom.baseIso f)
  shift s (n : X.base.face s.val) := CircleCell.Hom.shift f n.val
  isPLMap_shift _ := (CircleCell.Hom.isPLMap_shift f).comp PLCell.isPLMap_face_val
  smul_map s (n : X.base.face s.val) := by
    have h : ((MFSet.boundaryMap (CircleCell.Hom.baseIso f)).iso s n).val =
        CircleCell.Hom.baseIso f n.val := by
      rw [MFSet.boundaryMap_iso]
      exact PLCell.Iso.face_apply_coe _ s.val n
    refine Eq.trans ?_ (CircleCell.Hom.smul_map_baseIso f n.val)
    exact congrArg (fun y => (CircleCell.Hom.shift f n.val).toCircle • X'.map y) h

@[simp]
theorem boundaryMap_spaceMap (f : X ⟶ X') :
    Hom.spaceMap (boundaryMap hE f) = ContinuousMap.id E :=
  (rfl)

@[simp]
theorem boundaryMap_base (f : X ⟶ X') :
    Hom.base (boundaryMap hE f) = MFSet.boundaryMap (CircleCell.Hom.baseIso f) :=
  (rfl)

@[simp]
theorem boundaryMap_shift_apply (f : X ⟶ X') (s : (boundary hE X).base.ι)
    (n : (boundary hE X).base.cell s) :
    Hom.shift (boundaryMap hE f) s n = CircleCell.Hom.shift f n.val :=
  (rfl)

/-- At a proper stratum `s`, the morphism of boundaries given by a morphism of circle cells `f` is
the face `CircleCell.Hom.face f s` of `f` at `s`. -/
@[simp]
theorem cellHom_boundaryMap (f : X ⟶ X') (s : (boundary hE X).base.ι) :
    Hom.cellHom (boundaryMap hE f) s = CircleCell.Hom.face f s.val :=
  CircleCell.hom_ext
    ((Hom.cellHom_baseIso _ s).trans
      ((MFSet.boundaryMap_iso _ s).trans (CircleCell.Hom.face_baseIso f s.val).symm))
    (funext fun n => (congrFun (Hom.cellHom_shift _ s) n).trans
      (CircleCell.Hom.face_shift_apply f s.val n).symm)

/-- The morphisms of boundaries and of faces given by a morphism of circle cells commute with the
inclusions of the boundaries into the faces. -/
@[reassoc (attr := simp)]
theorem boundaryMap_comp_boundaryι (f : X ⟶ X') :
    boundaryMap hE f ≫ boundaryι hE X' = boundaryι hE X ≫ facesMap hE f :=
  hom_ext rfl (by
    rw [comp_base, comp_base, boundaryMap_base, boundaryι_base, boundaryι_base, facesMap_base]
    exact MFSet.boundaryMap_comp_boundaryι _)

@[simp]
theorem boundaryMap_id (X : CircleCell E) : boundaryMap hE (𝟙 X) = 𝟙 (boundary hE X) :=
  hom_ext rfl (by
    rw [boundaryMap_base, CircleCell.id_baseIso, MFSet.boundaryMap_id, id_base]
    -- The two identities are of `MFSet.boundary X.base`, written in two ways (`boundary_base`);
    -- `rw` cannot use `boundary_base` here, since the identity depends on the object.
    rfl)

@[simp]
theorem boundaryMap_comp (f : X ⟶ X') (g : X' ⟶ X'') :
    boundaryMap hE (f ≫ g) = boundaryMap hE f ≫ boundaryMap hE g :=
  hom_ext rfl (by
    rw [boundaryMap_base, CircleCell.comp_baseIso, MFSet.boundaryMap_comp, comp_base,
      boundaryMap_base, boundaryMap_base])

/-- **Boundaries of circle cells, as a functor** from the groupoid of circle cells into `E` to
circle MF-sets: it sends a circle cell `X` to `boundary hE X` and a morphism `f` to
`boundaryMap hE f`. -/
@[expose, simps -isSimp obj map]
def boundaryFunctor : CircleCell E ⥤ CircleMFSet.{v} where
  obj := boundary hE
  map := boundaryMap hE
  map_id := boundaryMap_id hE
  map_comp := boundaryMap_comp hE

instance (f : X ⟶ X') : IsIso (boundaryMap hE f) :=
  (boundaryFunctor hE).map_isIso f

@[simp]
theorem boundaryMap_inv (f : X ⟶ X') : boundaryMap hE (inv f) = inv (boundaryMap hE f) :=
  (boundaryFunctor hE).map_inv f

/-- The inclusions `SymplecticGeometry.CircleMFSet.boundaryι hE X` of the boundaries of circle
cells into their faces, as a natural transformation from
`SymplecticGeometry.CircleMFSet.boundaryFunctor hE` to
`SymplecticGeometry.CircleMFSet.facesFunctor hE`. -/
def boundaryFunctorι : boundaryFunctor hE ⟶ facesFunctor hE where
  app := boundaryι hE
  naturality _ _ f := boundaryMap_comp_boundaryι hE f

@[simp]
theorem boundaryFunctorι_app (X : CircleCell E) : (boundaryFunctorι hE).app X = boundaryι hE X :=
  (rfl)

end Map

/-! ### Morphisms from the faces of a circle cell -/

section FacesHom

variable (Y : CircleMFSet.{v})

/-- The morphism to a circle MF-set `Y` from the circle MF-set of faces of the circle cell of an
index `i`: the morphism `MFSet.facesHom` of the bases, which sends a stratum `s` to the face index
`Y.base.faceIdx i s` through the face identification, the identity of the space of `Y`, and at
`s` the face shift `Y.faceShift i s`. -/
@[expose]
def facesHom (i : Y.base.ι) : faces Y.exists_principalBundle (Y.circleCell i) ⟶ Y where
  spaceMap := ContinuousMap.id Y.space
  spaceMap_smul _ _ := rfl
  base := MFSet.facesHom Y.base i
  shift := Y.faceShift i
  isPLMap_shift := Y.isPLMap_faceShift i
  smul_map := Y.smul_map_faceIso i

@[simp]
theorem facesHom_spaceMap (i : Y.base.ι) :
    Hom.spaceMap (Y.facesHom i) = ContinuousMap.id Y.space :=
  (rfl)

@[simp]
theorem facesHom_base (i : Y.base.ι) : Hom.base (Y.facesHom i) = MFSet.facesHom Y.base i :=
  (rfl)

@[simp]
theorem facesHom_shift (i : Y.base.ι) : Hom.shift (Y.facesHom i) = Y.faceShift i :=
  (rfl)

/-- At a stratum `s`, the morphism to `Y` from the faces of the circle cell of `i` is the face
identification `Y.faceHom i s` of `Y`. -/
@[simp]
theorem cellHom_facesHom (i : Y.base.ι)
    (s : (faces Y.exists_principalBundle (Y.circleCell i)).base.ι) :
    Hom.cellHom (Y.facesHom i) s = Y.faceHom i s :=
  CircleCell.hom_ext
    ((Hom.cellHom_baseIso _ s).trans
      ((MFSet.facesHom_iso _ i s).trans (faceHom_baseIso Y i s).symm))
    ((Hom.cellHom_shift _ s).trans (faceHom_shift Y i s).symm)

end FacesHom

/-! ### Attaching circle cells along their boundaries -/

section Attach

variable {Y : CircleMFSet.{v}} {α : Type} {X : α → CircleCell Y.space}
  (b : ∀ a, boundary Y.exists_principalBundle (X a) ⟶ Y)

/-- The maps to the space of `Y` of the indices of the MF-set `MFSet.attachCells` of the bases:
an index of `Y` has its map in `Y`, and an index `⟨a, s⟩` that comes from the faces of `X a` has
the map of the face `(X a).face s`. Only the greatest stratum `s = ⊤` occurs: it is the attached
index of `X a`. -/
def attachCellsMap : (p : (MFSet.attachCells fun a => Hom.base (b a)).ι) →
    C((MFSet.attachCells fun a => Hom.base (b a)).cell p, Y.space)
  | .inl j => ((X j.val.1).face j.val.2).map
  | .inr i => Y.map i

theorem attachCellsMap_attachCellsIdx (a : α) :
    attachCellsMap b (MFSet.attachCellsIdx (fun a => Hom.base (b a)) a) = ((X a).face ⊤).map :=
  (rfl)

/-- The maps `SymplecticGeometry.CircleMFSet.attachCellsMap`, read through the cast along an
equality of indices `p' = p`. -/
theorem attachCellsMap_eqToHom_apply {p p' : (MFSet.attachCells fun a => Hom.base (b a)).ι}
    (h : p' = p) (x : (MFSet.attachCells fun a => Hom.base (b a)).cell p') :
    attachCellsMap b p (eqToHom (congrArg (MFSet.attachCells fun a => Hom.base (b a)).cell h) x) =
      attachCellsMap b p' x := by
  subst h
  rw [eqToHom_refl, CategoryTheory.id_apply]

variable (hb : ∀ a, Hom.spaceMap (b a) = ContinuousMap.id Y.space)

include hb in
/-- At a stratum `s` of the attached cell `X a` other than the greatest one, the face
identification of the attachment of the bases moves the maps
`SymplecticGeometry.CircleMFSet.attachCellsMap` by the shift of `b a` at `s`. -/
theorem smul_attachCellsMap_faceIso_attachCellsIdx (a : α)
    (s : ((MFSet.attachCells fun a => Hom.base (b a)).cell
      (MFSet.attachCellsIdx (fun a => Hom.base (b a)) a)).Idx)
    (hs : s.val ≠ ⊤) (x : ((MFSet.attachCells fun a => Hom.base (b a)).cell
      (MFSet.attachCellsIdx (fun a => Hom.base (b a)) a)).face s) :
    (Hom.shift (b a) ⟨s.val, hs⟩ ((X a).base.faceFaceIso ⊤ s x)).toCircle •
        attachCellsMap b ((MFSet.attachCells fun a => Hom.base (b a)).faceIdx
          (MFSet.attachCellsIdx (fun a => Hom.base (b a)) a) s)
          ((MFSet.attachCells fun a => Hom.base (b a)).faceIso
            (MFSet.attachCellsIdx (fun a => Hom.base (b a)) a) s x) =
      attachCellsMap b (MFSet.attachCellsIdx (fun a => Hom.base (b a)) a) x.val := by
  rw [MFSet.attachCells_faceIso_attachCellsIdx (fun a => Hom.base (b a)) a s hs]
  -- The cells depend on the indices, so `rw` cannot split the composite under `attachCellsMap b`.
  refine (congrArg (_ • ·) ((congrArg (attachCellsMap b _)
    ((CategoryTheory.comp_apply _ _ x).trans (CategoryTheory.comp_apply _ _ _))).trans
    (attachCellsMap_eqToHom_apply b
      (MFSet.attachCells_faceIdx_attachCellsIdx (fun a => Hom.base (b a)) a s hs).symm _))).trans ?_
  -- At an index of `Y`, `attachCellsMap b` is the map of `Y` by its definition.
  refine (Hom.smul_map (b a) ⟨s.val, hs⟩ _).trans ?_
  rw [hb]
  refine (ContinuousMap.id_apply _).trans ((boundary_map_apply _ _ _ _).trans ?_)
  refine (congrArg (X a).map (PLCell.faceFaceIso_apply_coe (X a).base ⊤ s x)).trans ?_
  rw [attachCellsMap_attachCellsIdx]
  exact (CircleCell.face_map_apply _ _ _).symm

include hb in
/-- Every face identification of the attachment of the bases moves the maps
`SymplecticGeometry.CircleMFSet.attachCellsMap` by a piecewise-linear shift of the circle
coordinate: at an index of `Y` the face shift of `Y`, at the greatest stratum `0`, and at a
proper stratum `s` of an attached cell `X a` the shift of `b a` at `s`. -/
theorem exists_attachCells_faceShift (p : (MFSet.attachCells fun a => Hom.base (b a)).ι)
    (s : ((MFSet.attachCells fun a => Hom.base (b a)).cell p).Idx) :
    ∃ c : ((MFSet.attachCells fun a => Hom.base (b a)).cell p).face s → AddCircle (1 : ℝ),
      (((MFSet.attachCells fun a => Hom.base (b a)).cell p).face s).triangulation.IsPLMap
        addCircle c ∧
      ∀ x, (c x).toCircle •
          attachCellsMap b ((MFSet.attachCells fun a => Hom.base (b a)).faceIdx p s)
            ((MFSet.attachCells fun a => Hom.base (b a)).faceIso p s x) =
        attachCellsMap b p x.val := by
  obtain ⟨i, rfl⟩ | ⟨a, rfl⟩ := MFSet.mem_range_or_eq_attachCellsIdx _ p
  · refine ⟨Y.faceShift i s, Y.isPLMap_faceShift i s, fun x => ?_⟩
    exact Y.smul_map_faceIso i s x
  · by_cases hs : s.val = ⊤
    · obtain rfl : s = ⊤ := Subtype.ext (hs.trans PLCell.coe_top_face.symm)
      refine ⟨0, isPLMap_const _ _ 0, fun x => ?_⟩
      rw [Pi.zero_apply, AddCircle.toCircle_zero, one_smul, MFSet.faceIso_top_apply,
        attachCellsMap_eqToHom_apply]
      exact ((MFSet.attachCells fun a => Hom.base (b a)).faceIdx_top _).symm
    · exact ⟨fun x => Hom.shift (b a) ⟨s.val, hs⟩ ((X a).base.faceFaceIso ⊤ s x),
        (Hom.isPLMap_shift (b a) _).comp (PLCell.Iso.isPLMap _),
        smul_attachCellsMap_faceIso_attachCellsIdx b hb a s hs⟩

/-- The circle MF-set obtained by **attaching** the circle cells `X a` into the space of `Y`
along morphisms `b a` from their boundaries whose maps of spaces are the identity: its MF-set of
bases is `MFSet.attachCells` of the bases along the morphisms of bases of the `b a`, its space is
that of `Y`, an index of `Y` keeps its map, and the attached index of `X a` has the map of
`X a`. Its face shifts, which the maps determine since the action is free, are those of `Y` at
the indices of `Y`; at the attached index of `X a` they are `0` at the greatest stratum and the
shift of `b a` at the other strata
(`SymplecticGeometry.CircleMFSet.attachCells_faceShift_toAttachCells_map`, `faceShift_top`,
`SymplecticGeometry.CircleMFSet.attachCells_faceShift_attachCellsIdx`).
-/
@[expose, implicit_reducible]
def attachCells : CircleMFSet.{v} where
  base := MFSet.attachCells fun a => Hom.base (b a)
  space := Y.space
  exists_principalBundle := Y.exists_principalBundle
  map := attachCellsMap b
  faceShift p s := (exists_attachCells_faceShift b hb p s).choose
  isPLMap_faceShift p s := (exists_attachCells_faceShift b hb p s).choose_spec.1
  smul_map_faceIso p s := (exists_attachCells_faceShift b hb p s).choose_spec.2

@[simp]
theorem attachCells_base :
    (attachCells b hb).base = MFSet.attachCells fun a => Hom.base (b a) :=
  (rfl)

@[simp]
theorem attachCells_space : (attachCells b hb).space = Y.space :=
  (rfl)

theorem attachCells_map : (attachCells b hb).map = attachCellsMap b :=
  (rfl)

/-- The map of an index of `Y` in the attachment is its map in `Y`. -/
@[simp]
theorem attachCells_map_toAttachCells_map (i : Y.base.ι) :
    (attachCells b hb).map ((MFSet.toAttachCells fun a => Hom.base (b a)).map i) = Y.map i :=
  (rfl)

/-- The map of the attached index of `X a` is the map of `X a`, on the face of its base at the
greatest stratum. -/
@[simp]
theorem attachCells_map_attachCellsIdx (a : α) :
    (attachCells b hb).map (MFSet.attachCellsIdx (fun a => Hom.base (b a)) a) =
      ((X a).face ⊤).map :=
  (rfl)

/-- The face shifts of an index of `Y` in the attachment are its face shifts in `Y`. The stratum
and the point lie in the cell of the attachment, which is the cell of `Y` by
`MFSet.attachCells_cell_toAttachCells_map`; stated this way, `simp` rewrites with the lemma. -/
@[simp]
theorem attachCells_faceShift_toAttachCells_map (i : Y.base.ι)
    (s : ((attachCells b hb).base.cell
      ((MFSet.toAttachCells fun a => Hom.base (b a)).map i)).Idx)
    (x : ((attachCells b hb).base.cell
      ((MFSet.toAttachCells fun a => Hom.base (b a)).map i)).face s) :
    (attachCells b hb).faceShift ((MFSet.toAttachCells fun a => Hom.base (b a)).map i) s x =
      Y.faceShift i s x :=
  faceShift_eq_of_smul_map _ (Y.smul_map_faceIso i s x)

/-- The face shift of the attached index of `X a` at a stratum `s` other than the greatest one
is the shift of `b a` at `s`. At the greatest stratum it is `0`, by `faceShift_top`. The stratum
and the point lie in the cell of the attachment, which is the face of the base of `X a` at `⊤` by
`MFSet.attachCells_cell_attachCellsIdx`; stated this way, `simp` rewrites with the lemma. -/
@[simp]
theorem attachCells_faceShift_attachCellsIdx (a : α)
    (s : ((attachCells b hb).base.cell (MFSet.attachCellsIdx (fun a => Hom.base (b a)) a)).Idx)
    (hs : s.val ≠ ⊤)
    (x : ((attachCells b hb).base.cell
      (MFSet.attachCellsIdx (fun a => Hom.base (b a)) a)).face s) :
    (attachCells b hb).faceShift (MFSet.attachCellsIdx (fun a => Hom.base (b a)) a) s x =
      Hom.shift (b a) ⟨s.val, hs⟩ ((X a).base.faceFaceIso ⊤ s x) :=
  faceShift_eq_of_smul_map _ (smul_attachCellsMap_faceIso_attachCellsIdx b hb a s hs x)

/-- The morphism from `Y` to the attachment of circle cells: the identity of the space, the
morphism `MFSet.toAttachCells` of the bases, and shifts `0`. -/
def toAttachCells : Y ⟶ attachCells b hb where
  spaceMap := ContinuousMap.id Y.space
  spaceMap_smul _ _ := rfl
  base := MFSet.toAttachCells fun a => Hom.base (b a)
  shift _ _ := 0
  isPLMap_shift _ := isPLMap_const _ _ 0
  smul_map i n := by
    rw [AddCircle.toCircle_zero, one_smul, MFSet.toAttachCells_iso, attachCells_map,
      ContinuousMap.id_apply]
    -- At an index of `Y`, `attachCellsMap b` is the map of `Y` by its definition.
    exact attachCellsMap_eqToHom_apply b
      (p := (MFSet.toAttachCells fun a => Hom.base (b a)).map i) rfl n

@[simp]
theorem toAttachCells_spaceMap :
    Hom.spaceMap (toAttachCells b hb) = ContinuousMap.id Y.space :=
  (rfl)

@[simp]
theorem toAttachCells_base :
    Hom.base (toAttachCells b hb) = MFSet.toAttachCells fun a => Hom.base (b a) :=
  (rfl)

@[simp]
theorem toAttachCells_shift_apply (i : Y.base.ι) (n : Y.base.cell i) :
    Hom.shift (toAttachCells b hb) i n = 0 :=
  (rfl)

/-- The morphism from `Y` to the attachment of circle cells is injective on indices. -/
theorem toAttachCells_injective : Function.Injective (Hom.base (toAttachCells b hb)).map :=
  MFSet.toAttachCells_injective _

open scoped Classical in
/-- The morphism from the circle MF-set of faces of `X a` to the attachment of circle cells: the
identity of the space, the morphism of bases from the faces of the base of `X a` to
`MFSet.attachCells`, and at a stratum `s` the shift `0` if `s` is the greatest stratum and the
shift of `b a` at `s` otherwise. -/
def facesToAttachCells (a : α) : faces Y.exists_principalBundle (X a) ⟶ attachCells b hb where
  spaceMap := ContinuousMap.id Y.space
  spaceMap_smul _ _ := rfl
  base := MFSet.sigmaι (fun a => MFSet.faces (X a).base) a ≫
    MFSet.facesToAttachCells fun a => Hom.base (b a)
  shift (s : (X a).base.Idx) n := if hs : s = ⊤ then 0 else Hom.shift (b a) ⟨s, hs⟩ n
  isPLMap_shift (s : (X a).base.Idx) := by
    by_cases hs : s = ⊤
    · simp only [hs, dite_true]
      exact isPLMap_const _ _ 0
    · simp only [hs, dite_false]
      exact Hom.isPLMap_shift (b a) ⟨s, hs⟩
  smul_map (s : (X a).base.Idx) n := by
    rw [MFSet.comp_iso]
    -- `MFSet.sigmaι` is reducible: it maps `s` to `⟨a, s⟩`, through the identity of its cell. The
    -- map of `attachCells b hb` is `attachCellsMap b`, and that of `faces` at `s` is the map of
    -- `X a`, by definition; `rw` cannot reach these, since the cells depend on the indices.
    change _ • attachCellsMap b ((MFSet.facesToAttachCells fun a => Hom.base (b a)).map ⟨a, s⟩)
        ((𝟙 _ ≫ (MFSet.facesToAttachCells fun a => Hom.base (b a)).iso ⟨a, s⟩) n) =
      (X a).map n.val
    rw [Category.id_comp]
    split_ifs with hs
    · subst hs
      rw [AddCircle.toCircle_zero, one_smul, MFSet.facesToAttachCells_iso_top]
      refine (attachCellsMap_eqToHom_apply b (MFSet.facesToAttachCells_map_top _ a).symm
        n).trans ?_
      rw [attachCellsMap_attachCellsIdx]
      exact CircleCell.face_map_apply _ _ _
    · refine (congrArg ((Hom.shift (b a) ⟨s, hs⟩ n).toCircle • ·)
        ((congrArg (fun φ => attachCellsMap b _ (φ n))
          (MFSet.facesToAttachCells_iso_of_ne_top (fun a => Hom.base (b a)) a s hs)).trans
          ((congrArg (attachCellsMap b _) (CategoryTheory.comp_apply _ _ n)).trans
            (attachCellsMap_eqToHom_apply b
              (MFSet.facesToAttachCells_map_of_ne_top (fun a => Hom.base (b a)) a s hs).symm
              _)))).trans ?_
      refine (Hom.smul_map (b a) ⟨s, hs⟩ n).trans ?_
      rw [hb]
      exact (ContinuousMap.id_apply _).trans (boundary_map_apply _ _ _ _)

@[simp]
theorem facesToAttachCells_spaceMap (a : α) :
    Hom.spaceMap (facesToAttachCells b hb a) = ContinuousMap.id Y.space :=
  (rfl)

@[simp]
theorem facesToAttachCells_base (a : α) :
    Hom.base (facesToAttachCells b hb a) =
      MFSet.sigmaι (fun a => MFSet.faces (X a).base) a ≫
        MFSet.facesToAttachCells fun a => Hom.base (b a) :=
  (rfl)

open scoped Classical in
@[simp]
theorem facesToAttachCells_shift_apply (a : α)
    (s : (X a).base.Idx) (n : (X a).base.face s) :
    Hom.shift (facesToAttachCells b hb a) s n =
      if hs : s = ⊤ then 0 else Hom.shift (b a) ⟨s, hs⟩ n :=
  (rfl)

/-- In the attachment of circle cells, `b a` extends over the faces of `X a`: the inclusion of the
boundary of `X a` into its faces, followed by the morphism from the faces of `X a` to the
attachment, is `b a` followed by the morphism from `Y`. -/
@[reassoc]
theorem boundaryι_facesToAttachCells (a : α) :
    boundaryι Y.exists_principalBundle (X a) ≫ facesToAttachCells b hb a =
      b a ≫ toAttachCells b hb :=
  hom_ext (by rw [comp_spaceMap, comp_spaceMap, hb]; rfl) (by
    rw [comp_base, comp_base, boundaryι_base, facesToAttachCells_base, toAttachCells_base]
    exact MFSet.boundaryι_sigmaι_facesToAttachCells (fun a => Hom.base (b a)) a)

/-- Attaching circle cells over collared bases to a circle MF-set with collared bases gives a
circle MF-set with collared bases. -/
theorem hasCollaredCells_attachCells (hY : Y.base.HasCollaredCells)
    (hX : ∀ a, (X a).base.IsCollared) : (attachCells b hb).base.HasCollaredCells :=
  MFSet.hasCollaredCells_attachCells _ hY hX

end Attach

end CircleMFSet

end SymplecticGeometry

end
