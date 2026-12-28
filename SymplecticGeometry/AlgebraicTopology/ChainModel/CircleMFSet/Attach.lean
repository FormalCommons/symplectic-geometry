/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.ChainModel.CircleMFSet.Basic
public import SymplecticGeometry.AlgebraicTopology.ChainModel.MFSet.Attach

/-!
# Faces and boundaries of circle cells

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

## Main results

* `SymplecticGeometry.CircleMFSet.boundaryι_injective`: the inclusion of the boundary is injective
  on indices.
* `SymplecticGeometry.CircleMFSet.facesMap_id`, `SymplecticGeometry.CircleMFSet.facesMap_comp`,
  `SymplecticGeometry.CircleMFSet.boundaryMap_id`,
  `SymplecticGeometry.CircleMFSet.boundaryMap_comp`,
  `SymplecticGeometry.CircleMFSet.boundaryMap_comp_boundaryι`: faces and boundaries are functorial
  in morphisms of circle cells, compatibly with the inclusions of the boundaries.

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

end CircleMFSet

end SymplecticGeometry

end
