/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.ChainModel.MFSet.Pushout
public import SymplecticGeometry.AlgebraicTopology.ChainModel.MFSet.Restrict
public import SymplecticGeometry.AlgebraicTopology.ChainModel.MFSet.Sigma
public import SymplecticGeometry.AlgebraicTopology.ChainModel.Cell.IsoFace

/-!
# Attaching cells to MF-sets along their boundaries

The strata of a cell `C : PLCell` form an MF-set, `SymplecticGeometry.MFSet.faces C`: its indices
are the strata `s : C.Idx`, the cell of `s` is the face `C.face s`, the face index of `s` at a
stratum `t` of that face is `t.val`, and the face identification is `PLCell.faceFaceIso s t`. The
two axioms of an MF-set are the compatibilities of `PLCell.faceFaceIso` with `PLCell.faceTopIso`
and with itself, which hold since all these isomorphisms are the identity on points. The
**boundary** `SymplecticGeometry.MFSet.boundary C` of a cell is the sub-MF-set
(`SymplecticGeometry.MFSet.restrict`) of `faces C` of the strata other than `⊤`, with the
inclusion `SymplecticGeometry.MFSet.boundaryι C`.

An isomorphism of cells `f : C ⟶ C'` maps the strata of `C` to those of `C'` by `f.idxIso`, and
restricts to isomorphisms of faces `PLCell.Iso.face f s`; these are compatible with
`PLCell.faceFaceIso` by `PLCell.Iso.face_face`. So `f` gives a morphism of MF-sets
`SymplecticGeometry.MFSet.facesMap f : faces C ⟶ faces C'`, which keeps the strata other than `⊤`
and so restricts to `SymplecticGeometry.MFSet.boundaryMap f : boundary C ⟶ boundary C'`. Both
respect identities and composites, so they are the maps of functors
`SymplecticGeometry.MFSet.facesFunctor` and `SymplecticGeometry.MFSet.boundaryFunctor` on the
groupoid of cells; in particular they are isomorphisms. The inclusions of the boundaries form a
natural transformation `SymplecticGeometry.MFSet.boundaryFunctorι` between these functors.

The face identifications of an index `i` of an MF-set `Y` form a morphism
`SymplecticGeometry.MFSet.facesHom Y i : faces (Y.cell i) ⟶ Y`, which sends a stratum `s` to
`Y.faceIdx i s` through `Y.faceIso i s`; its two axioms are those of `Y`. These morphisms commute
with the morphisms of MF-sets (`SymplecticGeometry.MFSet.facesMap_iso_comp_facesHom`), and every
morphism from the faces of a cell is one of them, read through an isomorphism of cells: it is
determined by the image of the greatest stratum and its isomorphism of cells
(`SymplecticGeometry.MFSet.facesMap_comp_facesHom`).

For a family of cells `C : α → PLCell` and morphisms `b a : boundary (C a) ⟶ Y`, the MF-set
`SymplecticGeometry.MFSet.attachCells b` attaches each `C a` to `Y` along `b a`: it is the
pushout (`SymplecticGeometry.MFSet.pushout`) of the coproduct
(`SymplecticGeometry.MFSet.sigmaMap`) of the inclusions of the boundaries into the faces and of
the morphism from the coproduct of the boundaries given by the `b a`. A morphism from
`boundary C` to `Y` is a cell of `Y` for each proper face of `C`, compatible with the face
identifications, so it prescribes the faces of the attached cell. The morphism
`SymplecticGeometry.MFSet.toAttachCells b` from `Y` is injective on indices, and keeps the cells,
face indices and face identifications of `Y`. The indices not in its range are the new indices
`SymplecticGeometry.MFSet.attachCellsIdx b a`, one for each `a`, whose cell is the face of `C a`
at `⊤` and whose face index and identification at a proper stratum `s` are those that `b a` gives
to `s`, through `PLCell.faceFaceIso`. This is the step of Pardon's construction of saturated
MF-sets that adds the missing cells, dimension by dimension [Pardon2016, §8.7].

The attachment, the morphism `toAttachCells b` and the indices of the attached cells are
`implicit_reducible` and not reducible. So `simp` works with the lemmas below rather than with
the internals of `SymplecticGeometry.MFSet.pushout`, but when it checks the types of implicit
arguments it sees the cell of `(toAttachCells b).map i` as `Y.cell i` and the cell of
`attachCellsIdx b a` as `(C a).face ⊤`. A stratum of the cell of the attachment is then a stratum
of the cell of `Y`, or of the face of `C a`, for `simp` and `rw`: the lemmas below on face indices
and face identifications rewrite, and lemmas about `Y` apply to what they produce.

## Main definitions

* `SymplecticGeometry.MFSet.faces`: the MF-set of faces of a cell.
* `SymplecticGeometry.MFSet.boundary`, `SymplecticGeometry.MFSet.boundaryι`: the boundary of a
  cell, the MF-set of its proper faces, and its inclusion into the faces.
* `SymplecticGeometry.MFSet.facesMap`, `SymplecticGeometry.MFSet.boundaryMap`: the morphisms of
  faces and of boundaries given by an isomorphism of cells.
* `SymplecticGeometry.MFSet.facesFunctor`, `SymplecticGeometry.MFSet.boundaryFunctor`,
  `SymplecticGeometry.MFSet.boundaryFunctorι`: faces and boundaries as functors on the groupoid
  of cells, and the inclusions of the boundaries as a natural transformation between them.
* `SymplecticGeometry.MFSet.facesHom`: the morphism to an MF-set from the faces of the cell of
  one of its indices.
* `SymplecticGeometry.MFSet.attachCells`, `SymplecticGeometry.MFSet.toAttachCells`,
  `SymplecticGeometry.MFSet.facesToAttachCells`, `SymplecticGeometry.MFSet.attachCellsIdx`: the
  MF-set obtained by attaching a family of cells along morphisms from their boundaries, the
  morphisms to it from the MF-set they are attached to and from the coproduct of the faces of the
  cells, and the indices of the attached cells.

## Main results

* `SymplecticGeometry.MFSet.facesMap_id`, `SymplecticGeometry.MFSet.facesMap_comp`,
  `SymplecticGeometry.MFSet.boundaryMap_id`, `SymplecticGeometry.MFSet.boundaryMap_comp`,
  `SymplecticGeometry.MFSet.boundaryMap_comp_boundaryι`, `SymplecticGeometry.MFSet.facesMap_inv`,
  `SymplecticGeometry.MFSet.boundaryMap_inv`: faces and boundaries are functorial in
  isomorphisms of cells, compatibly with the inclusions of the boundaries.
* `SymplecticGeometry.MFSet.facesMap_iso_comp_facesHom`,
  `SymplecticGeometry.MFSet.facesMap_faceTopIso`, `SymplecticGeometry.MFSet.facesMap_comp_facesHom`:
  the morphisms from the faces of the cells commute with the morphisms of MF-sets, and every
  morphism from the faces of a cell is determined by its greatest stratum.
* `SymplecticGeometry.MFSet.toAttachCells_injective`,
  `SymplecticGeometry.MFSet.attachCellsIdx_injective`,
  `SymplecticGeometry.MFSet.toAttachCells_map_ne_attachCellsIdx`,
  `SymplecticGeometry.MFSet.attachCellsIdx_ne_toAttachCells_map`,
  `SymplecticGeometry.MFSet.mem_range_or_eq_attachCellsIdx`: the indices of the attachment are
  those of `Y` and the new ones, each once.
* `SymplecticGeometry.MFSet.attachCells_cell_toAttachCells_map`,
  `SymplecticGeometry.MFSet.attachCells_faceIdx_toAttachCells_map`,
  `SymplecticGeometry.MFSet.attachCells_faceIso_toAttachCells_map`: the cells, face indices and
  face identifications of the indices of `Y`.
* `SymplecticGeometry.MFSet.attachCells_cell_attachCellsIdx`,
  `SymplecticGeometry.MFSet.attachCells_faceIdx_attachCellsIdx`,
  `SymplecticGeometry.MFSet.attachCells_faceIso_attachCellsIdx`: the cell of a new index, and its
  face indices and face identifications at the proper strata.
* `SymplecticGeometry.MFSet.facesToAttachCells_map_top`,
  `SymplecticGeometry.MFSet.facesToAttachCells_map_of_ne_top`,
  `SymplecticGeometry.MFSet.facesToAttachCells_iso_top`,
  `SymplecticGeometry.MFSet.facesToAttachCells_iso_of_ne_top`: where the faces of the cells go.
* `SymplecticGeometry.MFSet.attachCells_condition`,
  `SymplecticGeometry.MFSet.attachCells_isPushout`:
  the square of the attachment commutes, and is a pushout square.
* `SymplecticGeometry.MFSet.boundaryι_sigmaι_facesToAttachCells`: in the attachment, each
  `b a` extends over the faces of `C a`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016], §8.7
-/
public section

noncomputable section

open CategoryTheory

namespace SymplecticGeometry

namespace MFSet

universe u

/-! ### The MF-set of faces of a cell -/

/-- The **MF-set of faces** of a cell `C`: an index for each stratum `s` of `C`, with the face
`C.face s` as its cell; the face index of `s` at a stratum `t` of `C.face s` is `t.val`, and the
face identification is `PLCell.faceFaceIso s t`. -/
@[expose, reducible]
def faces (C : PLCell.{u}) : MFSet.{u} where
  ι := C.Idx
  cell := C.face
  faceIdx _ t := t.val
  faceIso := C.faceFaceIso
  faceIdx_top _ := PLCell.coe_top_face
  -- Both sides are the identity on points.
  faceIso_top _ := ConcreteCategory.hom_ext _ _ fun x => Subtype.ext <| by
    rw [comp_apply]
    refine (PLCell.faceFaceIso_apply_coe C _ _ x).trans
      ((PLCell.eqToHom_face_apply_coe (X := C) PLCell.coe_top_face.symm _).trans ?_).symm
    exact congrArg Subtype.val (congrFun (PLCell.coe_faceTopIso _) x)
  faceIdx_faceIdx _ _ _ := PLCell.faceFaceIso_idxIso_apply_coe _ _ _ _
  faceIso_faceIso _ _ _ := ConcreteCategory.hom_ext _ _ fun x => Subtype.ext (by simp)

variable (C : PLCell.{u})

-- Not `@[simp]`, as for the next two lemmas: `simp` reduces the projections of the reducible
-- structure literal `faces C` before it looks up lemmas, so it never uses them.
theorem faces_ι : (faces C).ι = C.Idx :=
  (rfl)

theorem faces_cell (s : (faces C).ι) : (faces C).cell s = C.face s :=
  (rfl)

theorem faces_faceIdx (s : (faces C).ι) (t : ((faces C).cell s).Idx) :
    (faces C).faceIdx s t = t.val :=
  (rfl)

theorem faces_faceIso (s : (faces C).ι) (t : ((faces C).cell s).Idx) :
    (faces C).faceIso s t = C.faceFaceIso s t :=
  (rfl)

/-! ### The boundary of a cell -/

/-- The **boundary** of a cell `C`: the sub-MF-set of the MF-set of faces of `C` on the strata
other than `⊤`. -/
@[expose, reducible]
def boundary : MFSet.{u} :=
  (faces C).restrict {s | s ≠ ⊤} fun _ hs t => ne_top_of_le_ne_top hs t.property

/-- The inclusion of the boundary of a cell into the MF-set of its faces. -/
@[expose, reducible]
def boundaryι : boundary C ⟶ faces C :=
  restrictι _ _ _

-- Not `@[simp]`, as for the lemmas below up to `boundaryι_iso`: `simp` reduces the projections
-- of the reducible `boundary C` and `boundaryι C`, such as `(boundary C).ι` to `↥{s | s ≠ ⊤}`,
-- before it looks up lemmas, so it never finds these left-hand sides.
theorem boundary_ι : (boundary C).ι = {s : C.Idx // s ≠ ⊤} :=
  (rfl)

theorem boundary_cell (s : (boundary C).ι) : (boundary C).cell s = C.face s.val :=
  (rfl)

theorem boundary_faceIdx_coe (s : (boundary C).ι) (t : ((boundary C).cell s).Idx) :
    ((boundary C).faceIdx s t).val = t.val :=
  (rfl)

theorem boundary_faceIso (s : (boundary C).ι) (t : ((boundary C).cell s).Idx) :
    (boundary C).faceIso s t = C.faceFaceIso s.val t :=
  (rfl)

theorem boundaryι_map (s : (boundary C).ι) : (boundaryι C).map s = s.val :=
  (rfl)

theorem boundaryι_iso (s : (boundary C).ι) : (boundaryι C).iso s = 𝟙 (C.face s.val) :=
  (rfl)

/-- The inclusion of the boundary of a cell into its faces is injective on indices. -/
theorem boundaryι_injective : Function.Injective (boundaryι C).map :=
  restrictι_injective _ _ _

/-- The boundary of a cell with a single stratum has no index, since its only stratum is `⊤`. -/
instance isEmpty_boundary_ι [Subsingleton C.Idx] : IsEmpty (boundary C).ι :=
  ⟨fun s => s.property (Subsingleton.elim _ _)⟩

/-- The greatest stratum of a cell is not an index of its boundary. -/
theorem top_notMem_range_boundaryι : (⊤ : C.Idx) ∉ Set.range (boundaryι C).map := by
  rintro ⟨s, hs⟩
  exact s.property hs

/-! ### Isomorphisms of cells act on faces and boundaries -/

section Iso

variable {C C' C'' : PLCell.{u}}

/-- The morphism of MF-sets of faces given by an isomorphism of cells `f : C ⟶ C'`: a stratum `s`
of `C` goes to `f.idxIso s`, through the face `PLCell.Iso.face f s` of `f` at `s`. -/
@[expose, reducible]
def facesMap (f : C ⟶ C') : faces C ⟶ faces C' where
  map := PLCell.Iso.idxIso f
  iso := PLCell.Iso.face f
  map_faceIdx s t := (PLCell.Iso.face_idxIso_apply_coe f s t).symm
  faceIso_comp_iso s t := (PLCell.Iso.face_face f s t).symm

-- Not `@[simp]`, as for the next lemma: `simp` reduces the projections of the reducible
-- structure literal `facesMap f` before it looks up lemmas, so it never uses them.
theorem facesMap_map (f : C ⟶ C') (s : (faces C).ι) :
    (facesMap f).map s = PLCell.Iso.idxIso f s :=
  (rfl)

theorem facesMap_iso (f : C ⟶ C') (s : (faces C).ι) : (facesMap f).iso s = PLCell.Iso.face f s :=
  (rfl)

@[simp]
theorem facesMap_id (C : PLCell.{u}) : facesMap (𝟙 C) = 𝟙 (faces C) :=
  hom_ext (fun s => by simp) fun s => by
    simp only [PLCell.Iso.face_id, eqToHom_trans, id_iso]
    -- The ends of the remaining `eqToHom` are `C.face s`, written in two ways.
    exact eqToHom_refl _ _

@[simp]
theorem facesMap_comp (f : C ⟶ C') (g : C' ⟶ C'') :
    facesMap (f ≫ g) = facesMap f ≫ facesMap g :=
  hom_ext (fun s => by simp) fun s => by
    simp only [PLCell.Iso.face_comp, comp_iso, Category.assoc, eqToHom_trans]
    -- The ends of the remaining `eqToHom` are the same face of `C''`, written in two ways.
    exact (_ ≫= _ ≫= eqToHom_refl _ _).trans (_ ≫= Category.comp_id _)

/-- **Faces of cells, as a functor** on the groupoid of cells: it sends a cell `C` to its MF-set of
faces `SymplecticGeometry.MFSet.faces C`, and an isomorphism of cells `f` to
`SymplecticGeometry.MFSet.facesMap f`.

It is reducible, like `SymplecticGeometry.MFSet.facesMap`, so that the lemmas about
`SymplecticGeometry.MFSet.facesMap` apply to `facesFunctor.map f`. -/
@[expose, reducible, simps -isSimp obj map]
def facesFunctor : PLCell.{u} ⥤ MFSet.{u} where
  obj := faces
  map := facesMap
  map_id := facesMap_id
  map_comp := facesMap_comp

instance (f : C ⟶ C') : IsIso (facesMap f) :=
  facesFunctor.map_isIso f

@[simp]
theorem facesMap_inv (f : C ⟶ C') : facesMap (inv f) = inv (facesMap f) :=
  facesFunctor.map_inv f

/-- The morphism of boundaries given by an isomorphism of cells `f : C ⟶ C'`: the restriction of
`SymplecticGeometry.MFSet.facesMap f` to the strata other than `⊤`, that is, the lift of
`boundaryι C ≫ facesMap f` through the inclusion `boundaryι C'`. -/
@[expose, reducible]
def boundaryMap (f : C ⟶ C') : boundary C ⟶ boundary C' :=
  restrictLift (boundaryι C ≫ facesMap f) fun s => (map_eq_top_iff _).not.mpr s.property

/-- The morphisms of boundaries and of faces given by an isomorphism of cells commute with the
inclusions of the boundaries into the faces. -/
@[reassoc (attr := simp)]
theorem boundaryMap_comp_boundaryι (f : C ⟶ C') :
    boundaryMap f ≫ boundaryι C' = boundaryι C ≫ facesMap f :=
  restrictLift_restrictι _ _

theorem boundaryMap_map_coe (f : C ⟶ C') (s : (boundary C).ι) :
    ((boundaryMap f).map s).val = PLCell.Iso.idxIso f s.val :=
  (rfl)

theorem boundaryMap_iso (f : C ⟶ C') (s : (boundary C).ι) :
    (boundaryMap f).iso s = PLCell.Iso.face f s.val := by
  rw [restrictLift_iso, comp_iso, boundaryι_iso, Category.id_comp]

@[simp]
theorem boundaryMap_id (C : PLCell.{u}) : boundaryMap (𝟙 C) = 𝟙 (boundary C) := by
  simp [← cancel_mono (boundaryι C)]

@[simp]
theorem boundaryMap_comp (f : C ⟶ C') (g : C' ⟶ C'') :
    boundaryMap (f ≫ g) = boundaryMap f ≫ boundaryMap g := by
  simp [← cancel_mono (boundaryι C'')]

/-- **Boundaries of cells, as a functor** on the groupoid of cells: it sends a cell `C` to its
boundary `SymplecticGeometry.MFSet.boundary C`, and an isomorphism of cells `f` to
`SymplecticGeometry.MFSet.boundaryMap f`.

It is reducible, like `SymplecticGeometry.MFSet.boundaryMap`, so that the lemmas about
`SymplecticGeometry.MFSet.boundaryMap` apply to `boundaryFunctor.map f`. -/
@[expose, reducible, simps -isSimp obj map]
def boundaryFunctor : PLCell.{u} ⥤ MFSet.{u} where
  obj := boundary
  map := boundaryMap
  map_id := boundaryMap_id
  map_comp := boundaryMap_comp

instance (f : C ⟶ C') : IsIso (boundaryMap f) :=
  boundaryFunctor.map_isIso f

@[simp]
theorem boundaryMap_inv (f : C ⟶ C') : boundaryMap (inv f) = inv (boundaryMap f) :=
  boundaryFunctor.map_inv f

/-- The inclusions `SymplecticGeometry.MFSet.boundaryι C` of the boundaries of cells into their
faces, as a natural transformation from `SymplecticGeometry.MFSet.boundaryFunctor` to
`SymplecticGeometry.MFSet.facesFunctor`. -/
@[expose, simps app]
def boundaryFunctorι : boundaryFunctor.{u} ⟶ facesFunctor where
  app := boundaryι
  naturality _ _ f := boundaryMap_comp_boundaryι f

end Iso

/-! ### Morphisms from the faces of a cell -/

section FacesHom

/-- The morphism to an MF-set `Y` from the MF-set of faces of the cell of an index `i`: a
stratum `s` goes to the face index `Y.faceIdx i s`, through the face identification
`Y.faceIso i s`. -/
@[expose, reducible]
def facesHom (Y : MFSet.{u}) (i : Y.ι) : faces (Y.cell i) ⟶ Y where
  map := Y.faceIdx i
  iso := Y.faceIso i
  map_faceIdx s t := (Y.faceIdx_faceIdx i s t).symm
  faceIso_comp_iso s t := (Y.faceIso_faceIso i s t).symm

-- Not `@[simp]`, as for the next lemma: `simp` reduces the projections of the reducible
-- structure literal `Y.facesHom i` before it looks up lemmas, so it never uses them.
theorem facesHom_map (Y : MFSet.{u}) (i : Y.ι) (s : (faces (Y.cell i)).ι) :
    (Y.facesHom i).map s = Y.faceIdx i s :=
  (rfl)

theorem facesHom_iso (Y : MFSet.{u}) (i : Y.ι) (s : (faces (Y.cell i)).ι) :
    (Y.facesHom i).iso s = Y.faceIso i s :=
  (rfl)

/-- The morphisms from the faces of the cells to an MF-set are natural: for a morphism
`g : X ⟶ Y` and an index `i` of `X`, the morphism from the faces of the cell of `i`, followed by
`g`, is the morphism of faces given by `g.iso i`, followed by the morphism from the faces of the
cell of `g.map i`. -/
theorem facesMap_iso_comp_facesHom {X Y : MFSet.{u}} (g : X ⟶ Y) (i : X.ι) :
    facesMap (g.iso i) ≫ Y.facesHom (g.map i) = X.facesHom i ≫ g :=
  hom_ext (fun t => (g.map_faceIdx i t).symm) fun t =>
    (Category.assoc _ _ _).trans (g.faceIso_comp_iso i t).symm

/-- The morphism of faces given by `PLCell.faceTopIso` is the morphism from the faces of the
cell of `⊤` in the MF-set of faces of `C`. -/
theorem facesMap_faceTopIso (C : PLCell.{u}) : facesMap C.faceTopIso = (faces C).facesHom ⊤ :=
  hom_ext (fun t => C.faceTopIso_idxIso_apply t) fun t => PLCell.Iso.face_faceTopIso C t

/-- A morphism `g` from the MF-set of faces of a cell `C` is determined by the index of the
greatest stratum and its isomorphism of cells: it is the morphism of faces given by the
isomorphism `inv C.faceTopIso ≫ g.iso ⊤` from `C` to the cell of `g.map ⊤`, followed by the
morphism from the faces of that cell. -/
theorem facesMap_comp_facesHom {C : PLCell.{u}} {Y : MFSet.{u}} (g : faces C ⟶ Y) :
    facesMap (inv C.faceTopIso ≫ g.iso ⊤) ≫ Y.facesHom (g.map ⊤) = g := by
  rw [facesMap_comp, Category.assoc, facesMap_iso_comp_facesHom, ← facesMap_faceTopIso,
    facesMap_inv, IsIso.inv_hom_id_assoc]

end FacesHom

/-! ### Attaching cells along their boundaries -/

section Attach

variable {α : Type u} {C : α → PLCell.{u}} {Y : MFSet.{u}} (b : ∀ a, boundary (C a) ⟶ Y)

/-- The coproduct of the inclusions of the boundaries of a family of cells into their faces is
injective on indices. -/
theorem sigmaMap_boundaryι_injective (C : α → PLCell.{u}) :
    Function.Injective (sigmaMap fun a => boundaryι (C a)).map :=
  sigmaMap_injective fun a => boundaryι_injective (C a)

/-- The MF-set obtained by **attaching** the cells `C a` to `Y` along the morphisms
`b a : boundary (C a) ⟶ Y`: the pushout of the coproduct of the inclusions of the boundaries of
the `C a` into their faces and of the morphism from the coproduct of the boundaries given by the
`b a`. -/
@[expose, implicit_reducible]
def attachCells : MFSet.{u} :=
  pushout (sigmaMap fun a => boundaryι (C a)) (sigmaDesc b) (sigmaMap_boundaryι_injective C)

/-- The morphism from `Y` to the MF-set obtained by attaching cells to it. -/
@[expose, implicit_reducible]
def toAttachCells : Y ⟶ attachCells b :=
  pushout.inr (sigmaMap fun a => boundaryι (C a)) (sigmaDesc b) (sigmaMap_boundaryι_injective C)

/-- The morphism from the coproduct of the faces of the cells to the MF-set obtained by attaching
them. -/
@[expose]
def facesToAttachCells : sigma (fun a => faces (C a)) ⟶ attachCells b :=
  pushout.inl (sigmaMap fun a => boundaryι (C a)) (sigmaDesc b) (sigmaMap_boundaryι_injective C)

/-- The square of the attachment commutes: the boundaries go to the same indices of the
attachment through the faces of the cells and through `Y`. -/
theorem attachCells_condition :
    sigmaMap (fun a => boundaryι (C a)) ≫ facesToAttachCells b =
      sigmaDesc b ≫ toAttachCells b :=
  pushout.condition _ _ _

/-- The square of the attachment is a pushout square. -/
theorem attachCells_isPushout :
    IsPushout (sigmaMap fun a => boundaryι (C a)) (sigmaDesc b) (facesToAttachCells b)
      (toAttachCells b) :=
  pushout.isPushout _ _ _

/-- In the attachment, `b a` extends over the faces of `C a`: the inclusion of the boundary of
`C a` into its faces, followed by the morphism from the faces of `C a` to the attachment, is `b a`
followed by the morphism from `Y`. -/
@[reassoc]
theorem boundaryι_sigmaι_facesToAttachCells (a : α) :
    boundaryι (C a) ≫ sigmaι (fun a => faces (C a)) a ≫ facesToAttachCells b =
      b a ≫ toAttachCells b := by
  simpa using sigmaι (fun a => boundary (C a)) a ≫= attachCells_condition b

theorem toAttachCells_map (i : Y.ι) : (toAttachCells b).map i = .inr i :=
  (rfl)

/-- The morphism from `Y` to the attachment of cells is injective on indices. -/
theorem toAttachCells_injective : Function.Injective (toAttachCells b).map :=
  Sum.inr_injective

@[simp]
theorem toAttachCells_map_inj {i j : Y.ι} :
    (toAttachCells b).map i = (toAttachCells b).map j ↔ i = j :=
  (toAttachCells_injective b).eq_iff

/-- The cell of an index of `Y` in the attachment is its cell in `Y`. -/
@[simp]
theorem attachCells_cell_toAttachCells_map (i : Y.ι) :
    (attachCells b).cell ((toAttachCells b).map i) = Y.cell i :=
  (rfl)

@[simp]
theorem toAttachCells_iso (i : Y.ι) :
    (toAttachCells b).iso i = eqToHom (attachCells_cell_toAttachCells_map b i).symm :=
  (rfl)

-- Not `@[simp]`: `Hom.map_faceIdx` rewrites the right-hand side back to the left-hand side, with
-- the stratum cast along `toAttachCells_iso`, so `simp` would loop. Use it with `rw` or
-- `simp only`.
/-- The face index in the attachment of an index of `Y` is the image of its face index in `Y`. -/
theorem attachCells_faceIdx_toAttachCells_map (i : Y.ι) (s : (Y.cell i).Idx) :
    (attachCells b).faceIdx ((toAttachCells b).map i) s = (toAttachCells b).map (Y.faceIdx i s) :=
  (rfl)

/-- The face identification in the attachment of an index of `Y` is its face identification in
`Y`. -/
@[simp]
theorem attachCells_faceIso_toAttachCells_map (i : Y.ι) (s : (Y.cell i).Idx) :
    (attachCells b).faceIso ((toAttachCells b).map i) s = Y.faceIso i s :=
  (rfl)

/-- The greatest stratum of the cell `C a` is not an index of the coproduct of the boundaries. -/
theorem top_notMem_range_sigmaMap_boundaryι (a : α) :
    (⟨a, ⊤⟩ : (sigma fun a => faces (C a)).ι) ∉
      Set.range (sigmaMap fun a => boundaryι (C a)).map := by
  rintro ⟨⟨a', s⟩, hs⟩
  obtain ⟨rfl, hs⟩ := Sigma.mk.inj_iff.mp hs
  exact top_notMem_range_boundaryι (C a') ⟨s, eq_of_heq hs⟩

/-- The index of the attached cell `C a` in the attachment. -/
@[expose, implicit_reducible]
def attachCellsIdx (a : α) : (attachCells b).ι :=
  .inl ⟨⟨a, ⊤⟩, top_notMem_range_sigmaMap_boundaryι a⟩

/-- The cell of the index of the attached cell `C a` is the face of `C a` at `⊤`, which
`PLCell.faceTopIso` identifies with `C a`. -/
@[simp]
theorem attachCells_cell_attachCellsIdx (a : α) :
    (attachCells b).cell (attachCellsIdx b a) = (C a).face ⊤ :=
  (rfl)

/-- The indices of attached cells are distinct. -/
theorem attachCellsIdx_injective : Function.Injective (attachCellsIdx b) := by
  intro a a' h
  exact (Sigma.mk.inj_iff.mp (Subtype.ext_iff.mp (Sum.inl_injective h))).1

@[simp]
theorem attachCellsIdx_inj {a a' : α} : attachCellsIdx b a = attachCellsIdx b a' ↔ a = a' :=
  (attachCellsIdx_injective b).eq_iff

/-- An index of `Y` is not the index of an attached cell. -/
@[simp]
theorem toAttachCells_map_ne_attachCellsIdx (i : Y.ι) (a : α) :
    (toAttachCells b).map i ≠ attachCellsIdx b a :=
  Sum.inr_ne_inl

/-- The index of an attached cell is not an index of `Y`. -/
@[simp]
theorem attachCellsIdx_ne_toAttachCells_map (a : α) (i : Y.ι) :
    attachCellsIdx b a ≠ (toAttachCells b).map i :=
  Sum.inl_ne_inr

/-- Every index of the attachment is an index of `Y` or the index of an attached cell. -/
theorem mem_range_or_eq_attachCellsIdx (p : (attachCells b).ι) :
    p ∈ Set.range (toAttachCells b).map ∨ ∃ a, p = attachCellsIdx b a := by
  rcases p with ⟨⟨a, s⟩, hs⟩ | i
  · refine .inr ⟨a, ?_⟩
    by_cases h : s = ⊤
    · subst h
      rfl
    · exact absurd ⟨⟨a, ⟨s, h⟩⟩, rfl⟩ hs
  · exact .inl ⟨i, rfl⟩

/-- The greatest stratum of the faces of `C a` goes to the index of the attached cell `C a`. -/
@[simp]
theorem facesToAttachCells_map_top (a : α) :
    (facesToAttachCells b).map (⟨a, ⊤⟩ : Σ a, (C a).Idx) = attachCellsIdx b a :=
  congrArg Sigma.fst
    (pushoutInlData_of_notMem _ (sigmaDesc b) (top_notMem_range_sigmaMap_boundaryι a))

/-- A stratum `s ≠ ⊤` of the faces of `C a` goes to the index of `Y` that `b a` gives to `s`. -/
@[simp]
theorem facesToAttachCells_map_of_ne_top (a : α) (s : (C a).Idx) (hs : s ≠ ⊤) :
    (facesToAttachCells b).map (⟨a, s⟩ : Σ a, (C a).Idx) =
      (toAttachCells b).map ((b a).map ⟨s, hs⟩) :=
  congrArg Sigma.fst (pushoutInlData_map _ (sigmaDesc b) (sigmaMap_boundaryι_injective C)
    (⟨a, ⟨s, hs⟩⟩ : (sigma fun a => boundary (C a)).ι))

/-- The isomorphism of cells of `facesToAttachCells b` at the greatest stratum of the faces of
`C a` is the identity, up to the cast along `facesToAttachCells_map_top`. -/
theorem facesToAttachCells_iso_top (a : α) :
    (facesToAttachCells b).iso (⟨a, ⊤⟩ : Σ a, (C a).Idx) =
      eqToHom (congrArg (attachCells b).cell (facesToAttachCells_map_top b a).symm) :=
  (pushoutInlData_snd_eq _ (sigmaDesc b)
    (pushoutInlData_of_notMem _ (sigmaDesc b) (top_notMem_range_sigmaMap_boundaryι a))).trans
    (Category.id_comp _)

/-- The isomorphism of cells of `facesToAttachCells b` at a stratum `s ≠ ⊤` of the faces of
`C a` is the isomorphism of cells of `b a` at `s`, up to the cast along
`facesToAttachCells_map_of_ne_top`. -/
theorem facesToAttachCells_iso_of_ne_top (a : α) (s : (C a).Idx) (hs : s ≠ ⊤) :
    (facesToAttachCells b).iso (⟨a, s⟩ : Σ a, (C a).Idx) =
      (b a).iso ⟨s, hs⟩ ≫ eqToHom ((attachCells_cell_toAttachCells_map b _).symm.trans
        (congrArg (attachCells b).cell (facesToAttachCells_map_of_ne_top b a s hs).symm)) := by
  refine (pushoutInlData_snd_eq _ (sigmaDesc b)
    (pushoutInlData_map _ (sigmaDesc b) (sigmaMap_boundaryι_injective C)
      (⟨a, ⟨s, hs⟩⟩ : (sigma fun a => boundary (C a)).ι))).trans ?_
  -- The isomorphism of cells of the inclusion of the boundary is an identity.
  simp only [sigmaMap_iso, Category.id_comp, inv_eqToHom, Category.assoc]
  -- The remaining cast is between two spellings of the face of `C a` at `s`.
  exact (eqToHom_refl _ _ =≫ _).trans (Category.id_comp _)

/-- The face index of the attached cell `C a` at a stratum `s` other than `⊤` is the index of `Y`
that `b a` gives to `s`. -/
@[simp]
theorem attachCells_faceIdx_attachCellsIdx (a : α) (s : ((C a).face ⊤).Idx) (hs : s.val ≠ ⊤) :
    (attachCells b).faceIdx (attachCellsIdx b a) s =
      (toAttachCells b).map ((b a).map ⟨s.val, hs⟩) :=
  facesToAttachCells_map_of_ne_top b a s.val hs

/-- The face identification of the attached cell `C a` at a stratum `s` other than `⊤` is
`PLCell.faceFaceIso` to the face of `C a` at `s`, followed by the isomorphism of cells of `b a`
at `s`, up to the cast along `attachCells_faceIdx_attachCellsIdx`. -/
theorem attachCells_faceIso_attachCellsIdx (a : α) (s : ((C a).face ⊤).Idx) (hs : s.val ≠ ⊤) :
    (attachCells b).faceIso (attachCellsIdx b a) s =
      (C a).faceFaceIso ⊤ s ≫ (b a).iso ⟨s.val, hs⟩ ≫
        eqToHom (congrArg (attachCells b).cell
          (attachCells_faceIdx_attachCellsIdx b a s hs).symm) := by
  -- The face identification of the attachment at a new index is that of the faces of `C a`,
  -- followed by the isomorphism of cells of `facesToAttachCells b` at its face index.
  exact congrArg (_ ≫ ·) (facesToAttachCells_iso_of_ne_top b a s.val hs)

end Attach

end MFSet

end SymplecticGeometry

end
