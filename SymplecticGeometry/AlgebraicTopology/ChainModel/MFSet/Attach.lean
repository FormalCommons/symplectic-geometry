/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.ChainModel.MFSet
public import SymplecticGeometry.AlgebraicTopology.ChainModel.Cell.IsoFace

/-!
# Attaching cells to MF-sets along their boundaries

The strata of a cell `C : PLCell` form an MF-set, `SymplecticGeometry.MFSet.faces C`: its indices
are the strata `s : C.Idx`, the cell of `s` is the face `C.face s`, the face index of `s` at a
stratum `t` of that face is `t.val`, and the face identification is `PLCell.faceFaceIso s t`. The
two axioms of an MF-set are the compatibilities of `PLCell.faceFaceIso` with `PLCell.faceTopIso`
and with itself, which hold since all these isomorphisms are the identity on points.

A set of indices of an MF-set that contains the face indices of its members carries an MF-set of
its own, `SymplecticGeometry.MFSet.restrict`, with the cells and face identifications of the
ambient MF-set, and its inclusion `SymplecticGeometry.MFSet.restrictι` is a morphism injective on
indices. The **boundary** `SymplecticGeometry.MFSet.boundary C` of a cell is the sub-MF-set of
`faces C` of the strata other than `⊤`, with the inclusion
`SymplecticGeometry.MFSet.boundaryι C`.

The **coproduct** `SymplecticGeometry.MFSet.sigma Y` of a family of MF-sets indexed by a type
`α : Type u` has as indices the pairs `⟨a, i⟩` of `a : α` and an index `i` of `Y a`, with the
cells and face identifications of `Y a`; it has the inclusions
`SymplecticGeometry.MFSet.sigmaι`, the morphism `SymplecticGeometry.MFSet.sigmaDesc` given by a
morphism out of each summand, and the coproduct `SymplecticGeometry.MFSet.sigmaMap` of a family
of morphisms, injective on indices when each of them is.

For a family of cells `C : α → PLCell` and morphisms `b a : boundary (C a) ⟶ Y`, the MF-set
`SymplecticGeometry.MFSet.attachCells b` attaches each `C a` to `Y` along `b a`: it is the
pushout (`SymplecticGeometry.MFSet.pushout`) of the coproduct of the inclusions of the boundaries
into the faces and of the morphism from the coproduct of the boundaries given by the `b a`. A
morphism from `boundary C` to `Y` is a cell of `Y` for each proper face of `C`, compatible with
the face identifications, so it prescribes the faces of the attached cell. The morphism
`SymplecticGeometry.MFSet.toAttachCells b` from `Y` is injective on indices, and the indices not
in its range are the new indices `SymplecticGeometry.MFSet.attachCellsIdx b a`, one for each
`a`, whose cell is the face of `C a` at `⊤` and whose face index and identification at a proper
stratum `s` are those that `b a` gives to `s`, through `PLCell.faceFaceIso`. This is the step of
Pardon's construction of saturated MF-sets that adds the missing cells, dimension by
dimension [Pardon2016, §8.7].

## Main definitions

* `SymplecticGeometry.MFSet.faces`: the MF-set of faces of a cell.
* `SymplecticGeometry.MFSet.restrict`, `SymplecticGeometry.MFSet.restrictι`: the sub-MF-set on a
  set of indices closed under taking faces, and its inclusion.
* `SymplecticGeometry.MFSet.boundary`, `SymplecticGeometry.MFSet.boundaryι`: the boundary of a
  cell, the MF-set of its proper faces, and its inclusion into the faces.
* `SymplecticGeometry.MFSet.sigma`, `SymplecticGeometry.MFSet.sigmaι`,
  `SymplecticGeometry.MFSet.sigmaDesc`, `SymplecticGeometry.MFSet.sigmaMap`: the coproduct of a
  family of MF-sets, its inclusions, the morphism out of it given by a family of morphisms, and
  the coproduct of a family of morphisms.
* `SymplecticGeometry.MFSet.attachCells`, `SymplecticGeometry.MFSet.toAttachCells`,
  `SymplecticGeometry.MFSet.attachCellsIdx`: the MF-set obtained by attaching a family of cells
  along morphisms from their boundaries, the morphism from the MF-set they are attached to, and
  the indices of the attached cells.

## Main results

* `SymplecticGeometry.MFSet.restrictι_injective`, `SymplecticGeometry.MFSet.sigmaMap_injective`:
  the inclusion of a sub-MF-set, and a coproduct of morphisms injective on indices, are injective
  on indices.
* `SymplecticGeometry.MFSet.sigmaι_sigmaDesc`, `SymplecticGeometry.MFSet.sigma_hom_ext`: the
  morphism out of the coproduct restricts to the given ones, and is determined by them.
* `SymplecticGeometry.MFSet.toAttachCells_injective`,
  `SymplecticGeometry.MFSet.attachCellsIdx_injective`,
  `SymplecticGeometry.MFSet.toAttachCells_map_ne_attachCellsIdx`,
  `SymplecticGeometry.MFSet.mem_range_or_eq_attachCellsIdx`: the indices of the attachment are
  those of `Y` and the new ones, each once.
* `SymplecticGeometry.MFSet.attachCells_cell_attachCellsIdx`,
  `SymplecticGeometry.MFSet.attachCells_faceIdx_attachCellsIdx`,
  `SymplecticGeometry.MFSet.attachCells_faceIso_attachCellsIdx`: the cell of a new index, and its
  face indices and face identifications at the proper strata.
* `SymplecticGeometry.MFSet.attachCells_isPushout`: the square of the attachment is a pushout.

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

@[simp]
theorem faces_ι : (faces C).ι = C.Idx :=
  (rfl)

@[simp]
theorem faces_cell (s : (faces C).ι) : (faces C).cell s = C.face s :=
  (rfl)

@[simp]
theorem faces_faceIdx (s : (faces C).ι) (t : ((faces C).cell s).Idx) :
    (faces C).faceIdx s t = t.val :=
  (rfl)

theorem faces_faceIso (s : (faces C).ι) (t : ((faces C).cell s).Idx) :
    (faces C).faceIso s t = C.faceFaceIso s t :=
  (rfl)

/-! ### Sub-MF-sets -/

variable (Y : MFSet.{u}) (S : Set Y.ι) (hS : ∀ i ∈ S, ∀ s, Y.faceIdx i s ∈ S)

/-- The **sub-MF-set** of `Y` on a set `S` of indices that contains the face indices of its
members: its indices are the elements of `S`, with the cells, face indices and face
identifications of `Y`. -/
@[expose, reducible]
def restrict : MFSet.{u} where
  ι := S
  cell i := Y.cell i.val
  faceIdx i s := ⟨Y.faceIdx i.val s, hS _ i.property s⟩
  faceIso i s := Y.faceIso i.val s
  faceIdx_top i := Subtype.ext (Y.faceIdx_top i.val)
  faceIso_top i := Y.faceIso_top i.val
  faceIdx_faceIdx i s t := Subtype.ext (Y.faceIdx_faceIdx i.val s t)
  faceIso_faceIso i s t := Y.faceIso_faceIso i.val s t

@[simp]
theorem restrict_ι : (Y.restrict S hS).ι = S :=
  (rfl)

@[simp]
theorem restrict_cell (i : (Y.restrict S hS).ι) : (Y.restrict S hS).cell i = Y.cell i.val :=
  (rfl)

@[simp]
theorem restrict_faceIdx_coe (i : (Y.restrict S hS).ι) (s : ((Y.restrict S hS).cell i).Idx) :
    ((Y.restrict S hS).faceIdx i s).val = Y.faceIdx i.val s :=
  (rfl)

theorem restrict_faceIso (i : (Y.restrict S hS).ι) (s : ((Y.restrict S hS).cell i).Idx) :
    (Y.restrict S hS).faceIso i s = Y.faceIso i.val s :=
  (rfl)

/-- The inclusion of a sub-MF-set: each index goes to itself, through the identity of its
cell. -/
@[expose, reducible]
def restrictι : Y.restrict S hS ⟶ Y where
  map i := i.val
  iso i := 𝟙 (Y.cell i.val)
  -- The face indices and identifications are those of `Y`, so the axioms are those of the
  -- identity of `Y`.
  map_faceIdx i s := (Hom.id Y).map_faceIdx i.val s
  faceIso_comp_iso i s := (Hom.id Y).faceIso_comp_iso i.val s

@[simp]
theorem restrictι_map (i : (Y.restrict S hS).ι) : (Y.restrictι S hS).map i = i.val :=
  (rfl)

@[simp]
theorem restrictι_iso (i : (Y.restrict S hS).ι) : (Y.restrictι S hS).iso i = 𝟙 (Y.cell i.val) :=
  (rfl)

/-- The inclusion of a sub-MF-set is injective on indices. -/
theorem restrictι_injective : Function.Injective (Y.restrictι S hS).map :=
  Subtype.val_injective

/-! ### The boundary of a cell -/

/-- A stratum of a face of `C` at a stratum other than `⊤` is not `⊤`. -/
theorem faces_faceIdx_ne_top {s : C.Idx} (hs : s ≠ ⊤) (t : (C.face s).Idx) : t.val ≠ ⊤ :=
  ne_top_of_le_ne_top hs t.property

/-- The **boundary** of a cell `C`: the sub-MF-set of the MF-set of faces of `C` on the strata
other than `⊤`. -/
@[expose, reducible]
def boundary : MFSet.{u} :=
  (faces C).restrict {s | s ≠ ⊤} fun _ hs t => faces_faceIdx_ne_top C hs t

/-- The inclusion of the boundary of a cell into the MF-set of its faces. -/
@[expose, reducible]
def boundaryι : boundary C ⟶ faces C :=
  restrictι _ _ _

@[simp]
theorem boundary_ι : (boundary C).ι = {s : C.Idx // s ≠ ⊤} :=
  (rfl)

@[simp]
theorem boundary_cell (s : (boundary C).ι) : (boundary C).cell s = C.face s.val :=
  (rfl)

@[simp]
theorem boundary_faceIdx_coe (s : (boundary C).ι) (t : ((boundary C).cell s).Idx) :
    ((boundary C).faceIdx s t).val = t.val :=
  (rfl)

theorem boundary_faceIso (s : (boundary C).ι) (t : ((boundary C).cell s).Idx) :
    (boundary C).faceIso s t = C.faceFaceIso s.val t :=
  (rfl)

@[simp]
theorem boundaryι_map (s : (boundary C).ι) : (boundaryι C).map s = s.val :=
  (rfl)

@[simp]
theorem boundaryι_iso (s : (boundary C).ι) : (boundaryι C).iso s = 𝟙 (C.face s.val) :=
  (rfl)

/-- The inclusion of the boundary of a cell into its faces is injective on indices. -/
theorem boundaryι_injective : Function.Injective (boundaryι C).map :=
  restrictι_injective _ _ _

/-- The greatest stratum of a cell is not an index of its boundary. -/
theorem top_notMem_range_boundaryι : (⊤ : C.Idx) ∉ Set.range (boundaryι C).map := by
  rintro ⟨s, hs⟩
  exact s.property hs

/-! ### Coproducts of MF-sets -/

section Sigma

variable {α : Type u} (Y : α → MFSet.{u})

/-- The **coproduct** of a family of MF-sets `Y : α → MFSet`: its indices are the pairs of
`a : α` and an index of `Y a`, with the cells, face indices and face identifications of
`Y a`. -/
@[expose, reducible]
def sigma : MFSet.{u} where
  ι := Σ a, (Y a).ι
  cell i := (Y i.1).cell i.2
  faceIdx i s := ⟨i.1, (Y i.1).faceIdx i.2 s⟩
  faceIso i s := (Y i.1).faceIso i.2 s
  faceIdx_top i := congrArg (Sigma.mk i.1) ((Y i.1).faceIdx_top i.2)
  faceIso_top i := (Y i.1).faceIso_top i.2
  faceIdx_faceIdx i s t := congrArg (Sigma.mk i.1) ((Y i.1).faceIdx_faceIdx i.2 s t)
  faceIso_faceIso i s t := (Y i.1).faceIso_faceIso i.2 s t

@[simp]
theorem sigma_ι : (sigma Y).ι = Σ a, (Y a).ι :=
  (rfl)

@[simp]
theorem sigma_cell (i : (sigma Y).ι) : (sigma Y).cell i = (Y i.1).cell i.2 :=
  (rfl)

@[simp]
theorem sigma_faceIdx (i : (sigma Y).ι) (s : ((sigma Y).cell i).Idx) :
    (sigma Y).faceIdx i s = ⟨i.1, (Y i.1).faceIdx i.2 s⟩ :=
  (rfl)

theorem sigma_faceIso (i : (sigma Y).ι) (s : ((sigma Y).cell i).Idx) :
    (sigma Y).faceIso i s = (Y i.1).faceIso i.2 s :=
  (rfl)

/-- The inclusion of a summand into the coproduct of MF-sets: an index `i` of `Y a` goes to
`⟨a, i⟩`, through the identity of its cell. -/
@[expose, reducible]
def sigmaι (a : α) : Y a ⟶ sigma Y where
  map i := ⟨a, i⟩
  iso i := 𝟙 ((Y a).cell i)
  map_faceIdx i s := congrArg (Sigma.mk a) ((Hom.id (Y a)).map_faceIdx i s)
  faceIso_comp_iso i s := (Hom.id (Y a)).faceIso_comp_iso i s

@[simp]
theorem sigmaι_map (a : α) (i : (Y a).ι) : (sigmaι Y a).map i = ⟨a, i⟩ :=
  (rfl)

@[simp]
theorem sigmaι_iso (a : α) (i : (Y a).ι) : (sigmaι Y a).iso i = 𝟙 ((Y a).cell i) :=
  (rfl)

variable {Y} {Z : MFSet.{u}}

/-- The morphism out of the coproduct of MF-sets given by a morphism out of each summand: the
index `⟨a, i⟩` goes where `g a` sends `i`, through the isomorphism of cells of `g a` at `i`. -/
@[expose, reducible]
def sigmaDesc (g : ∀ a, Y a ⟶ Z) : sigma Y ⟶ Z where
  map i := (g i.1).map i.2
  iso i := (g i.1).iso i.2
  map_faceIdx i s := (g i.1).map_faceIdx i.2 s
  faceIso_comp_iso i s := (g i.1).faceIso_comp_iso i.2 s

@[simp]
theorem sigmaDesc_map (g : ∀ a, Y a ⟶ Z) (i : (sigma Y).ι) :
    (sigmaDesc g).map i = (g i.1).map i.2 :=
  (rfl)

@[simp]
theorem sigmaDesc_iso (g : ∀ a, Y a ⟶ Z) (i : (sigma Y).ι) :
    (sigmaDesc g).iso i = (g i.1).iso i.2 :=
  (rfl)

/-- The morphism out of the coproduct given by morphisms out of the summands restricts to each of
them. -/
@[reassoc (attr := simp)]
theorem sigmaι_sigmaDesc (g : ∀ a, Y a ⟶ Z) (a : α) : sigmaι Y a ≫ sigmaDesc g = g a :=
  hom_ext (fun _ => rfl) fun _ =>
    (Category.id_comp _ =≫ _).trans <| (congrArg _ (eqToHom_refl _ _)).trans (Category.comp_id _)

/-- Morphisms out of the coproduct of MF-sets are equal when their restrictions to the summands
are. -/
theorem sigma_hom_ext {f g : sigma Y ⟶ Z} (h : ∀ a, sigmaι Y a ≫ f = sigmaι Y a ≫ g) : f = g := by
  refine hom_ext (fun i => Hom.congr_map (h i.1) i.2) fun ⟨a, i⟩ => ?_
  have := Hom.congr_iso (h a) i
  simp only [comp_iso, Category.id_comp] at this
  rw [this]
  exact (Category.assoc _ _ _).trans
    ((congrArg _ (eqToHom_trans _ _)).trans
      ((congrArg _ (eqToHom_refl _ _)).trans (Category.comp_id _)))

variable {Z : α → MFSet.{u}}

/-- The coproduct of a family of morphisms of MF-sets `g a : Y a ⟶ Z a`: the index `⟨a, i⟩` goes
to `⟨a, (g a).map i⟩`, through the isomorphism of cells of `g a` at `i`. -/
@[expose, reducible]
def sigmaMap (g : ∀ a, Y a ⟶ Z a) : sigma Y ⟶ sigma Z :=
  sigmaDesc fun a => g a ≫ sigmaι Z a

@[simp]
theorem sigmaMap_map (g : ∀ a, Y a ⟶ Z a) (i : (sigma Y).ι) :
    (sigmaMap g).map i = ⟨i.1, (g i.1).map i.2⟩ :=
  (rfl)

@[simp]
theorem sigmaMap_iso (g : ∀ a, Y a ⟶ Z a) (i : (sigma Y).ι) :
    (sigmaMap g).iso i = (g i.1).iso i.2 :=
  Category.comp_id _

/-- The coproduct of morphisms of MF-sets that are injective on indices is injective on
indices. -/
theorem sigmaMap_injective {g : ∀ a, Y a ⟶ Z a} (hg : ∀ a, Function.Injective (g a).map) :
    Function.Injective (sigmaMap g).map := by
  rintro ⟨a, i⟩ ⟨a', i'⟩ h
  obtain ⟨rfl, h⟩ := Sigma.mk.inj_iff.mp h
  exact congrArg (Sigma.mk a) (hg a (eq_of_heq h))

end Sigma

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
@[expose, reducible]
def attachCells : MFSet.{u} :=
  pushout (sigmaMap fun a => boundaryι (C a)) (sigmaDesc b) (sigmaMap_boundaryι_injective C)

/-- The morphism from `Y` to the MF-set obtained by attaching cells to it. -/
@[expose, reducible]
def toAttachCells : Y ⟶ attachCells b :=
  pushout.inr _ _ _

/-- The morphism from the coproduct of the faces of the cells to the MF-set obtained by attaching
them. -/
@[expose, reducible]
def facesToAttachCells : sigma (fun a => faces (C a)) ⟶ attachCells b :=
  pushout.inl _ _ _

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

@[simp]
theorem toAttachCells_map (i : Y.ι) : (toAttachCells b).map i = .inr i :=
  (rfl)

@[simp]
theorem toAttachCells_iso (i : Y.ι) : (toAttachCells b).iso i = 𝟙 (Y.cell i) :=
  (rfl)

/-- The morphism from `Y` to the attachment of cells is injective on indices. -/
theorem toAttachCells_injective : Function.Injective (toAttachCells b).map :=
  Sum.inr_injective

/-- The greatest stratum of the cell `C a` is not an index of the coproduct of the boundaries. -/
theorem top_notMem_range_sigmaMap_boundaryι (a : α) :
    (⟨a, ⊤⟩ : (sigma fun a => faces (C a)).ι) ∉
      Set.range (sigmaMap fun a => boundaryι (C a)).map := by
  rintro ⟨⟨a', s⟩, hs⟩
  obtain ⟨rfl, hs⟩ := Sigma.mk.inj_iff.mp hs
  exact s.property (eq_of_heq hs)

/-- The index of the attached cell `C a` in the attachment. -/
@[expose, reducible]
def attachCellsIdx (a : α) : (attachCells b).ι :=
  .inl ⟨⟨a, ⊤⟩, top_notMem_range_sigmaMap_boundaryι a⟩

/-- The cell of the index of the attached cell `C a` is the face of `C a` at `⊤`, which
`PLCell.faceTopIso` identifies with `C a`. -/
theorem attachCells_cell_attachCellsIdx (a : α) :
    (attachCells b).cell (attachCellsIdx b a) = (C a).face ⊤ :=
  (rfl)

/-- The indices of attached cells are distinct. -/
theorem attachCellsIdx_injective : Function.Injective (attachCellsIdx b) := by
  intro a a' h
  exact (Sigma.mk.inj_iff.mp (Subtype.ext_iff.mp (Sum.inl_injective h))).1

/-- An index of an attached cell is not an index of `Y`. -/
theorem toAttachCells_map_ne_attachCellsIdx (i : Y.ι) (a : α) :
    (toAttachCells b).map i ≠ attachCellsIdx b a :=
  Sum.inr_ne_inl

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

/-- The face index of the attached cell `C a` at a stratum `s` other than `⊤` is the index of `Y`
that `b a` gives to `s`. -/
theorem attachCells_faceIdx_attachCellsIdx (a : α) (s : ((C a).face ⊤).Idx) (hs : s.val ≠ ⊤) :
    (attachCells b).faceIdx (attachCellsIdx b a) s =
      (toAttachCells b).map ((b a).map ⟨s.val, hs⟩) :=
  congrArg Sigma.fst (pushoutInlData_map _ (sigmaDesc b) (sigmaMap_boundaryι_injective C)
    (⟨a, ⟨s.val, hs⟩⟩ : (sigma fun a => boundary (C a)).ι))

/-- The face identification of the attached cell `C a` at a stratum `s` other than `⊤` is
`PLCell.faceFaceIso` to the face of `C a` at `s`, followed by the isomorphism of cells of `b a`
at `s`, up to the cast along `attachCells_faceIdx_attachCellsIdx`. -/
theorem attachCells_faceIso_attachCellsIdx (a : α) (s : ((C a).face ⊤).Idx) (hs : s.val ≠ ⊤) :
    (attachCells b).faceIso (attachCellsIdx b a) s =
      (C a).faceFaceIso ⊤ s ≫ (b a).iso ⟨s.val, hs⟩ ≫
        eqToHom (congrArg (attachCells b).cell
          (attachCells_faceIdx_attachCellsIdx b a s hs).symm) := by
  have h := pushoutInlData_snd_eq _ (sigmaDesc b)
    (pushoutInlData_map _ (sigmaDesc b) (sigmaMap_boundaryι_injective C)
      (⟨a, ⟨s.val, hs⟩⟩ : (sigma fun a => boundary (C a)).ι))
  refine (congrArg (_ ≫ ·) h).trans ?_
  -- The isomorphism of cells of the inclusion of the boundary is an identity.
  simp only [Category.assoc, comp_iso, Category.comp_id]
  exact congrArg (_ ≫ ·) ((IsIso.inv_id (X := _) =≫ _).trans (Category.id_comp _))

end Attach

end MFSet

end SymplecticGeometry

end
