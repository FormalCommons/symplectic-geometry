/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.CategoryTheory.ObjectProperty.Retract
public import SymplecticGeometry.AlgebraicTopology.ChainModel.MFSet.Attach
public import SymplecticGeometry.AlgebraicTopology.ChainModel.Cell.Collar
public import SymplecticGeometry.AlgebraicTopology.ChainModel.MFSet.FilteredColimit
import SymplecticGeometry.AlgebraicTopology.ChainModel.Cell.Representative

/-!
# Saturated MF-sets

An MF-set `Y` is **saturated**, `SymplecticGeometry.MFSet.IsSaturated Y`, when its cells are
collared (`SymplecticGeometry.PLCell.IsCollared`), and every collared cell whose proper faces are
already cells of `Y`, compatibly with the face identifications, is itself a cell of `Y` with
these faces. In the language of `ChainModel/MFSet/Attach.lean`: for every collared cell
`C : PLCell` and every morphism `b : boundary C ⟶ Y` from the MF-set of its proper faces, there is
a morphism `f : faces C ⟶ Y` from the MF-set of all its faces with `boundaryι C ≫ f = b`. The index
`f.map ⊤` is then the required index of `Y`, and `f.iso ⊤`, after `PLCell.faceTopIso`, is an
isomorphism of its cell with `C` that respects the given face identifications. This has the form
of Pardon's definition of a saturated MF-set [Pardon2016, §8.7.1], with the collared cells
`PLCell` of this library in place of his PL manifolds with cells. Collars of the boundaries of
the closed strata are what the triangulation of the cells in Pardon's proof of his Lemma 8.7.7
needs, and they are not automatic for a `PLCell`. It is still not Pardon's notion: collared cells
are a wider class of cells, and by `MFSet.IsSaturated.exists_nonempty_iso_of_subsingleton` a
saturated MF-set here has a cell isomorphic to every `PLCell` with a single stratum, which is
collared, also to one that is not a manifold, so it is none of Pardon's MF-sets (`ERRATA.md`,
*Cells of MF-sets are wider than Pardon's PL manifolds with cells*). In particular every morphism
from the boundary of a standard simplex, or of the cylinder `PLCell.cylinder` of a collared cell,
to a saturated MF-set extends over its faces; these are the cells that Pardon's proof of his
Lemma 8.7.7 asks for.

The extension property for a cell depends on the cell only up to isomorphism, through
`SymplecticGeometry.MFSet.facesMap` and `SymplecticGeometry.MFSet.boundaryMap`, so saturation can
be tested on any family of cells that contains every collared cell up to isomorphism.

Saturation passes to retracts, so `IsSaturated` is an `ObjectProperty` of MF-sets that is
stable under retracts, hence closed under isomorphisms; and a saturated MF-set has a cell
isomorphic to each cell with a single stratum, such as the standard `0`-simplex; in particular it
has an index.

Every MF-set `Y` whose cells are collared embeds into a saturated one, by a morphism injective on
indices (`SymplecticGeometry.MFSet.exists_saturated_embedding`). As in Pardon's proof of his
Lemma 8.7.7, the saturated MF-set is the colimit of a sequence `Y = Y 0 ⟶ Y 1 ⟶ ⋯` of morphisms
injective on indices (`SymplecticGeometry.MFSet.filteredColimit`), in which `Y (n + 1)` is `Y n`
with a cell attached along each morphism from the boundary of a collared cell to `Y n`
(`SymplecticGeometry.MFSet.attachCells`). All cells are attached at each step, rather than
dimension by dimension. Since the cells of a universe do not form a type of that universe, the
cells attached are the collared members of the family `SymplecticGeometry.PLCell.representative`,
one cell of each isomorphism class, which is enough by
`SymplecticGeometry.MFSet.isSaturated_iff_of_forall_nonempty_iso`. The cells of every `Y n`, and
so those of the colimit, are collared (`SymplecticGeometry.MFSet.isCollared_attachCells_cell`,
`SymplecticGeometry.MFSet.isCollared_filteredColimit_cell`). A morphism from the boundary of a
cell to the colimit factors through some `Y n`, since the boundary has finitely many indices
(`SymplecticGeometry.MFSet.exists_comp_ofSequenceι_eq`), and so extends over the faces of the
cell in `Y (n + 1)`.

## Main definitions

* `SymplecticGeometry.MFSet.IsSaturated`: an MF-set is saturated.

## Main results

* `SymplecticGeometry.MFSet.IsSaturated.isCollared_cell`,
  `SymplecticGeometry.MFSet.IsSaturated.exists_extension`: the cells of a saturated MF-set are
  collared, and a morphism from the boundary of a collared cell into it extends over the faces of
  the cell.
* `SymplecticGeometry.MFSet.exists_extension_of_iso`,
  `SymplecticGeometry.MFSet.isSaturated_iff_of_forall_nonempty_iso`: the extension property is
  invariant under isomorphism of cells, and saturation is tested on a family of cells that
  represents every collared cell up to isomorphism.
* `SymplecticGeometry.MFSet.IsSaturated.of_retract`: a retract of a saturated MF-set is
  saturated. The instance `CategoryTheory.ObjectProperty.IsStableUnderRetracts` that it gives
  makes Mathlib's `CategoryTheory.ObjectProperty.prop_of_iso` and
  `CategoryTheory.ObjectProperty.prop_iff_of_iso` apply: saturation is invariant under
  isomorphism.
* `SymplecticGeometry.MFSet.IsSaturated.exists_nonempty_iso_of_subsingleton`,
  `SymplecticGeometry.MFSet.IsSaturated.nonempty_ι`: a saturated MF-set has a cell isomorphic to
  each cell with a single stratum, and is not empty.
* `SymplecticGeometry.MFSet.isCollared_attachCells_cell`,
  `SymplecticGeometry.MFSet.isCollared_filteredColimit_cell`: attaching collared cells, and
  filtered colimits, keep the cells collared.
* `SymplecticGeometry.MFSet.exists_saturated_embedding`: every MF-set whose cells are collared
  has a morphism injective on indices into a saturated MF-set.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016], §8.7, proof of
  Lemma 8.7.7 (numbered as in arXiv:1309.2370v6)
-/

public section

noncomputable section

open CategoryTheory

namespace SymplecticGeometry

namespace MFSet

universe u

variable {Y Z : MFSet.{u}}

/-- A morphism of MF-sets carries collared cells to collared cells and back: the cell of an
index is collared if and only if the cell of its image is. -/
theorem Hom.isCollared_cell_map_iff (f : Y ⟶ Z) (i : Y.ι) :
    (Z.cell (f.map i)).IsCollared ↔ (Y.cell i).IsCollared :=
  (PLCell.Iso.isCollared_iff (f.iso i)).symm

/-- An MF-set `Y` is **saturated** when its cells are collared (`PLCell.IsCollared`), and every
morphism `b : boundary C ⟶ Y` from the boundary of a collared cell `C` extends over the faces of
`C`: there is a morphism `f : faces C ⟶ Y` whose restriction `boundaryι C ≫ f` to the boundary
is `b`. So every collared cell whose proper faces are identified with cells of `Y`, compatibly,
is the cell of an index of `Y`, with these face identifications. -/
def IsSaturated (Y : MFSet.{u}) : Prop :=
  (∀ i, (Y.cell i).IsCollared) ∧
    ∀ C : PLCell.{u}, C.IsCollared → ∀ b : boundary C ⟶ Y, ∃ f : faces C ⟶ Y, boundaryι C ≫ f = b

theorem isSaturated_iff :
    Y.IsSaturated ↔ (∀ i, (Y.cell i).IsCollared) ∧
      ∀ C : PLCell.{u}, C.IsCollared → ∀ b : boundary C ⟶ Y,
        ∃ f : faces C ⟶ Y, boundaryι C ≫ f = b :=
  Iff.rfl

/-- The cells of a saturated MF-set are collared. -/
theorem IsSaturated.isCollared_cell (hY : Y.IsSaturated) (i : Y.ι) : (Y.cell i).IsCollared :=
  hY.1 i

/-- In a saturated MF-set, a morphism from the boundary of a collared cell extends over its
faces. -/
theorem IsSaturated.exists_extension (hY : Y.IsSaturated) {C : PLCell.{u}} (hC : C.IsCollared)
    (b : boundary C ⟶ Y) : ∃ f : faces C ⟶ Y, boundaryι C ≫ f = b :=
  hY.2 C hC b

/-- Extending morphisms from the boundary over the faces is invariant under isomorphism of cells:
if every morphism `boundary C' ⟶ Y` extends over `faces C'`, and `f : C ⟶ C'` is an isomorphism
of cells, then every morphism `boundary C ⟶ Y` extends over `faces C`. The extension of `b` is
that of `boundaryMap (inv f) ≫ b`, composed with `facesMap f`. -/
theorem exists_extension_of_iso {C C' : PLCell.{u}} (f : C ⟶ C')
    (h : ∀ b : boundary C' ⟶ Y, ∃ g : faces C' ⟶ Y, boundaryι C' ≫ g = b)
    (b : boundary C ⟶ Y) : ∃ g : faces C ⟶ Y, boundaryι C ≫ g = b := by
  obtain ⟨g, hg⟩ := h (boundaryMap (inv f) ≫ b)
  refine ⟨facesMap f ≫ g, ?_⟩
  simp [← boundaryMap_comp_boundaryι_assoc, hg]

/-- Saturation can be tested on a family of cells `R` that contains every collared cell up to
isomorphism: `Y` is saturated if and only if its cells are collared and every morphism
`boundary (R s) ⟶ Y` extends over `faces (R s)` whenever `R s` is collared. -/
theorem isSaturated_iff_of_forall_nonempty_iso {σ : Sort*} (R : σ → PLCell.{u})
    (hR : ∀ C : PLCell.{u}, C.IsCollared → ∃ s, Nonempty (C ≅ R s)) :
    Y.IsSaturated ↔ (∀ i, (Y.cell i).IsCollared) ∧
      ∀ s, (R s).IsCollared → ∀ b : boundary (R s) ⟶ Y,
        ∃ g : faces (R s) ⟶ Y, boundaryι (R s) ≫ g = b := by
  refine ⟨fun hY => ⟨hY.1, fun s hs b => hY.exists_extension hs b⟩,
    fun h => ⟨h.1, fun C hC b => ?_⟩⟩
  obtain ⟨s, ⟨e⟩⟩ := hR C hC
  exact exists_extension_of_iso e.hom (h.2 s (hC.of_iso e.hom)) b

/-- A retract of a saturated MF-set is saturated: its cells are isomorphic to cells of the
saturated MF-set, and a morphism from a boundary to the retract is extended through the
saturated MF-set and brought back by the retraction. -/
theorem IsSaturated.of_retract (h : Retract Z Y) (hY : Y.IsSaturated) : Z.IsSaturated := by
  refine ⟨fun i => (h.i.isCollared_cell_map_iff i).mp (hY.isCollared_cell _), fun C hC b => ?_⟩
  obtain ⟨f, hf⟩ := hY.exists_extension hC (b ≫ h.i)
  exact ⟨f ≫ h.r, by rw [← Category.assoc, hf, Category.assoc, h.retract, Category.comp_id]⟩

/-- Saturation is stable under retracts, so Mathlib's API for such properties applies to it. -/
instance : ObjectProperty.IsStableUnderRetracts IsSaturated.{u} where
  of_retract h hY := hY.of_retract h

/-- A saturated MF-set has an index whose cell is isomorphic to a given cell with a single
stratum: such a cell is collared, and its boundary has no index, so it maps to any MF-set, by
`SymplecticGeometry.MFSet.homOfIsEmpty`. -/
theorem IsSaturated.exists_nonempty_iso_of_subsingleton (hY : Y.IsSaturated) (C : PLCell.{u})
    [Subsingleton C.Idx] : ∃ i, Nonempty (Y.cell i ≅ C) := by
  obtain ⟨f, -⟩ :=
    hY.exists_extension PLCell.isCollared_of_subsingleton (homOfIsEmpty (boundary C) Y)
  exact ⟨f.map ⊤, ⟨(asIso (f.iso ⊤)).symm ≪≫ asIso C.faceTopIso⟩⟩

/-- A saturated MF-set has an index. -/
theorem IsSaturated.nonempty_ι (hY : Y.IsSaturated) : Nonempty Y.ι :=
  ⟨(hY.exists_nonempty_iso_of_subsingleton (PLCell.simplex.{u} 0)).choose⟩

/-! ### Collared cells of attachments and of filtered colimits -/

/-- Attaching collared cells to an MF-set whose cells are collared gives an MF-set whose cells
are collared: the cell of an attached cell `C a` is its face at the greatest stratum. -/
theorem isCollared_attachCells_cell {α : Type u} {C : α → PLCell.{u}}
    (b : ∀ a, boundary (C a) ⟶ Y) (hY : ∀ i, (Y.cell i).IsCollared)
    (hC : ∀ a, (C a).IsCollared) (p : (attachCells b).ι) :
    ((attachCells b).cell p).IsCollared := by
  obtain ⟨i, rfl⟩ | ⟨a, rfl⟩ := mem_range_or_eq_attachCellsIdx b p
  · exact ((toAttachCells b).isCollared_cell_map_iff i).mpr (hY i)
  · rw [attachCells_cell_attachCellsIdx]
    exact (hC a).face ⊤

/-- The filtered colimit of a filtered diagram of MF-sets whose cells are collared has collared
cells: each of its indices is the image of an index of a term of the diagram. -/
theorem isCollared_filteredColimit_cell {J : Type u} [Category J] [IsFiltered J]
    {F : J ⥤ MFSet.{u}} (hF : ∀ j i, ((F.obj j).cell i).IsCollared)
    (x : (filteredColimit F).ι) : ((filteredColimit F).cell x).IsCollared := by
  obtain ⟨j, hj⟩ := exists_forall_mem_range_filteredColimitι_map fun _ : Unit => x
  obtain ⟨i, hi⟩ := hj ()
  rw [← hi]
  exact ((filteredColimitι F j).isCollared_cell_map_iff i).mpr (hF j i)

/-! ### Embedding an MF-set into a saturated one -/

section Embedding

/-- The members of the family `PLCell.representative` that are collared. -/
private abbrev CollaredRepresentative : Type u :=
  {s : PLCell.Representative.{u} // (PLCell.representative s).IsCollared}

/-- One step of the construction of a saturated MF-set containing `Y`: `Y` with a cell attached
along each morphism from the boundary of a collared member of the family `PLCell.representative`
to `Y`. -/
private def saturationStep (Y : MFSet.{u}) : MFSet.{u} :=
  attachCells (C := fun p : Σ s : CollaredRepresentative,
    boundary (PLCell.representative s.val) ⟶ Y => PLCell.representative p.1.val) Sigma.snd

/-- The sequence of steps of the construction, starting at `Y`. -/
private def saturationSeq (Y : MFSet.{u}) : ℕ → MFSet.{u}
  | 0 => Y
  | n + 1 => saturationStep (saturationSeq Y n)

/-- The morphism from a step of the construction to the next, written with the target
`saturationSeq Y (n + 1)` so that its composites with the morphisms
`SymplecticGeometry.MFSet.ofSequenceι` into the colimit can be rewritten. -/
private def saturationSeqMap (Y : MFSet.{u}) (n : ℕ) :
    saturationSeq Y n ⟶ saturationSeq Y (n + 1) :=
  toAttachCells _

private theorem saturationSeqMap_injective (Y : MFSet.{u}) (n : ℕ) :
    Function.Injective (saturationSeqMap Y n).map :=
  toAttachCells_injective _

/-- If the cells of `Y` are collared, so are those of every step, since only collared cells are
attached. -/
private theorem isCollared_saturationSeq_cell (hY : ∀ i, (Y.cell i).IsCollared) :
    ∀ n i, ((saturationSeq Y n).cell i).IsCollared
  | 0 => hY
  | n + 1 =>
    isCollared_attachCells_cell _ (isCollared_saturationSeq_cell hY n) fun p => p.1.property

/-- Every morphism from the boundary of a collared member of the representing family to a step
extends over its faces after the morphism to the next step. -/
private theorem exists_extension_saturationSeqMap {s : CollaredRepresentative.{u}} {n : ℕ}
    (b : boundary (PLCell.representative s.val) ⟶ saturationSeq Y n) :
    ∃ g : faces (PLCell.representative s.val) ⟶ saturationSeq Y (n + 1),
      boundaryι _ ≫ g = b ≫ saturationSeqMap Y n :=
  ⟨_, boundaryι_sigmaι_facesToAttachCells (C := fun p : Σ s : CollaredRepresentative,
    boundary (PLCell.representative.{u} s.val) ⟶ saturationSeq Y n => PLCell.representative p.1.val)
    Sigma.snd ⟨s, b⟩⟩

/-- If the cells of `Y` are collared, the colimit of the sequence of steps is saturated: its
cells are those of the steps, and a morphism from the boundary of a collared cell factors through
a step, since the boundary has finitely many indices, and extends over the faces in the next
step. -/
private theorem isSaturated_filteredColimit_saturationSeqMap (hY : ∀ i, (Y.cell i).IsCollared) :
    (filteredColimit (sequenceDiagram (saturationSeqMap Y))).IsSaturated := by
  refine (isSaturated_iff_of_forall_nonempty_iso _ fun C _ =>
    PLCell.exists_nonempty_iso_representative C).mpr
      ⟨isCollared_filteredColimit_cell fun j => isCollared_saturationSeq_cell hY j.down,
        fun s hs b => ?_⟩
  obtain ⟨n, g, rfl⟩ := exists_comp_ofSequenceι_eq _ (saturationSeqMap_injective Y) b
  obtain ⟨h, hh⟩ := exists_extension_saturationSeqMap (s := ⟨s, hs⟩) g
  exact ⟨h ≫ ofSequenceι _ (n + 1), by rw [reassoc_of% hh, comp_ofSequenceι_succ]⟩

/-- Every MF-set `Y` whose cells are collared embeds into a saturated MF-set: there is a morphism
`Y ⟶ Z`, injective on indices, into a saturated MF-set `Z`. This is the embedding that Pardon's
proof of his Lemma 8.7.7 uses [Pardon2016, §8.7], for the cells `PLCell` of this library and the
saturation `SymplecticGeometry.MFSet.IsSaturated` that they give, which are not Pardon's. The
hypothesis on the cells of `Y` is needed, since the cells of a saturated MF-set are collared. -/
theorem exists_saturated_embedding (Y : MFSet.{u}) (hY : ∀ i, (Y.cell i).IsCollared) :
    ∃ (Z : MFSet.{u}) (f : Y ⟶ Z), Function.Injective f.map ∧ Z.IsSaturated :=
  ⟨_, ofSequenceι (saturationSeqMap Y) 0,
    ofSequenceι_map_injective _ (saturationSeqMap_injective Y) 0,
    isSaturated_filteredColimit_saturationSeqMap hY⟩

end Embedding

end MFSet

end SymplecticGeometry

end
