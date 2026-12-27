/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.CategoryTheory.ObjectProperty.ClosedUnderIsomorphisms
public import SymplecticGeometry.AlgebraicTopology.ChainModel.MFSet.Attach
public import SymplecticGeometry.AlgebraicTopology.ChainModel.MFSet.FilteredColimit
public import SymplecticGeometry.AlgebraicTopology.ChainModel.Cell.Collar
public import SymplecticGeometry.AlgebraicTopology.ChainModel.MFSet.SimplicialCylinder
import SymplecticGeometry.AlgebraicTopology.ChainModel.Cell.Simplex.Collar
import SymplecticGeometry.AlgebraicTopology.ChainModel.Cylinder.Collar

/-!
# MF-sets with collared cells

An MF-set `Y` **has collared cells**, `SymplecticGeometry.MFSet.HasCollaredCells Y`, when the cell
of each of its indices is collared (`SymplecticGeometry.PLCell.IsCollared`). Saturated MF-sets
(`ChainModel/MFSet/Saturated.lean`) have collared cells, and the extension properties of
saturated MF-sets hold for morphisms out of MF-sets with collared cells, as in Pardon's proof of
his Lemma 8.7.7 [Pardon2016, §8.7].

A morphism of MF-sets identifies the cell of each index with the cell of its image, so the
property passes from the target of a morphism to its source, and is invariant under isomorphism.
It holds for the MF-set `SymplecticGeometry.MFSet.faces C` of the faces of a cell exactly when
`C` is collared, since the faces of a collared cell are collared and its greatest face is
isomorphic to `C`; and then also for the boundary `SymplecticGeometry.MFSet.boundary C`, which
maps to it. Attaching collared cells keeps it, and so do filtered colimits, whose cells are cells
of terms of the diagram. The standard simplicial MF-set has it, since its cells are standard
simplices, and so does `SymplecticGeometry.MFSet.simplicialCylinder`, whose cells are standard
simplices and their cylinders.

## Main definitions

* `SymplecticGeometry.MFSet.HasCollaredCells`: the cells of an MF-set are collared.

## Main results

* `SymplecticGeometry.MFSet.HasCollaredCells.of_hom`: the property passes from the target of a
  morphism to its source. The instance `CategoryTheory.ObjectProperty.IsClosedUnderIsomorphisms`
  makes Mathlib's `CategoryTheory.ObjectProperty.prop_iff_of_iso` apply to it.
* `SymplecticGeometry.MFSet.hasCollaredCells_faces_iff`,
  `SymplecticGeometry.MFSet.hasCollaredCells_boundary`: the faces of a cell have collared cells
  exactly when the cell is collared, and then so does its boundary.
* `SymplecticGeometry.MFSet.hasCollaredCells_attachCells`,
  `SymplecticGeometry.MFSet.hasCollaredCells_filteredColimit`: attaching collared cells, and
  filtered colimits, keep the cells collared.
* `SymplecticGeometry.MFSet.hasCollaredCells_simplicial`: the cells of the standard simplicial
  MF-set are collared.
* `SymplecticGeometry.MFSet.hasCollaredCells_simplicialCylinder`: the cells of the MF-set of
  standard simplices and their cylinders are collared.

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

/-- An MF-set **has collared cells** when the cell of each of its indices is collared
(`PLCell.IsCollared`). -/
def HasCollaredCells (Y : MFSet.{u}) : Prop :=
  ∀ i, (Y.cell i).IsCollared

theorem hasCollaredCells_iff : Y.HasCollaredCells ↔ ∀ i, (Y.cell i).IsCollared :=
  Iff.rfl

theorem HasCollaredCells.isCollared_cell (hY : Y.HasCollaredCells) (i : Y.ι) :
    (Y.cell i).IsCollared :=
  hY i

/-- If the target of a morphism of MF-sets has collared cells, so does its source: the cell of
each index is isomorphic to the cell of its image. -/
theorem HasCollaredCells.of_hom (f : Y ⟶ Z) (hZ : Z.HasCollaredCells) : Y.HasCollaredCells :=
  fun i => (f.isCollared_cell_map_iff i).mp (hZ.isCollared_cell _)

/-- Having collared cells is invariant under isomorphism, so Mathlib's API for such properties
applies to it. -/
instance : ObjectProperty.IsClosedUnderIsomorphisms HasCollaredCells.{u} where
  of_iso e h := h.of_hom e.inv

/-- The MF-set of the faces of a cell has collared cells if and only if the cell is collared:
the faces of a collared cell are collared, and the face at the greatest stratum is isomorphic to
the cell. -/
theorem hasCollaredCells_faces_iff {C : PLCell.{u}} : (faces C).HasCollaredCells ↔ C.IsCollared :=
  ⟨fun h => (h.isCollared_cell ⊤).of_iso C.faceTopIso, fun hC s => by
    rw [faces_cell]
    exact hC.face s⟩

/-- The boundary of a collared cell has collared cells. -/
theorem hasCollaredCells_boundary {C : PLCell.{u}} (hC : C.IsCollared) :
    (boundary C).HasCollaredCells :=
  (hasCollaredCells_faces_iff.mpr hC).of_hom (boundaryι C)

/-- Attaching collared cells to an MF-set with collared cells gives an MF-set with collared
cells: the cell of an attached cell `C a` is its face at the greatest stratum. -/
theorem hasCollaredCells_attachCells {α : Type u} {C : α → PLCell.{u}}
    (b : ∀ a, boundary (C a) ⟶ Y) (hY : Y.HasCollaredCells) (hC : ∀ a, (C a).IsCollared) :
    (attachCells b).HasCollaredCells := fun p => by
  obtain ⟨i, rfl⟩ | ⟨a, rfl⟩ := mem_range_or_eq_attachCellsIdx b p
  · exact ((toAttachCells b).isCollared_cell_map_iff i).mpr (hY.isCollared_cell i)
  · rw [attachCells_cell_attachCellsIdx]
    exact (hC a).face ⊤

/-- The filtered colimit of a filtered diagram of MF-sets with collared cells has collared cells:
its cell at an index is the cell of a term of the diagram at a representative of that index. -/
theorem hasCollaredCells_filteredColimit {J : Type u} [Category J] [IsFiltered J]
    {F : J ⥤ MFSet.{u}} (hF : ∀ j, (F.obj j).HasCollaredCells) :
    (filteredColimit F).HasCollaredCells := fun x => by
  rw [filteredColimit_cell]
  exact (hF _).isCollared_cell _

/-- The standard simplicial MF-set has collared cells: its cells are the standard simplices. -/
theorem hasCollaredCells_simplicial : simplicial.{u}.HasCollaredCells := fun n => by
  rw [simplicial_cell]
  exact PLCell.isCollared_simplex n.down

/-- The MF-set `simplicialCylinder` has collared cells: its cells are the standard simplices and
their cylinders. -/
theorem hasCollaredCells_simplicialCylinder : simplicialCylinder.{u}.HasCollaredCells :=
  hasCollaredCells_iff.mpr fun
  | .zero n => by rw [simplicialCylinder_cell_zero]; exact PLCell.isCollared_simplex n
  | .one n => by rw [simplicialCylinder_cell_one]; exact PLCell.isCollared_simplex n
  | .cyl n => by rw [simplicialCylinder_cell_cyl]; exact PLCell.isCollared_cylinder_simplex n

end MFSet

end SymplecticGeometry

end
