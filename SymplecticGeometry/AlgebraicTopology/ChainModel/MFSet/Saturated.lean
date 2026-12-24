/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.CategoryTheory.ObjectProperty.Retract
public import SymplecticGeometry.AlgebraicTopology.ChainModel.MFSet.Attach

/-!
# Saturated MF-sets

An MF-set `Y` is **saturated**, `SymplecticGeometry.MFSet.IsSaturated Y`, when every cell whose
proper faces are already cells of `Y`, compatibly with the face identifications, is itself a cell
of `Y` with these faces. In the language of `ChainModel/MFSet/Attach.lean`: for every cell
`C : PLCell` and every morphism `b : boundary C ⟶ Y` from the MF-set of its proper faces, there is
a morphism `f : faces C ⟶ Y` from the MF-set of all its faces with `boundaryι C ≫ f = b`. The index
`f.map ⊤` is then the required index of `Y`, and `f.iso ⊤`, after `PLCell.faceTopIso`, is an
isomorphism of its cell with `C` that respects the given face identifications. This is Pardon's
definition of a saturated MF-set [Pardon2016, §8.7.1], with Pardon's PL manifolds with cells read
as the cells `PLCell` of this library. In particular every morphism from the boundary of a
standard simplex, or of a cylinder `PLCell.cylinder`, to a saturated MF-set extends over its
faces; these are the cells that Pardon's proof of his Lemma 8.7.4 asks for.

Saturation passes to retracts, so `IsSaturated` is an `ObjectProperty` of MF-sets that is
stable under retracts, hence closed under isomorphisms; and a saturated MF-set has a cell
isomorphic to each cell with a single stratum, such as the standard `0`-simplex; in particular it
has an index.

## Main definitions

* `SymplecticGeometry.MFSet.IsSaturated`: an MF-set is saturated.

## Main results

* `SymplecticGeometry.MFSet.IsSaturated.exists_extension`: in a saturated MF-set, a morphism from
  the boundary of a cell extends over the faces of the cell.
* `SymplecticGeometry.MFSet.IsSaturated.of_retract`: a retract of a saturated MF-set is
  saturated. The instance `CategoryTheory.ObjectProperty.IsStableUnderRetracts` that it gives
  makes Mathlib's `CategoryTheory.ObjectProperty.prop_of_iso` and
  `CategoryTheory.ObjectProperty.prop_iff_of_iso` apply: saturation is invariant under
  isomorphism.
* `SymplecticGeometry.MFSet.IsSaturated.exists_nonempty_iso_of_subsingleton`,
  `SymplecticGeometry.MFSet.IsSaturated.nonempty_ι`: a saturated MF-set has a cell isomorphic to
  each cell with a single stratum, and is not empty.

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

variable {Y Z : MFSet.{u}}

/-- An MF-set `Y` is **saturated** when every morphism `b : boundary C ⟶ Y` from the boundary of a
cell `C` extends over the faces of `C`: there is a morphism `f : faces C ⟶ Y` whose restriction
`boundaryι C ≫ f` to the boundary is `b`. So every cell whose proper faces are identified with
cells of `Y`, compatibly, is the cell of an index of `Y`, with these face identifications. -/
def IsSaturated (Y : MFSet.{u}) : Prop :=
  ∀ (C : PLCell.{u}) (b : boundary C ⟶ Y), ∃ f : faces C ⟶ Y, boundaryι C ≫ f = b

theorem isSaturated_iff :
    Y.IsSaturated ↔
      ∀ (C : PLCell.{u}) (b : boundary C ⟶ Y), ∃ f : faces C ⟶ Y, boundaryι C ≫ f = b :=
  Iff.rfl

/-- In a saturated MF-set, a morphism from the boundary of a cell extends over its faces. -/
theorem IsSaturated.exists_extension (hY : Y.IsSaturated) {C : PLCell.{u}}
    (b : boundary C ⟶ Y) : ∃ f : faces C ⟶ Y, boundaryι C ≫ f = b :=
  hY C b

/-- A retract of a saturated MF-set is saturated: a morphism from a boundary to the retract is
extended through the saturated MF-set and brought back by the retraction. -/
theorem IsSaturated.of_retract (h : Retract Z Y) (hY : Y.IsSaturated) : Z.IsSaturated := by
  intro C b
  obtain ⟨f, hf⟩ := hY.exists_extension (b ≫ h.i)
  exact ⟨f ≫ h.r, by rw [← Category.assoc, hf, Category.assoc, h.retract, Category.comp_id]⟩

/-- Saturation is stable under retracts, so Mathlib's API for such properties applies to it. -/
instance : ObjectProperty.IsStableUnderRetracts IsSaturated.{u} where
  of_retract h hY := hY.of_retract h

/-- A saturated MF-set has an index whose cell is isomorphic to a given cell with a single
stratum: the boundary of such a cell has no index, so it maps to any MF-set, by
`SymplecticGeometry.MFSet.homOfIsEmpty`. -/
theorem IsSaturated.exists_nonempty_iso_of_subsingleton (hY : Y.IsSaturated) (C : PLCell.{u})
    [Subsingleton C.Idx] : ∃ i, Nonempty (Y.cell i ≅ C) := by
  obtain ⟨f, -⟩ := hY.exists_extension (homOfIsEmpty (boundary C) Y)
  exact ⟨f.map ⊤, ⟨(asIso (f.iso ⊤)).symm ≪≫ asIso C.faceTopIso⟩⟩

/-- A saturated MF-set has an index. -/
theorem IsSaturated.nonempty_ι (hY : Y.IsSaturated) : Nonempty Y.ι :=
  ⟨(hY.exists_nonempty_iso_of_subsingleton (PLCell.simplex.{u} 0)).choose⟩

end MFSet

end SymplecticGeometry

end
