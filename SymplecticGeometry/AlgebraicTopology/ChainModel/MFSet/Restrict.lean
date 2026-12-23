/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.ChainModel.MFSet

/-!
# Sub-MF-sets

A set `S` of indices of an MF-set `Y` that contains the face indices of its members carries an
MF-set of its own, `SymplecticGeometry.MFSet.restrict Y S hS`: its indices are the elements of
`S`, with the cells, face indices and face identifications of `Y`. Its inclusion
`SymplecticGeometry.MFSet.restrictι Y S hS` into `Y` is the identity on cells, and is injective
on indices.

## Main definitions

* `SymplecticGeometry.MFSet.restrict`: the sub-MF-set on a set of indices closed under taking
  faces.
* `SymplecticGeometry.MFSet.restrictι`: its inclusion.

## Main results

* `SymplecticGeometry.MFSet.restrictι_injective`: the inclusion of a sub-MF-set is injective on
  indices.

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

end MFSet

end SymplecticGeometry

end
