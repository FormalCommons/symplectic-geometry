/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.ChainModel.MFSet.Basic
public import SymplecticGeometry.AlgebraicTopology.ChainModel.Cell.Simplex.Basic

/-!
# The standard simplicial MF-set

The standard simplicial MF-set `SymplecticGeometry.MFSet.simplicial`, in any universe, has an
index for each natural number `n` (in `ULift ℕ`), with the standard simplex `PLCell.simplex n` as
its cell; the face of a
standard simplex at a nonempty set of vertices is identified with a standard simplex by
`PLCell.simplexFaceIso`, whose transitivity identities are the two axioms.

## Main definitions

* `SymplecticGeometry.MFSet.simplicial`: the standard simplicial MF-set.

## Main results

* `SymplecticGeometry.MFSet.simplicial_ι`, `SymplecticGeometry.MFSet.simplicial_cell`,
  `SymplecticGeometry.MFSet.simplicial_faceIdx`, `SymplecticGeometry.MFSet.simplicial_faceIso`:
  its indices, cells, face indices and face identifications.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016], §8.7
-/

public section

noncomputable section

open CategoryTheory

namespace SymplecticGeometry

universe u

namespace MFSet

/-- The **standard simplicial MF-set**, in any universe: its indices are the natural numbers,
lifted to `ULift ℕ`, the cell of `n` is the standard simplex `PLCell.simplex n`, and the face of
`PLCell.simplex n` at a nonempty set `V` of vertices has the index `V.card - 1`, with which it
is identified through `PLCell.simplexFaceIso n V`, the isomorphism that keeps the order of the
vertices.

As for `PLCell.simplex`, the body is exposed and `implicit_reducible`, so that an element of
`ULift ℕ` is accepted as an index and `(simplicial.cell n).Idx` unfolds to
`(PLCell.simplex n.down).Idx` when implicit arguments are unified. -/
@[expose, implicit_reducible]
def simplicial : MFSet.{u} where
  ι := ULift.{u} ℕ
  cell n := PLCell.simplex.{u} n.down
  faceIdx _ V := ⟨V.val.card - 1⟩
  faceIso n := PLCell.simplexFaceIso n.down
  faceIdx_top _ := ULift.ext ((PLCell.simplex_dim ⊤).symm.trans PLCell.simplex_dim_top)
  faceIso_top n := by
    rw [← PLCell.simplexFaceIso_top_comp_eqToHom, Category.assoc, eqToHom_trans, eqToHom_refl,
      Category.comp_id]
  faceIdx_faceIdx n V W :=
    congrArg (fun k => ULift.up (k - 1)) (PLCell.card_coe_simplexFaceIso_idxIso_apply V W)
  faceIso_faceIso n V W := PLCell.simplexFaceIso_face_comp_simplexFaceIso V W

/-- The indices of the standard simplicial MF-set are the natural numbers, lifted to `ULift ℕ`. -/
@[simp]
theorem simplicial_ι : simplicial.{u}.ι = ULift.{u} ℕ :=
  (rfl)

/-- The cell of `n` in the standard simplicial MF-set is the standard `n`-simplex. -/
@[simp]
theorem simplicial_cell (n : ULift.{u} ℕ) : simplicial.cell n = PLCell.simplex.{u} n.down :=
  (rfl)

/-- In the standard simplicial MF-set, the face of the standard `n`-simplex at a nonempty set `V`
of vertices has the index `V.card - 1`. -/
@[simp]
theorem simplicial_faceIdx (n : ULift.{u} ℕ) (V : (PLCell.simplex.{u} n.down).Idx) :
    simplicial.faceIdx n V = ⟨V.val.card - 1⟩ :=
  (rfl)

/-- In the standard simplicial MF-set, the face of the standard `n`-simplex at `V` is identified
with the standard simplex of dimension `V.card - 1` by `PLCell.simplexFaceIso n V`. -/
@[simp]
theorem simplicial_faceIso (n : ULift.{u} ℕ) (V : (PLCell.simplex.{u} n.down).Idx) :
    simplicial.faceIso n V = PLCell.simplexFaceIso n.down V :=
  (rfl)

end MFSet

end SymplecticGeometry

end
