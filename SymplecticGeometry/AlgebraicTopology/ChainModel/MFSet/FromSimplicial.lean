/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.ChainModel.MFSet.Saturated
import SymplecticGeometry.AlgebraicTopology.ChainModel.Cell.Simplex.Collar
import SymplecticGeometry.AlgebraicTopology.ChainModel.MFSet.Extension

/-!
# A morphism from the standard simplicial MF-set into a saturated MF-set

A saturated MF-set `Y` receives a morphism from the standard simplicial MF-set
`SymplecticGeometry.MFSet.simplicial`
(`SymplecticGeometry.MFSet.IsSaturated.nonempty_simplicial_hom`), as in Pardon's proof of his
Lemma 8.7.7 [Pardon2016, §8.7]. Such a morphism is an index of `Y` for each `n`, with an
isomorphism from the standard `n`-simplex to its cell, compatible with the face identifications
(the case `X := SymplecticGeometry.MFSet.simplicial` of `SymplecticGeometry.MFSet.homMk`).

It is the case `Z := SymplecticGeometry.MFSet.simplicial` of
`SymplecticGeometry.MFSet.IsSaturated.nonempty_hom`, by which every MF-set `Z` whose cells are
collared has a morphism to a saturated MF-set: the cells of the standard simplicial MF-set are
the standard simplices, which are collared (`SymplecticGeometry.MFSet.isCollared_simplicial_cell`).

## Main results

* `SymplecticGeometry.MFSet.isCollared_simplicial_cell`: the cells of the standard simplicial
  MF-set are collared.
* `SymplecticGeometry.MFSet.IsSaturated.nonempty_simplicial_hom`: a saturated MF-set receives a
  morphism from the standard simplicial MF-set.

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

variable {Y : MFSet.{u}}

/-- The cells of the standard simplicial MF-set, the standard simplices, are collared. -/
theorem isCollared_simplicial_cell (n : ULift.{u} ℕ) : (simplicial.cell n).IsCollared := by
  rw [simplicial_cell]
  exact PLCell.isCollared_simplex n.down

/-- **A saturated MF-set receives a morphism from the standard simplicial MF-set**: there are
indices of `Y`, one for each `n`, with isomorphisms from the standard `n`-simplices to their
cells, compatible with the face identifications. This is the morphism of Pardon's proof of his
Lemma 8.7.7 [Pardon2016, §8.7], here for the saturation `SymplecticGeometry.MFSet.IsSaturated`
of this library, which is not Pardon's. -/
theorem IsSaturated.nonempty_simplicial_hom (hY : Y.IsSaturated) :
    Nonempty (simplicial.{u} ⟶ Y) :=
  hY.nonempty_hom isCollared_simplicial_cell

end MFSet

end SymplecticGeometry

end
