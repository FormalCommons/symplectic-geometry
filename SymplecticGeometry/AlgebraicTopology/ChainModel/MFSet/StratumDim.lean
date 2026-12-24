/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.ChainModel.MFSet
import SymplecticGeometry.AlgebraicTopology.ChainModel.IsoStratumDim

/-!
# Face identifications of an MF-set keep the dimensions of strata

The face identification `Y.faceIso i s` of an MF-set `Y` is an isomorphism of cells, so by
`SymplecticGeometry.PLCell.Iso.dim_idxIso` it keeps the dimensions of strata. Since the strata of
the face of `Y.cell i` at `s` have the dimensions they have in `Y.cell i`
(`SymplecticGeometry.PLCell.face_dim`), the cell `Y.cell (Y.faceIdx i s)` has greatest stratum of
the dimension of `s`, and each of its strata has the dimension of the stratum of `Y.cell i` it
comes from.

## Main results

* `SymplecticGeometry.MFSet.dim_top_faceIdx`: the greatest stratum of `Y.cell (Y.faceIdx i s)`
  has the dimension of `s`.
* `SymplecticGeometry.MFSet.dim_idxIso_faceIso`: the face identification at `s` keeps the
  dimensions of the strata of the face at `s`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016], §8.7.1
-/

public section

namespace SymplecticGeometry

universe u

namespace MFSet

variable {Y : MFSet.{u}}

/-- The face identification of `Y` at a stratum `s` of `Y.cell i` sends the greatest stratum of
the face at `s` to the greatest stratum of `Y.cell (Y.faceIdx i s)`, so the latter has the
dimension of `s`. -/
@[simp]
theorem dim_top_faceIdx (i : Y.ι) (s : (Y.cell i).Idx) :
    (Y.cell (Y.faceIdx i s)).dim ⊤ = (Y.cell i).dim s := by
  rw [← (Y.faceIso i s).idxIso.map_top, PLCell.Iso.dim_idxIso, PLCell.face_dim,
    PLCell.coe_top_face]

/-- The face identification of `Y` at a stratum `s` of `Y.cell i` preserves the dimension of the
strata of the face at `s`. -/
theorem dim_idxIso_faceIso (i : Y.ι) (s : (Y.cell i).Idx) (u : ((Y.cell i).face s).Idx) :
    (Y.cell (Y.faceIdx i s)).dim ((Y.faceIso i s).idxIso u) = (Y.cell i).dim u.val := by
  rw [PLCell.Iso.dim_idxIso, PLCell.face_dim]

end MFSet

end SymplecticGeometry

end
