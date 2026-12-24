/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.ChainModel.Cylinder.Orientation
public import SymplecticGeometry.AlgebraicTopology.ChainModel.Incidence
import SymplecticGeometry.AlgebraicTopology.SimplicialComplex.OrderedProd.Orientation
import SymplecticGeometry.AlgebraicTopology.SimplicialComplex.OrderedProd.StaircaseProd

/-!
# The incidence maps of the cylinder between strata `s × Δ¹`

Let `X` be a cell and `t < s` strata of `X` with `X.dim s = X.dim t + 1`. Then
`interval t < interval s` in the cylinder `X.cylinder`, and their dimensions differ by one. Read
through the identifications `SymplecticGeometry.PLCell.orientationCylinderInterval` of the
orientation modules of `s` and `t` with those of `interval s` and `interval t`, the incidence map
of the cylinder from `interval s` to `interval t` is the incidence map of `X` from `s` to `t`,
with no sign (`SymplecticGeometry.PLCell.incidence_cylinder_orientationCylinderInterval`). The
case `s = ⊤` gives the incidence maps of the cylinder from its greatest stratum `interval ⊤` to
the strata `interval t` of codimension one.

The proof follows that of `SymplecticGeometry.PLCell.incidence_orientationProd_tmul_left` for
product cells. On functions on finite sets of vertices, the image of `z` under
`orientationCylinderInterval s` is the shuffle product `f ⊠ [0, 1]` of the function `f` of `z`
with the edge of `Fin 2`, the interval factor second. Its boundary is
`∂f ⊠ [0, 1] + (-1) ^ X.dim s • (f ⊠ ∂[0, 1])` (`SymplecticGeometry.flagFaceSum_staircaseProd`),
and restricting to the faces of `interval t`, the staircase product of the subcomplex of `t` with
the full complex on `Fin 2`, restricts the first factor to the faces of `t`. Since `f` has no face
on `t`, only the first term remains, and it is the image of the incidence map of `X`. So the
interval direction, placed last, contributes no sign to these incidence maps, in the Koszul
convention of `SymplecticGeometry.PLCell.incidence` that the product cells follow.

## Main results

* `SymplecticGeometry.PLCell.incidence_cylinder_orientationCylinderInterval`: the incidence map
  of the cylinder from `interval s` to `interval t` sends `orientationCylinderInterval s z` to
  `orientationCylinderInterval t (X.incidence hts hdim z)`.
* `SymplecticGeometry.PLCell.incidence_cylinder_comp_orientationCylinderInterval`: the same
  identity of linear isomorphisms.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016], §8.7.1 and the
  proof of Lemma 8.7.7
* [S. Eilenberg, J. A. Zilber, *On products of complexes*, Amer. J. Math. 75 (1953),
  200–204][EilenbergZilber1953]
-/

public section

noncomputable section

open TauCeti AbstractSimplicialComplex PreAbstractSimplicialComplex OrderedSimplicialChain

namespace SymplecticGeometry

namespace PLCell

universe u

variable {X : PLCell.{u}} {s t : X.Idx}

/-- The strata `interval s` and `interval t` of the cylinder differ in dimension by one when `s`
and `t` do. -/
theorem cylinder_dim_interval_eq_add_one (hdim : X.dim s = X.dim t + 1) :
    X.cylinder.dim (CylinderIdx.interval s) = X.cylinder.dim (CylinderIdx.interval t) + 1 := by
  rw [cylinder_dim_interval, cylinder_dim_interval, hdim]

/-- **The incidence maps of the cylinder between strata `s × Δ¹`.** For strata `t < s` of a cell
`X` with `X.dim s = X.dim t + 1`, the incidence map of the cylinder `X.cylinder` from
`interval s` to `interval t` sends `PLCell.orientationCylinderInterval s z` to
`PLCell.orientationCylinderInterval t` of the image of `z` under the incidence map of `X` from `s`
to `t`, with no sign. -/
theorem incidence_cylinder_orientationCylinderInterval (hts : t < s)
    (hdim : X.dim s = X.dim t + 1) (z : X.orientation s) :
    X.cylinder.incidence (CylinderIdx.interval_lt_interval_iff.mpr hts)
        (cylinder_dim_interval_eq_add_one hdim) (X.orientationCylinderInterval s z) =
      X.orientationCylinderInterval t (X.incidence hts hdim z) := by
  classical
  refine Subtype.ext (toFinsetFinsupp_injective ?_)
  rw [toFinsetFinsupp_incidence, toFinsetFinsupp_orientationCylinderInterval,
    toFinsetFinsupp_orientationCylinderInterval, toFinsetFinsupp_incidence,
    flagFaceSum_staircaseProd fun σ hσ ↦
      (mem_and_card_of_mem_support_toFinsetFinsupp_orientation z hσ).2,
    Finsupp.filter_add, Finsupp.filter_smul]
  -- The subcomplex of `interval t` is the staircase product by definition, and the vertex type of
  -- the cylinder is `X.triangulation.ι ×ₗ Fin 2` by definition, but neither syntactically.
  erw [filter_mem_orderedProdLex_staircaseProd, filter_mem_orderedProdLex_staircaseProd]
  rw [filter_toFinsetFinsupp_orientation_eq_zero (t := t) (by omega) z, map_zero,
    LinearMap.zero_apply, smul_zero, add_zero]
  exact congrArg _ <|
    Finsupp.filter_single_of_pos (· ∈ ⊤) (mem_top.mpr (Finset.univ_nonempty (α := Fin 2)))

/-- Read through the identifications `PLCell.orientationCylinderInterval`, the incidence map of
the cylinder `X.cylinder` from `interval s` to `interval t`, for strata `t < s` of `X` with
`X.dim s = X.dim t + 1`, is the incidence map of `X` from `s` to `t`. -/
theorem incidence_cylinder_comp_orientationCylinderInterval (hts : t < s)
    (hdim : X.dim s = X.dim t + 1) :
    X.orientationCylinderInterval s ≪≫ₗ
        X.cylinder.incidence (CylinderIdx.interval_lt_interval_iff.mpr hts)
          (cylinder_dim_interval_eq_add_one hdim) =
      X.incidence hts hdim ≪≫ₗ X.orientationCylinderInterval t :=
  LinearEquiv.ext (incidence_cylinder_orientationCylinderInterval hts hdim)

end PLCell

end SymplecticGeometry

end
