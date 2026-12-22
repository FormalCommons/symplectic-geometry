/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.ChainModel.Cell.Retriangulation
public import SymplecticGeometry.AlgebraicTopology.ChainModel.FundamentalChain
public import SymplecticGeometry.AlgebraicTopology.ChainModel.IsoOrientation.Basic

/-!
# The fundamental chains of a cell for a compatible retriangulation

Let `r` be a retriangulation of the triangulation of a cell `X` that is compatible with its strata
(`hr : X.IsCompatible r`), and let `hr.toPLCell` be the cell `X` triangulated by `r`
(`SymplecticGeometry.PLCell.IsCompatible.toPLCell`). The orientation module of a stratum `s` of
`X` is made of chains of the triangulation of `X`, not of `r`; it is carried to the orientation
module of `s` in `hr.toPLCell` by the transport along the isomorphism of cells
`hr.isoToPLCell`, which is the identity on points and on strata
(`SymplecticGeometry.PLCell.Iso.orientationEquiv`). The **fundamental chain of `s` for `r`**,
`SymplecticGeometry.PLCell.IsCompatible.fundamentalChain hr s`, is this transport followed by the
fundamental chain of `s` in `hr.toPLCell` (`SymplecticGeometry.PLCell.fundamentalChain`): a
`ℤ`-linear map from `X.orientation s` to the ordered simplicial chains, in degree `X.dim s`, of
the vertex scheme of `r.complex`.

It is injective, its chains are supported on the stratum subcomplex of `r` at `s`, the
simplices of `r` in the closed stratum of `s`, and it satisfies the boundary formula of
`SymplecticGeometry.PLCell.boundary_fundamentalChain` with the incidence maps of `X`, since the
transport commutes with the incidence maps
(`SymplecticGeometry.PLCell.Iso.orientationEquiv_incidence`).

## Main definitions

* `SymplecticGeometry.PLCell.IsCompatible.fundamentalChain`: the fundamental chain of a stratum
  for a compatible retriangulation.

## Main results

* `SymplecticGeometry.PLCell.IsCompatible.fundamentalChain_injective`: it is injective.
* `SymplecticGeometry.PLCell.IsCompatible.fundamentalChain_mem_supportedOn`: it is supported on
  the stratum subcomplex of `r` at `s`.
* `SymplecticGeometry.PLCell.IsCompatible.boundary_fundamentalChain`: its boundary is the sum of
  the fundamental chains for `r` of the images of `z` under the incidence maps of `X` to the
  strata of codimension one.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016], §8.7, the chains of
  cells in the proof of Lemma 8.7.4
-/

public section

noncomputable section

open TauCeti TauCeti.OrderedSimplicialChain

namespace SymplecticGeometry

namespace PLCell

namespace IsCompatible

universe u

variable {X : PLCell.{u}} {r : X.triangulation.Retriangulation} (hr : X.IsCompatible r)

/-- The **fundamental chain** of a stratum `s` of a cell `X` for a compatible retriangulation `r`:
the transport of `X.orientation s` to the orientation module of `s` in the cell triangulated by
`r`, along the isomorphism `hr.isoToPLCell`, followed by the fundamental chain of `s` in that
cell. Its values are ordered simplicial chains, in degree `X.dim s`, of the vertex scheme of
`r.complex`. -/
def fundamentalChain (s : X.Idx) :
    X.orientation s →ₗ[ℤ] OrderedSimplicialChain hr.toPLCell.triangulation.K ℤ (X.dim s) :=
  hr.toPLCell.fundamentalChain s ∘ₗ
    (hr.isoToPLCell.orientationEquiv (t := s) (by simp)).toLinearMap

theorem fundamentalChain_def (s : X.Idx) :
    hr.fundamentalChain s =
      hr.toPLCell.fundamentalChain s ∘ₗ
        (hr.isoToPLCell.orientationEquiv (t := s) (by simp)).toLinearMap :=
  (rfl)

theorem fundamentalChain_apply (s : X.Idx) (z : X.orientation s) :
    hr.fundamentalChain s z =
      hr.toPLCell.fundamentalChain s (hr.isoToPLCell.orientationEquiv (t := s) (by simp) z) :=
  (rfl)

/-- The fundamental chain for a compatible retriangulation is injective. -/
theorem fundamentalChain_injective (s : X.Idx) : Function.Injective (hr.fundamentalChain s) :=
  (PLCell.fundamentalChain_injective (X := hr.toPLCell) s).comp (LinearEquiv.injective _)

/-- The fundamental chain of a stratum `s` for a compatible retriangulation `r` is supported on
the stratum subcomplex of `r` at `s`: the simplices of `r` whose closed simplices lie in the
closed stratum of `s`. -/
theorem fundamentalChain_mem_supportedOn (s : X.Idx) (z : X.orientation s) :
    hr.fundamentalChain s z ∈
      supportedOn hr.toPLCell.triangulation.K ℤ (stratumSubcomplex r s) (X.dim s) :=
  PLCell.fundamentalChain_mem_supportedOn (X := hr.toPLCell) s _

/-- The **boundary formula** of the fundamental chain for a compatible retriangulation: for a
stratum `s` of dimension `n + 1`, the boundary of the fundamental chain of `z` for `r` is the sum,
over the strata `t < s` of dimension `n`, of the fundamental chains for `r` of the images of `z`
under the incidence maps of `X` from `s` to `t`. The degrees are moved to `n + 1` and `n` by
`LinearEquiv.cast`, as in `PLCell.boundary_fundamentalChain`. -/
theorem boundary_fundamentalChain {s : X.Idx} {n : ℕ} (hn : X.dim s = n + 1)
    (z : X.orientation s) :
    boundary ℤ n (LinearEquiv.cast (R := ℤ)
        (M := OrderedSimplicialChain hr.toPLCell.triangulation.K ℤ) hn
        (hr.fundamentalChain s z)) =
      ∑ᶠ t : {t // t < s ∧ X.dim t = n},
        LinearEquiv.cast (R := ℤ) (M := OrderedSimplicialChain hr.toPLCell.triangulation.K ℤ)
          t.prop.2
          (hr.fundamentalChain t.val (X.incidence t.prop.1 (hn.trans (by rw [t.prop.2])) z)) := by
  rw [fundamentalChain_apply, PLCell.boundary_fundamentalChain (X := hr.toPLCell) hn]
  refine finsum_congr fun t => ?_
  rw [fundamentalChain_apply, Iso.orientationEquiv_incidence]

end IsCompatible

end PLCell

end SymplecticGeometry

end
