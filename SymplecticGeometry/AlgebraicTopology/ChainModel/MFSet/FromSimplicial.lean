/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.ChainModel.MFSet.Saturated
public import SymplecticGeometry.AlgebraicTopology.ChainModel.MFSet.SimplicialCylinder
import SymplecticGeometry.AlgebraicTopology.ChainModel.MFSet.Extension

/-!
# Morphisms from the standard simplicial MF-set and its cylinders into a saturated MF-set

A saturated MF-set `Y` receives a morphism from the standard simplicial MF-set
`SymplecticGeometry.MFSet.simplicial`
(`SymplecticGeometry.MFSet.IsSaturated.nonempty_simplicial_hom`), as in Pardon's proof of his
Lemma 8.7.7 [Pardon2016, §8.7]. Such a morphism is an index of `Y` for each `n`, with an
isomorphism from the standard `n`-simplex to its cell, compatible with the face identifications
(the case `X := SymplecticGeometry.MFSet.simplicial` of `SymplecticGeometry.MFSet.homMk`).

It is the case `Z := SymplecticGeometry.MFSet.simplicial` of
`SymplecticGeometry.MFSet.IsSaturated.nonempty_hom`, by which every MF-set `Z` whose cells are
collared has a morphism to a saturated MF-set: the cells of the standard simplicial MF-set are
the standard simplices, which are collared (`SymplecticGeometry.MFSet.hasCollaredCells_simplicial`).

Two such morphisms `f g : simplicial ⟶ Y` are joined by a morphism `h` to `Y` from the cylinder
MF-set `SymplecticGeometry.MFSet.triangulationCylinder` of the standard triangulation
`SymplecticGeometry.MFSet.simplicialTriangulation`, which is `f` at the end `0` and `g` at the end
`1`
(`SymplecticGeometry.MFSet.IsSaturated.exists_triangulationCylinder_simplicialTriangulation_hom`):
in each dimension `n`, an index of `Y` whose cell is identified with the cylinder on the standard
`n`-simplex, with faces given by `f`, `g` and the cylinders of lower dimension. These are the
cylinders of Pardon's proof of his Lemma 8.7.7. Pardon builds them by induction on `n`; here they
are the case of the standard triangulation of
`SymplecticGeometry.MFSet.IsSaturated.exists_triangulationCylinder_hom`, which extends along the
inclusion of the two ends of the cylinder MF-set of any ordered triangulation of an MF-set with
collared cells, such as `MFSet.simplicial`.

## Main results

* `SymplecticGeometry.MFSet.IsSaturated.nonempty_simplicial_hom`: a saturated MF-set receives a
  morphism from the standard simplicial MF-set.
* `SymplecticGeometry.MFSet.IsSaturated.exists_triangulationCylinder_simplicialTriangulation_hom`:
  two morphisms from the standard simplicial MF-set into a saturated MF-set are the two ends of a
  morphism from the cylinder MF-set of the standard triangulation.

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

/-- **A saturated MF-set receives a morphism from the standard simplicial MF-set**: there are
indices of `Y`, one for each `n`, with isomorphisms from the standard `n`-simplices to their
cells, compatible with the face identifications. This is the morphism of Pardon's proof of his
Lemma 8.7.7 [Pardon2016, §8.7], here for the saturation `SymplecticGeometry.MFSet.IsSaturated`
of this library, which is not Pardon's. -/
theorem IsSaturated.nonempty_simplicial_hom (hY : Y.IsSaturated) :
    Nonempty (simplicial.{u} ⟶ Y) :=
  hY.nonempty_hom hasCollaredCells_simplicial

/-- **Two morphisms from the standard simplicial MF-set into a saturated MF-set are joined by
cylinders.** If `Y` is saturated, for `f g : simplicial ⟶ Y` there is a morphism `h` to `Y` from
the cylinder MF-set of the standard triangulation of the standard simplices, with
`triangulationCylinderι₀ _ ≫ h = f` and `triangulationCylinderι₁ _ ≫ h = g`. It gives, in each
dimension `n`, an index of `Y` with an isomorphism from the cylinder on the standard `n`-simplex
to its cell, compatible with the face identifications. These are the cylinders of Pardon's proof
of his Lemma 8.7.7 [Pardon2016, §8.7], here for the saturation
`SymplecticGeometry.MFSet.IsSaturated` of this library, which is not Pardon's. -/
theorem IsSaturated.exists_triangulationCylinder_simplicialTriangulation_hom (hY : Y.IsSaturated)
    (f g : simplicial.{u} ⟶ Y) :
    ∃ h : triangulationCylinder (simplicialTriangulation.simplicialAssignment
        isOrdered_simplicialTriangulation) ⟶ Y,
      triangulationCylinderι₀ _ ≫ h = f ∧ triangulationCylinderι₁ _ ≫ h = g :=
  hY.exists_triangulationCylinder_hom _ hasCollaredCells_simplicial hasCollaredCells_simplicial f g

end MFSet

end SymplecticGeometry

end
