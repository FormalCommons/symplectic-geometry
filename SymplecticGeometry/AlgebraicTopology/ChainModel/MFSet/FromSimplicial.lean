/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.ChainModel.MFSet.Collared
public import SymplecticGeometry.AlgebraicTopology.ChainModel.MFSet.Saturated
public import SymplecticGeometry.AlgebraicTopology.ChainModel.MFSet.SimplicialCylinder
import SymplecticGeometry.AlgebraicTopology.ChainModel.Cell.Simplex.Collar
import SymplecticGeometry.AlgebraicTopology.ChainModel.Cylinder.Collar
import SymplecticGeometry.AlgebraicTopology.ChainModel.MFSet.Extension
import SymplecticGeometry.AlgebraicTopology.ChainModel.MFSet.Sigma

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

Two such morphisms `f g : simplicial ⟶ Y` are joined by a morphism
`h : SymplecticGeometry.MFSet.simplicialCylinder ⟶ Y` that is `f` at the end `0` and `g` at the
end `1` (`SymplecticGeometry.MFSet.IsSaturated.exists_simplicialCylinder_hom`): in each dimension
`n`, an index of `Y` whose cell is identified with the cylinder on the standard `n`-simplex, with
faces given by `f`, `g` and the cylinders of lower dimension. These are the cylinders of Pardon's
proof of his Lemma 8.7.7. Pardon builds them by induction on `n`; here they come from
`SymplecticGeometry.MFSet.IsSaturated.exists_comp_eq_of_injective`, which does that induction for
every extension along a morphism injective on indices. It is applied to the morphism from the
coproduct of two copies of `simplicial` that is `simplicialCylinderι₀` on the first and
`simplicialCylinderι₁` on the second (`SymplecticGeometry.MFSet.sigmaDesc`). The cells of
`simplicialCylinder` are collared (`SymplecticGeometry.MFSet.hasCollaredCells_simplicialCylinder`),
by `SymplecticGeometry.PLCell.isCollared_simplex` and
`SymplecticGeometry.PLCell.isCollared_cylinder_simplex`.

## Main results

* `SymplecticGeometry.MFSet.IsSaturated.nonempty_simplicial_hom`: a saturated MF-set receives a
  morphism from the standard simplicial MF-set.
* `SymplecticGeometry.MFSet.hasCollaredCells_simplicialCylinder`: the cells of the MF-set of
  standard simplices and their cylinders are collared.
* `SymplecticGeometry.MFSet.IsSaturated.exists_simplicialCylinder_hom`: two morphisms from the
  standard simplicial MF-set into a saturated MF-set are the two ends of a morphism from
  `simplicialCylinder`.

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

/-- The MF-set `simplicialCylinder` has collared cells: its cells are the standard simplices and
their cylinders. -/
theorem hasCollaredCells_simplicialCylinder : simplicialCylinder.{u}.HasCollaredCells :=
  hasCollaredCells_iff.mpr fun
  | .zero n => by rw [simplicialCylinder_cell_zero]; exact PLCell.isCollared_simplex n
  | .one n => by rw [simplicialCylinder_cell_one]; exact PLCell.isCollared_simplex n
  | .cyl n => by rw [simplicialCylinder_cell_cyl]; exact PLCell.isCollared_cylinder_simplex n

/-- The morphism from two copies of the standard simplicial MF-set to `simplicialCylinder`,
`simplicialCylinderι₀` on the copy `false` and `simplicialCylinderι₁` on the copy `true`. -/
private abbrev simplicialCylinderEnds :
    sigma (fun _ : ULift.{u} Bool => simplicial.{u}) ⟶ simplicialCylinder.{u} :=
  sigmaDesc fun b => bif b.down then simplicialCylinderι₁ else simplicialCylinderι₀

/-- The two ends of `simplicialCylinder` together are injective on indices. -/
private theorem simplicialCylinderEnds_map_injective :
    Function.Injective simplicialCylinderEnds.{u}.map := by
  rintro ⟨⟨a⟩, m⟩ ⟨⟨b⟩, n⟩ h
  cases a <;> cases b
  · cases simplicialCylinderι₀_map_injective h; rfl
  · exact absurd h (simplicialCylinderι₀_map_ne_simplicialCylinderι₁_map m n)
  · exact absurd h.symm (simplicialCylinderι₀_map_ne_simplicialCylinderι₁_map n m)
  · cases simplicialCylinderι₁_map_injective h; rfl

/-- **Two morphisms from the standard simplicial MF-set into a saturated MF-set are joined by
cylinders.** If `Y` is saturated, for `f g : simplicial ⟶ Y` there is
`h : simplicialCylinder ⟶ Y` with `simplicialCylinderι₀ ≫ h = f` and
`simplicialCylinderι₁ ≫ h = g`. It gives, in each dimension `n`, an index of `Y` with an
isomorphism from the cylinder on the standard `n`-simplex to its cell, compatible with the face
identifications. These are the cylinders of Pardon's proof of his Lemma 8.7.7 [Pardon2016, §8.7],
here for the saturation `SymplecticGeometry.MFSet.IsSaturated` of this library, which is not
Pardon's, and obtained from `SymplecticGeometry.MFSet.IsSaturated.exists_comp_eq_of_injective`
rather than by Pardon's induction on `n`. -/
theorem IsSaturated.exists_simplicialCylinder_hom (hY : Y.IsSaturated)
    (f g : simplicial.{u} ⟶ Y) :
    ∃ h : simplicialCylinder.{u} ⟶ Y,
      simplicialCylinderι₀ ≫ h = f ∧ simplicialCylinderι₁ ≫ h = g := by
  obtain ⟨h, hh⟩ := hY.exists_comp_eq_of_injective hasCollaredCells_simplicialCylinder _
    simplicialCylinderEnds_map_injective
    (sigmaDesc fun b : ULift.{u} Bool => bif b.down then g else f)
  have hend (b : ULift.{u} Bool) := sigmaι _ b ≫= hh
  simp only [sigmaι_sigmaDesc_assoc, sigmaι_sigmaDesc] at hend
  exact ⟨h, hend ⟨false⟩, hend ⟨true⟩⟩

end MFSet

end SymplecticGeometry

end
