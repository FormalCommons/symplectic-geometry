/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.ChainModel.Cylinder.SimplexFace
public import SymplecticGeometry.AlgebraicTopology.ChainModel.MFSet.Collared
public import SymplecticGeometry.AlgebraicTopology.ChainModel.MFSet.TriangulationCylinder
import SymplecticGeometry.AlgebraicTopology.ChainModel.Cell.Simplex.Collar
import SymplecticGeometry.AlgebraicTopology.ChainModel.Cylinder.Collar
import SymplecticGeometry.AlgebraicTopology.SimplicialComplex.Basic

/-!
# The cylinder MF-set of the standard triangulation of the standard simplices

The standard triangulation `SymplecticGeometry.MFSet.simplicialTriangulation` of the standard
simplicial MF-set `SymplecticGeometry.MFSet.simplicial` is ordered
(`SymplecticGeometry.MFSet.isOrdered_simplicialTriangulation`), so it has a cylinder MF-set
`triangulationCylinder simplicialTriangulation isOrdered_simplicialTriangulation`
(`SymplecticGeometry.MFSet.triangulationCylinder`). In each dimension `n` it has a standard
`n`-simplex at each end and the cylinder `(PLCell.simplex n).cylinder` between them. This file
reads the face identifications of the cylinders in this case through the standard simplices:
they are `PLCell.cylinderFaceAtZeroSimplexIso V` at `V × {0}`,
`PLCell.cylinderFaceAtOneSimplexIso σ` at `σ × {1}` and `PLCell.cylinderFaceIntervalSimplexIso V`
at `V × Δ¹`. These are the forms in which the chains of this MF-set use them. Such cylinders
between the simplices at the two ends appear in Pardon's proof of [Pardon2016, Lemma 8.7.7].

## Main results

* `SymplecticGeometry.MFSet.triangulationCylinder_simplicialTriangulation_cell_cyl`: the cell of
  the cylinder of `n` is the cylinder on the standard `n`-simplex.
* `SymplecticGeometry.MFSet.triangulationCylinder_simplicialTriangulation_faceIso_cyl_atZero`,
  `SymplecticGeometry.MFSet.triangulationCylinder_simplicialTriangulation_faceIso_cyl_atOne`,
  `SymplecticGeometry.MFSet.triangulationCylinder_simplicialTriangulation_faceIso_cyl_interval`:
  its face identifications, read through the standard simplices.
* `SymplecticGeometry.MFSet.hasCollaredCells_triangulationCylinder_simplicialTriangulation`: its
  cells are collared.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016], §8.7, proof of
  Lemma 8.7.7 (numbered as in arXiv:1309.2370v6)
-/

public section

noncomputable section

open CategoryTheory TauCeti.SetLike

namespace SymplecticGeometry

namespace MFSet

universe u

open PLCell PLCell.CylinderIdx TriangulationCylinderIdx

/-- In the cylinder MF-set of the standard triangulation of the standard simplices, the cell of
the cylinder of `n` is the cylinder on the standard `n`-simplex. -/
theorem triangulationCylinder_simplicialTriangulation_cell_cyl (n : simplicial.{u}.ι) :
    (triangulationCylinder simplicialTriangulation isOrdered_simplicialTriangulation).cell
        (cyl n) = (simplex.{u} n.down).cylinder :=
  (rfl)

/-- In the cylinder MF-set of the standard triangulation of the standard simplices, the face of
the cylinder on the standard `n`-simplex at `V × {0}` is identified with the standard simplex of
dimension `V.card - 1` at the end `0` by `PLCell.cylinderFaceAtZeroSimplexIso V`. -/
theorem triangulationCylinder_simplicialTriangulation_faceIso_cyl_atZero (n : simplicial.{u}.ι)
    (V : (simplex.{u} n.down).Idx) :
    (triangulationCylinder simplicialTriangulation isOrdered_simplicialTriangulation).faceIso
        (cyl n) (atZero V : (simplex.{u} n.down).CylinderIdx) =
      cylinderFaceAtZeroSimplexIso V := by
  refine (triangulationCylinder_faceIso_cyl_atZero simplicialTriangulation
    isOrdered_simplicialTriangulation n V).trans ?_
  rw [cylinderFaceAtZeroSimplexIso_def]
  refine congrArg (_ ≫ ·) ?_
  rw [IsIso.inv_eq_of_hom_inv_id (f := simplicialTriangulation.cellIso _) (g := 𝟙 _)
    ((congrArg (· ≫ _) (simplicialTriangulation_cellIso _)).trans (Category.comp_id _))]
  exact (Category.comp_id _).trans (simplicialTriangulation_faceIso n V)

/-- In the cylinder MF-set of the standard triangulation of the standard simplices, the face of
the cylinder on the standard `n`-simplex at `σ × {1}` is identified with the standard simplex of
dimension `σ.card - 1` at the end `1` by `PLCell.cylinderFaceAtOneSimplexIso σ`. -/
theorem triangulationCylinder_simplicialTriangulation_faceIso_cyl_atOne (n : simplicial.{u}.ι)
    (σ : Face (simplex.{u} n.down).triangulation.K) :
    (triangulationCylinder simplicialTriangulation isOrdered_simplicialTriangulation).faceIso
        (cyl n) (atOne σ : (simplex.{u} n.down).CylinderIdx) =
      cylinderFaceAtOneSimplexIso σ := by
  refine (triangulationCylinder_faceIso_cyl_atOne simplicialTriangulation
    isOrdered_simplicialTriangulation n σ).trans ?_
  rw [cylinderFaceAtOneSimplexIso_def]
  refine congrArg (cylinderFaceAtOneIso σ ≫ ·) ((@stdSimplexIsoSimplex_def _ _ _ _
    (AbstractSimplicialComplex.instNonemptyCoeSortFace _ σ) _).trans ?_)
  -- Two order isomorphisms from `ULift (Fin _)` onto the vertices of `σ` agree.
  congr 2
  exact Subsingleton.elim _ _

/-- In the cylinder MF-set of the standard triangulation of the standard simplices, the face of
the cylinder on the standard `n`-simplex at `V × Δ¹` is identified with the cylinder on the
standard simplex of dimension `V.card - 1` by `PLCell.cylinderFaceIntervalSimplexIso V`. -/
theorem triangulationCylinder_simplicialTriangulation_faceIso_cyl_interval (n : simplicial.{u}.ι)
    (V : (simplex.{u} n.down).Idx) :
    (triangulationCylinder simplicialTriangulation isOrdered_simplicialTriangulation).faceIso
        (cyl n) (interval V : (simplex.{u} n.down).CylinderIdx) =
      cylinderFaceIntervalSimplexIso V := by
  refine (triangulationCylinder_faceIso_cyl_interval simplicialTriangulation
    isOrdered_simplicialTriangulation n V).trans ?_
  rw [cylinderFaceIntervalSimplexIso_def,
    cylinderSimplexFaceIso_def]
  exact congrArg (cylinderFaceIntervalIso (simplex.{u} n.down) V ≫ ·)
    (Iso.cylinder_congr (simplicialTriangulation_faceIso n V) _ _ _ _)

/-- The cylinder MF-set of the standard triangulation of the standard simplices has collared
cells: its cells are the standard simplices and their cylinders. -/
theorem hasCollaredCells_triangulationCylinder_simplicialTriangulation :
    (triangulationCylinder simplicialTriangulation.{u}
      isOrdered_simplicialTriangulation).HasCollaredCells :=
  hasCollaredCells_iff.mpr fun
  | .zero n => PLCell.isCollared_simplex n.down
  | .cyl n => PLCell.isCollared_cylinder_simplex n.down
  | .one n => PLCell.isCollared_simplex n

end MFSet

end SymplecticGeometry

end
