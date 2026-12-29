/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.ChainModel.Cylinder.Orientation.Basic
public import SymplecticGeometry.AlgebraicTopology.ChainModel.MFSet.Chains.Triangulation.Basic
public import SymplecticGeometry.AlgebraicTopology.ChainModel.MFSet.Chains.Triangulation.Family
public import SymplecticGeometry.AlgebraicTopology.ChainModel.MFSet.TriangulationCylinder
import SymplecticGeometry.AlgebraicTopology.ChainModel.Cylinder.FaceInterval.Orientation
import SymplecticGeometry.AlgebraicTopology.ChainModel.Cylinder.IncidenceAtOne
import SymplecticGeometry.AlgebraicTopology.ChainModel.Cylinder.IncidenceAtZero
import SymplecticGeometry.AlgebraicTopology.ChainModel.Cylinder.Iso.Orientation

/-!
# The face coefficients of the cylinder cells of the cylinder MF-set

Let `τ` be a triangulation of an MF-set `Y` and `a : τ.SimplexAssignment S` an assignment of its
simplices to an MF-set `S`. The cell of the index `cyl i` of the cylinder MF-set
`SymplecticGeometry.MFSet.triangulationCylinder a` is the cylinder on the triangulated cell
`τ.cell i`. This file computes the coefficients of its faces of codimension one, on the
orientation `w × [0, 1]` (`PLCell.orientationCylinderInterval ⊤`) for `w` an orientation of
`τ.cell i`, at the three kinds of strata of codimension one of a cylinder
(`PLCell.finsum_codimOne_cylinder`).

* At the end `⊤ × {0}`, with `w` the transport of an orientation `z` of `Y.cell i` along
  `τ.cellIso i`, the coefficient is `(-1) ^ (d + 1)` times `z` carried to the face of the copy
  `zero i` of `Y.cell i`, for `d` the dimension of `Y.cell i`: the incidence
  `PLCell.orientationEquiv_cylinderFaceAtZeroIso_incidence_atZero`, read through `τ.cellIso`
  (`SymplecticGeometry.MFSet.Triangulation.faceCoeff_cyl_atZero_top`).
* At `s × Δ¹`, for `s` of codimension one, it is the orientation `w' × [0, 1]` of the cylinder of
  the face, for `w'` the transport of the face coefficient of `Y` at `s` applied to `z`, with no
  sign: the incidence of the cylinder along the interval is that of the cell
  (`PLCell.orientationEquiv_cylinderFaceIntervalIso_incidence_cylinder`), carried along the
  cylinder of `τ.faceIso` (`PLCell.Iso.orientationEquiv_cylinder_orientationCylinderInterval`)
  (`SymplecticGeometry.MFSet.Triangulation.faceCoeff_cyl_interval`).
* At a stratum `σ × {1}`, it is `(-1) ^ d` times the coefficient of `σ` in `w`, for `d` the
  dimension of `τ.cell i`, times the standard orientation of the standard simplex on the vertices
  of `σ` carried along `a.iso i σ`, by the incidence
  `PLCell.orientationEquiv_cylinderFaceAtOneIso_incidence_atOne`
  (`SymplecticGeometry.MFSet.Triangulation.faceCoeff_cyl_atOne`).

The faces of the cylinder generators of a family over the cylinder MF-set
(`SymplecticGeometry.MFSet.Family.CylinderData.cylinderGenerator`) are computed from these, and
through them the cylinder homotopy
`SymplecticGeometry.MFSet.Family.CylinderData.chainsCylinderHomotopy`.

## Main results

* `SymplecticGeometry.MFSet.Triangulation.dim_top_cylinder_cell`: the dimension of the cylinder on
  the triangulated cell of a generator.
* `SymplecticGeometry.MFSet.Triangulation.faceCoeff_cyl_atZero_top`,
  `SymplecticGeometry.MFSet.Triangulation.faceCoeff_cyl_interval`,
  `SymplecticGeometry.MFSet.Triangulation.faceCoeff_cyl_atOne`: the coefficients of the faces of
  a cylinder cell at the end `0`, along the interval and at the end `1`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016], §8.7, proof of
  Lemma 8.7.7 (numbered as in arXiv:1309.2370v6)
-/

public section

noncomputable section

open CategoryTheory TauCeti

namespace SymplecticGeometry

universe u v

namespace MFSet

namespace Triangulation

open PLCell.CylinderIdx
open TriangulationCylinderIdx (cyl zero)

variable {Y : MFSet.{u}} {τ : Y.Triangulation} {S : MFSet.{u}} (a : τ.SimplexAssignment S)

/-- The cylinder on the triangulated cell of a generator of degree `n` has a greatest stratum of
dimension `n + 1`. -/
theorem dim_top_cylinder_cell {F : Family.{u, v} Y} {n : ℕ} (g : F.Generator n) :
    ((triangulationCylinder a).cell (cyl g.idx)).dim ⊤ = n + 1 :=
  (PLCell.cylinder_dim_interval (X := τ.cell g.idx) ⊤).trans
    (congrArg (· + 1) (g.dim_top_triangulation τ))

/-- The coefficient of the face of the cylinder `cyl i` at the end `0`, on the orientation
`w × [0, 1]` given by `PLCell.orientationCylinderInterval ⊤`, for `w` the transport of an
orientation `z` of `Y.cell i` along `τ.cellIso i`, is `(-1) ^ (d + 1)` times the transport of `z`
to the face of the copy `zero i` of `Y.cell i` at its greatest stratum, where `d` is the dimension
of `Y.cell i`. -/
theorem faceCoeff_cyl_atZero_top (i : Y.ι)
    (hs : ((triangulationCylinder a).cell (cyl i)).dim ⊤ =
      ((triangulationCylinder a).cell (cyl i)).dim (atZero ⊤ : (τ.cell i).CylinderIdx) + 1)
    (z : (Y.cell i).orientation ⊤) :
    (triangulationCylinder a).faceCoeff (cyl i) (atZero ⊤) hs
        ((τ.cell i).orientationCylinderInterval ⊤
          ((τ.cellIso i).orientationEquiv (PLCell.Iso.idxIso _).map_top z)) =
      (-1 : ℤ) ^ ((Y.cell i).dim ⊤ + 1) •
        (triangulationCylinder a).faceOrientationEquiv (zero i) ⊤ z := by
  have hsl : (atZero ⊤ : (τ.cell i).CylinderIdx) < interval ⊤ :=
    atZero_lt_interval_iff.mpr le_rfl
  refine (faceCoeff_apply (Y := triangulationCylinder a) (cyl i) _ hs hsl _).trans ?_
  refine (LinearEquiv.congr_fun (PLCell.Iso.orientationEquiv_congr
    (triangulationCylinder_faceIso_cyl_atZero a i ⊤) _
        (PLCell.Iso.idxIso _).map_top) _).trans ?_
  refine (LinearEquiv.congr_fun (PLCell.Iso.orientationEquiv_comp _ _ (OrderIso.map_top _)
    (PLCell.Iso.idxIso _).map_top _) _).trans ?_
  refine (congrArg _ (PLCell.orientationEquiv_cylinderFaceAtZeroIso_incidence_atZero _ _ _)).trans
    ?_
  refine (LinearEquiv.map_smul _ _ _).trans ?_
  refine congrArg₂ (· • ·) (congrArg (fun d => (-1 : ℤ) ^ (d + 1))
    (PLCell.PLTriangulation.toPLCell_dim _ ⊤)) ((τ.orientationEquiv_faceIso_comp_inv_cellIso i ⊤
      _).trans ?_)
  -- The cell of `zero i` and its face identification at `⊤` are `Y.cell i` and `Y.faceIso i ⊤`
  -- by definition (`triangulationCylinder_faceIso_zero` holds by `rfl`), and the two sides of the
  -- goal are not type-correct otherwise; so the transport is matched up to unfolding.
  refine Eq.trans ?_ (faceOrientationEquiv_apply (Y := triangulationCylinder a) (zero i) ⊤ z).symm
  refine congrArg _ (congrArg _ ?_)
  rw [PLCell.Iso.orientationEquiv_inv _ (PLCell.Iso.idxIso _).map_top, LinearEquiv.symm_apply_apply]

/-- The coefficient of the face of the cylinder `cyl i` at `s × Δ¹`, for a stratum `s` of
codimension one of `Y.cell i`, on the orientation `w × [0, 1]` given by
`PLCell.orientationCylinderInterval ⊤`, for `w` the transport of an orientation `z` of `Y.cell i`
along `τ.cellIso i`, is `w' × [0, 1]`, for `w'` the transport along `τ.cellIso` of the coefficient
of the face of `Y.cell i` at `s` applied to `z`. There is no sign. -/
theorem faceCoeff_cyl_interval (i : Y.ι) (s : (Y.cell i).Idx)
    (hs : (Y.cell i).dim ⊤ = (Y.cell i).dim s + 1) (z : (Y.cell i).orientation ⊤) :
    (triangulationCylinder a).faceCoeff (cyl i) (interval s)
        (PLCell.cylinder_dim_interval_eq_add_one (X := τ.cell i) hs)
        ((τ.cell i).orientationCylinderInterval ⊤
          ((τ.cellIso i).orientationEquiv (PLCell.Iso.idxIso _).map_top z)) =
      (τ.cell (Y.faceIdx i s)).orientationCylinderInterval ⊤
        ((τ.cellIso (Y.faceIdx i s)).orientationEquiv (PLCell.Iso.idxIso _).map_top
          (Y.faceCoeff i s hs z)) := by
  have hslt : s < ⊤ := lt_top_iff_ne_top.mpr (by rintro rfl; omega)
  have hsl : (interval s : (τ.cell i).CylinderIdx) < interval ⊤ :=
    interval_lt_interval_iff.mpr hslt
  have hS : (PLCell.Iso.cylinder (τ.faceIso i s) (τ.vertexEquiv i s)
      (τ.realizes_faceIso i s)).idxIso (interval ⊤) =
      (interval ⊤ : (τ.cell (Y.faceIdx i s)).CylinderIdx) :=
    (PLCell.Iso.cylinder_idxIso_interval _ _ _ ⊤).trans (congrArg interval (OrderIso.map_top _))
  have hR : PLCell.Iso.idxIso (PLCell.cylinderFaceIntervalIso (τ.cell i) s ≫
      PLCell.Iso.cylinder (τ.faceIso i s) (τ.vertexEquiv i s) (τ.realizes_faceIso i s)) ⊤ =
      (interval ⊤ : (τ.cell (Y.faceIdx i s)).CylinderIdx) := by
    rw [PLCell.comp_idxIso, OrderIso.trans_apply, PLCell.cylinderFaceIntervalIso_idxIso_top, hS]
  refine (faceCoeff_apply (Y := triangulationCylinder a) (cyl i) _ _ hsl _).trans ?_
  refine (LinearEquiv.congr_fun (PLCell.Iso.orientationEquiv_congr
    (triangulationCylinder_faceIso_cyl_interval a i s) _ hR) _).trans ?_
  -- The strata of the cell of `cyl i` are those of the cylinder on `τ.cell i` only by unfolding,
  -- so the goal is not type-correct at the transparency of `rw`; hence `erw`.
  erw [PLCell.Iso.orientationEquiv_comp _ _ PLCell.cylinderFaceIntervalIso_idxIso_top hS,
    LinearEquiv.trans_apply, PLCell.orientationEquiv_cylinderFaceIntervalIso_incidence_cylinder,
    PLCell.Iso.orientationEquiv_cylinder_orientationCylinderInterval _ _ _ (OrderIso.map_top _),
    τ.orientationEquiv_faceIso_incidence i s hs hslt]

/-- The coefficient of the face of the cylinder `cyl i` at the stratum `σ × {1}`, on the
orientation `w × [0, 1]` given by `PLCell.orientationCylinderInterval ⊤`, is `(-1) ^ d` times the
coefficient of `σ` in `w`, read as a chain of the triangulating complex, times the standard
orientation of the standard simplex on the vertices of `σ` carried along `a.iso i σ` to the cell of
`a.idx i σ`, where `d` is the dimension of `τ.cell i`. -/
theorem faceCoeff_cyl_atOne (i : Y.ι) (σ : TauCeti.SetLike.Face (τ.cell i).triangulation.K)
    (hs : ((triangulationCylinder a).cell (cyl i)).dim ⊤ =
      ((triangulationCylinder a).cell (cyl i)).dim (atOne σ : (τ.cell i).CylinderIdx) + 1)
    (w : (τ.cell i).orientation ⊤) :
    (triangulationCylinder a).faceCoeff (cyl i) (atOne σ) hs
        ((τ.cell i).orientationCylinderInterval ⊤ w) =
      ((-1 : ℤ) ^ (τ.cell i).dim ⊤ *
          OrderedSimplicialChain.toFinsetFinsupp ℤ ((τ.cell i).dim ⊤) w.val σ.val) •
        (a.iso i σ).orientationEquiv (OrderIso.map_top _) (PLCell.stdSimplexOrientation ⊤) := by
  have hsl : (atOne σ : (τ.cell i).CylinderIdx) < interval ⊤ :=
    atOne_lt_interval_iff.mpr (by rw [PLCell.subcomplex_top]; exact σ.prop)
  refine (faceCoeff_apply (Y := triangulationCylinder a) _ _ hs hsl _).trans ?_
  refine (LinearEquiv.congr_fun (PLCell.Iso.orientationEquiv_congr
    (triangulationCylinder_faceIso_cyl_atOne a i σ) _ (PLCell.Iso.idxIso _).map_top) _).trans ?_
  refine (LinearEquiv.congr_fun (PLCell.Iso.orientationEquiv_comp _ _ (PLCell.Iso.idxIso _).map_top
    (OrderIso.map_top _) _) _).trans ?_
  rw [LinearEquiv.trans_apply]
  -- The incidence and the transport of orientations to the face are those of the cylinder on
  -- `τ.cell i`, the cell of `cyl i` by definition; they are restated on the cylinder before the
  -- incidence at `σ × {1}` is rewritten, since checking the rewritten goal against the cell of
  -- the cylinder MF-set directly does not terminate within the default limits.
  have h1 : ((triangulationCylinder a).cell (cyl i)).incidence hsl hs
      ((τ.cell i).orientationCylinderInterval ⊤ w) =
      (τ.cell i).cylinder.incidence hsl hs ((τ.cell i).orientationCylinderInterval ⊤ w) :=
    rfl
  have h2 : ∀ x, (((triangulationCylinder a).cell (cyl i)).faceOrientationEquiv (atOne σ) ⊤).symm
      x = ((τ.cell i).cylinder.faceOrientationEquiv (atOne σ) ⊤).symm x :=
    fun _ => rfl
  erw [h1, h2]
  rw [PLCell.orientationEquiv_cylinderFaceAtOneIso_incidence_atOne (X := τ.cell i) hsl hs w]
  exact LinearEquiv.map_smul _ _ _

end Triangulation

end MFSet

end SymplecticGeometry

end
