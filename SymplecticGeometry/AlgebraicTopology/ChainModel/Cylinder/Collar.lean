/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.ChainModel.Cell.Collar
public import SymplecticGeometry.AlgebraicTopology.ChainModel.Cell.Prod.Basic
public import SymplecticGeometry.AlgebraicTopology.ChainModel.Cell.StdSimplex
public import SymplecticGeometry.AlgebraicTopology.ChainModel.Cylinder.Basic
import SymplecticGeometry.AlgebraicTopology.ChainModel.Cell.Prod.Collar
import SymplecticGeometry.AlgebraicTopology.ChainModel.Cell.Simplex.Collar
import SymplecticGeometry.AlgebraicTopology.ChainModel.Cylinder.FaceAtOne.Basic
import SymplecticGeometry.AlgebraicTopology.ChainModel.Cylinder.FaceAtZero
import SymplecticGeometry.AlgebraicTopology.ChainModel.Cylinder.FaceInterval.Basic
import SymplecticGeometry.Topology.PL.Triangulation.StdSimplex

/-!
# The cylinder of a collared cell is collared

The cylinder `X.cylinder` and the product cell `X.prod (simplex 1)` have the same space `X × Δ¹`
and the same triangulation, up to the vertex types `Fin 2` and `ULift (Fin 2)` of `Δ¹`
(`SymplecticGeometry.PLCell.prodSimplexOnePLHomeomorphCylinder`, a piecewise-linear
homeomorphism). They differ in their strata, since the cylinder refines the end `X × {1}` by the
simplices of the triangulation of `X`, but this refinement does not change the boundary as a set:
a point `(x, t)` lies in the boundary of either cell exactly when `x` lies in `∂X` or `t` is a
vertex of `Δ¹`
(`SymplecticGeometry.PLCell.prodSimplexOnePLHomeomorphCylinder_mem_boundary_iff`). A collar of
the boundary only sees the boundary, so it passes from one cell to the other
(`SymplecticGeometry.PLCell.BoundaryCollar.mapPLHomeomorph`), and the collar of the boundary of
`X.prod (simplex 1)` built by rounding the corner (`SymplecticGeometry.PLCell.IsCollared.prod`,
`SymplecticGeometry.PLCell.isCollared_simplex`) gives one of the boundary of `X.cylinder` when
`X` is collared.

The faces of the cylinder are, up to isomorphism, the cylinders `(X.face s).cylinder`
(`SymplecticGeometry.PLCell.cylinderFaceIntervalIso`), the faces `X.face s` at the end `0`
(`SymplecticGeometry.PLCell.cylinderFaceAtZeroIso`), and standard simplices at the end `1`
(`SymplecticGeometry.PLCell.cylinderFaceAtOneIso`). The faces of a collared cell are collared,
and so are the standard simplices, so **the cylinder of a collared cell is collared**
(`SymplecticGeometry.PLCell.IsCollared.cylinder`). In particular the cylinders of the standard
simplices are collared (`SymplecticGeometry.PLCell.isCollared_cylinder_simplex`), as Pardon's
proof of Lemma 8.7.7 [Pardon2016, §8.7] needs of the cylinders that it fills.

## Main definitions

* `SymplecticGeometry.PLCell.prodSimplexOnePLHomeomorphCylinder`: the identity of `X × Δ¹`, as a
  piecewise-linear homeomorphism from `X.prod (simplex 1)` to `X.cylinder`.

## Main results

* `SymplecticGeometry.PLCell.prodSimplexOnePLHomeomorphCylinder_mem_boundary_iff`: it maps the
  boundary onto the boundary.
* `SymplecticGeometry.PLCell.IsCollared.nonempty_boundaryCollar_cylinder`: the boundary of the
  cylinder of a collared cell has a collar.
* `SymplecticGeometry.PLCell.IsCollared.cylinder`: the cylinder of a collared cell is collared.
* `SymplecticGeometry.PLCell.isCollared_cylinder_simplex`: the cylinders of the standard
  simplices are collared.

## References

* [C. P. Rourke, B. J. Sanderson,
  *Introduction to Piecewise-Linear Topology*][RourkeSanderson1972], Chapter 2
* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016], §8.7
-/

public section

noncomputable section

open CategoryTheory

namespace SymplecticGeometry

namespace PLCell

universe u

variable (X : PLCell.{u})

/-- The identity of `X × Δ¹` as a piecewise-linear homeomorphism from the product cell
`X.prod (simplex 1)` to the cylinder `X.cylinder`: on the second factor it reads the vertices
`ULift (Fin 2)` of `simplex 1` as the vertices `Fin 2` of the triangulation of the cylinder. -/
def prodSimplexOnePLHomeomorphCylinder :
    OrderedTriangulation.PLHomeomorph (X.prod (simplex.{u} 1)).triangulation
      X.cylinder.triangulation :=
  (OrderedTriangulation.PLHomeomorph.refl X.triangulation).prod
    (OrderedTriangulation.PLHomeomorph.stdSimplexCongr Equiv.ulift)

/-- The piecewise-linear homeomorphism from `X.prod (simplex 1)` to `X.cylinder` keeps the first
coordinate and pushes the weights of the second forward along `Equiv.ulift`. -/
@[simp]
theorem prodSimplexOnePLHomeomorphCylinder_apply (p : X.prod (simplex.{u} 1)) :
    X.prodSimplexOnePLHomeomorphCylinder p =
      (p.1, Convexity.StdSimplex.map (R := ℝ) Equiv.ulift p.2) := by
  rw [prodSimplexOnePLHomeomorphCylinder, OrderedTriangulation.PLHomeomorph.coe_prod]
  refine Prod.ext ?_ ?_
  · rw [Prod.map_fst, OrderedTriangulation.PLHomeomorph.coe_refl, id]
  · rw [Prod.map_snd, OrderedTriangulation.PLHomeomorph.coe_stdSimplexCongr]

/-- The inverse of the piecewise-linear homeomorphism from `X.prod (simplex 1)` to `X.cylinder`
keeps the first coordinate and pushes the weights of the second forward along `ULift.up`. -/
@[simp]
theorem prodSimplexOnePLHomeomorphCylinder_symm_apply (q : X.cylinder) :
    X.prodSimplexOnePLHomeomorphCylinder.symm q = (q.1, q.2.map (R := ℝ) ULift.up) := by
  refine X.prodSimplexOnePLHomeomorphCylinder.toHomeomorph.injective ?_
  rw [OrderedTriangulation.PLHomeomorph.coe_toHomeomorph,
    OrderedTriangulation.PLHomeomorph.apply_symm_apply, prodSimplexOnePLHomeomorphCylinder_apply,
    ← Convexity.StdSimplex.map_comp, Equiv.ulift_apply,
    Function.LeftInverse.comp_eq_id ULift.down_up, Convexity.StdSimplex.map_id, Prod.mk.eta]

/-- **The cylinder and the product with `simplex 1` have the same boundary**: the
piecewise-linear homeomorphism `prodSimplexOnePLHomeomorphCylinder` maps a point into the
boundary of `X.cylinder` exactly when the point lies in the boundary of `X.prod (simplex 1)`.
Both say that the first coordinate lies in `∂X` or the second is a vertex of `Δ¹`. -/
theorem prodSimplexOnePLHomeomorphCylinder_mem_boundary_iff (p : X.prod (simplex.{u} 1)) :
    X.prodSimplexOnePLHomeomorphCylinder p ∈ X.cylinder.boundary ↔
      p ∈ (X.prod (simplex.{u} 1)).boundary := by
  rw [prodSimplexOnePLHomeomorphCylinder_apply, mem_boundary_prod_iff, mem_boundary_iff,
    mem_boundary_iff, mem_boundary_iff]
  have h (i : Fin 2) : Finsupp.mapDomain Equiv.ulift p.2.weights i = p.2.weights (ULift.up i) :=
    Finsupp.mapDomain_equiv_apply _ i
  have h2 : (simplex.{u} 1).stratum p.2 = ⊤ ↔ ∀ i : Fin 2, p.2.weights (ULift.up i) ≠ 0 := by
    refine (stdSimplex_stratum_eq_iff (ι := ULift.{u} (Fin 2))).trans ?_
    rw [coe_top_stdSimplex, Finset.eq_univ_iff_forall, ULift.forall]
    simp only [Finsupp.mem_support_iff]
  simp only [cylinder_stratum, cylinder_top, Ne, cylinder_idx_eq_iff,
    cylinderStratum_eq_interval_iff, Convexity.StdSimplex.weights_map, h, h2, Fin.forall_fin_two]
  tauto

variable {X}

/-- **The boundary of the cylinder of a collared cell has a collar**: the collar of the boundary
of `X.prod (simplex 1)` (`SymplecticGeometry.PLCell.IsCollared.prod`), carried to the cylinder,
which has the same space, triangulation and boundary. -/
theorem IsCollared.nonempty_boundaryCollar_cylinder (h : X.IsCollared) :
    Nonempty X.cylinder.BoundaryCollar := by
  obtain ⟨c⟩ := (h.prod (isCollared_simplex 1)).nonempty_boundaryCollar
  exact ⟨c.mapPLHomeomorph _ X.prodSimplexOnePLHomeomorphCylinder_mem_boundary_iff⟩

/-- **The cylinder of a collared cell is collared.** Its faces are isomorphic to the cylinders of
the faces of `X` (strata `s × Δ¹`), to the faces of `X` (strata `s × {0}`), and to standard
simplices (strata `σ × {1}`), whose boundaries have collars. -/
theorem IsCollared.cylinder (h : X.IsCollared) : X.cylinder.IsCollared := by
  refine isCollared_iff.mpr fun c => ?_
  cases c with
  | interval s =>
    exact (Iso.nonempty_boundaryCollar_iff (cylinderFaceIntervalIso X s)).mpr
      (h.face s).nonempty_boundaryCollar_cylinder
  | atZero s =>
    exact (Iso.nonempty_boundaryCollar_iff (cylinderFaceAtZeroIso X s)).mpr
      (h.face s).nonempty_boundaryCollar
  | atOne σ =>
    exact (Iso.nonempty_boundaryCollar_iff (cylinderFaceAtOneIso σ)).mpr
      (isCollared_stdSimplex _).nonempty_boundaryCollar

/-- **The cylinders of the standard simplices are collared.** -/
theorem isCollared_cylinder_simplex (n : ℕ) : (simplex.{u} n).cylinder.IsCollared :=
  (isCollared_simplex n).cylinder

end PLCell

end SymplecticGeometry

end
