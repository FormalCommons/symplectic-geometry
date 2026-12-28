/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.PL.Triangulation.Basic
public import TauCeti.Geometry.Convex.ConvexSpace.Topology

/-!
# Piecewise-linear homeomorphisms of triangulated standard simplices

An equivalence `e : ι ≃ κ` of nonempty finite linearly ordered types gives a piecewise-linear
homeomorphism `SymplecticGeometry.OrderedTriangulation.PLHomeomorph.stdSimplexCongr e` between the
triangulated standard simplices `OrderedTriangulation.stdSimplex ι` and
`OrderedTriangulation.stdSimplex κ`. On points it pushes the weights forward along `e` (Tau Ceti's
`Equiv.stdSimplexHomeomorph`); in barycentric coordinates this is the map of vertices `e`, so it
is piecewise linear by `OrderedTriangulation.Realizes.isPLMap`. The equivalence need not keep
the orders, and `ι` and `κ` may lie in different universes.

## Main definitions

* `SymplecticGeometry.OrderedTriangulation.PLHomeomorph.stdSimplexCongr e`: the
  piecewise-linear homeomorphism of triangulated standard simplices along `e`.

## Main results

* `SymplecticGeometry.OrderedTriangulation.stdSimplex_coord_apply`: the barycentric coordinates
  of a point of the standard simplex are its weights.
* `SymplecticGeometry.OrderedTriangulation.realizes_stdSimplex_map`: a map of vertices `g`
  realizes the map that pushes the weights forward along `g`.
* `SymplecticGeometry.OrderedTriangulation.PLHomeomorph.realizes_stdSimplexCongr`: the
  equivalence of vertices `e` realizes `stdSimplexCongr e`.
* `SymplecticGeometry.OrderedTriangulation.PLHomeomorph.coe_stdSimplexCongr`: it pushes the
  weights forward along `e`.
* `SymplecticGeometry.OrderedTriangulation.PLHomeomorph.stdSimplexCongr_eq_ofVertexEquiv`: it is
  the piecewise-linear homeomorphism `OrderedTriangulation.PLHomeomorph.ofVertexEquiv` of the
  equivalence of vertices `e`.

## References

* [C. P. Rourke, B. J. Sanderson,
  *Introduction to Piecewise-Linear Topology*][RourkeSanderson1972], Chapter 2
-/

public section

noncomputable section

namespace SymplecticGeometry

variable {ι : Type*} {κ : Type*} [LinearOrder ι] [Fintype ι] [Nonempty ι] [LinearOrder κ]
  [Fintype κ] [Nonempty κ]

/-- The barycentric coordinates of a point of the standard simplex, for the triangulation
`stdSimplex ι`, are its weights. -/
theorem OrderedTriangulation.stdSimplex_coord_apply (x : Convexity.StdSimplex ℝ ι) :
    (stdSimplex ι).coord x = ⇑x.weights := by
  rw [coord_apply]
  exact congrArg DFunLike.coe (coe_stdSimplex_e_symm_apply x)

/-- A map `g : ι → κ` of vertices realizes the map of triangulated standard simplices that pushes
the weights of a point forward along `g`. -/
theorem OrderedTriangulation.realizes_stdSimplex_map (g : ι → κ) :
    (stdSimplex ι).Realizes (stdSimplex κ) g (Convexity.StdSimplex.map (R := ℝ) g) :=
  realizes_iff.mpr fun x => by
    rw [coe_stdSimplex_e_symm_apply, coe_stdSimplex_e_symm_apply,
      Convexity.StdSimplex.weights_map]

namespace OrderedTriangulation.PLHomeomorph

/-- The **piecewise-linear homeomorphism of standard simplices along an equivalence**
`e : ι ≃ κ` of vertex types, which may lie in different universes: a point goes to the point
with its weights pushed forward along `e` (Tau Ceti's `Equiv.stdSimplexHomeomorph`). -/
def stdSimplexCongr (e : ι ≃ κ) :
    PLHomeomorph (OrderedTriangulation.stdSimplex ι) (OrderedTriangulation.stdSimplex κ) where
  toHomeomorph := e.stdSimplexHomeomorph
  -- In barycentric coordinates, the map pushes the weights forward along `e`.
  isPLMap := by
    rw [Equiv.coe_stdSimplexHomeomorph]
    exact (OrderedTriangulation.realizes_stdSimplex_map e).isPLMap

/-- The piecewise-linear homeomorphism `stdSimplexCongr e` pushes the weights of a point forward
along `e`. -/
@[simp]
theorem coe_stdSimplexCongr (e : ι ≃ κ) :
    ⇑(stdSimplexCongr e) = Convexity.StdSimplex.map (R := ℝ) e := by
  rw [stdSimplexCongr, coe_mk, Equiv.coe_stdSimplexHomeomorph]

/-- The equivalence `e` of vertices realizes the piecewise-linear homeomorphism
`stdSimplexCongr e`. -/
theorem realizes_stdSimplexCongr (e : ι ≃ κ) :
    (OrderedTriangulation.stdSimplex ι).Realizes (OrderedTriangulation.stdSimplex κ) e
      (stdSimplexCongr e) := by
  rw [coe_stdSimplexCongr]
  exact OrderedTriangulation.realizes_stdSimplex_map e

/-- The piecewise-linear homeomorphism `stdSimplexCongr e` is the one that the equivalence `e` of
vertices gives, since `e` carries the full complex on `ι` onto the full complex on `κ`
(`OrderedTriangulation.stdSimplex_K_map_equiv`). -/
theorem stdSimplexCongr_eq_ofVertexEquiv (e : ι ≃ κ) :
    stdSimplexCongr e = ofVertexEquiv e (OrderedTriangulation.stdSimplex_K_map_equiv e) :=
  DFunLike.coe_injective <| (realizes_stdSimplexCongr e).eq (realizes_ofVertexEquiv _ _)

end OrderedTriangulation.PLHomeomorph

end SymplecticGeometry
