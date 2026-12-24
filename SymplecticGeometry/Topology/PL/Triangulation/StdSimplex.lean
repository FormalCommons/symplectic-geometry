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
is piecewise linear by `OrderedTriangulation.isPLMap_of_mapDomain`. The equivalence need not keep
the orders, and `ι` and `κ` may lie in different universes.

## Main definitions

* `SymplecticGeometry.OrderedTriangulation.PLHomeomorph.stdSimplexCongr e`: the
  piecewise-linear homeomorphism of triangulated standard simplices along `e`.

## Main results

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

namespace OrderedTriangulation.PLHomeomorph

variable {ι : Type*} {κ : Type*} [LinearOrder ι] [Fintype ι] [Nonempty ι] [LinearOrder κ]
  [Fintype κ] [Nonempty κ]

/-- The **piecewise-linear homeomorphism of standard simplices along an equivalence**
`e : ι ≃ κ` of vertex types, which may lie in different universes: a point goes to the point
with its weights pushed forward along `e` (Tau Ceti's `Equiv.stdSimplexHomeomorph`). -/
def stdSimplexCongr (e : ι ≃ κ) :
    PLHomeomorph (OrderedTriangulation.stdSimplex ι) (OrderedTriangulation.stdSimplex κ) where
  toHomeomorph := e.stdSimplexHomeomorph
  -- In barycentric coordinates, the map pushes the weights forward along `e`.
  isPLMap := isPLMap_of_mapDomain e fun y => by
    refine (OrderedTriangulation.coe_stdSimplex_e_symm_apply _).trans ?_
    rw [Equiv.coe_stdSimplexHomeomorph, Convexity.StdSimplex.weights_map]
    exact congrArg _ (OrderedTriangulation.weights_stdSimplex_e_apply y)

/-- The piecewise-linear homeomorphism `stdSimplexCongr e` pushes the weights of a point forward
along `e`. -/
@[simp]
theorem coe_stdSimplexCongr (e : ι ≃ κ) :
    ⇑(stdSimplexCongr e) = Convexity.StdSimplex.map (R := ℝ) e := by
  rw [stdSimplexCongr, coe_mk, Equiv.coe_stdSimplexHomeomorph]

/-- The piecewise-linear homeomorphism `stdSimplexCongr e` is the one that the equivalence `e` of
vertices gives, since `e` carries the full complex on `ι` onto the full complex on `κ`. -/
theorem stdSimplexCongr_eq_ofVertexEquiv (e : ι ≃ κ)
    (hK : (OrderedTriangulation.stdSimplex ι).K.toPreAbstractSimplicialComplex.map
        e.toEmbedding = (OrderedTriangulation.stdSimplex κ).K.toPreAbstractSimplicialComplex) :
    stdSimplexCongr e = ofVertexEquiv e hK := by
  refine ext fun x => ?_
  refine (OrderedTriangulation.stdSimplex κ).e.symm.injective (Subtype.ext ?_)
  rw [e_symm_ofVertexEquiv_apply_val, OrderedTriangulation.coe_stdSimplex_e_symm_apply,
    OrderedTriangulation.coe_stdSimplex_e_symm_apply, coe_stdSimplexCongr,
    Convexity.StdSimplex.weights_map]

end OrderedTriangulation.PLHomeomorph

end SymplecticGeometry
