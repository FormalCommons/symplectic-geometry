/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Geometric
public import SymplecticGeometry.AlgebraicTopology.SimplicialComplex.Realization.Vertex
public import SymplecticGeometry.Analysis.Convex.SimplicialComplex.Basic
public import SymplecticGeometry.Topology.PL.Triangulation.Basic

/-!
# Triangulations by complexes with the same polyhedron as the coordinate complex

Let `s` be an ordered triangulation of `M`, and `L` a finite geometric simplicial complex in the
coordinate space `s.ι → ℝ` whose underlying space is that of the coordinate complex of `s.K`,
without `L` being asked to subdivide it. Then the vertex scheme of `L`, with an order of its
vertices, triangulates `M` (`OrderedTriangulation.ofSpaceEq`), and the identity of `M` is a
piecewise-linear homeomorphism from this triangulation to `s`
(`OrderedTriangulation.PLHomeomorph.ofSpaceEq`). The retriangulations of
`SymplecticGeometry/Topology/PL/Triangulation/Retriangulation.lean`, which subdivide the
coordinate complex, are the special case on which that file builds.

Such complexes arise when complexes in the coordinate space are glued: the glued complex has the
right underlying space, but its simplices need not lie in simplices of the coordinate complex.

## Main definitions

* `OrderedTriangulation.homeomorphOfSpaceEq`: the homeomorphism from the realization of the
  vertex scheme of `L` onto `M` that keeps the coordinates in `s.ι → ℝ`.
* `OrderedTriangulation.ofSpaceEq`: the ordered triangulation of `M` by the vertex scheme of `L`.
* `OrderedTriangulation.PLHomeomorph.ofSpaceEq`: the identity of `M`, as a piecewise-linear
  homeomorphism from `ofSpaceEq` to `s`.

## Main results

* `OrderedTriangulation.isPLMap_vertexScheme_of_coord_eq`: for a triangulation by the vertex
  scheme of a geometric complex, a map whose barycentric coordinates are an affine function of the
  represented point is piecewise linear.

## Implementation notes

`homeomorphOfSpaceEq` follows Tau Ceti's
`Geometry.SimplicialComplex.IsSubdivision.coordinateRealizationHomeomorph`, whose proof uses of
the subdivision only that the two complexes have the same underlying space.

## References

* [C. P. Rourke, B. J. Sanderson,
  *Introduction to Piecewise-Linear Topology*][RourkeSanderson1972], Chapters 1–2
-/

public section

noncomputable section

open AbstractSimplicialComplex Set
open Geometry.SimplicialComplex (Vertex)

namespace SymplecticGeometry

namespace OrderedTriangulation

universe u v

/-- **A map that is affine in the represented points is piecewise linear.** Let `M` be
triangulated by the vertex scheme of a geometric complex `L` in a real vector space `E`, on the
vertices of `L` as a type of their own, through a homeomorphism `e`. If a map `f : M → N` reads,
in the barycentric coordinates of a triangulation `t` of `N`, as an affine map `A` of the point
of `E` that a point of the realization represents, then `f` is piecewise linear: in barycentric
coordinates it is `A` composed with the linear map sending each vertex of `L` to its point. -/
theorem isPLMap_vertexScheme_of_coord_eq {M E : Type u} {N : Type v} [TopologicalSpace M]
    [TopologicalSpace N] [AddCommGroup E] [Module ℝ E] {L : Geometry.SimplicialComplex ℝ E}
    [LinearOrder L.Vertex] [Finite L.Vertex] (e : Realization (Vertex.vertexScheme L) ≃ₜ M)
    {t : OrderedTriangulation N} {f : M → N} (A : E →ᵃ[ℝ] (t.ι → ℝ))
    (hf : ∀ y, t.coord (f (e y)) =
      A (L.realizationToAmbient (Vertex.realizationHomeomorph L y))) :
    IsPLMap ⟨L.Vertex, Vertex.vertexScheme L, e⟩ t f := by
  have := Fintype.ofFinite L.Vertex
  have := Fintype.ofFinite t.ι
  let G : (L.Vertex → ℝ) →ᵃ[ℝ] (t.ι → ℝ) :=
    A.comp (Fintype.linearCombination ℝ (Vertex.val : L.Vertex → E)).toAffineMap
  refine isPLMap_iff.mpr
    ⟨G, TauCeti.isPLOn_continuousAffineMap ⟨G, G.continuous_of_finiteDimensional⟩ _,
      fun y => ?_⟩
  rw [← coord_apply, hf, Vertex.realizationToAmbient_realizationHomeomorph]
  simp [G, ← Finsupp.linearCombination_eq_fintype_linearCombination_apply]

variable {M : Type u} [TopologicalSpace M] (s : OrderedTriangulation M)
  {L : Geometry.SimplicialComplex ℝ (s.ι → ℝ)}

/-- For a finite geometric complex `L` in the coordinate space of `s` with the underlying space
of the coordinate complex of `s.K`, the homeomorphism from the realization of the vertex scheme
of `L` onto `M`: the realization of `L` onto its underlying space, which is the polyhedron of the
coordinate complex of `s.K`, followed by `OrderedTriangulation.coordComplexHomeomorph`. -/
def homeomorphOfSpaceEq (hL : L.faces.Finite) (h : L.space = s.K.coordComplex.space) :
    Realization L.vertexScheme ≃ₜ M :=
  haveI : Finite L.faces := hL.to_subtype
  ((L.realizationHomeomorph (locallyFinite_of_finite _)).trans (Homeomorph.setCongr h)).trans
    s.coordComplexHomeomorph

/-- In the barycentric coordinates of `s`, the homeomorphism `homeomorphOfSpaceEq` is the
comparison map of the realization of the vertex scheme of `L` into the coordinate space. -/
@[simp]
theorem coe_e_symm_homeomorphOfSpaceEq_apply (hL : L.faces.Finite)
    (h : L.space = s.K.coordComplex.space) (y : Realization L.vertexScheme) :
    ((s.e.symm (s.homeomorphOfSpaceEq hL h y)).val : s.ι → ℝ) = L.realizationToAmbient y := by
  rw [← coord_apply, homeomorphOfSpaceEq, Homeomorph.trans_apply,
    coord_coordComplexHomeomorph_apply]
  simp [Homeomorph.setCongr]

/-- The ordered triangulation of `M` given by a finite geometric complex `L` in the coordinate
space of `s` with the underlying space of the coordinate complex of `s.K`: the vertex scheme of
`L` on the vertices of `L` as a type of their own (`Geometry.SimplicialComplex.Vertex`), ordered
by the given order, with the homeomorphism `homeomorphOfSpaceEq` read through the relabelling
`Geometry.SimplicialComplex.Vertex.realizationHomeomorph`. The body is exposed so that its vertex
type and complex are `L.Vertex` and `Vertex.vertexScheme L` by definition, and it is
`implicit_reducible`, so that `simp` sees its vertex type as `L.Vertex`. -/
@[expose, implicit_reducible]
def ofSpaceEq (L : Geometry.SimplicialComplex ℝ (s.ι → ℝ)) (hL : L.faces.Finite)
    (h : L.space = s.K.coordComplex.space) [LinearOrder L.Vertex] :
    OrderedTriangulation M :=
  haveI : Finite L.vertices := (Geometry.SimplicialComplex.finite_vertices hL).to_subtype
  { ι := L.Vertex
    K := Vertex.vertexScheme L
    e := (Vertex.realizationHomeomorph L).trans (s.homeomorphOfSpaceEq hL h) }

variable [LinearOrder L.Vertex]

@[simp]
theorem ofSpaceEq_e (hL : L.faces.Finite) (h : L.space = s.K.coordComplex.space) :
    (s.ofSpaceEq L hL h).e =
      (Vertex.realizationHomeomorph L).trans (s.homeomorphOfSpaceEq hL h) :=
  (rfl)

/-- The identity of `M` is piecewise linear from `s.ofSpaceEq L hL h` to `s`: in barycentric
coordinates it is the linear map sending each vertex of `L` to its position in the coordinate
space of `s`. -/
theorem isPLMap_id_ofSpaceEq (hL : L.faces.Finite) (h : L.space = s.K.coordComplex.space) :
    (s.ofSpaceEq L hL h).IsPLMap s id := by
  have : Finite L.vertices := (Geometry.SimplicialComplex.finite_vertices hL).to_subtype
  -- `s.ofSpaceEq L hL h` is, by definition, the triangulation by `Vertex.vertexScheme L` through
  -- `(Vertex.realizationHomeomorph L).trans (s.homeomorphOfSpaceEq hL h)`.
  exact isPLMap_vertexScheme_of_coord_eq _ (AffineMap.id ℝ (s.ι → ℝ)) fun y => by
    rw [id, Homeomorph.trans_apply, coord_apply, coe_e_symm_homeomorphOfSpaceEq_apply,
      AffineMap.id_apply]

/-- The identity of `M` is piecewise linear from `s` to `s.ofSpaceEq L hL h`. -/
theorem isPLMap_id_ofSpaceEq_symm (hL : L.faces.Finite) (h : L.space = s.K.coordComplex.space) :
    s.IsPLMap (s.ofSpaceEq L hL h) id :=
  IsPLMap.symm (f := Homeomorph.refl M) (s.isPLMap_id_ofSpaceEq hL h)

/-- The identity of `M`, as a piecewise-linear homeomorphism from `s.ofSpaceEq L hL h` to `s`. -/
def PLHomeomorph.ofSpaceEq (hL : L.faces.Finite) (h : L.space = s.K.coordComplex.space) :
    PLHomeomorph (s.ofSpaceEq L hL h) s where
  toHomeomorph := Homeomorph.refl M
  isPLMap := s.isPLMap_id_ofSpaceEq hL h

@[simp]
theorem PLHomeomorph.coe_ofSpaceEq (hL : L.faces.Finite) (h : L.space = s.K.coordComplex.space) :
    ⇑(PLHomeomorph.ofSpaceEq s hL h) = id :=
  (rfl)

@[simp]
theorem PLHomeomorph.coe_ofSpaceEq_symm (hL : L.faces.Finite)
    (h : L.space = s.K.coordComplex.space) :
    ⇑(PLHomeomorph.ofSpaceEq s hL h).symm = id :=
  funext fun x => by simpa using (PLHomeomorph.ofSpaceEq s hL h).symm_apply_apply x

end OrderedTriangulation

end SymplecticGeometry

end
