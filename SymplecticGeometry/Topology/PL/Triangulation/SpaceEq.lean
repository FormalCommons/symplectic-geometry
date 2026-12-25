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
import TauCeti.Topology.Homeomorph.IsEmbedding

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

More generally, for a set `A ⊆ M` and a finite geometric complex `L` whose underlying space is
the image `s.coord '' A` of `A` in the coordinate space, the vertex scheme of `L` triangulates
the subspace `A` (`OrderedTriangulation.ofSpaceEqImage`), and the inclusion `A → M` is
piecewise linear from this triangulation to `s`. The homeomorphism for `M` is the case
`A = univ` of the one for `A`.

## Main definitions

* `OrderedTriangulation.homeomorphOfSpaceEqImage`: the homeomorphism from the realization of the
  vertex scheme of `L` onto a set `A ⊆ M` with `L.space = s.coord '' A`, which keeps the
  coordinates in `s.ι → ℝ`.
* `OrderedTriangulation.ofSpaceEqImage`: the ordered triangulation of `A` by the vertex scheme
  of `L`.
* `OrderedTriangulation.homeomorphOfSpaceEq`: the homeomorphism from the realization of the
  vertex scheme of `L` onto `M` that keeps the coordinates in `s.ι → ℝ`.
* `OrderedTriangulation.ofSpaceEq`: the ordered triangulation of `M` by the vertex scheme of `L`.
* `OrderedTriangulation.PLHomeomorph.ofSpaceEq`: the identity of `M`, as a piecewise-linear
  homeomorphism from `ofSpaceEq` to `s`.

## Main results

* `OrderedTriangulation.coord_coe_homeomorphOfSpaceEqImage_apply`,
  `OrderedTriangulation.coord_homeomorphOfSpaceEq_apply`: in barycentric coordinates, these
  homeomorphisms send a point of the realization to the point of `L` that it represents.
* `OrderedTriangulation.isPLMap_val_ofSpaceEqImage`: the inclusion `A → M` is piecewise linear
  from `ofSpaceEqImage` to `s`.
* `OrderedTriangulation.isPLMap_id_ofSpaceEq`: the identity of `M` is piecewise linear from
  `ofSpaceEq` to `s`.

## Implementation notes

`homeomorphOfSpaceEqImage` follows Tau Ceti's
`Geometry.SimplicialComplex.IsSubdivision.coordinateRealizationHomeomorph`, whose proof uses of
the subdivision only that the two complexes have the same underlying space; in place of the whole
coordinate complex it takes the image of `A`, which the closed embedding `s.coord` identifies
with `A` (Mathlib's `Topology.IsEmbedding.homeomorphImage`).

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

universe u

variable {M : Type u} [TopologicalSpace M] (s : OrderedTriangulation M)
  {L : Geometry.SimplicialComplex ℝ (s.ι → ℝ)}

/-- For a set `A ⊆ M` and a finite geometric complex `L` in the coordinate space of `s` whose
underlying space is the set `s.coord '' A` of barycentric coordinates of the points of `A`, the
homeomorphism from the realization of the vertex scheme of `L` onto `A`: the realization of `L`
onto its underlying space, followed by the inverse of the homeomorphism of `A` onto its image
under the closed embedding `s.coord`. -/
def homeomorphOfSpaceEqImage (hL : L.faces.Finite) {A : Set M} (h : L.space = s.coord '' A) :
    Realization L.vertexScheme ≃ₜ A :=
  haveI : Finite L.faces := hL.to_subtype
  ((L.realizationHomeomorph (locallyFinite_of_finite _)).trans (Homeomorph.setCongr h)).trans
    (s.isClosedEmbedding_coord.isEmbedding.homeomorphImage A).symm

/-- In the barycentric coordinates of `s`, the homeomorphism `homeomorphOfSpaceEqImage`, followed
by the inclusion `A → M`, is the comparison map of the realization of the vertex scheme of `L`
into the coordinate space. -/
@[simp]
theorem coord_coe_homeomorphOfSpaceEqImage_apply (hL : L.faces.Finite) {A : Set M}
    (h : L.space = s.coord '' A) (y : Realization L.vertexScheme) :
    s.coord (s.homeomorphOfSpaceEqImage hL h y : M) = L.realizationToAmbient y := by
  rw [homeomorphOfSpaceEqImage, Homeomorph.trans_apply,
    ← Topology.IsEmbedding.homeomorphImage_apply_coe s.isClosedEmbedding_coord.isEmbedding,
    Homeomorph.apply_symm_apply]
  simp [Homeomorph.setCongr]

/-- For a finite geometric complex `L` in the coordinate space of `s` with the underlying space
of the coordinate complex of `s.K`, the homeomorphism from the realization of the vertex scheme
of `L` onto `M`: `homeomorphOfSpaceEqImage` for the set `univ`, whose barycentric coordinates fill
the polyhedron of the coordinate complex (`OrderedTriangulation.range_coord`), followed by the
homeomorphism of `univ` with `M`. -/
def homeomorphOfSpaceEq (hL : L.faces.Finite) (h : L.space = s.K.coordComplex.space) :
    Realization L.vertexScheme ≃ₜ M :=
  (s.homeomorphOfSpaceEqImage hL (A := univ) (by rw [image_univ, range_coord, h])).trans
    (Homeomorph.Set.univ M)

/-- In the barycentric coordinates of `s`, the homeomorphism `homeomorphOfSpaceEq` is the
comparison map of the realization of the vertex scheme of `L` into the coordinate space. -/
@[simp]
theorem coord_homeomorphOfSpaceEq_apply (hL : L.faces.Finite)
    (h : L.space = s.K.coordComplex.space) (y : Realization L.vertexScheme) :
    s.coord (s.homeomorphOfSpaceEq hL h y) = L.realizationToAmbient y := by
  rw [homeomorphOfSpaceEq, Homeomorph.trans_apply, Homeomorph.Set.univ_apply,
    coord_coe_homeomorphOfSpaceEqImage_apply]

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
    rw [id, Homeomorph.trans_apply, coord_homeomorphOfSpaceEq_apply, AffineMap.id_apply]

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
  PLHomeomorph.coe_symm_eq_id (PLHomeomorph.coe_ofSpaceEq s hL h)

section Image

variable {A : Set M}

/-- The ordered triangulation of a set `A ⊆ M` given by a finite geometric complex `L` in the
coordinate space of `s` whose underlying space is the set `s.coord '' A` of barycentric
coordinates of the points of `A`: the vertex scheme of `L` on the vertices of `L` as a type of
their own, ordered by the given order, with the homeomorphism `homeomorphOfSpaceEqImage` read
through the relabelling `Geometry.SimplicialComplex.Vertex.realizationHomeomorph`. As for
`ofSpaceEq`, the body is exposed and the definition is `implicit_reducible`. -/
@[expose, implicit_reducible]
def ofSpaceEqImage (L : Geometry.SimplicialComplex ℝ (s.ι → ℝ)) (hL : L.faces.Finite)
    (h : L.space = s.coord '' A) [LinearOrder L.Vertex] :
    OrderedTriangulation A :=
  haveI : Finite L.vertices := (Geometry.SimplicialComplex.finite_vertices hL).to_subtype
  { ι := L.Vertex
    K := Vertex.vertexScheme L
    e := (Vertex.realizationHomeomorph L).trans (s.homeomorphOfSpaceEqImage hL h) }

@[simp]
theorem ofSpaceEqImage_e (hL : L.faces.Finite) (h : L.space = s.coord '' A) :
    (s.ofSpaceEqImage L hL h).e =
      (Vertex.realizationHomeomorph L).trans (s.homeomorphOfSpaceEqImage hL h) :=
  (rfl)

/-- The inclusion `A → M` is piecewise linear from `s.ofSpaceEqImage L hL h` to `s`: in
barycentric coordinates it is the linear map sending each vertex of `L` to its position in the
coordinate space of `s`. -/
theorem isPLMap_val_ofSpaceEqImage (hL : L.faces.Finite) (h : L.space = s.coord '' A) :
    (s.ofSpaceEqImage L hL h).IsPLMap s Subtype.val := by
  have : Finite L.vertices := (Geometry.SimplicialComplex.finite_vertices hL).to_subtype
  -- `s.ofSpaceEqImage L hL h` is, by definition, the triangulation by `Vertex.vertexScheme L`
  -- through `(Vertex.realizationHomeomorph L).trans (s.homeomorphOfSpaceEqImage hL h)`.
  exact isPLMap_vertexScheme_of_coord_eq _ (AffineMap.id ℝ (s.ι → ℝ)) fun y => by
    rw [Homeomorph.trans_apply, coord_coe_homeomorphOfSpaceEqImage_apply, AffineMap.id_apply]

end Image

end OrderedTriangulation

end SymplecticGeometry

end
