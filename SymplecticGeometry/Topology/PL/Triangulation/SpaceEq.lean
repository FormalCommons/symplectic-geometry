/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Geometric
public import SymplecticGeometry.Analysis.Convex.SimplicialComplex.Basic
public import SymplecticGeometry.Topology.PL.Triangulation.Basic
import SymplecticGeometry.Data.Finsupp.Basic
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Finite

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

* `OrderedTriangulation.Retriangulation.Vertex`: the vertices of a geometric complex in a
  coordinate space, as a type of their own, which unlike the subtype of the coordinate space has
  no pointwise order; it is the vertex type of `ofSpaceEq`. `Retriangulation.Vertex.vertexScheme`
  is the vertex scheme relabelled onto it, and `Retriangulation.Vertex.realizationHomeomorph`
  identifies the two realizations.
* `OrderedTriangulation.homeomorphOfSpaceEq`: the homeomorphism from the realization of the
  vertex scheme of `L` onto `M` that keeps the coordinates in `s.ι → ℝ`.
* `OrderedTriangulation.ofSpaceEq`: the ordered triangulation of `M` by the vertex scheme of `L`.
* `OrderedTriangulation.PLHomeomorph.ofSpaceEq`: the identity of `M`, as a piecewise-linear
  homeomorphism from `ofSpaceEq` to `s`.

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

namespace SymplecticGeometry

namespace OrderedTriangulation

universe u

/-- The vertices of a geometric simplicial complex `L` in a coordinate space `ι → ℝ`, as a type of
their own: a point of `ι → ℝ` together with the fact that it is a vertex of `L`. The subtype
`L.vertices` of `ι → ℝ` has the pointwise order of functions; this type has no order of its own,
so that an order of the vertices can be put on it, as `ofSpaceEq` and the retriangulations of
`SymplecticGeometry/Topology/PL/Triangulation/Retriangulation.lean` do, without a second order on
the same type. -/
@[ext]
structure Retriangulation.Vertex {ι : Type u} (L : Geometry.SimplicialComplex ℝ (ι → ℝ)) where
  /-- The vertex, as a point of the coordinate space. -/
  val : ι → ℝ
  /-- The point is a vertex of `L`. -/
  property : val ∈ L.vertices

namespace Retriangulation.Vertex

variable {ι : Type u} (L : Geometry.SimplicialComplex ℝ (ι → ℝ))

/-- The vertices of `L`, as a type of their own, are the elements of the subtype `L.vertices`. -/
def equivVertices : Vertex L ≃ L.vertices where
  toFun v := ⟨v.val, v.property⟩
  invFun v := ⟨v.val, v.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
theorem coe_equivVertices_apply (v : Vertex L) : (equivVertices L v : ι → ℝ) = v.val :=
  (rfl)

@[simp]
theorem equivVertices_symm_apply_val (v : L.vertices) :
    ((equivVertices L).symm v).val = v :=
  (rfl)

variable {L} in
/-- A vertex of `L` is determined by its point of the coordinate space. -/
theorem val_injective : Function.Injective (Vertex.val : Vertex L → ι → ℝ) :=
  fun _ _ => Vertex.ext

/-- Followed by the inclusion of the subtype `L.vertices`, the relabelling `equivVertices` is the
point of the coordinate space of a vertex. -/
theorem equivVertices_toEmbedding_trans_subtype :
    (equivVertices L).toEmbedding.trans (Function.Embedding.subtype (· ∈ L.vertices)) =
      ⟨Vertex.val, val_injective⟩ :=
  Function.Embedding.ext fun v => by
    rw [Function.Embedding.trans_apply, Equiv.coe_toEmbedding, Function.Embedding.coe_subtype,
      coe_equivVertices_apply, Function.Embedding.coeFn_mk]

instance [Finite L.vertices] : Finite (Vertex L) :=
  (equivVertices L).finite_iff.2 ‹_›

/-- The vertex scheme of `L` on `Vertex L`: Tau Ceti's `Geometry.SimplicialComplex.vertexScheme`,
on the subtype `L.vertices`, relabelled along `equivVertices`. Its faces are the finite sets of
vertices that span a simplex of `L` (`Retriangulation.Vertex.mem_vertexScheme_iff`). -/
def vertexScheme : AbstractSimplicialComplex (Vertex L) :=
  open Classical in
  L.vertexScheme.mapEquiv (equivVertices L).symm

open Classical in
/-- The vertex scheme on `Vertex L` is the image of Tau Ceti's vertex scheme of `L` under the
inverse of `equivVertices`. -/
theorem vertexScheme_def : vertexScheme L = L.vertexScheme.mapEquiv (equivVertices L).symm :=
  (rfl)

theorem vertexScheme_toPreAbstractSimplicialComplex [DecidableEq (Vertex L)] :
    (vertexScheme L).toPreAbstractSimplicialComplex =
      L.vertexScheme.toPreAbstractSimplicialComplex.map (equivVertices L).symm := by
  -- The definition relabels with classical decidable equality; any other instance gives the
  -- same family of faces.
  rw [vertexScheme_def]
  convert AbstractSimplicialComplex.toPreAbstractSimplicialComplex_mapEquiv _ _

variable {L} in
/-- A finite set of vertices of `L` is a face of the vertex scheme on `Vertex L` exactly when its
points span a simplex of `L`. -/
@[simp]
theorem mem_vertexScheme_iff {σ : Finset (Vertex L)} :
    σ ∈ vertexScheme L ↔ σ.map ⟨Vertex.val, val_injective⟩ ∈ L.faces := by
  classical
  rw [← AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex,
    vertexScheme_toPreAbstractSimplicialComplex,
    PreAbstractSimplicialComplex.mem_map_equiv_symm_iff,
    AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex,
    Geometry.SimplicialComplex.mem_vertexScheme_iff, Finset.map_map,
    equivVertices_toEmbedding_trans_subtype]

open Classical in
/-- The relabelling `equivVertices`, as a simplicial map from the vertex scheme on `Vertex L` to
Tau Ceti's vertex scheme of `L`. -/
def toVertexScheme : PreAbstractSimplicialComplex.SimplicialMap
    (vertexScheme L).toPreAbstractSimplicialComplex
    L.vertexScheme.toPreAbstractSimplicialComplex :=
  L.vertexScheme.ofMapEquiv (equivVertices L).symm

open Classical in
@[simp]
theorem coe_toVertexScheme : ⇑(toVertexScheme L) = equivVertices L :=
  (AbstractSimplicialComplex.coe_ofMapEquiv _ _).trans (congrArg _ (Equiv.symm_symm _))

open Classical in
/-- The homeomorphism between the realization of the vertex scheme on `Vertex L` and that of Tau
Ceti's vertex scheme of `L`, which relabels barycentric coordinates along `equivVertices`
(`Retriangulation.Vertex.realizationHomeomorph_apply_val`): the identification along
`Retriangulation.Vertex.vertexScheme_def`, then the inverse of
`AbstractSimplicialComplex.realizationMapEquiv` along the inverse relabelling. -/
noncomputable def realizationHomeomorph :
    Realization (vertexScheme L) ≃ₜ Realization L.vertexScheme :=
  (Homeomorph.cast (fun K => Realization K) (vertexScheme_def L)).trans
    (L.vertexScheme.realizationMapEquiv (equivVertices L).symm).symm

@[simp]
theorem realizationHomeomorph_apply_val (y : Realization (vertexScheme L)) :
    (realizationHomeomorph L y).val = Finsupp.mapDomain (equivVertices L) y.val := by
  simp [realizationHomeomorph]

open Classical in
/-- `realizationHomeomorph` is the realization of the simplicial map `toVertexScheme`. -/
theorem realizationHomeomorph_apply (y : Realization (vertexScheme L)) :
    realizationHomeomorph L y = (toVertexScheme L).realizationMap y :=
  Subtype.ext <| by
    rw [realizationHomeomorph_apply_val,
      PreAbstractSimplicialComplex.SimplicialMap.realizationMap_val, coe_toVertexScheme]

end Retriangulation.Vertex

variable {M : Type u} [TopologicalSpace M] (s : OrderedTriangulation M)
  {L : Geometry.SimplicialComplex ℝ (s.ι → ℝ)}

/-- For a finite geometric complex `L` in the coordinate space of `s` with the underlying space
of the coordinate complex of `s.K`, the homeomorphism from the realization of the vertex scheme
of `L` onto `M`: the realization of `L` onto its underlying space, which is the set of barycentric
coordinate vectors of the realization of `s.K`, followed by `s.e`. -/
def homeomorphOfSpaceEq (hL : L.faces.Finite) (h : L.space = s.K.coordComplex.space) :
    Realization L.vertexScheme ≃ₜ M :=
  haveI : Finite L.faces := hL.to_subtype
  ((L.realizationHomeomorph (locallyFinite_of_finite _)).trans
    (Homeomorph.setCongr (h.trans s.K.space_coordComplex))).trans
    ((s.K.realizationHomeomorphRange s.K.toPreAbstractSimplicialComplex.finite_faces).symm.trans
      s.e)

/-- In the barycentric coordinates of `s`, the homeomorphism `homeomorphOfSpaceEq` is the
comparison map of the realization of the vertex scheme of `L` into the coordinate space. -/
@[simp]
theorem coe_e_symm_homeomorphOfSpaceEq_apply (hL : L.faces.Finite)
    (h : L.space = s.K.coordComplex.space) (y : Realization L.vertexScheme) :
    ((s.e.symm (s.homeomorphOfSpaceEq hL h y)).val : s.ι → ℝ) = L.realizationToAmbient y := by
  simp [homeomorphOfSpaceEq, Homeomorph.setCongr]

/-- The ordered triangulation of `M` given by a finite geometric complex `L` in the coordinate
space of `s` with the underlying space of the coordinate complex of `s.K`: the vertex scheme of
`L` on the vertices of `L` as a type of their own (`Retriangulation.Vertex`), ordered by the given
order, with the homeomorphism `homeomorphOfSpaceEq` read through the relabelling
`Retriangulation.Vertex.realizationHomeomorph`. The body is exposed so that its vertex type and
complex are `Retriangulation.Vertex L` and `Retriangulation.Vertex.vertexScheme L` by
definition. -/
@[expose] def ofSpaceEq (L : Geometry.SimplicialComplex ℝ (s.ι → ℝ)) (hL : L.faces.Finite)
    (h : L.space = s.K.coordComplex.space) [LinearOrder (Retriangulation.Vertex L)] :
    OrderedTriangulation M :=
  haveI : Finite L.vertices := (Geometry.SimplicialComplex.finite_vertices hL).to_subtype
  { ι := Retriangulation.Vertex L
    K := Retriangulation.Vertex.vertexScheme L
    e := (Retriangulation.Vertex.realizationHomeomorph L).trans (s.homeomorphOfSpaceEq hL h) }

variable [LinearOrder (Retriangulation.Vertex L)]

@[simp]
theorem ofSpaceEq_e (hL : L.faces.Finite) (h : L.space = s.K.coordComplex.space) :
    (s.ofSpaceEq L hL h).e =
      (Retriangulation.Vertex.realizationHomeomorph L).trans (s.homeomorphOfSpaceEq hL h) :=
  (rfl)

/-- The identity of `M` is piecewise linear from `s.ofSpaceEq L hL h` to `s`: in barycentric
coordinates it is the linear map sending each vertex of `L` to its position in the coordinate
space of `s`. -/
theorem isPLMap_id_ofSpaceEq (hL : L.faces.Finite) (h : L.space = s.K.coordComplex.space) :
    (s.ofSpaceEq L hL h).IsPLMap s id := by
  have : Finite L.vertices := (Geometry.SimplicialComplex.finite_vertices hL).to_subtype
  have := Fintype.ofFinite (Retriangulation.Vertex L)
  let F : (Retriangulation.Vertex L → ℝ) →L[ℝ] (s.ι → ℝ) :=
    (Fintype.linearCombination ℝ
      (Retriangulation.Vertex.val : Retriangulation.Vertex L → s.ι → ℝ)).toContinuousLinearMap
  have key (y : Realization (Retriangulation.Vertex.vertexScheme L)) :
      F (y.val : Retriangulation.Vertex L → ℝ) =
        ((s.e.symm (s.homeomorphOfSpaceEq hL h
          (Retriangulation.Vertex.realizationHomeomorph L y))).val : s.ι → ℝ) := by
    rw [coe_e_symm_homeomorphOfSpaceEq_apply,
      Geometry.SimplicialComplex.realizationToAmbient_apply,
      Retriangulation.Vertex.realizationHomeomorph_apply_val,
      Finsupp.linearCombination_mapDomain, Finsupp.linearCombination_apply,
      Finsupp.sum_fintype _ _ (by simp)]
    simp [F, Fintype.linearCombination_apply]
  -- The vertex type and complex of `s.ofSpaceEq L hL h` are `Retriangulation.Vertex L` and
  -- `Retriangulation.Vertex.vertexScheme L` by definition, so `key` is the required identity.
  exact isPLMap_iff.mpr ⟨F, TauCeti.isPLOn_continuousAffineMap F.toContinuousAffineMap _, key⟩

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
