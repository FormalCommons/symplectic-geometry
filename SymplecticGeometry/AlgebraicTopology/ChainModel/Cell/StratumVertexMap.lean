/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.ChainModel.Cell.PLTriangulation.ToPLCell
public import SymplecticGeometry.AlgebraicTopology.ChainModel.Orientation.Basic
public import SymplecticGeometry.AlgebraicTopology.SimplicialComplex.RelativeTopCyclesMap
public import TauCeti.AlgebraicTopology.SimplicialComplex.Maps
import SymplecticGeometry.AlgebraicTopology.SimplicialComplex.Pseudomanifold

/-!
# The vertices of a subdivided stratum as vertices of a retriangulation

Let `r` be a retriangulation of the triangulation of a cell `X`, `s` a stratum, and
`L = r.complex.restrictConvexHull (X.stratumComplex s).space` the geometric complex of the
simplices of `r` whose closed simplices lie in the closed stratum of `s`. Its vertices are vertices
of `r`, so the inclusion followed by the relabelling `Vertex.equivVertices` is an injective vertex
map `SymplecticGeometry.PLCell.stratumVertexMap r s` from the vertices of `L` to the vertex type
`Vertex r.complex` of the ordered triangulation that `r` gives. It carries the faces of Tau Ceti's
vertex scheme `L.vertexScheme` exactly onto the stratum subcomplex of `r` at `s`, which is how
that subcomplex is defined (`SymplecticGeometry.PLCell.stratumSubcomplex_def`), and, being
injective, the boundary subcomplex of `L.vertexScheme` as a pseudomanifold of any dimension onto
that of the stratum subcomplex (`PreAbstractSimplicialComplex.pseudomanifoldBoundary_map`).

As a simplicial map into the vertex scheme on `Vertex r.complex`
(`SymplecticGeometry.PLCell.stratumSimplicialMap`) it therefore induces a map of relative top cycles
(`PreAbstractSimplicialComplex.relativeTopCyclesMap`). The relative top cycles of the stratum
subcomplex in degree `X.dim s` are the orientation module of `s` in the cell
`(PLCell.PLTriangulation.ofRetriangulation r).toPLCell` that `r` triangulates, and this map is
`OrderedTriangulation.Retriangulation.stratumOrientationMap`. It is injective;
the order on the vertices of `L`, which the relative top cycles of `L.vertexScheme` need, is
arbitrary. The order `SymplecticGeometry.PLCell.stratumVerticesLinearOrder`, lifted from the
vertices of `r` along `stratumVertexMap r s`, is the one for which this map keeps the order of the
vertices.

## Main definitions

* `SymplecticGeometry.PLCell.stratumVertexMap`: the vertices of `L` as vertices of `r`.
* `SymplecticGeometry.PLCell.stratumVerticesLinearOrder`: the order on the vertices of `L` given
  by that of their images among the vertices of `r`.
* `SymplecticGeometry.PLCell.stratumSimplicialMap`: the same map, as a simplicial map from
  `L.vertexScheme` to the vertex scheme on `Vertex r.complex`.
* `OrderedTriangulation.Retriangulation.stratumOrientationMap`: the induced map
  from the relative top cycles of `L.vertexScheme` in degree `X.dim s` to the orientation module of
  `s` in `(PLCell.PLTriangulation.ofRetriangulation r).toPLCell`.

## Main results

* `SymplecticGeometry.PLCell.map_stratumVertexMap_vertexScheme`: the image of `L.vertexScheme` is
  the stratum subcomplex of `r` at `s`.
* `SymplecticGeometry.PLCell.map_stratumVertexMap_pseudomanifoldBoundary`: the image of its
  boundary subcomplex is the boundary subcomplex of the stratum subcomplex.
* `PLCell.realizationToAmbient_realizationHomeomorph_stratumSimplicialMap_realizationMap`:
  the realization of `stratumSimplicialMap r s` keeps the points of the coordinate space.
* `OrderedTriangulation.Retriangulation.card_le_of_mem_vertexScheme`: the
  faces of `L.vertexScheme` have at most `X.dim s + 1` vertices.
* `OrderedTriangulation.Retriangulation.coe_stratumOrientationMap_apply`: the map
  on chains.
* `OrderedTriangulation.Retriangulation.stratumOrientationMap_apply`: the map is
  that of relative top cycles of `stratumSimplicialMap r s`.
* `OrderedTriangulation.Retriangulation.stratumOrientationMap_injective`: the map
  is injective.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016], §8.7, proof of
  Lemma 8.7.7 (numbered as in arXiv:1309.2370v6).
-/

public section

noncomputable section

universe u

namespace SymplecticGeometry

namespace PLCell

open AbstractSimplicialComplex PreAbstractSimplicialComplex TauCeti
open Geometry.SimplicialComplex (Vertex)

variable {X : PLCell.{u}} (r : X.triangulation.Retriangulation) (s : X.Idx)

/-- The vertices of the simplices of `r` whose closed simplices lie in the closed stratum of `s`,
as vertices of `r` in the vertex type `Vertex r.complex` of the ordered triangulation that `r`
gives. -/
def stratumVertexMap :
    (r.complex.restrictConvexHull (X.stratumComplex s).space).vertices → Vertex r.complex :=
  (Vertex.equivVertices r.complex).symm ∘ Set.inclusion
    (Geometry.SimplicialComplex.vertices_mono Geometry.SimplicialComplex.restrictConvexHull_le)

theorem stratumVertexMap_def :
    stratumVertexMap r s = (Vertex.equivVertices r.complex).symm ∘ Set.inclusion
      (Geometry.SimplicialComplex.vertices_mono Geometry.SimplicialComplex.restrictConvexHull_le) :=
  (rfl)

/-- A vertex of the subdivided stratum is, as a vertex of `r`, the same point of the coordinate
space. -/
@[simp]
theorem stratumVertexMap_apply_val
    (v : (r.complex.restrictConvexHull (X.stratumComplex s).space).vertices) :
    (stratumVertexMap r s v).val = v := by
  rw [stratumVertexMap_def, Function.comp_apply, Vertex.equivVertices_symm_apply_val,
    Set.coe_inclusion]

/-- The vertex map `stratumVertexMap r s` is injective. -/
theorem stratumVertexMap_injective : Function.Injective (stratumVertexMap r s) :=
  fun _ _ h => Subtype.ext <| by
    rw [← stratumVertexMap_apply_val r s, h, stratumVertexMap_apply_val]

/-- The linear order on the vertices of the complex of the simplices of `r` in the closed stratum
of `s` that orders them as their images under `stratumVertexMap r s` are ordered among the
vertices of `r`. -/
abbrev stratumVerticesLinearOrder :
    LinearOrder (r.complex.restrictConvexHull (X.stratumComplex s).space).vertices :=
  LinearOrder.lift' (stratumVertexMap r s) (stratumVertexMap_injective r s)

/-- For the order `stratumVerticesLinearOrder r s`, the vertex map `stratumVertexMap r s` is
strictly increasing. The order is named, since the vertices also carry the pointwise order of
`X.triangulation.ι → ℝ`, which instance search would find first. -/
theorem strictMono_stratumVertexMap :
    @StrictMono _ _ (stratumVerticesLinearOrder r s).toPartialOrder.toPreorder _
      (stratumVertexMap r s) := fun _ _ hvw =>
  -- The order is lifted along the map, so its comparisons are those of the images.
  hvw

/-- **The relabelling of the subdivided stratum.** The vertex map `stratumVertexMap r s` carries
the faces of Tau Ceti's vertex scheme of the complex of the simplices of `r` lying in the closed
stratum of `s` onto the stratum subcomplex of `r` at `s`. -/
theorem map_stratumVertexMap_vertexScheme [DecidableEq (Vertex r.complex)] :
    (r.complex.restrictConvexHull
        (X.stratumComplex s).space).vertexScheme.toPreAbstractSimplicialComplex.map
      (stratumVertexMap r s) = stratumSubcomplex r s := by
  classical
  -- The vertex map is the inclusion of the vertices of the subdivided stratum into those of `r`,
  -- then the relabelling; the inclusion carries Tau Ceti's vertex scheme, the restriction of
  -- the complex to its own vertices, to its restriction to the vertices of `r`.
  rw [stratumVertexMap_def, ← PreAbstractSimplicialComplex.map_map,
    Geometry.SimplicialComplex.vertexScheme_toPreAbstractSimplicialComplex,
    PreAbstractSimplicialComplex.map_inclusion_restrict
      (fun _ hτ _ hx => Geometry.SimplicialComplex.mem_vertices_of_mem_faces hτ hx),
    stratumSubcomplex_def]

/-- The vertex map `stratumVertexMap r s` carries the faces of the boundary subcomplex, as a
pseudomanifold of dimension `k`, of Tau Ceti's vertex scheme of the complex of the simplices of
`r` lying in the closed stratum of `s` onto the boundary subcomplex of the stratum subcomplex of
`r` at `s`. -/
theorem map_stratumVertexMap_pseudomanifoldBoundary [DecidableEq (Vertex r.complex)] (k : ℕ) :
    (pseudomanifoldBoundary (r.complex.restrictConvexHull
        (X.stratumComplex s).space).vertexScheme.toPreAbstractSimplicialComplex k).map
        (stratumVertexMap r s) =
      (stratumSubcomplex r s).pseudomanifoldBoundary k := by
  rw [← pseudomanifoldBoundary_map (stratumVertexMap_injective r s),
    map_stratumVertexMap_vertexScheme]

/-- The vertex map `stratumVertexMap r s`, as a simplicial map from Tau Ceti's vertex scheme of
the complex of the simplices of `r` lying in the closed stratum of `s` to the vertex scheme on the
vertices of `r`. -/
def stratumSimplicialMap :
    SimplicialMap
      (r.complex.restrictConvexHull
        (X.stratumComplex s).space).vertexScheme.toPreAbstractSimplicialComplex
      (Vertex.vertexScheme r.complex).toPreAbstractSimplicialComplex :=
  SimplicialMap.ofMapLE (stratumVertexMap r s)
    ((map_stratumVertexMap_vertexScheme r s).le.trans (stratumSubcomplex_le r s))

@[simp]
theorem coe_stratumSimplicialMap : ⇑(stratumSimplicialMap r s) = stratumVertexMap r s :=
  SimplicialMap.coe_ofMapLE _ _

/-- The simplicial map `stratumSimplicialMap r s` carries the faces of Tau Ceti's vertex scheme of
the complex of the simplices of `r` lying in the closed stratum of `s` onto the stratum subcomplex
of `r` at `s`. -/
theorem map_stratumSimplicialMap_vertexScheme [DecidableEq (Vertex r.complex)] :
    (r.complex.restrictConvexHull
        (X.stratumComplex s).space).vertexScheme.toPreAbstractSimplicialComplex.map
      (stratumSimplicialMap r s) = stratumSubcomplex r s := by
  rw [coe_stratumSimplicialMap, map_stratumVertexMap_vertexScheme]

/-- The simplicial map `stratumSimplicialMap r s` carries the faces of the boundary subcomplex,
as a pseudomanifold of dimension `k`, of Tau Ceti's vertex scheme of the complex of the simplices
of `r` lying in the closed stratum of `s` onto the boundary subcomplex of the stratum subcomplex
of `r` at `s`. -/
theorem map_stratumSimplicialMap_pseudomanifoldBoundary [DecidableEq (Vertex r.complex)]
    (k : ℕ) :
    (pseudomanifoldBoundary (r.complex.restrictConvexHull
        (X.stratumComplex s).space).vertexScheme.toPreAbstractSimplicialComplex k).map
        (stratumSimplicialMap r s) =
      (stratumSubcomplex r s).pseudomanifoldBoundary k := by
  rw [coe_stratumSimplicialMap, map_stratumVertexMap_pseudomanifoldBoundary]

/-- The relabelling `stratumSimplicialMap r s` keeps the points of the coordinate space: the
comparison map of the complex of the simplices of `r` in the closed stratum of `s` is that of
`r.complex` after the realization of the relabelling, read through
`Geometry.SimplicialComplex.Vertex.realizationHomeomorph`. -/
theorem realizationToAmbient_realizationHomeomorph_stratumSimplicialMap_realizationMap
    (y : Realization (r.complex.restrictConvexHull (X.stratumComplex s).space).vertexScheme) :
    r.complex.realizationToAmbient
        (Vertex.realizationHomeomorph r.complex ((stratumSimplicialMap r s).realizationMap y)) =
      (r.complex.restrictConvexHull (X.stratumComplex s).space).realizationToAmbient y := by
  rw [Geometry.SimplicialComplex.realizationToAmbient_apply,
    Geometry.SimplicialComplex.realizationToAmbient_apply,
    Vertex.realizationHomeomorph_apply_val, SimplicialMap.realizationMap_val,
    coe_stratumSimplicialMap, ← Finsupp.mapDomain_comp, Finsupp.linearCombination_mapDomain]
  congr 2
  funext v
  rw [Function.comp_apply, Function.comp_apply, Vertex.coe_equivVertices_apply,
    stratumVertexMap_apply_val]

end PLCell

namespace OrderedTriangulation.Retriangulation

open PLCell AbstractSimplicialComplex PreAbstractSimplicialComplex TauCeti
open PLCell.PLTriangulation (ofRetriangulation)
open Geometry.SimplicialComplex (Vertex)

variable {X : PLCell.{u}} (r : X.triangulation.Retriangulation) (s : X.Idx)

/-- For a retriangulation `r`, a face of Tau Ceti's vertex scheme of the complex of the
simplices of `r` in the closed stratum of `s` has at most `X.dim s + 1` vertices. -/
theorem card_le_of_mem_vertexScheme {σ : Finset
      (r.complex.restrictConvexHull (X.stratumComplex s).space).vertices}
    (hσ : σ ∈ (r.complex.restrictConvexHull
      (X.stratumComplex s).space).vertexScheme.toPreAbstractSimplicialComplex) :
    σ.card ≤ X.dim s + 1 := by
  classical
  have hmem := (SimplicialMap.map_le_iff _).mp (map_stratumVertexMap_vertexScheme r s).le hσ
  rw [← Finset.card_image_of_injective σ (stratumVertexMap_injective r s)]
  exact ((ofRetriangulation r).toPLCell.isPseudomanifold s).isPure.card_le hmem

variable [LinearOrder (r.complex.restrictConvexHull (X.stratumComplex s).space).vertices]

/-- For a retriangulation `r`, the map from the relative top cycles of
Tau Ceti's vertex scheme of the complex of the simplices of `r` lying in the closed stratum of `s`,
in degree `X.dim s`, to the orientation module of `s` in the cell `(ofRetriangulation r).toPLCell`
that `r` triangulates, given by the chain map of the relabelling `stratumVertexMap r s`. Its target
is the module of relative top cycles of the stratum subcomplex of `r` at `s`. -/
def stratumOrientationMap :
    relativeTopCycles (r.complex.restrictConvexHull
        (X.stratumComplex s).space).vertexScheme.toPreAbstractSimplicialComplex ℤ (X.dim s) →ₗ[ℤ]
      (ofRetriangulation r).toPLCell.orientation s :=
  (LinearEquiv.ofEq _ _
      (orientation_def (X := (ofRetriangulation r).toPLCell) s).symm).toLinearMap ∘ₗ
    relativeTopCyclesMap (K' := (ofRetriangulation r).toPLCell.subcomplex s)
      (k := (ofRetriangulation r).toPLCell.dim s) ℤ
      (map_stratumVertexMap_vertexScheme r s).le
      (map_stratumVertexMap_pseudomanifoldBoundary r s _).le

/-- The underlying chain of the image of a relative top cycle under `r.stratumOrientationMap s`
is its image under the chain map of the relabelling `stratumVertexMap r s`. -/
theorem coe_stratumOrientationMap_apply
    (z : relativeTopCycles (r.complex.restrictConvexHull
        (X.stratumComplex s).space).vertexScheme.toPreAbstractSimplicialComplex ℤ (X.dim s)) :
    (r.stratumOrientationMap s z : OrderedSimplicialChain
        (addSingletons (ofRetriangulation r).toPLCell.triangulation.ι
          ((ofRetriangulation r).toPLCell.subcomplex s)) ℤ
          ((ofRetriangulation r).toPLCell.dim s)) =
      OrderedSimplicialChain.map ℤ
        (addSingletonsMap (κ := (ofRetriangulation r).toPLCell.triangulation.ι)
          (stratumVertexMap r s)
          (map_stratumVertexMap_vertexScheme r s).le) (X.dim s) z := by
  rw [stratumOrientationMap, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearEquiv.coe_ofEq_apply]
  exact coe_relativeTopCyclesMap_apply _ _ z

/-- The map `r.stratumOrientationMap s` is the map of relative top cycles of the simplicial map
`stratumSimplicialMap r s`, read in the orientation module. -/
theorem stratumOrientationMap_apply
    (z : relativeTopCycles (r.complex.restrictConvexHull
        (X.stratumComplex s).space).vertexScheme.toPreAbstractSimplicialComplex ℤ (X.dim s)) :
    r.stratumOrientationMap s z =
      LinearEquiv.ofEq _ _ (orientation_def (X := (ofRetriangulation r).toPLCell) s).symm
        (relativeTopCyclesMap ℤ (map_stratumSimplicialMap_vertexScheme r s).le
          (map_stratumSimplicialMap_pseudomanifoldBoundary r s _).le z) := by
  apply Subtype.ext
  rw [r.coe_stratumOrientationMap_apply s z]
  refine Eq.trans ?_ (LinearEquiv.coe_ofEq_apply _ _).symm
  refine Eq.trans ?_ (coe_relativeTopCyclesMap_apply _ _ z).symm
  simp only [coe_stratumSimplicialMap]
  -- The two sides differ only in the vertex type, `Vertex r.complex`, which is that of
  -- `(ofRetriangulation r).toPLCell` by definition.
  rfl

/-- The map `r.stratumOrientationMap s` is injective. -/
theorem stratumOrientationMap_injective :
    Function.Injective (r.stratumOrientationMap s) :=
  (LinearEquiv.ofEq _ _
      (orientation_def (X := (ofRetriangulation r).toPLCell) s).symm).injective.comp
    (relativeTopCyclesMap_injective (stratumVertexMap_injective r s) _ _)

end OrderedTriangulation.Retriangulation

end SymplecticGeometry

end
