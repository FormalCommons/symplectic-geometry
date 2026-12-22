/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Geometric
public import SymplecticGeometry.AlgebraicTopology.SimplicialComplex.Realization.Support

/-!
# Polyhedra of subcomplexes in the realization of a geometric complex

Let `K` be a geometric simplicial complex in a real vector space `E`, and `L ≤ K` a subcomplex.
Read on the vertices of `K` (Tau Ceti's `PreAbstractSimplicialComplex.restrict`), the faces of `L`
form a subcomplex of the vertex scheme of `K`. This file shows that its polyhedron in the
realization of the vertex scheme of `K` (`AbstractSimplicialComplex.realizationPolyhedron`) is the
preimage of the underlying space of `L` under Tau Ceti's comparison map
`Geometry.SimplicialComplex.realizationToAmbient`.

## Main results

* `Geometry.SimplicialComplex.mem_realizationPolyhedron_restrict_iff`: a point of the realization
  of the vertex scheme of `K` lies in the polyhedron of `L` exactly when its image in `E` lies in
  the underlying space of `L`.

## References

* [C. P. Rourke, B. J. Sanderson,
  *Introduction to Piecewise-Linear Topology*][RourkeSanderson1972], Chapter 2
-/

public section

open AbstractSimplicialComplex

namespace Geometry.SimplicialComplex

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {K L : SimplicialComplex ℝ E}

/-- For a subcomplex `L ≤ K` of a geometric complex, a point of the realization of the vertex
scheme of `K` has its barycentric support in `L` exactly when its image in the ambient space lies
in the underlying space of `L`. -/
theorem mem_realizationPolyhedron_restrict_iff (hLK : L ≤ K) (y : Realization K.vertexScheme) :
    y ∈ realizationPolyhedron K.vertexScheme (L.toPreAbstractSimplicialComplex.restrict K.vertices)
      ↔ K.realizationToAmbient y ∈ L.space := by
  rw [mem_realizationPolyhedron, PreAbstractSimplicialComplex.mem_restrict_iff_map,
    ← PreAbstractSimplicialComplex.mem_faces]
  constructor
  · intro hy
    refine convexHull_subset_space hy ?_
    have h := realizationToAmbient_mem_convexHull_map_iff (carrier K.vertexScheme y) y
    rw [carrier_val] at h
    exact h.2 subset_rfl
  · intro hy
    obtain ⟨t, ht, hyt⟩ := mem_space_iff.1 hy
    have hsub := (realizationToAmbient_mem_convexHull_face_iff ⟨t, hLK ht⟩ y).1 hyt
    exact L.down_closed ht ((Finset.map_subset_map.2 hsub).trans
      (map_vertexSchemeFaceEquiv_symm_apply_coe ⟨t, hLK ht⟩).le) (support_nonempty _ y).map

end Geometry.SimplicialComplex

end
