/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Geometric
public import SymplecticGeometry.AlgebraicTopology.SimplicialComplex.Realization.Support
import Mathlib.LinearAlgebra.AffineSpace.Combination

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
* `Geometry.SimplicialComplex.apply_realizationToAmbient`: a map that agrees with an affine map on
  each closed simplex of `K` takes the image in `E` of a point of the realization to the
  combination of the images of the vertices, with its barycentric coordinates as weights.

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

/-- If `f` agrees with an affine map on each closed simplex of `K`, then `f` sends the image in
`E` of a point of the realization of the vertex scheme of `K` to the combination of the images
of the vertices, weighted by the barycentric coordinates of the point. -/
theorem apply_realizationToAmbient {F : Type*} [AddCommGroup F] [Module ℝ F] {f : E → F}
    (haff : ∀ s ∈ K.faces, ∃ g : E →ᵃ[ℝ] F, Set.EqOn f g (convexHull ℝ (s : Set E)))
    (y : Realization K.vertexScheme) :
    f (K.realizationToAmbient y) =
      Finsupp.linearCombination ℝ (fun v : K.vertices => f v) y.val := by
  classical
  set S := y.val.support
  obtain ⟨g, hg⟩ := haff _ (mem_vertexScheme_iff.1 (support_mem K.vertexScheme y))
  have hw : ∑ v ∈ S, y.val v = 1 := Realization.sum_eq_one_of_support_subset _ y subset_rfl
  -- The point is a convex combination of the vertices of its carrier, where `f` is `g`.
  have hmem : ∑ v ∈ S, y.val v • (v : E) ∈
      convexHull ℝ ((S.map (Function.Embedding.subtype (· ∈ K.vertices)) : Finset E) : Set E) :=
    (convex_convexHull ℝ _).sum_mem (fun v _ => Realization.nonneg _ y v) hw fun v hv =>
      subset_convexHull ℝ _ (Finset.mem_coe.2 (Finset.mem_map_of_mem _ hv))
  have hvert (v : K.vertices) (hv : v ∈ S) : f v = g v :=
    hg (subset_convexHull ℝ _ (Finset.mem_coe.2 (Finset.mem_map_of_mem _ hv)))
  rw [realizationToAmbient_apply, Finsupp.linearCombination_apply, Finsupp.sum,
    Finsupp.linearCombination_apply, Finsupp.sum, hg hmem,
    ← S.affineCombination_eq_linear_combination _ _ hw, S.map_affineCombination _ _ hw,
    S.affineCombination_eq_linear_combination _ _ hw]
  exact Finset.sum_congr rfl fun v hv => by rw [Function.comp_apply, hvert v hv]

end Geometry.SimplicialComplex

end
