/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Analysis.Convex.SimplicialComplex.Carrier
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Geometric
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.SimplicialApproximation
import TauCeti.Topology.Homeomorph.SetCongr

/-!
# The carrier vertex map of a subdivision is a simplicial approximation of the identity

Let `L` be a subdivision of a geometric simplicial complex `K` in a real normed space. The
carrier vertex map `Geometry.SimplicialComplex.IsSubdivision.carrierSimplicialMap` sends each
vertex of `L` to a vertex of its carrier in `K`. This file shows that it is a simplicial
approximation, in the sense of Tau Ceti's
`PreAbstractSimplicialComplex.SimplicialMap.IsSimplicialApproximation`, of the identity of the
common underlying space `|L| = |K|`, read on the realizations of the vertex schemes.

The key fact is that the comparison map `Geometry.SimplicialComplex.realizationToAmbient` sends a
point of the realization of the vertex scheme of `K` to a point whose carrier in `K` is the
barycentric support of that point (`Geometry.SimplicialComplex.carrier_realizationToAmbient`).

## Main results

* `Geometry.SimplicialComplex.carrier_realizationToAmbient`: the carrier in `K` of the image of a
  point of the realization is its support, read as a finite set of points.
* `Geometry.SimplicialComplex.IsSubdivision.isSimplicialApproximation_carrierSimplicialMap`: the
  carrier vertex map is a simplicial approximation of every map between the realizations that
  commutes with the comparison maps into the ambient space.
* `IsSubdivision.vertexSchemeRealizationHomeomorph`, in the same namespace: the homeomorphism
  `|V(L)| ≃ |L| = |K| ≃ |V(K)|` built from Tau Ceti's
  `Geometry.SimplicialComplex.realizationHomeomorph`, which keeps images in the ambient space.
* `IsSubdivision.isSimplicialApproximation_carrierSimplicialMap_homeomorph`: in particular, the
  carrier vertex map is a simplicial approximation of that homeomorphism.

## References

* [C. P. Rourke, B. J. Sanderson, *Introduction to Piecewise-Linear Topology*][RourkeSanderson1972],
  Chapter 2 (carriers and simplicial approximation).
* [J. R. Munkres, *Elements of Algebraic Topology*][Munkres1984], §§14–16.
-/

public section

open AbstractSimplicialComplex Function

namespace Geometry.SimplicialComplex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {K L : SimplicialComplex ℝ E}

/-- The carrier in `K` of the image under the comparison map of a point `x` of the realization of
the vertex scheme of `K` is the barycentric support of `x`, read as a finite set of points. -/
theorem carrier_realizationToAmbient (x : Realization K.vertexScheme) :
    K.carrier (K.realizationToAmbient x) =
      x.val.support.map (Embedding.subtype (· ∈ K.vertices)) := by
  have hp := K.realizationToAmbient_mem_space x
  refine (carrier_subset_of_mem_convexHull
    (mem_vertexScheme_iff.1 (support_mem K.vertexScheme x)) ?_).antisymm ?_
  · simpa only [AbstractSimplicialComplex.carrier_val] using
      (realizationToAmbient_mem_convexHull_map_iff
        (AbstractSimplicialComplex.carrier K.vertexScheme x) x).2
        (AbstractSimplicialComplex.carrier_val _ x).ge
  · have hsub := (realizationToAmbient_mem_convexHull_face_iff ⟨_, carrier_mem_faces hp⟩ x).1
      (mem_convexHull_carrier hp)
    exact (Finset.map_subset_map.2 hsub).trans
      (map_vertexSchemeFaceEquiv_symm_apply_coe ⟨_, carrier_mem_faces hp⟩).le

/-- **The carrier vertex map is a simplicial approximation of the identity.** Let `L` subdivide
`K`. The carrier vertex map is a simplicial approximation of every map `φ` from the realization of
the vertex scheme of `L` to that of `K` under which the comparison maps into the ambient space
agree: for each point `x`, it sends the support of `x` into the support of `φ x`. -/
theorem IsSubdivision.isSimplicialApproximation_carrierSimplicialMap [DecidableEq K.vertices]
    (h : L.IsSubdivision K)
    {φ : Realization L.vertexScheme → Realization K.vertexScheme}
    (hφ : ∀ x, K.realizationToAmbient (φ x) = L.realizationToAmbient x) :
    h.carrierSimplicialMap.IsSimplicialApproximation φ := by
  rw [PreAbstractSimplicialComplex.SimplicialMap.isSimplicialApproximation_iff]
  intro x w hw
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hw
  have hp := L.realizationToAmbient_mem_space x
  -- The vertex `v` lies in the carrier of `p = |x|` in `L`, and `p` in the open simplex of that
  -- carrier, so the carrier vertex map sends `v` into the carrier of `p` in `K`.
  have hmem := h.carrierVertexMap_mem_carrier (carrier_mem_faces hp)
    (mem_intrinsicInterior_carrier hp) (v := v)
    (by simpa [carrier_realizationToAmbient] using hv)
  rw [← hφ x, carrier_realizationToAmbient] at hmem
  simpa using hmem

/-- For a subdivision `L` of `K` whose closed simplices, and those of `K`, form locally finite
families in the underlying space, the homeomorphism `|V(L)| ≃ |L| = |K| ≃ |V(K)|` between the
realizations of the vertex schemes, built from Tau Ceti's
`Geometry.SimplicialComplex.realizationHomeomorph`. -/
noncomputable def IsSubdivision.vertexSchemeRealizationHomeomorph (h : L.IsSubdivision K)
    (hL : LocallyFinite fun s : L.faces => ((↑) : L.space → E) ⁻¹' convexHull ℝ (s : Set E))
    (hK : LocallyFinite fun s : K.faces => ((↑) : K.space → E) ⁻¹' convexHull ℝ (s : Set E)) :
    Realization L.vertexScheme ≃ₜ Realization K.vertexScheme :=
  ((L.realizationHomeomorph hL).trans (Homeomorph.setCongr h.space_eq)).trans
    (K.realizationHomeomorph hK).symm

theorem IsSubdivision.vertexSchemeRealizationHomeomorph_def (h : L.IsSubdivision K)
    (hL : LocallyFinite fun s : L.faces => ((↑) : L.space → E) ⁻¹' convexHull ℝ (s : Set E))
    (hK : LocallyFinite fun s : K.faces => ((↑) : K.space → E) ⁻¹' convexHull ℝ (s : Set E)) :
    h.vertexSchemeRealizationHomeomorph hL hK =
      ((L.realizationHomeomorph hL).trans (Homeomorph.setCongr h.space_eq)).trans
        (K.realizationHomeomorph hK).symm :=
  (rfl)

/-- The homeomorphism `IsSubdivision.vertexSchemeRealizationHomeomorph` keeps the image of a point
in the ambient space. -/
@[simp]
theorem IsSubdivision.realizationToAmbient_vertexSchemeRealizationHomeomorph_apply
    (h : L.IsSubdivision K)
    (hL : LocallyFinite fun s : L.faces => ((↑) : L.space → E) ⁻¹' convexHull ℝ (s : Set E))
    (hK : LocallyFinite fun s : K.faces => ((↑) : K.space → E) ⁻¹' convexHull ℝ (s : Set E))
    (x : Realization L.vertexScheme) :
    K.realizationToAmbient (h.vertexSchemeRealizationHomeomorph hL hK x) =
      L.realizationToAmbient x := by
  simp [vertexSchemeRealizationHomeomorph_def, coe_realizationHomeomorph_apply]

/-- The inverse of `IsSubdivision.vertexSchemeRealizationHomeomorph` keeps the image of a point in
the ambient space. -/
@[simp]
theorem IsSubdivision.realizationToAmbient_vertexSchemeRealizationHomeomorph_symm_apply
    (h : L.IsSubdivision K)
    (hL : LocallyFinite fun s : L.faces => ((↑) : L.space → E) ⁻¹' convexHull ℝ (s : Set E))
    (hK : LocallyFinite fun s : K.faces => ((↑) : K.space → E) ⁻¹' convexHull ℝ (s : Set E))
    (y : Realization K.vertexScheme) :
    L.realizationToAmbient ((h.vertexSchemeRealizationHomeomorph hL hK).symm y) =
      K.realizationToAmbient y := by
  rw [← h.realizationToAmbient_vertexSchemeRealizationHomeomorph_apply hL hK,
    Homeomorph.apply_symm_apply]

/-- **The carrier vertex map approximates the identity of the polyhedron.** For a subdivision `L`
of `K` whose closed simplices, and those of `K`, form locally finite families in the underlying
space (for instance, finite complexes), the carrier vertex map is a simplicial approximation of
the homeomorphism `IsSubdivision.vertexSchemeRealizationHomeomorph`, `|V(L)| ≃ |L| = |K| ≃ |V(K)|`.
-/
theorem IsSubdivision.isSimplicialApproximation_carrierSimplicialMap_homeomorph
    [DecidableEq K.vertices] (h : L.IsSubdivision K)
    (hL : LocallyFinite fun s : L.faces => ((↑) : L.space → E) ⁻¹' convexHull ℝ (s : Set E))
    (hK : LocallyFinite fun s : K.faces => ((↑) : K.space → E) ⁻¹' convexHull ℝ (s : Set E)) :
    h.carrierSimplicialMap.IsSimplicialApproximation (h.vertexSchemeRealizationHomeomorph hL hK) :=
  h.isSimplicialApproximation_carrierSimplicialMap (by simp)

end Geometry.SimplicialComplex

end
