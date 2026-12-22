/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Convex.SimplicialComplex.Basic
public import Mathlib.Topology.LocallyFinite
public import SymplecticGeometry.Analysis.Convex.OpenSimplex
import TauCeti.Analysis.Convex.Extreme
import TauCeti.Analysis.Convex.SimplicialComplex.Carrier

/-!
# Basic facts about geometric simplicial complexes

Facts about Mathlib's `Geometry.SimplicialComplex` that Mathlib and Tau Ceti do not state.

## Main results

* `Geometry.SimplicialComplex.finite_vertices`: a complex with finitely many simplices has
  finitely many vertices.
* `Geometry.SimplicialComplex.locallyFinite_convexHull_of_le`: a subcomplex of a complex whose
  simplices form a locally finite family has the same property.
* `Geometry.SimplicialComplex.centroid_mem_intrinsicInterior_convexHull`: the centroid of a face
  lies in the intrinsic interior of the face's convex hull. This is
  `Finset.centroid_mem_intrinsicInterior_convexHull`, which rests on Tau Ceti's
  `AffineIndependent.centroid_mem_intrinsicInterior_convexHull`, read for a face of a complex.
* `Geometry.SimplicialComplex.subset_convexHull_of_mem_intrinsicInterior`: if a set `C` inside a
  face of a complex has a point of its intrinsic interior in the convex hull of a face `t`, then
  `C` lies in the convex hull of `t`.
-/

public section

namespace Geometry.SimplicialComplex

section Ring

variable {𝕜 E : Type*} [Ring 𝕜] [PartialOrder 𝕜] [AddCommGroup E] [Module 𝕜 E]
  {K L : SimplicialComplex 𝕜 E}

/-- A geometric simplicial complex with finitely many simplices has finitely many vertices. -/
theorem finite_vertices (hK : K.faces.Finite) : K.vertices.Finite := by
  rw [vertices_eq]
  exact hK.biUnion fun t _ => t.finite_toSet

/-- If the convex hulls of the faces of `L` form a locally finite family, so do those of the faces
of a subcomplex `K ≤ L`. -/
theorem locallyFinite_convexHull_of_le [TopologicalSpace E] (hKL : K ≤ L)
    (hL : LocallyFinite fun f : L.faces => convexHull 𝕜 (f : Set E)) :
    LocallyFinite fun f : K.faces => convexHull 𝕜 (f : Set E) :=
  hL.comp_injective (g := Set.inclusion hKL) (Set.inclusion_injective _)

end Ring

section Real

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : SimplicialComplex ℝ E}
  {s σ t : Finset E} {C : Set E} {x : E}

/-- The centroid of a face of a geometric simplicial complex lies in the intrinsic interior of the
face's convex hull. -/
theorem centroid_mem_intrinsicInterior_convexHull (hs : s ∈ K.faces) :
    s.centroid ℝ id ∈ intrinsicInterior ℝ (convexHull ℝ (s : Set E)) :=
  Finset.centroid_mem_intrinsicInterior_convexHull (K.nonempty_of_mem_faces hs) (K.indep hs)

/-- Let `C` be a subset of the convex hull of a face `σ` of a geometric simplicial complex, and `t`
a face. If a point of the intrinsic interior of `C` lies in the convex hull of `t`, then all of `C`
does. -/
theorem subset_convexHull_of_mem_intrinsicInterior (hσ : σ ∈ K.faces)
    (hCσ : C ⊆ convexHull ℝ (σ : Set E)) (ht : t ∈ K.faces) (hx : x ∈ intrinsicInterior ℝ C)
    (hxt : x ∈ convexHull ℝ (t : Set E)) : C ⊆ convexHull ℝ (t : Set E) := by
  -- `x` lies in the open simplex of a face `σ'` of `σ`, and `σ' ⊆ t`.
  obtain ⟨σ', hσ', hσ'σ, hxσ'⟩ :=
    exists_mem_faces_subset_mem_intrinsicInterior hσ (hCσ (intrinsicInterior_subset hx))
  have hσ't := subset_of_mem_intrinsicInterior_of_mem_convexHull hσ' ht hxσ' hxt
  -- The convex hull of `σ'` is an extreme subset of that of `σ` containing `x`.
  have hF : IsExtreme ℝ (convexHull ℝ (σ : Set E)) (convexHull ℝ (σ' : Set E)) := by
    simpa [Set.inter_eq_right.2 (Finset.coe_subset.2 hσ'σ)] using
      AffineIndependent.isExtreme_convexHull_inter (K.indep hσ) (σ' : Set E)
  exact (hF.subset_of_mem_intrinsicInterior hCσ (intrinsicInterior_subset hxσ') hx).trans
    (convexHull_mono (Finset.coe_subset.2 hσ't))

end Real

end Geometry.SimplicialComplex

end
