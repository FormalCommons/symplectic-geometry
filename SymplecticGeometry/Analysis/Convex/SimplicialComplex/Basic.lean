/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Convex.Intrinsic
public import Mathlib.Analysis.Convex.SimplicialComplex.Basic
public import Mathlib.Analysis.Normed.Module.Basic
import TauCeti.Analysis.Convex.OpenSimplex

/-!
# Basic facts about geometric simplicial complexes

Facts about Mathlib's `Geometry.SimplicialComplex` that Mathlib and Tau Ceti do not state.

## Main results

* `Geometry.SimplicialComplex.finite_vertices`: a complex with finitely many simplices has
  finitely many vertices.
* `Geometry.SimplicialComplex.centroid_mem_intrinsicInterior_convexHull`: the centroid of a face
  lies in the intrinsic interior of the face's convex hull. This is Tau Ceti's
  `AffineIndependent.centroid_mem_intrinsicInterior_convexHull`, read for a face of a complex.
-/

public section

namespace Geometry.SimplicialComplex

section Ring

variable {𝕜 E : Type*} [Ring 𝕜] [PartialOrder 𝕜] [AddCommGroup E] [Module 𝕜 E]
  {K : SimplicialComplex 𝕜 E}

/-- A geometric simplicial complex with finitely many simplices has finitely many vertices. -/
theorem finite_vertices (hK : K.faces.Finite) : K.vertices.Finite := by
  rw [vertices_eq]
  exact hK.biUnion fun t _ => t.finite_toSet

end Ring

section Real

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : SimplicialComplex ℝ E}
  {s : Finset E}

/-- The centroid of a face of a geometric simplicial complex lies in the intrinsic interior of the
face's convex hull. -/
theorem centroid_mem_intrinsicInterior_convexHull (hs : s ∈ K.faces) :
    s.centroid ℝ id ∈ intrinsicInterior ℝ (convexHull ℝ (s : Set E)) := by
  have : Nonempty s := (K.nonempty_of_mem_faces hs).coe_sort
  rw [← Finset.centroid_univ, ← Finset.setOfPred_mem, ← Subtype.range_coe_subtype]
  exact (K.indep hs).centroid_mem_intrinsicInterior_convexHull

end Real

end Geometry.SimplicialComplex
