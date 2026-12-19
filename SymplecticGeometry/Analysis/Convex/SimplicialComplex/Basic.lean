/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Convex.SimplicialComplex.Basic

/-!
# Basic facts about geometric simplicial complexes

Facts about Mathlib's `Geometry.SimplicialComplex` that Mathlib and Tau Ceti do not state.

## Main results

* `Geometry.SimplicialComplex.finite_vertices`: a complex with finitely many simplices has
  finitely many vertices.
-/

public section

namespace Geometry.SimplicialComplex

variable {𝕜 E : Type*} [Ring 𝕜] [PartialOrder 𝕜] [AddCommGroup E] [Module 𝕜 E]
  {K : SimplicialComplex 𝕜 E}

/-- A geometric simplicial complex with finitely many simplices has finitely many vertices. -/
theorem finite_vertices (hK : K.faces.Finite) : K.vertices.Finite := by
  rw [vertices_eq]
  exact hK.biUnion fun t _ => t.finite_toSet

end Geometry.SimplicialComplex
