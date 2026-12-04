/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Manifold.Complex.AlmostComplexStructure

/-!
# The almost complex structure of a complex manifold on tangent vectors

Tau Ceti's `TauCeti.SmoothAlmostComplexStructure.ofComplexManifold_apply` says that the almost
complex structure `ofComplexManifold E M` of a complex manifold `M` modelled on `E` is
multiplication by `i`, for a vector of the model space `E`. Stated so, it does not rewrite a goal
in which the structure is applied to a tangent vector. This file states the same fact for a
tangent vector at `x`, both for the endomorphism `toEndomorphism x` of the tangent space and for
the structure applied as a function.

## Main results

* `TauCeti.SmoothAlmostComplexStructure.toEndomorphism_ofComplexManifold_apply`: on a tangent
  vector `v` at `x`, the endomorphism of `ofComplexManifold E M` at `x` is `v ↦ i • v`.
* `TauCeti.SmoothAlmostComplexStructure.ofComplexManifold_apply_tangentSpace`: the same, for the
  structure applied as a function.

## References

* Daniel Huybrechts, *Complex Geometry: An Introduction*, Universitext, Springer, 2005,
  Section 2.6.
-/

public section

open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace TauCeti.SmoothAlmostComplexStructure

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [TopologicalSpace M]
  [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

/-- On a tangent vector `v` at `x` of a complex manifold `M` modelled on `E`, the endomorphism
of the tangent space at `x` given by the almost complex structure of `M` is multiplication by
`i`, the tangent space being `E`. -/
-- Not `@[simp]`: the right side is a vector of `E`, not of the tangent space, so rewriting with it
-- inside a form on the tangent space stops lemmas such as `SmoothForm.bilinFormAt_apply` from
-- matching.
theorem toEndomorphism_ofComplexManifold_apply (x : M) (v : TangentSpace 𝓘(ℝ, E) x) :
    (ofComplexManifold E M).toEndomorphism x v = Complex.I • (show E from v) :=
  ofComplexManifold_apply (E := E) x v

/-- On a tangent vector `v` at `x` of a complex manifold `M` modelled on `E`, the almost complex
structure of `M` is multiplication by `i`, the tangent space being `E`. -/
-- Not `@[simp]`, for the reason given at `toEndomorphism_ofComplexManifold_apply`.
theorem ofComplexManifold_apply_tangentSpace (x : M) (v : TangentSpace 𝓘(ℝ, E) x) :
    ofComplexManifold E M x v = Complex.I • (show E from v) :=
  ofComplexManifold_apply (E := E) x v

end TauCeti.SmoothAlmostComplexStructure

end
