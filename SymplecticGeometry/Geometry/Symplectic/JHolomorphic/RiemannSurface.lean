/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Symplectic.JHolomorphic.RiemannSurface

/-!
# Injectivity of the differential of a pseudoholomorphic curve on a Riemann surface

Let `u` be a nonconstant `C¹` pseudoholomorphic map from a compact connected Riemann surface to
an almost complex manifold. Its real differential is injective at all but finitely many points:
`u` has finitely many critical points
(`TauCeti.finite_setOf_mfderiv_eq_zero_of_isPseudoholomorphic`), and at every other point its
differential is nonzero and complex linear, hence injective
(`TauCeti.IsPseudoholomorphicAt.injective_mfderiv_iff_ne_zero`).

## Main results

* `TauCeti.finite_setOf_not_injective_mfderiv_of_isPseudoholomorphic`: the points where the
  differential of `u` is not injective form a finite set.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  Lemma 2.4.1, for the critical points of a pseudoholomorphic curve.
-/

public section

open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace TauCeti

open SmoothAlmostComplexStructure

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ∞ S]
  {E H N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace N]
  [ChartedSpace H N] [IsManifold I ∞ N] {J : SmoothAlmostComplexStructure I N} {u : S → N}

/-- **The differential of a pseudoholomorphic curve is injective off a finite set.** On a
compact connected Riemann surface, a nonconstant `C¹` pseudoholomorphic map into an almost complex
manifold has injective real differential at all but finitely many points. -/
theorem finite_setOf_not_injective_mfderiv_of_isPseudoholomorphic [CompactSpace S]
    [PreconnectedSpace S] (hu : ContMDiff 𝓘(ℝ, ℂ) I 1 u)
    (hJu : IsPseudoholomorphic (ofComplexManifold ℂ S) J u) (hne : ∃ x₁ x₂, u x₁ ≠ u x₂) :
    {x | ¬ Function.Injective (mfderiv 𝓘(ℝ, ℂ) I u x)}.Finite := by
  simpa [(hJu.isPseudoholomorphicAt _).injective_mfderiv_iff_ne_zero] using
    finite_setOf_mfderiv_eq_zero_of_isPseudoholomorphic hu hJu hne

end TauCeti

end
