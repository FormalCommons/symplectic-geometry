/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Geometry.Manifold.ContMDiff.Defs
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc

/-!
# `C^1` maps for the trivial complex models are `C^n` for every `n`

Let `M` be charted on a finite-dimensional complex normed space `E` and `N` on a complete complex
normed space `F`. A map `M → N` that is `C^1` at a point for the models `𝓘(ℂ, E)` and `𝓘(ℂ, F)`
is `C^n` there for every `n`, `n = ω` included. In the charts at the point and at its image, the
map is complex differentiable on a neighbourhood, hence analytic at the point
(`TauCeti.analyticAt_iff_eventually_differentiableAt_of_finiteDimensional`).

No compatibility of the charts is assumed: `ContMDiffAt` only reads the map in the charts at the
point and at its image, so `M` and `N` need not be manifolds. This is what distinguishes these
results from Tau Ceti's `MDifferentiable.contMDiff`, which allows any model with corners in place
of the trivial ones, but assumes `IsManifold` on both sides and a boundaryless source model.

## Main results

* `ContMDiffAt.of_one_complex`, `ContMDiff.of_one_complex`: a map which is `C^1` for the trivial
  complex models (at a point, globally) is `C^n` for every `n`.

## References

* Daniel Huybrechts, *Complex Geometry: An Introduction*, Chapter 1.
-/

public section

open scoped Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] {N : Type*} [TopologicalSpace N]
  [ChartedSpace F N] {n : WithTop ℕ∞} {f : M → N} {x : M}

/-- A map which is `C^1` at a point for the trivial complex models is `C^n` there for every `n`,
`n = ω` included. The charted spaces need not be manifolds. -/
theorem ContMDiffAt.of_one_complex (h : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, F) 1 f x) :
    ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, F) n f x := by
  rw [contMDiffAt_iff] at h ⊢
  simp only [modelWithCornersSelf_coe, Set.range_id, contDiffWithinAt_univ] at h ⊢
  refine ⟨h.1, ?_⟩
  -- The map read in the charts is complex differentiable near the point, hence analytic there.
  exact (TauCeti.analyticAt_iff_eventually_differentiableAt_of_finiteDimensional.2
    ((h.2.eventually (by simp)).mono fun _ hy ↦ hy.differentiableAt one_ne_zero)).contDiffAt

/-- A map which is `C^1` for the trivial complex models is `C^n` for every `n`, `n = ω`
included. The charted spaces need not be manifolds. -/
theorem ContMDiff.of_one_complex (h : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, F) 1 f) :
    ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, F) n f :=
  fun x ↦ (h x).of_one_complex

end
