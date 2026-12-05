/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Manifold.IsManifold.RestrictScalars

/-!
# Complex manifolds as real manifolds over the trivial real model

A `C^n` manifold modelled on `𝓘(ℂ, E)` is a `C^n` manifold modelled on `𝓘(ℝ, E)`, with the same
charts. Tau Ceti proves this as `IsManifold.restrictScalars`, which takes the complex structure
as an explicit argument, so instance search cannot use it. Tau Ceti's scoped instance
`TauCeti.ComplexManifold.isManifold_restrictScalars_real` gives the model
`𝓘(ℂ, E).restrictScalars ℝ`, which is not syntactically `𝓘(ℝ, E)`.

This file states the fact once, as `IsManifold.restrictScalars_real`, with the complex structure
as an instance argument. It is not a global instance: a file that works with the real structure
of a complex manifold turns it on with `attribute [local instance] IsManifold.restrictScalars_real`.
Having one named declaration, instead of a local instance in each such file, keeps two files that
both do this from declaring instances under the same automatic name.
-/

public section

open scoped Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {M : Type*} [TopologicalSpace M]
  [ChartedSpace E M] {n : WithTop ℕ∞}

/-- A `C^n` manifold modelled on `𝓘(ℂ, E)` is a `C^n` manifold modelled on `𝓘(ℝ, E)` with the
same charts. Meant for use as a local instance. -/
theorem IsManifold.restrictScalars_real [h : IsManifold 𝓘(ℂ, E) n M] :
    IsManifold 𝓘(ℝ, E) n M :=
  h.restrictScalars ℝ

end
